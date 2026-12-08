"""
LibreLane plugin for the SRAM Metal4 obstruction view and tile power stripes.

Based on Ken Pettit's librelane_plugin_prism_pdn.py from
https://github.com/kdp1965/ihp-um-janestreet-prism.

LibreLane loads this file automatically, as it imports any librelane_plugin_*
module from the directory it runs in (the repository root). The "meta" block
in src/config.json runs the step right after OpenROAD.GeneratePDN.
"""
import os
import re
from decimal import Decimal
from hashlib import sha256
from pathlib import Path

from librelane.common import TclUtils
from librelane.config import Variable
from librelane.state import DesignFormat
from librelane.steps import Step, StepException
from librelane.steps.odb import OdbpyStep
from librelane.steps.openroad import Floorplan

HERE = os.path.dirname(os.path.abspath(__file__))

# The LEF bridges between VDD! and VDDARRAY! cover empty Metal4 in these
# specific PDK views. The digests bind the correction to the audited geometry.
SRAM_VIEWS = {
    "RM_IHPSG13_1P_256x64_c2_bm_bist": (
        "246405148ef9df63af32d955f20491c4d087678d03cbfec3eb3ad6653fc8d4c3",
        "3e069a7f0011eef53f69f8f2015497b123837e4be7d3102a2f9412920e5989d4",
    ),
    "RM_IHPSG13_1P_512x32_c2_bm_bist": (
        "6e483caff960deaeb97e69a205bbb811b94b4aba15d27d48658e9d5248733cfd",
        "c0da50c3e63190f49776e0f5127ae241500605f2f6c9cf6000b625a0772560d1",
    ),
}


def sram_pdn_lef(lef_path, gds_path, digests):
    """Open the obstruction bands at the shared VPWR port columns."""
    lef_bytes = lef_path.read_bytes()
    if (sha256(lef_bytes).hexdigest(), sha256(gds_path.read_bytes()).hexdigest()) != digests:
        raise StepException(f"SRAM LEF/GDS geometry needs re-audit before opening the PDN corridors: {lef_path}")

    lef = lef_bytes.decode("ascii")
    columns = {}
    for pin in ("VDD!", "VDDARRAY!"):
        # Both pins have only Metal4 rectangles in the audited abstracts.
        section = lef.split(f"  PIN {pin}\n", 1)[1].split(f"  END {pin}\n", 1)[0]
        columns[pin] = {
            (Decimal(x_min), Decimal(x_max))
            for x_min, x_max in re.findall(r"RECT (\S+) \S+ (\S+) \S+ ;", section)
        }

    clearance = Decimal("0.24")
    corridors = {(left - clearance, right + clearance) for left, right in columns["VDD!"] & columns["VDDARRAY!"]}
    layer_header = "    LAYER Metal4 SPACING 0.21 ;\n"
    pins, obs = lef.split("  OBS\n", 1)
    before, bands = obs.split(layer_header, 1)
    remaining = corridors.copy()

    def split_band(match):
        left, right = map(Decimal, match.groups())
        for cut_left, cut_right in corridors:
            if left < cut_left < cut_right < right:
                remaining.remove((cut_left, cut_right))
                return (
                    f"      RECT {left} 39.085 {cut_left} 45.205 ;\n"
                    f"      RECT {cut_right} 39.085 {right} 45.205 ;"
                )
        return match[0]

    bands = re.sub(r"^      RECT (\S+) 39\.085 (\S+) 45\.205 ;$", split_band, bands, flags=re.M)
    if not corridors or remaining:
        raise StepException(f"Could not find exactly one SRAM obstruction bridge per VPWR column in {lef_path}")
    return f"{pins}  OBS\n{before}{layer_header}{bands}"


@Step.factory.register()
class FloorplanWithSramPdnViews(Floorplan):
    id = "Project.FloorplanWithSramPdnViews"
    name = "Floorplan Init with SRAM PDN Corridors"

    def prepare_env(self, env, state):
        env = super().prepare_env(env, state)
        corrected_lefs = {}
        for name, macro in (self.config["MACROS"] or {}).items():
            if name not in SRAM_VIEWS:
                continue
            if len(macro.lef) != 1 or len(macro.gds) != 1:
                raise StepException(f"Expected one LEF/GDS pair for {name}")
            lef_path = Path(macro.lef[0])
            gds_path = Path(macro.gds[0])
            output = Path(env["STEP_DIR"]) / f"{name}.pdn.lef"
            output.write_bytes(sram_pdn_lef(lef_path, gds_path, SRAM_VIEWS[name]).encode("ascii"))
            corrected_lefs[lef_path] = output

        macro_lefs = self.toolbox.get_macro_views(self.config, DesignFormat.LEF)
        env["MACRO_LEFS"] = TclUtils.join([str(corrected_lefs.get(Path(lef), lef)) for lef in macro_lefs])
        return env


@Step.factory.register()
class ExtendPowerStripes(OdbpyStep):
    id = "Project.ExtendPowerStripes"
    name = "Extend Power Stripes Over the IHP SRAM"

    config_vars = [
        Variable("EXTEND_STRIPES_LAYER", str, "The tile's vertical single-layer PDN layer, which is also the layer of the IHP SRAM's power columns.", default="Metal4"),
        Variable("EXTEND_STRIPES_CLEARANCE", Decimal, "Spacing kept between a drawn stripe and the tile's signal pins on the stripe layer.", units="µm", default=Decimal("0.24")),
        Variable("EXTEND_STRIPES_PIN_FACE_MARGIN", Decimal, "No rail via stack within this distance of a macro edge that carries pins (the stack would block the pins' escape); 0 leaves pdngen's stacks alone.", units="µm", default=Decimal("3")),
        Variable("EXTEND_STRIPES_SRAM_ARRAY_EVERY_OTHER", bool, "In each bit-cell array of an IHP SRAM, add a VPWR/VGND stripe pair on every other available pair position (the grid's pairs stay; the macro's standard-cell band is left as the grid gives it).", default=False),
    ]

    def get_script_path(self):
        return os.path.join(HERE, "odb_stripes.py")

    def get_command(self):
        cmd = super().get_command() + [
            "--layer", self.config["EXTEND_STRIPES_LAYER"],
            "--clearance", str(self.config["EXTEND_STRIPES_CLEARANCE"]),
            "--pin-face-margin", str(self.config["EXTEND_STRIPES_PIN_FACE_MARGIN"]),
        ]
        if self.config["EXTEND_STRIPES_SRAM_ARRAY_EVERY_OTHER"]:
            cmd += ["--sram-array-every-other"]
        return cmd
