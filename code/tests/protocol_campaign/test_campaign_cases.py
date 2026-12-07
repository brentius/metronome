"""Fast checks for protocol contracts before running full-chip simulation."""

import json

import pytest

import campaign
from protocol_decode import validate, verify_decoder_negative_control


def test_original_cases_are_registered():
    assert {"weave_strobe", "credit_pulse", "triad_route"} <= set(campaign.ALL_CASES)
    assert campaign.ALL_CASES[:len(campaign.CASES)] == list(campaign.CASES)
    assert len(campaign.ALL_CASES) == len(set(campaign.ALL_CASES))


def test_winbond_dual_read_lane_order():
    # W25Q32JV Fig. 18: IO1 carries the higher bit of each dual output pair.
    # The second pair of 0xDE is 01, so IO1 (O3) is low and IO0 (O2) high.
    case = campaign.get_case("qspi_dual_io_fragment")
    assert case.cells[85] == 0b0101


def test_i2s_word_select_leads_both_channel_words():
    # NXP UM11732 Figure 1: WS changes one BCLK before the next word's MSB.
    cells = campaign.get_case("i2s_philips").cells
    sampled = [current for previous, current in zip(cells, cells[1:]) if not previous & 1 and current & 1]
    assert [(word >> 1) & 1 for word in sampled] == [0] * 16 + [1] * 16 + [0]


@pytest.mark.parametrize("name", campaign.ALL_CASES)
def test_wire_contract(name):
    scenario = campaign.build(name)
    words = scenario.campaign["expected_words"]
    assert scenario.proto.name == name
    assert len(words) == len(scenario.campaign["oe_expected"])
    assert json.loads(json.dumps(validate(name, words)))
    if name not in campaign.CASES:
        assert (campaign.EXTENDED_CASES[name] / "README.md").is_file()
        assert verify_decoder_negative_control(name, words)
