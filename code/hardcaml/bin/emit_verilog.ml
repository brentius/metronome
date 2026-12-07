(* Print the Hardcaml twin of md2_line as Verilog on stdout.

   dune exec bin/emit_verilog.exe                      -> module md2_line_hc
   dune exec bin/emit_verilog.exe -- -name md2_line    -> module md2_line (drop-in name) *)

open! Base
open Hardcaml

let () =
  let name = ref "md2_line_hc" in
  Stdlib.Arg.parse
    [ "-name", Stdlib.Arg.Set_string name, "NAME  Verilog module name (default md2_line_hc)" ]
    (fun a -> raise (Stdlib.Arg.Bad ("unexpected argument " ^ a)))
    "emit_verilog [-name NAME]";
  Rtl.print Verilog (Hardcaml_metronome.Md2_line.circuit ~name:!name ())
;;
