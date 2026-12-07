(* Render the Score_dsl examples (UART 8N1, SPI mode 0, HDLC) as .score files.

   dune exec bin/emit_scores.exe -- OUTDIR     (default: scores/out)

   Exits with status 1 when Score_dsl.check reports a problem in any example. *)

open! Base
open Hardcaml_metronome

let () =
  let argv = Stdlib.Sys.argv in
  let dir = if Array.length argv > 1 then argv.(1) else "scores/out" in
  (try Stdlib.Sys.mkdir dir 0o755 with
   | Stdlib.Sys_error _ -> ());
  let bad = ref false in
  List.iter Score_examples.all ~f:(fun s ->
    let name = Score_dsl.name s in
    (match Score_dsl.check s with
     | [] -> ()
     | problems ->
       bad := true;
       List.iter problems ~f:(fun p -> Stdio.eprintf "%s: %s\n" name p));
    let path = Stdlib.Filename.concat dir (name ^ ".score") in
    Stdio.Out_channel.write_all path ~data:(Score_dsl.to_string s);
    Stdio.printf "wrote %s\n" path);
  if !bad then Stdlib.exit 1
;;
