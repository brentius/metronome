(* Score_dsl: the examples are well formed and render exactly to the checked-in goldens in
   scores/ (which code/hardcaml/scores/check_scores.py validates with the Python reference
   parser, checker and codec). Also exercises the renderer's precedence and the checker. *)

open! Base
open Hardcaml_metronome
open Score_dsl

let golden name =
  (* dune runs tests from _build/default/test; the goldens are copied by the (deps) rule *)
  Stdio.In_channel.read_all (Stdlib.Filename.concat "../scores" (name ^ ".score"))
;;

let test_examples_check () =
  List.iter Score_examples.all ~f:(fun s ->
    Alcotest.(check (list string)) (name s ^ " is well formed") [] (check s))
;;

let test_examples_golden () =
  List.iter Score_examples.all ~f:(fun s ->
    Alcotest.(check string) (name s ^ " matches scores/") (golden (name s)) (to_string s))
;;

let test_precedence () =
  let open Grammar in
  let body =
    alt [ seq [ sym "a"; sym "b" ]; star (dup (sym "c") (alt [ sym "d"; sym "e" ])) ]
  in
  let s =
    score
      ~name:"p"
      ~roles:("x", "y")
      ~wires:[ wire "w" Out ~by:"x" ]
      ~clock:(clock (KHz 10) [ "x", generated () ])
      ~symbols:(List.map [ "a"; "b"; "c"; "d"; "e" ] ~f:(fun n -> symbol n [ "w", "1" ]))
      ~grammar:[ prod "top" body ]
      ()
  in
  let text = to_string s in
  Alcotest.(check bool)
    "braces where precedence needs them"
    true
    (String.is_substring text ~substring:"  top = a b | { c || { d | e } }*")
;;

let test_checker_finds_errors () =
  let s =
    score
      ~name:"bad"
      ~roles:("x", "x")
      ~wires:[ wire "w" Out ~by:"z" ]
      ~clock:(clock (MHz 1) ~split:[ 50 ] [ "x", follow "nowire" Rise ])
      ~symbols:[ symbol "b" [ "w", "011" ] ]
      ~grammar:Grammar.[ prod "top" (seq [ sym "b"; sym "missing" ]) ]
      ()
  in
  let errs = check s in
  List.iter
    [ "roles must differ"; "unknown role z"; "unknown wire nowire"; "3 characters"; "missing" ]
    ~f:(fun frag ->
      Alcotest.(check bool)
        ("reports " ^ frag)
        true
        (List.exists errs ~f:(fun e -> String.is_substring e ~substring:frag)))
;;

let () =
  Alcotest.run
    "score_dsl"
    [ ( "score_dsl"
      , [ Alcotest.test_case "examples are well formed" `Quick test_examples_check
        ; Alcotest.test_case "examples render to the goldens" `Quick test_examples_golden
        ; Alcotest.test_case "grammar precedence" `Quick test_precedence
        ; Alcotest.test_case "checker" `Quick test_checker_finds_errors
        ] )
    ]
;;
