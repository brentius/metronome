(* Library protocols written with Score_dsl. Each renders to the score in scores/*.score; the
   CI job parses and checks the rendered text with the Python reference (code/score) and
   compares its codec waveforms with the hand-written library score of the same name in
   code/score/lib/. *)

open! Base
open Score_dsl

(* code/score/lib/uart_8n1.score *)
let uart_8n1 =
  score
    ~name:"uart_8n1"
    ~roles:("sender", "receiver")
    ~wires:[ wire "tx" Out ~drive:Push_pull ~idle:High ~by:"sender" ]
    ~clock:
      (clock
         (Hz 115200)
         ~tolerance:3
         [ "sender", generated (); "receiver", started_by "tx" Fall ])
    ~symbols:[ symbol "bit" ~params:[ "d" ] [ "tx", "d" ] ~samples:[ Some "tx", At_percent 50 ] ]
    ~bits:(bits Lsb_first)
    ~grammar:
      Grammar.
        [ prod "line" (star (sym "char"))
        ; prod
            "char"
            (seq
               [ sym "bit" ~args:[ "0" ] (* start bit *)
               ; field "data" (U 8)
               ; sym "bit" ~args:[ "1" ] (* stop bit *)
               ; gap_beats 0
               ])
        ]
    ()
;;

(* code/score/lib/spi_mode0.score *)
let spi_mode0 =
  let sample_at_sck_rise w = Some w, At_edge ("sck", Rise) in
  score
    ~name:"spi_mode0"
    ~roles:("controller", "peripheral")
    ~wires:
      [ wire "sck" Out ~idle:Low ~by:"controller"
      ; wire "cs_n" Out ~idle:High ~by:"controller"
      ; wire "mosi" Out ~idle:Low ~by:"controller"
      ; wire "miso" Out ~idle:Low ~by:"peripheral"
      ]
    ~clock:
      (clock
         (MHz 1)
         ~split:[ 50 ]
         [ "controller", generated ()
         ; "peripheral", follow "sck" Fall ~capture:("sck", Rise)
         ])
    ~symbols:
      [ symbol
          "bit"
          ~params:[ "m"; "s" ]
          [ "sck", "01"; "cs_n", "0"; "mosi", "m"; "miso", "s" ]
          ~samples:[ sample_at_sck_rise "mosi"; sample_at_sck_rise "miso" ]
      ; symbol "select" [ "sck", "0"; "cs_n", "0" ]
      ; symbol "deselect" [ "sck", "0"; "cs_n", "1" ]
      ]
    ~recognise:[ edge_event "cs_on" "cs_n" Fall; edge_event "cs_off" "cs_n" Rise ]
    ~bits:(bits Msb_first)
    ~grammar:
      Grammar.
        [ prod "bus" (star (sym "transfer"))
        ; prod
            "transfer"
            (seq
               [ sym "select"
               ; star
                   (dup (field "out" (U 8) ~by:"controller") (field "in" (U 8) ~by:"peripheral"))
               ; sym "deselect"
               ])
        ]
    ~aborts:[ abort ~on:"cs_off" "bus" ]
    ()
;;

(* code/score/lib/hdlc.score: zero-bit insertion, CRC-16/X-25 FCS *)
let hdlc =
  score
    ~name:"hdlc"
    ~roles:("sender", "receiver")
    ~uses:[ "std" ]
    ~wires:
      [ wire "clk" Out ~drive:Push_pull ~idle:Low ~by:"sender"
      ; wire "d" Out ~drive:Push_pull ~idle:Low ~by:"sender"
      ]
    ~clock:
      (clock
         (MHz 1)
         ~split:[ 50 ]
         [ "sender", generated (); "receiver", follow "clk" Fall ~capture:("clk", Rise) ])
    ~symbols:
      [ symbol
          "bit"
          ~params:[ "v" ]
          [ "clk", "01"; "d", "v" ]
          ~samples:[ Some "d", At_edge ("clk", Rise) ]
      ; symbol "idle" [ "clk", "0"; "d", "0" ]
      ]
    ~bits:(bits Lsb_first ~stuff:(Some 0, 5, Ones))
    ~crcs:
      [ crc
          ~name:"crc16_x25"
          ~width:16
          ~poly:0x1021
          ~init:0xFFFF
          ~refin:true
          ~refout:true
          ~xorout:0xFFFF
          ()
      ]
    ~grammar:
      Grammar.
        [ prod "link" (star (sym "frame"))
        ; prod
            "frame"
            (seq
               [ sym "flag"
               ; field "addr" (U 8)
               ; field "ctrl" (U 8)
               ; field "info" (Bytes 4)
               ; field
                   "fcs"
                   (Crc
                      { crc = "crc16_x25"
                      ; first = "addr"
                      ; last = Some "info"
                      ; order = Some Lsb_first
                      })
               ; sym "flag"
               ])
        ; prod
            "flag"
            (seq (List.map [ 0; 1; 1; 1; 1; 1; 1; 0 ] ~f:(fun b -> sym "bit" ~args:[ Int.to_string b ])))
        ]
    ()
;;

let all = [ uart_8n1; spi_mode0; hdlc ]
