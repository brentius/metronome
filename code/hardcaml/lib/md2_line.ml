(* Hardcaml twin of src/md2_line.v (Metronome v5). Each block below names the section of the
   Verilog it mirrors. Keep the two files in lock step; the Yosys/EQY harness in equiv/ proves
   the emitted line with the line-coding table (HAS_LCT = 1) equivalent in CI. *)

open! Base
open Hardcaml

module Map = struct
  (* src/md2_map.vh: HS_LINE, HS_LCT and HO_LINE_* *)
  let cfg_bits = 8 * 32
  let lct_bits = 8 * 16
  let ho_line_inc = 0
  let ho_line_mod = 2
  let ho_line_t0 = 4
  let ho_line_t1 = 6
  let ho_line_t2 = 8
  let ho_line_pre = 10
  let ho_line_wlo = 12
  let ho_line_whi = 14
  let ho_line_edge = 16
  let ho_line_t0edge = 17
  let ho_line_pins = 18
  let ho_line_snap = 19
  let ho_line_lut0 = 20
  let ho_line_lut1 = 24
  let ho_line_hold = 28
  let ho_line_mod2 = 29
  let ho_line_v5 = 31
end

module Line_cfg = struct
  type t =
    { inc : int
    ; mod_ : int
    ; t0 : int
    ; t1 : int
    ; t2 : int
    ; pre : int
    ; wlo : int
    ; whi : int
    ; edge : int
    ; t0edge : int
    ; pins : int
    ; snap : int
    ; lut0 : int
    ; lut1 : int
    ; hold : int
    ; mod2 : int
    ; v5 : int
    }

  let zero =
    { inc = 0
    ; mod_ = 0
    ; t0 = 0
    ; t1 = 0
    ; t2 = 0
    ; pre = 0
    ; wlo = 0
    ; whi = 0
    ; edge = 0
    ; t0edge = 0
    ; pins = 0
    ; snap = 0
    ; lut0 = 0
    ; lut1 = 0
    ; hold = 0
    ; mod2 = 0
    ; v5 = 0
    }
  ;;

  let to_bytes t =
    let b = Array.create ~len:32 0 in
    let put off nbytes v =
      for i = 0 to nbytes - 1 do
        b.(off + i) <- (v lsr (8 * i)) land 0xff
      done
    in
    put Map.ho_line_inc 2 t.inc;
    put Map.ho_line_mod 2 t.mod_;
    put Map.ho_line_t0 2 t.t0;
    put Map.ho_line_t1 2 t.t1;
    put Map.ho_line_t2 2 t.t2;
    put Map.ho_line_pre 2 t.pre;
    put Map.ho_line_wlo 2 t.wlo;
    put Map.ho_line_whi 2 t.whi;
    put Map.ho_line_edge 1 t.edge;
    put Map.ho_line_t0edge 1 t.t0edge;
    put Map.ho_line_pins 1 t.pins;
    put Map.ho_line_snap 1 t.snap;
    put Map.ho_line_lut0 4 t.lut0;
    put Map.ho_line_lut1 4 t.lut1;
    put Map.ho_line_hold 1 t.hold;
    put Map.ho_line_mod2 2 t.mod2;
    put Map.ho_line_v5 1 t.v5;
    b
  ;;

  let to_bits t =
    to_bytes t |> Array.to_list |> List.map ~f:(Bits.of_int ~width:8) |> Bits.concat_lsb
  ;;
end

module I = struct
  type 'a t =
    { clk : 'a
    ; rst_n : 'a
    ; frz : 'a
    ; cfg : 'a [@bits Map.cfg_bits]
    ; lvl : 'a [@bits 16]
    ; rise : 'a [@bits 16]
    ; fall : 'a [@bits 16]
    ; tx_ok_s : 'a [@bits 2]
    ; tx_end_s : 'a [@bits 2]
    ; tx_bit_s : 'a [@bits 2]
    ; rx_ok_s : 'a [@bits 2]
    ; lct_tab : 'a [@bits Map.lct_bits]
    ; ctl_we : 'a
    ; ctl_d : 'a [@bits 3]
    ; sym_we : 'a
    ; sym_op : 'a [@bits 2]
    ; sym_d : 'a [@bits 4]
    ; h_ph_we : 'a [@bits 2]
    ; h_ctl_we : 'a
    ; h_stat_we : 'a
    ; h_d : 'a [@bits 8]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { auto_adv : 'a
    ; tx_sel : 'a
    ; rx_we : 'a
    ; rx_bit : 'a
    ; rx_sel : 'a
    ; beat : 'a
    ; tap : 'a [@bits 3]
    ; in_sym : 'a [@bits 2]
    ; cap : 'a [@bits 5]
    ; sp : 'a
    ; ph : 'a [@bits 16]
    ; run : 'a
    ; arm : 'a
    ; ren : 'a
    ; fired : 'a [@bits 3]
    ; held : 'a
    ; staged : 'a [@bits 4]
    ; committed : 'a [@bits 4]
    ; tapmiss : 'a
    ; lct_err : 'a
    ; seg : 'a [@bits 2]
    ; pina : 'a
    ; pinb : 'a
    ; pina_rise : 'a
    ; pina_fall : 'a
    }
  [@@deriving hardcaml]
end

(* The signals the g_lct / g_no_lct generate blocks of the Verilog drive. *)
type lct_path =
  { use_tx : Signal.t (* lct_tx *)
  ; use_rx : Signal.t (* lct_rx *)
  ; hold_start : Signal.t
  ; hold_step : Signal.t
  ; raw_rx : Signal.t
  ; out0_step : Signal.t
  ; sym_start : Signal.t
  ; sym_step : Signal.t
  ; err_q : Signal.t
  ; update : Signal.t -> unit (* clocks the LCT registers; the argument is tx_beat *)
  }

let create ?(has_lct = true) (i : Signal.t I.t) : Signal.t O.t =
  let open Signal in
  (* [named] instead of infix [--]: [--] binds tighter than [&:]/[|:] *)
  let named name s = Signal.( -- ) s name in
  (* ------------------------------------------------------------ state *)
  let spec = Reg_spec.create ~clock:i.clk () in
  let qv (v : Always.Variable.t) = v.Always.Variable.value in
  let reg ?name width =
    let v = Always.Variable.reg spec ~enable:vdd ~width in
    Option.iter name ~f:(fun n -> ignore (named n (qv v) : Signal.t));
    v
  in
  (* registers that are also output ports are left unnamed: Hardcaml names them after the port *)
  let ph = reg 16 in
  let run = reg 1 in
  let arm = reg 1 in
  let ren = reg 1 in
  let sp = reg 1 in
  let fired = reg 3 in
  let held = reg 1 in
  let staged = reg 4 in
  let committed = reg 4 in
  let tapmiss = reg 1 in
  let sc = reg ~name:"sc" 1 in
  let first = reg ~name:"first" 1 in
  let w = reg ~name:"w" 4 in
  let sn = reg ~name:"sn" 4 in
  let rem = reg ~name:"rem" 1 in
  let snap_d = reg ~name:"snap_d" 1 in
  let ph_q = qv ph
  and run_q = qv run
  and arm_q = qv arm
  and ren_q = qv ren
  and fired_q = qv fired
  and staged_q = qv staged
  and committed_q = qv committed in
  (* ------------------------------------------------------------ configuration fields *)
  let field off width = i.cfg.:[(8 * off) + width - 1, 8 * off] in
  let c_inc = field Map.ho_line_inc 16 in
  let c_mod = field Map.ho_line_mod 16 in
  let c_t0 = field Map.ho_line_t0 16 in
  let c_t1 = field Map.ho_line_t1 16 in
  let c_t2 = field Map.ho_line_t2 16 in
  let c_pre = field Map.ho_line_pre 16 in
  let c_wlo = field Map.ho_line_wlo 16 in
  let c_whi = field Map.ho_line_whi 16 in
  let c_edge = field Map.ho_line_edge 8 in
  let c_t0e = field Map.ho_line_t0edge 8 in
  let c_pins = field Map.ho_line_pins 8 in
  let c_snap = field Map.ho_line_snap 2 in
  let c_lut0 = field Map.ho_line_lut0 32 in
  let c_lut1 = field Map.ho_line_lut1 32 in
  let c_hold = field Map.ho_line_hold 8 in
  let c_mod2 = field Map.ho_line_mod2 16 in
  let c_v5 = field Map.ho_line_v5 8 in
  let c_wen = c_edge.:(6) in
  let c_follow = c_edge.:(7) in
  let c_t0src = c_t0e.:(6) in
  let c_tmmask = c_t0e.:(7) in
  let c_hpin = c_hold.:[3, 0] in
  let c_hlvl = c_hold.:(4) in
  let c_htap = c_hold.:[6, 5] in
  let c_hen = c_hold.:(7) in
  (* v[sel] for a 4/5-bit index into a 16/32-bit vector: mux over the bits, LSB first *)
  let index v sel = mux sel (bits_lsb v) in
  (* function esel: polarity 0 none, 1 rise, 2 fall, 3 either *)
  let esel pin pol =
    let r = index i.rise pin
    and f = index i.fall pin in
    mux pol [ gnd; r; f; r |: f ]
  in
  (* function mod2_selected (D53): MOD2_SEL 1/2/3 picks symbol bit 0/1/3 *)
  let mod2_selected sym = mux c_v5.:[1, 0] [ gnd; sym.:(0); sym.:(1); sym.:(3) ] in
  (* ------------------------------------------------------------ beat generator *)
  let nfrz = ~:(i.frz) in
  let edg = named "edg" (esel c_edge.:[3, 0] c_edge.:[5, 4] &: nfrz) in
  let e0 = named "e0" (esel c_t0e.:[3, 0] c_t0e.:[5, 4] &: nfrz) in
  let runa = named "runa" (run_q &: nfrz) in
  let inwin =
    named
      "inwin"
      (mux2
        (c_wlo <=: c_whi)
        (c_wlo <=: ph_q &: (ph_q <=: c_whi))
        (ph_q >=: c_wlo |: (ph_q <=: c_whi)))
  in
  let start = named "start" (edg &: arm_q &: ~:run_q) in
  let accept = named "accept" (edg &: run_q &: ren_q &: (~:c_wen |: inwin)) in
  let n = named "n" (uresize ph_q 17 +: uresize c_inc 17) in
  let eff_m2 = named "eff_m2" (mod2_selected committed_q) in
  let eff_mod = named "eff_mod" (mux2 eff_m2 c_mod2 c_mod) in
  let over = named "over" (n >=: uresize eff_mod 17) in
  let nxw = named "nxw" (n -: uresize eff_mod 17) in
  let nx = named "nx" (mux2 over nxw.:[15, 0] n.:[15, 0]) in
  (* function crossing: tap at t crossed by this cycle's advance from p to x *)
  let crossing t ~p ~x ~o = mux2 o (t >: p |: (t <=: x)) (p <: t &: (t <=: x)) in
  let tk = [| c_t0; c_t1; c_t2 |] in
  (* v5 timing (report 7.5 Option B): compare the taps against both moduli in parallel and
     select by eff_m2, so the tap compares no longer wait for the modulus mux *)
  let tlt_m1 = named "tlt_m1" (concat_msb [ c_t2 <: c_mod; c_t1 <: c_mod; c_t0 <: c_mod ]) in
  let tlt_m2 = named "tlt_m2" (concat_msb [ c_t2 <: c_mod2; c_t1 <: c_mod2; c_t0 <: c_mod2 ]) in
  let tlt_v = named "tlt" (mux2 eff_m2 tlt_m2 tlt_m1) in
  let tlt = [| tlt_v.:(0); tlt_v.:(1); tlt_v.:(2) |] in
  (* ------------------------------------------------------------ hold *)
  (* (htap == 0) ? t0 : (htap == 1) ? t1 : t2  -- Hardcaml mux repeats the last entry for 3 *)
  let th = named "th" (mux c_htap [ c_t0; c_t1; c_t2 ]) in
  let h_tok =
    named
      "h_tok"
      (c_htap <>: of_int ~width:2 3
      &: ~:(c_htap ==: of_int ~width:2 0 &: c_t0src)
      &: mux c_htap [ tlt.(0); tlt.(1); tlt.(2) ])
  in
  let hold =
    named
      "hold"
      (c_hen
      &: runa
      &: ~:accept
      &: h_tok
      &: crossing th ~p:ph_q ~x:nx ~o:over
      &: (index i.lvl c_hpin ^: c_hlvl))
  in
  let adv = named "adv" (runa &: ~:accept &: ~:hold) in
  let wrap = named "wrap" (adv &: over) in
  let beat = mux2 c_follow accept wrap in
  (* ------------------------------------------------------------ taps *)
  let ph_cross0 = adv &: tlt.(0) &: crossing c_t0 ~p:ph_q ~x:nx ~o:over in
  let ph_next0 = ph_cross0 &: beat &: over &: (c_t0 <=: nx) in
  let en0 = mux2 c_t0src (c_t0e.:[5, 4] <>: zero 2) tlt.(0) in
  let cross0 = mux2 c_t0src (run_q &: e0) ph_cross0 in
  let next0 = mux2 c_t0src (run_q &: e0 &: beat) ph_next0 in
  let phase_tap k =
    let cross = adv &: tlt.(k) &: crossing tk.(k) ~p:ph_q ~x:nx ~o:over in
    let next = cross &: beat &: over &: (tk.(k) <=: nx) in
    tlt.(k), cross, next
  in
  let en1, cross1, next1 = phase_tap 1 in
  let en2, cross2, next2 = phase_tap 2 in
  let en_k = named "en_k" (concat_msb [ en2; en1; en0 ]) in
  let cross_k = named "cross_k" (concat_msb [ cross2; cross1; cross0 ]) in
  let next_k = named "next_k" (concat_msb [ next2; next1; next0 ]) in
  let cur_k = named "cur_k" (cross_k &: ~:next_k) in
  let tap = cur_k &: ~:fired_q |: next_k in
  (* FIRST (D28): an edge-sourced tap 0 does not count as missed in the starting beat *)
  let miss_ok = named "miss_ok" (concat_msb [ vdd; vdd; ~:(c_t0src &: qv first) ]) in
  let miss_ev = named "miss_ev" (beat &: reduce ~f:( |: ) (bits_lsb (en_k &: ~:fired_q &: ~:cur_k &: miss_ok))) in
  let tapmiss_ev = named "tapmiss_ev" (miss_ev &: ~:c_tmmask) in
  let fired_next = named "fired_next" (mux2 beat next_k (fired_q |: cur_k)) in
  let seg = uresize fired_q.:(0) 2 +: uresize fired_q.:(1) 2 +: uresize fired_q.:(2) 2 in
  (* ------------------------------------------------------------ capture, snapshot, input symbol *)
  let pina = index i.lvl c_pins.:[3, 0] in
  let pinb = index i.lvl c_pins.:[7, 4] in
  let pina_rise = index i.rise c_pins.:[3, 0] in
  let pina_fall = index i.fall c_pins.:[3, 0] in
  let w_q = qv w in
  let w_next =
    named
      "w_next"
      (concat_msb
        [ mux2 tap.:(1) pinb w_q.:(3)
        ; mux2 tap.:(2) pina w_q.:(2)
        ; mux2 tap.:(1) pina w_q.:(1)
        ; mux2 tap.:(0) pina w_q.:(0)
        ])
  in
  (* (c_snap == 3) ? beat : tap[c_snap] *)
  let snap = named "snap" (mux c_snap [ tap.:(0); tap.:(1); tap.:(2); beat ]) in
  let cap = concat_msb [ qv rem; qv sn ] in
  let in_sym = concat_msb [ index c_lut1 cap; index c_lut0 cap ] in
  (* ------------------------------------------------------------ next state *)
  let ph_c = named "ph_c" (mux2 (start |: accept) c_pre (mux2 adv nx ph_q)) in
  let run_c = named "run_c" (mux2 i.ctl_we i.ctl_d.:(0) (run_q |: start)) in
  let arm_c = named "arm_c" (mux2 i.ctl_we i.ctl_d.:(1) (arm_q &: ~:start)) in
  let ren_c = named "ren_c" (mux2 i.ctl_we i.ctl_d.:(2) ren_q) in
  let run_f = named "run_f" (mux2 i.h_ctl_we i.h_d.:(0) run_c) in
  let ph_f =
    named
      "ph_f"
      (mux2
        i.h_ph_we.:(0)
        (concat_msb [ ph_c.:[15, 8]; i.h_d ])
        (mux2 i.h_ph_we.:(1) (concat_msb [ i.h_d; ph_c.:[7, 0] ]) ph_c))
  in
  let starting = named "starting" (run_f &: ~:run_q) in
  (* sym_op: 0 SYM, 1 DBIT, 2 XOR, 3 XOR (Verilog `default`) *)
  let staged_n =
    named
      "staged_n"
      (mux2
        i.sym_we
        (mux
           i.sym_op
           [ i.sym_d
           ; concat_msb [ staged_q.:[3, 1]; i.sym_d.:(0) ]
           ; staged_q ^: i.sym_d
           ])
        staged_q)
  in
  (* ------------------------------------------------------------ direct stream paths (D54, D55) *)
  let ser_tx = c_v5.:(2) in
  let ser_rx = c_v5.:(3) in
  let tx_sel = c_v5.:(4) in
  let rx_sel = tx_sel ^: (ser_tx &: ser_rx) in
  let tx_ok = named "tx_ok" (index i.tx_ok_s tx_sel &: nfrz) in
  let tx_end = named "tx_end" (index i.tx_end_s tx_sel) in
  let tx_bit = named "tx_bit" (index i.tx_bit_s tx_sel &: tx_ok) in
  let rx_act = named "rx_act" (ser_rx &: qv snap_d &: index i.rx_ok_s rx_sel &: nfrz) in
  let tx_start = named "tx_start" (ser_tx &: tx_ok &: ~:tx_end) in
  (* function tx_level: q_op 0 out0, 1 q xor out0, 2 the stream bit, 3 not q *)
  let tx_level q_op ~out0 ~q = mux q_op [ out0; q ^: out0; tx_bit; ~:q ] in
  let lct =
    if has_lct
    then (
      (* Match the Yosys-normalized names of the state inside Verilog's g_lct. *)
      let st = reg ~name:"g_lct_lct_st" 3 in
      let q = reg ~name:"g_lct_lct_q" 1 in
      let err = reg 1 in
      let st_q = qv st
      and q_q = qv q in
      let use_tx = named "lct_tx" (c_v5.:(5) &: ~:(c_v5.:(7))) in
      let use_rx = named "lct_rx" (c_v5.:(5) &: c_v5.:(7)) in
      (* beat TX and snapshot RX share the full lookup; a start reads the state-0 entries only *)
      let step_in = mux2 c_v5.:(7) in_sym.:(0) tx_bit in
      let step_d = mux2 c_v5.:(6) (step_in ==: q_q) step_in in
      let start_d = mux2 c_v5.:(6) (tx_bit ==: staged_n.:(0)) tx_bit in
      let entry k = i.lct_tab.:[(8 * k) + 7, 8 * k] in
      let step_e = mux (concat_msb [ st_q; step_d ]) (List.init 16 ~f:entry) in
      let start_e = mux2 start_d (entry 1) (entry 0) in
      let q_step = tx_level step_e.:[7, 6] ~out0:step_e.:(3) ~q:q_q in
      let q_start = tx_level start_e.:[7, 6] ~out0:start_e.:(3) ~q:staged_n.:(0) in
      let hold_start = named "hold_start" start_e.:(5) in
      let hold_step = named "hold_step" step_e.:(5) in
      let raw_rx = named "raw_rx" step_e.:(6) in
      let out0_step = named "out0_step" step_e.:(3) in
      let sym_start = named "sym_start" (concat_msb [ start_e.:(4); q_start ]) in
      let sym_step = named "sym_step" (concat_msb [ step_e.:(4); q_step ]) in
      let update tx_beat =
        let first_tx = tx_start &: use_tx in
        let tx_step = beat &: tx_beat &: use_tx in
        let rx_step = rx_act &: use_rx in
        Always.(
          compile
            [ if_
                ~:(i.rst_n)
                [ st <-- zero 3; q <-- gnd; err <-- gnd ]
                [ if_
                    starting
                    [ st <-- mux2 first_tx start_e.:[2, 0] (zero 3)
                    ; q <-- mux2 first_tx q_start staged_n.:(0)
                    ]
                    [ if_
                        tx_step
                        [ st <-- step_e.:[2, 0]; q <-- q_step ]
                        [ when_ rx_step [ st <-- step_e.:[2, 0]; q <-- in_sym.:(0) ] ]
                    ]
                ; (* LCTERR: a same-cycle set wins over the write-1-clear of STAT bit 1 *)
                  err
                  <-- (rx_step &: step_e.:(7) |: (qv err &: ~:(i.h_stat_we &: i.h_d.:(1))))
                ]
            ])
      in
      { use_tx
      ; use_rx
      ; hold_start
      ; hold_step
      ; raw_rx
      ; out0_step
      ; sym_start
      ; sym_step
      ; err_q = qv err
      ; update
      })
    else
      { use_tx = gnd
      ; use_rx = gnd
      ; hold_start = gnd
      ; hold_step = gnd
      ; raw_rx = gnd
      ; out0_step = gnd
      ; sym_start = zero 2
      ; sym_step = zero 2
      ; err_q = gnd
      ; update = (fun _ -> ())
      }
  in
  (* a hold entry can emit a final stuff bit or biphase half after the stream reaches END *)
  let tx_beat =
    named "tx_beat" (ser_tx &: tx_ok &: (~:tx_end |: (lct.use_tx &: lct.hold_step)))
  in
  let () = lct.update tx_beat in
  let auto_adv =
    starting
    &: tx_start
    &: ~:(lct.use_tx &: lct.hold_start)
    |: (beat &: tx_beat &: ~:(lct.use_tx &: lct.hold_step) &: ~:tx_end)
  in
  let rx_we = rx_act &: ~:(lct.use_rx &: lct.hold_step) in
  let rx_bit = mux2 (lct.use_rx &: ~:(lct.raw_rx)) lct.out0_step in_sym.:(0) in
  (* the symbol a start or a beat commits (3.6, D54, D55) *)
  let comm_direct = named "comm_direct" (concat_msb [ staged_n.:[3, 1]; tx_bit ]) in
  let comm_lct sym = concat_msb [ staged_n.:[3, 2]; sym ] in
  let comm_start =
    named
      "comm_start"
      (mux2 tx_start (mux2 lct.use_tx (comm_lct lct.sym_start) comm_direct) staged_n)
  in
  let comm_beat =
    named
      "comm_beat"
      (mux2 tx_beat (mux2 lct.use_tx (comm_lct lct.sym_step) comm_direct) staged_n)
  in
  (* function start_bits, applied to the final phase ph_f against the modulus of the
     symbol the start commits *)
  let start_tlt = named "start_tlt" (mux2 (mod2_selected comm_start) tlt_m2 tlt_m1) in
  let start_bits =
    concat_msb
      [ start_tlt.:(2) &: (c_t2 <=: ph_f)
      ; start_tlt.:(1) &: (c_t1 <=: ph_f)
      ; ~:c_t0src &: start_tlt.:(0) &: (c_t0 <=: ph_f)
      ]
  in
  (* ------------------------------------------------------------ registers *)
  let open Always in
  compile
    [ if_
        ~:(i.rst_n)
        [ ph <-- zero 16
        ; run <-- gnd
        ; arm <-- gnd
        ; ren <-- gnd
        ; sc <-- gnd
        ; sp <-- gnd
        ; fired <-- zero 3
        ; held <-- gnd
        ; first <-- gnd
        ; w <-- zero 4
        ; sn <-- zero 4
        ; rem <-- gnd
        ; staged <-- zero 4
        ; committed <-- zero 4
        ; tapmiss <-- gnd
        ; snap_d <-- gnd
        ]
        [ when_ nfrz [ held <-- hold ]
        ; ph <-- ph_f
        ; run <-- run_f
        ; arm <-- mux2 i.h_ctl_we i.h_d.:(1) arm_c
        ; ren <-- mux2 i.h_ctl_we i.h_d.:(2) ren_c
        ; if_
            c_follow
            [ sc <-- gnd; sp <-- mux2 beat vdd (mux2 wrap gnd (qv sp)) ]
            [ sp <-- mux2 beat (qv sc) (qv sp)
            ; sc <-- mux2 accept vdd (mux2 beat gnd (qv sc))
            ]
        ; fired <-- mux2 starting start_bits fired_next
        ; first <-- (starting |: (qv first &: ~:beat))
        ; staged <-- staged_n
        ; (* a boundary or a line start commits (3.6) *)
          if_
            starting
            [ committed <-- comm_start ]
            [ when_ beat [ committed <-- comm_beat ] ]
        ; tapmiss <-- (tapmiss_ev |: (qv tapmiss &: ~:(i.h_stat_we &: i.h_d.:(0))))
        ; w <-- w_next
        ; when_ nfrz [ snap_d <-- snap ]
        ; when_ snap [ sn <-- w_next; rem <-- in_sym.:(1) ]
        ]
    ];
  { O.auto_adv
  ; tx_sel
  ; rx_we
  ; rx_bit
  ; rx_sel
  ; beat
  ; tap
  ; in_sym
  ; cap
  ; sp = qv sp
  ; ph = ph_q
  ; run = run_q
  ; arm = arm_q
  ; ren = ren_q
  ; fired = fired_q
  ; held = qv held
  ; staged = staged_q
  ; committed = committed_q
  ; tapmiss = qv tapmiss
  ; lct_err = lct.err_q
  ; seg
  ; pina
  ; pinb
  ; pina_rise
  ; pina_fall
  }
;;

let circuit ?(name = "md2_line_hc") ?(has_lct = true) () =
  let module C = Circuit.With_interface (I) (O) in
  C.create_exn ~name (create ~has_lct)
;;
