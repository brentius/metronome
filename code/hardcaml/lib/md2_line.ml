(* Hardcaml twin of src/md2_line.v. Each block below names the Verilog lines it mirrors
   (src/md2_line.v at HEAD 1b9257d). Keep the two files in lock step; the Yosys/EQY harness in
   equiv/ proves them equivalent in CI. *)

open! Base
open Hardcaml

module Map = struct
  (* src/md2_map.vh lines 30 and 55-69 *)
  let cfg_bits = 8 * 32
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
    { beat : 'a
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
    ; seg : 'a [@bits 2]
    ; pina : 'a
    ; pinb : 'a
    ; pina_rise : 'a
    ; pina_fall : 'a
    }
  [@@deriving hardcaml]
end

let create (i : Signal.t I.t) : Signal.t O.t =
  let open Signal in
  (* [named] instead of infix [--]: [--] binds tighter than [&:]/[|:] *)
  let named name s = Signal.( -- ) s name in
  (* ------------------------------------------------------------ state (md2_line.v 34-43, 159, 180-182, 193) *)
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
  let ph_q = qv ph
  and run_q = qv run
  and arm_q = qv arm
  and ren_q = qv ren
  and fired_q = qv fired
  and staged_q = qv staged in
  (* ------------------------------------------------------------ configuration fields (56-79) *)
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
  let c_wen = c_edge.:(6) in
  let c_follow = c_edge.:(7) in
  let c_t0src = c_t0e.:(6) in
  let c_hpin = c_hold.:[3, 0] in
  let c_hlvl = c_hold.:(4) in
  let c_htap = c_hold.:[6, 5] in
  let c_hen = c_hold.:(7) in
  (* v[sel] for a 4/5-bit index into a 16/32-bit vector: mux over the bits, LSB first *)
  let index v sel = mux sel (bits_lsb v) in
  (* function esel (82-95): polarity 0 none, 1 rise, 2 fall, 3 either *)
  let esel pin pol =
    let r = index i.rise pin
    and f = index i.fall pin in
    mux pol [ gnd; r; f; r |: f ]
  in
  (* ------------------------------------------------------------ beat generator (97-108) *)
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
  let over = named "over" (n >=: uresize c_mod 17) in
  let nxw = named "nxw" (n -: uresize c_mod 17) in
  let nx = named "nx" (mux2 over nxw.:[15, 0] n.:[15, 0]) in
  (* function crossing (111-119): tap at t crossed by this cycle's advance from p to x *)
  let crossing t ~p ~x ~o = mux2 o (t >: p |: (t <=: x)) (p <: t &: (t <=: x)) in
  let tk = [| c_t0; c_t1; c_t2 |] in
  let tlt = Array.map tk ~f:(fun t -> t <: c_mod) in
  (* ------------------------------------------------------------ hold (130-137) *)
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
  (* ------------------------------------------------------------ taps (139-158) *)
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
  (* FIRST (159-163, D28): an edge-sourced tap 0 does not count as missed in the starting beat *)
  let miss_ok = named "miss_ok" (concat_msb [ vdd; vdd; ~:(c_t0src &: qv first) ]) in
  let miss_ev = named "miss_ev" (beat &: reduce ~f:( |: ) (bits_lsb (en_k &: ~:fired_q &: ~:cur_k &: miss_ok))) in
  let fired_next = named "fired_next" (mux2 beat next_k (fired_q |: cur_k)) in
  let seg = uresize fired_q.:(0) 2 +: uresize fired_q.:(1) 2 +: uresize fired_q.:(2) 2 in
  (* ------------------------------------------------------------ capture, snapshot, input symbol (179-190) *)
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
  (* ------------------------------------------------------------ next state (192-212) *)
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
  (* function start_bits (166-177), applied to the final phase ph_f *)
  let start_bits =
    concat_msb
      [ tlt.(2) &: (c_t2 <=: ph_f)
      ; tlt.(1) &: (c_t1 <=: ph_f)
      ; ~:c_t0src &: tlt.(0) &: (c_t0 <=: ph_f)
      ]
  in
  (* ------------------------------------------------------------ registers (214-242) *)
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
          when_ (beat |: starting) [ committed <-- staged_n ]
        ; tapmiss <-- (miss_ev |: (qv tapmiss &: ~:(i.h_stat_we &: i.h_d.:(0))))
        ; w <-- w_next
        ; when_ snap [ sn <-- w_next; rem <-- in_sym.:(1) ]
        ]
    ];
  { O.beat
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
  ; committed = qv committed
  ; tapmiss = qv tapmiss
  ; seg
  ; pina
  ; pinb
  ; pina_rise
  ; pina_fall
  }
;;

let circuit ?(name = "md2_line_hc") () =
  let module C = Circuit.With_interface (I) (O) in
  C.create_exn ~name create
;;
