(* Cyclesim tests of the Hardcaml md2_line twin.

   Two layers:
   - directed tests with hand-derived expectations for each behaviour (reset, beat
     accumulator / wrap / SEG, hold, follower window, TAPMISS, capture / LUT symbol, FIRST and
     the D28 start commit, frz invariance, write precedence);
   - random co-simulation against [Model], an integer port of
     sim/reference/metronome2/line.py (comb + commit + fix_fired) extended with what the v3 RTL
     adds: the frz gating (SPEC v2 12.3) and the host writes of PHASE / CTL / STAT applied
     after the generator and the CTL move.

   Pin levels respect the md2_line input contract: bits 13..15 of lvl / rise / fall are 0. *)

open! Base
open Hardcaml
module L = Hardcaml_metronome.Md2_line
module Cfg = L.Line_cfg
module Sim = Cyclesim.With_interface (L.I) (L.O)

(* -------------------------------------------------------------------------------- harness *)

type h =
  { sim : Sim.t
  ; i : Bits.t ref L.I.t
  ; ob : Bits.t ref L.O.t (* combinational view during the cycle (before the edge) *)
  ; oa : Bits.t ref L.O.t (* register view after the edge *)
  }

let set (r : Bits.t ref) v = r := Bits.of_int ~width:(Bits.width !r) v
let get (r : Bits.t ref) = Bits.to_int !r

let clear_inputs h =
  let i = h.i in
  List.iter
    [ i.frz
    ; i.lvl
    ; i.rise
    ; i.fall
    ; i.ctl_we
    ; i.ctl_d
    ; i.sym_we
    ; i.sym_op
    ; i.sym_d
    ; i.h_ph_we
    ; i.h_ctl_we
    ; i.h_stat_we
    ; i.h_d
    ]
    ~f:(fun r -> set r 0);
  set i.rst_n 1
;;

let cycle h = Cyclesim.cycle h.sim

let make cfg =
  let sim = Sim.create L.create in
  let h =
    { sim
    ; i = Cyclesim.inputs sim
    ; ob = Cyclesim.outputs ~clock_edge:Side.Before sim
    ; oa = Cyclesim.outputs sim
    }
  in
  clear_inputs h;
  h.i.cfg := Cfg.to_bits cfg;
  set h.i.rst_n 0;
  cycle h;
  set h.i.rst_n 1;
  h
;;

(* one cycle with a host write, then the strobes are dropped again *)
let host_ctl h v =
  set h.i.h_ctl_we 1;
  set h.i.h_d v;
  cycle h;
  set h.i.h_ctl_we 0;
  set h.i.h_d 0
;;

let check_int msg expected actual = Alcotest.(check int) msg expected actual
let off = 0xFFFF (* a tap value >= MOD: tap disabled *)

(* -------------------------------------------------------------------------------- reference model *)

module Model = struct
  let bit x k = (x lsr k) land 1
  let b2i b = if b then 1 else 0
  let popcount3 x = bit x 0 + bit x 1 + bit x 2

  type st =
    { mutable ph : int
    ; mutable run : int
    ; mutable arm : int
    ; mutable ren : int
    ; mutable sc : int
    ; mutable sp : int
    ; mutable fired : int
    ; mutable held : int
    ; mutable first : int
    ; mutable w : int
    ; mutable sn : int
    ; mutable rem : int
    ; mutable staged : int
    ; mutable committed : int
    ; mutable tapmiss : int
    }

  let create () =
    { ph = 0
    ; run = 0
    ; arm = 0
    ; ren = 0
    ; sc = 0
    ; sp = 0
    ; fired = 0
    ; held = 0
    ; first = 0
    ; w = 0
    ; sn = 0
    ; rem = 0
    ; staged = 0
    ; committed = 0
    ; tapmiss = 0
    }
  ;;

  type inp =
    { frz : bool
    ; lvl : int
    ; rise : int
    ; fall : int
    ; ctl : int option (* Lk.CTL move *)
    ; sym : (int * int) option (* (op, d) *)
    ; h_ph_we : int
    ; h_ctl_we : bool
    ; h_stat_we : bool
    ; h_d : int
    }

  let idle =
    { frz = false
    ; lvl = 0
    ; rise = 0
    ; fall = 0
    ; ctl = None
    ; sym = None
    ; h_ph_we = 0
    ; h_ctl_we = false
    ; h_stat_we = false
    ; h_d = 0
    }
  ;;

  type comb =
    { beat : int
    ; tap : int
    ; in_sym : int
    ; cap : int
    ; seg : int
    ; pina : int
    ; pinb : int
    ; pina_rise : int
    ; pina_fall : int
    }

  let edge_sel pin pol r f =
    match pol with
    | 1 -> bit r pin
    | 2 -> bit f pin
    | 3 -> bit r pin lor bit f pin
    | _ -> 0
  ;;

  (* one cycle: returns the combinational outputs and updates [s] to the post-edge state *)
  let step (c : Cfg.t) s (x : inp) =
    let t = [| c.t0; c.t1; c.t2 |] in
    let e_pin = c.edge land 15
    and e_pol = (c.edge lsr 4) land 3
    and wen = bit c.edge 6 = 1
    and follow = bit c.edge 7 = 1 in
    let t0e_pin = c.t0edge land 15
    and t0e_pol = (c.t0edge lsr 4) land 3
    and t0src = bit c.t0edge 6 = 1 in
    let pa_sel = c.pins land 15
    and pb_sel = (c.pins lsr 4) land 15 in
    let hpin = c.hold land 15
    and hlvl = bit c.hold 4
    and htap = (c.hold lsr 5) land 3
    and hen = bit c.hold 7 = 1 in
    let nf = not x.frz in
    let edge = nf && edge_sel e_pin e_pol x.rise x.fall = 1 in
    let e0 = nf && edge_sel t0e_pin t0e_pol x.rise x.fall = 1 in
    let run = s.run = 1 in
    let runa = run && nf in
    let ph = s.ph in
    let inwin = if c.wlo <= c.whi then c.wlo <= ph && ph <= c.whi else ph >= c.wlo || ph <= c.whi in
    let start = edge && s.arm = 1 && not run in
    let accept = edge && run && s.ren = 1 && ((not wen) || inwin) in
    let n = ph + c.inc in
    let over = n >= c.mod_ in
    let nx = if over then n - c.mod_ else n in
    let crossing tv = if over then tv > ph || tv <= nx else ph < tv && tv <= nx in
    let tlt k = t.(k) < c.mod_ in
    let hold =
      hen
      && runa
      && (not accept)
      && htap < 3
      && (not (htap = 0 && t0src))
      && tlt htap
      && crossing t.(htap)
      && bit x.lvl hpin <> hlvl
    in
    let adv = runa && (not accept) && not hold in
    let wrap = adv && over in
    let beat = if follow then accept else wrap in
    let tap = ref 0
    and cur_bits = ref 0
    and nxt_bits = ref 0
    and miss = ref false in
    for k = 0 to 2 do
      let en, cross, nxt =
        if k = 0 && t0src
        then (
          let cross = run && e0 in
          t0e_pol <> 0, cross, cross && beat)
        else (
          let en = tlt k in
          let cross = adv && en && crossing t.(k) in
          en, cross, cross && beat && over && t.(k) <= nx)
      in
      let cur = cross && not nxt in
      let fired_k = bit s.fired k = 1 in
      if (cur && not fired_k) || nxt then tap := !tap lor (1 lsl k);
      if cur then cur_bits := !cur_bits lor (1 lsl k);
      if nxt then nxt_bits := !nxt_bits lor (1 lsl k);
      if beat && en && (not fired_k) && (not cur) && not (k = 0 && t0src && s.first = 1)
      then miss := true
    done;
    let tap = !tap in
    let fired_next = if beat then !nxt_bits else s.fired lor !cur_bits in
    let pa = bit x.lvl pa_sel
    and pb = bit x.lvl pb_sel in
    let w = ref s.w in
    if bit tap 0 = 1 then w := !w land lnot 0b0001 lor pa;
    if bit tap 1 = 1 then w := !w land lnot 0b1010 lor (pa lsl 1) lor (pb lsl 3);
    if bit tap 2 = 1 then w := !w land lnot 0b0100 lor (pa lsl 2);
    let w_next = !w in
    let snap = if c.snap = 3 then beat else bit tap c.snap = 1 in
    let cap = (s.rem lsl 4) lor s.sn in
    let in_sym = (bit c.lut1 cap lsl 1) lor bit c.lut0 cap in
    let comb =
      { beat = b2i beat
      ; tap
      ; in_sym
      ; cap
      ; seg = popcount3 s.fired
      ; pina = pa
      ; pinb = pb
      ; pina_rise = bit x.rise pa_sel
      ; pina_fall = bit x.fall pa_sel
      }
    in
    (* next state: generator, then the CTL move, then the host writes *)
    let ph_c = if start || accept then c.pre else if adv then nx else ph in
    let run_c, arm_c, ren_c =
      match x.ctl with
      | Some d -> bit d 0, bit d 1, bit d 2
      | None -> b2i (run || start), b2i (s.arm = 1 && not start), s.ren
    in
    let staged_n =
      match x.sym with
      | None -> s.staged
      | Some (0, d) -> d land 15
      | Some (1, d) -> s.staged land 0xE lor (d land 1)
      | Some (_, d) -> s.staged lxor (d land 15)
    in
    let run_f, arm_f, ren_f =
      if x.h_ctl_we then bit x.h_d 0, bit x.h_d 1, bit x.h_d 2 else run_c, arm_c, ren_c
    in
    let ph_f =
      if bit x.h_ph_we 0 = 1
      then ph_c land 0xFF00 lor x.h_d
      else if bit x.h_ph_we 1 = 1
      then (x.h_d lsl 8) lor (ph_c land 0xFF)
      else ph_c
    in
    let starting = run_f = 1 && not run in
    let start_bits =
      let b k = (not (k = 0 && t0src)) && tlt k && t.(k) <= ph_f in
      b2i (b 0) lor (b2i (b 1) lsl 1) lor (b2i (b 2) lsl 2)
    in
    if nf then s.held <- b2i hold;
    s.ph <- ph_f;
    s.run <- run_f;
    s.arm <- arm_f;
    s.ren <- ren_f;
    if follow
    then (
      s.sc <- 0;
      s.sp <- (if beat then 1 else if wrap then 0 else s.sp))
    else (
      let sc = s.sc in
      s.sp <- (if beat then sc else s.sp);
      s.sc <- (if accept then 1 else if beat then 0 else sc));
    s.fired <- (if starting then start_bits else fired_next);
    s.first <- b2i (starting || (s.first = 1 && not beat));
    s.staged <- staged_n;
    if beat || starting then s.committed <- staged_n;
    s.tapmiss <- b2i (!miss || (s.tapmiss = 1 && not (x.h_stat_we && bit x.h_d 0 = 1)));
    s.w <- w_next;
    if snap
    then (
      s.sn <- w_next;
      s.rem <- bit in_sym 1);
    comb
  ;;
end

(* drive the simulator with a model input *)
let drive h (x : Model.inp) =
  set h.i.frz (Model.b2i x.frz);
  set h.i.lvl x.lvl;
  set h.i.rise x.rise;
  set h.i.fall x.fall;
  (match x.ctl with
   | Some d ->
     set h.i.ctl_we 1;
     set h.i.ctl_d d
   | None ->
     set h.i.ctl_we 0;
     set h.i.ctl_d 0);
  (match x.sym with
   | Some (op, d) ->
     set h.i.sym_we 1;
     set h.i.sym_op op;
     set h.i.sym_d d
   | None ->
     set h.i.sym_we 0;
     set h.i.sym_op 0;
     set h.i.sym_d 0);
  set h.i.h_ph_we x.h_ph_we;
  set h.i.h_ctl_we (Model.b2i x.h_ctl_we);
  set h.i.h_stat_we (Model.b2i x.h_stat_we);
  set h.i.h_d x.h_d
;;

let compare_cycle ~ctx h (c : Model.comb) (s : Model.st) =
  let chk name e r = check_int (ctx ^ " " ^ name) e (get r) in
  chk "beat" c.beat h.ob.beat;
  chk "tap" c.tap h.ob.tap;
  chk "in_sym" c.in_sym h.ob.in_sym;
  chk "cap" c.cap h.ob.cap;
  chk "seg" c.seg h.ob.seg;
  chk "pina" c.pina h.ob.pina;
  chk "pinb" c.pinb h.ob.pinb;
  chk "pina_rise" c.pina_rise h.ob.pina_rise;
  chk "pina_fall" c.pina_fall h.ob.pina_fall;
  chk "ph" s.ph h.oa.ph;
  chk "run" s.run h.oa.run;
  chk "arm" s.arm h.oa.arm;
  chk "ren" s.ren h.oa.ren;
  chk "sp" s.sp h.oa.sp;
  chk "fired" s.fired h.oa.fired;
  chk "held" s.held h.oa.held;
  chk "staged" s.staged h.oa.staged;
  chk "committed" s.committed h.oa.committed;
  chk "tapmiss" s.tapmiss h.oa.tapmiss;
  chk "cap'" ((s.rem lsl 4) lor s.sn) h.oa.cap
;;

(* run the simulator and the model side by side on a list of inputs *)
let lockstep ?(ctx = "") cfg inputs =
  let h = make cfg in
  let s = Model.create () in
  List.iteri inputs ~f:(fun k x ->
    drive h x;
    cycle h;
    let c = Model.step cfg s x in
    compare_cycle ~ctx:(Printf.sprintf "%s cycle %d" ctx k) h c s);
  h
;;

(* -------------------------------------------------------------------------------- directed tests *)

let test_reset () =
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 4; t0 = 1; edge = 0x10; snap = 3; lut1 = 0xFFFF } in
  let h = make cfg in
  (* make state non-zero: start, stage and commit a symbol, run some beats *)
  set h.i.sym_we 1;
  set h.i.sym_d 0xA;
  host_ctl h 0b111;
  set h.i.sym_we 0;
  set h.i.lvl 0x1FFF;
  for _ = 1 to 9 do
    cycle h
  done;
  check_int "running before reset" 1 (get h.oa.run);
  check_int "committed before reset" 0xA (get h.oa.committed);
  set h.i.rst_n 0;
  cycle h;
  set h.i.rst_n 1;
  List.iter
    [ "ph", h.oa.ph
    ; "run", h.oa.run
    ; "arm", h.oa.arm
    ; "ren", h.oa.ren
    ; "sp", h.oa.sp
    ; "fired", h.oa.fired
    ; "held", h.oa.held
    ; "staged", h.oa.staged
    ; "committed", h.oa.committed
    ; "tapmiss", h.oa.tapmiss
    ; "cap", h.oa.cap
    ; "seg", h.oa.seg
    ]
    ~f:(fun (n, r) -> check_int ("after reset " ^ n) 0 (get r))
;;

(* INC 3, MOD 10, taps at 2, 5, 8: ph 0 3 6 9 2 5 8 1 4 7 0 *)
let test_beat_accumulator () =
  let cfg = { Cfg.zero with Cfg.inc = 3; mod_ = 10; t0 = 2; t1 = 5; t2 = 8 } in
  let h = make cfg in
  host_ctl h 0b001;
  check_int "run after host start" 1 (get h.oa.run);
  check_int "ph unchanged in the starting cycle" 0 (get h.oa.ph);
  check_int "no tap at or behind phase 0" 0 (get h.oa.fired);
  let exp_ph = [ 3; 6; 9; 2; 5; 8; 1; 4; 7; 0 ]
  and exp_beat = [ 0; 0; 0; 1; 0; 0; 1; 0; 0; 1 ]
  and exp_tap = [ 1; 2; 4; 1; 2; 4; 0; 1; 2; 4 ]
  and exp_fired = [ 1; 3; 7; 1; 3; 7; 0; 1; 3; 0 ] in
  List.iteri
    (List.zip_exn (List.zip_exn exp_ph exp_beat) (List.zip_exn exp_tap exp_fired))
    ~f:(fun k ((p, b), (t, f)) ->
      let ctx = Printf.sprintf "cycle %d" k in
      cycle h;
      check_int (ctx ^ " beat") b (get h.ob.beat);
      check_int (ctx ^ " tap") t (get h.ob.tap);
      check_int (ctx ^ " ph") p (get h.oa.ph);
      check_int (ctx ^ " fired") f (get h.oa.fired);
      check_int (ctx ^ " seg") (Model.popcount3 f) (get h.oa.seg);
      check_int (ctx ^ " tapmiss") 0 (get h.oa.tapmiss))
;;

(* hold on tap 1 (T1 = 4) until pin 2 reads 1; frz keeps HELD *)
let test_hold () =
  let hold = 0x80 lor (1 lsl 5) lor (1 lsl 4) lor 2 in
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 8; t0 = off; t1 = 4; t2 = off; hold } in
  let h = make cfg in
  host_ctl h 0b001;
  for p = 1 to 3 do
    cycle h;
    check_int (Printf.sprintf "advance to %d" p) p (get h.oa.ph)
  done;
  for k = 1 to 4 do
    cycle h;
    check_int (Printf.sprintf "held %d: ph" k) 3 (get h.oa.ph);
    check_int (Printf.sprintf "held %d: HELD" k) 1 (get h.oa.held);
    check_int (Printf.sprintf "held %d: no tap" k) 0 (get h.ob.tap)
  done;
  (* frozen with the pin released: nothing moves and HELD keeps its value *)
  set h.i.frz 1;
  set h.i.lvl 0b100;
  cycle h;
  check_int "frz: ph" 3 (get h.oa.ph);
  check_int "frz: HELD kept" 1 (get h.oa.held);
  set h.i.frz 0;
  cycle h;
  check_int "released: ph" 4 (get h.oa.ph);
  check_int "released: HELD" 0 (get h.oa.held);
  check_int "released: tap 1 fires" 0b010 (get h.ob.tap)
;;

(* follower, window 8..2 (wrapping), PRE 5: an edge outside the window is ignored,
   inside it re-aligns the phase and is the beat; SYNC follows *)
let test_follower_window () =
  let edge = 0x80 lor 0x40 lor (1 lsl 4) in
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 10; pre = 5; wlo = 8; whi = 2; edge; t0 = off; t1 = off; t2 = off } in
  let h = make cfg in
  host_ctl h 0b110;
  (* ARM | REN *)
  let pulse () =
    set h.i.rise 1;
    set h.i.lvl 1;
    cycle h;
    set h.i.rise 0;
    set h.i.lvl 0
  in
  pulse ();
  check_int "start: run" 1 (get h.oa.run);
  check_int "start: arm cleared" 0 (get h.oa.arm);
  check_int "start: ph = PRE" 5 (get h.oa.ph);
  check_int "start is not a beat" 0 (get h.ob.beat);
  cycle h;
  cycle h;
  check_int "ph 7" 7 (get h.oa.ph);
  pulse ();
  check_int "edge at 7 is outside 8..2: no beat" 0 (get h.ob.beat);
  check_int "free-running to 8" 8 (get h.oa.ph);
  cycle h;
  check_int "ph 9" 9 (get h.oa.ph);
  pulse ();
  check_int "edge at 9 inside the window: beat" 1 (get h.ob.beat);
  check_int "re-aligned to PRE" 5 (get h.oa.ph);
  check_int "SYNC set by the follower beat" 1 (get h.oa.sp)
;;

(* T0 = 2, MOD 4: a host PHASE write jumps over T0, the beat flags TAPMISS, the host clears it *)
let test_tapmiss () =
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 4; t0 = 2; t1 = off; t2 = off } in
  let h = make cfg in
  host_ctl h 0b001;
  set h.i.h_ph_we 0b01;
  set h.i.h_d 3;
  cycle h;
  set h.i.h_ph_we 0;
  set h.i.h_d 0;
  check_int "host PHASE write" 3 (get h.oa.ph);
  check_int "tap 0 not fired" 0 (get h.oa.fired);
  cycle h;
  check_int "beat" 1 (get h.ob.beat);
  check_int "TAPMISS set" 1 (get h.oa.tapmiss);
  cycle h;
  check_int "TAPMISS sticky" 1 (get h.oa.tapmiss);
  set h.i.h_stat_we 1;
  set h.i.h_d 0b10;
  cycle h;
  check_int "STAT write without bit 0 keeps TAPMISS" 1 (get h.oa.tapmiss);
  set h.i.h_d 0b01;
  cycle h;
  set h.i.h_stat_we 0;
  set h.i.h_d 0;
  check_int "TAPMISS cleared by the host" 0 (get h.oa.tapmiss)
;;

(* taps at 1, 2, 3, SNAP = beat, PINA = P1, PINB = P3, LUT0 = cap[0], LUT1 = 1 iff cap < 16 *)
let test_capture_lut () =
  let cfg =
    { Cfg.zero with
      Cfg.inc = 1
    ; mod_ = 4
    ; t0 = 1
    ; t1 = 2
    ; t2 = 3
    ; pins = 0x31
    ; snap = 3
    ; lut0 = 0xAAAAAAAA
    ; lut1 = 0x0000FFFF
    }
  in
  let h = make cfg in
  host_ctl h 0b001;
  set h.i.lvl 0b0010;
  (* pina = 1 *)
  cycle h;
  check_int "tap 0" 0b001 (get h.ob.tap);
  check_int "pina" 1 (get h.ob.pina);
  set h.i.lvl 0b1000;
  (* pina = 0, pinb = 1 *)
  cycle h;
  check_int "tap 1" 0b010 (get h.ob.tap);
  check_int "pinb" 1 (get h.ob.pinb);
  set h.i.lvl 0b0010;
  cycle h;
  check_int "tap 2" 0b100 (get h.ob.tap);
  check_int "cap before the beat" 0 (get h.oa.cap);
  set h.i.lvl 0;
  cycle h;
  check_int "beat" 1 (get h.ob.beat);
  (* W = {B1 = 1, A2 = 1, A1 = 0, A0 = 1}; REM <- LUT1[0] = 1 *)
  check_int "cap = {REM, SN}" ((1 lsl 4) lor 0b1101) (get h.oa.cap);
  check_int "in_sym = {LUT1[29], LUT0[29]}" 0b01 (get h.oa.in_sym)
;;

(* D28: a line start commits the staged symbol; the starting beat forgives an edge-sourced tap 0 *)
let test_first_start_commit () =
  let t0edge = 0x40 lor (1 lsl 4) in
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 3; t0edge; t1 = off; t2 = off } in
  let h = make cfg in
  set h.i.sym_we 1;
  set h.i.sym_op 0;
  set h.i.sym_d 0x6;
  cycle h;
  check_int "staged" 6 (get h.oa.staged);
  check_int "not committed while stopped" 0 (get h.oa.committed);
  (* start and a same-cycle DBIT write: the start commits the new staged value *)
  set h.i.sym_op 1;
  set h.i.sym_d 1;
  host_ctl h 0b001;
  set h.i.sym_we 0;
  check_int "DBIT" 7 (get h.oa.staged);
  check_int "start commit" 7 (get h.oa.committed);
  (* XOR while running: staged changes, committed waits for the beat *)
  set h.i.sym_we 1;
  set h.i.sym_op 2;
  set h.i.sym_d 0xF;
  cycle h;
  set h.i.sym_we 0;
  check_int "XOR" 8 (get h.oa.staged);
  check_int "committed holds" 7 (get h.oa.committed);
  cycle h;
  cycle h;
  check_int "first beat" 1 (get h.ob.beat);
  check_int "beat commits" 8 (get h.oa.committed);
  check_int "edge tap 0 forgiven in the starting beat" 0 (get h.oa.tapmiss);
  cycle h;
  cycle h;
  cycle h;
  check_int "second beat" 1 (get h.ob.beat);
  check_int "edge tap 0 missed in a later beat" 1 (get h.oa.tapmiss)
;;

(* frz: no edge, no advance, no tap, no beat; all state holds *)
let test_frz () =
  let cfg =
    { Cfg.zero with
      Cfg.inc = 5
    ; mod_ = 7
    ; t0 = 1
    ; t1 = 3
    ; t2 = 6
    ; edge = 0x80 lor 0x40 lor 0x30
    ; t0edge = 0x40 lor 0x30 lor 1
    ; snap = 3
    ; lut0 = 0x12345678
    ; lut1 = 0x0F0F0F0F
    ; hold = 0x80 lor 2
    }
  in
  let h = make cfg in
  host_ctl h 0b111;
  for _ = 1 to 5 do
    cycle h
  done;
  let snapshot () =
    List.map
      [ h.oa.ph
      ; h.oa.run
      ; h.oa.arm
      ; h.oa.ren
      ; h.oa.sp
      ; h.oa.fired
      ; h.oa.held
      ; h.oa.staged
      ; h.oa.committed
      ; h.oa.tapmiss
      ; h.oa.cap
      ]
      ~f:get
  in
  let before = snapshot () in
  set h.i.frz 1;
  for k = 1 to 6 do
    set h.i.lvl (if k % 2 = 0 then 0x1FFF else 0);
    set h.i.rise (if k % 2 = 0 then 0x1FFF else 0);
    set h.i.fall (if k % 2 = 1 then 0x1FFF else 0);
    cycle h;
    check_int (Printf.sprintf "frz %d: beat" k) 0 (get h.ob.beat);
    check_int (Printf.sprintf "frz %d: tap" k) 0 (get h.ob.tap);
    Alcotest.(check (list int)) (Printf.sprintf "frz %d: state" k) before (snapshot ())
  done
;;

(* end-of-cycle precedence: generator < Lk.CTL move < host CTL; host PHASE byte 0 over byte 1 *)
let test_precedence () =
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 0x4000; pre = 0x1200; edge = 0x10; t0 = off; t1 = off; t2 = off } in
  let start_cycle ~ctl ~host ~ph_we ~ph_d =
    let h = make cfg in
    host_ctl h 0b010;
    (* ARM *)
    set h.i.rise 1;
    Option.iter ctl ~f:(fun d ->
      set h.i.ctl_we 1;
      set h.i.ctl_d d);
    Option.iter host ~f:(fun d ->
      set h.i.h_ctl_we 1;
      set h.i.h_d d);
    if ph_we <> 0
    then (
      set h.i.h_ph_we ph_we;
      set h.i.h_d ph_d);
    cycle h;
    get h.oa.run, get h.oa.arm, get h.oa.ren, get h.oa.ph
  in
  let r, a, e, p = start_cycle ~ctl:None ~host:None ~ph_we:0 ~ph_d:0 in
  check_int "generator: run" 1 r;
  check_int "generator: arm" 0 a;
  check_int "generator: ren" 0 e;
  check_int "generator: ph = PRE" 0x1200 p;
  let r, a, e, _ = start_cycle ~ctl:(Some 0b010) ~host:None ~ph_we:0 ~ph_d:0 in
  check_int "move over generator: run" 0 r;
  check_int "move over generator: arm" 1 a;
  check_int "move over generator: ren" 0 e;
  let r, a, e, _ = start_cycle ~ctl:(Some 0b010) ~host:(Some 0b101) ~ph_we:0 ~ph_d:0 in
  check_int "host over move: run" 1 r;
  check_int "host over move: arm" 0 a;
  check_int "host over move: ren" 1 e;
  let _, _, _, p = start_cycle ~ctl:None ~host:None ~ph_we:0b01 ~ph_d:0x34 in
  check_int "host PHASE byte 0 over PRE" 0x1234 p;
  let _, _, _, p = start_cycle ~ctl:None ~host:None ~ph_we:0b10 ~ph_d:0x34 in
  check_int "host PHASE byte 1 over PRE" 0x3400 p;
  let _, _, _, p = start_cycle ~ctl:None ~host:None ~ph_we:0b11 ~ph_d:0x34 in
  check_int "byte 0 wins when both strobes are set" 0x1234 p
;;

(* the directed scenarios, replayed against the reference model *)
let test_directed_vs_model () =
  let cfg = { Cfg.zero with Cfg.inc = 3; mod_ = 10; t0 = 2; t1 = 5; t2 = 8; snap = 3; pins = 0x10 } in
  let start = { Model.idle with Model.h_ctl_we = true; h_d = 1 } in
  ignore (lockstep ~ctx:"accumulator" cfg (start :: List.init 30 ~f:(fun k -> { Model.idle with Model.lvl = k land 3 })) : h)
;;

(* -------------------------------------------------------------------------------- random co-simulation *)

let random_cfg st : Cfg.t =
  let r n = Random.State.int st n in
  let word () = Random.State.bits st lor (Random.State.bits st lsl 30) land 0xFFFFFFFF in
  let md = if r 8 = 0 then r 0x10000 else 1 + r 24 in
  let near () = if r 10 = 0 then r 0x10000 else r (md + 3) in
  { inc = (if r 10 = 0 then r 0x10000 else r (md + 2))
  ; mod_ = md
  ; t0 = near ()
  ; t1 = near ()
  ; t2 = near ()
  ; pre = near ()
  ; wlo = near ()
  ; whi = near ()
  ; edge = r 256
  ; t0edge = r 256
  ; pins = r 256
  ; snap = r 4
  ; lut0 = word ()
  ; lut1 = word ()
  ; hold = r 256
  }
;;

let random_inputs st ~cycles =
  let r n = Random.State.int st n in
  let prev = ref 0 in
  List.init cycles ~f:(fun _ ->
    let lvl = if r 3 = 0 then r 0x2000 else !prev in
    let rise = lvl land lnot !prev
    and fall = !prev land lnot lvl in
    prev := lvl;
    let h_d = r 256 in
    { Model.frz = r 10 = 0
    ; lvl
    ; rise
    ; fall
    ; ctl = (if r 25 = 0 then Some (r 8) else None)
    ; sym = (if r 5 = 0 then Some (r 4, r 16) else None)
    ; h_ph_we = (if r 40 = 0 then r 4 else 0)
    ; h_ctl_we = r 30 = 0
    ; h_stat_we = r 20 = 0
    ; h_d
    })
;;

let test_random_cosim () =
  for seed = 1 to 40 do
    let st = Random.State.make [| seed |] in
    let cfg = random_cfg st in
    let inputs = random_inputs st ~cycles:1500 in
    (* start the line early so most cycles exercise the running path *)
    let inputs = { Model.idle with Model.h_ctl_we = true; h_d = 0b111 } :: inputs in
    ignore (lockstep ~ctx:(Printf.sprintf "seed %d" seed) cfg inputs : h)
  done
;;

let () =
  Alcotest.run
    "md2_line (Hardcaml twin)"
    [ ( "directed"
      , [ Alcotest.test_case "synchronous reset" `Quick test_reset
        ; Alcotest.test_case "beat accumulator, wrap, SEG" `Quick test_beat_accumulator
        ; Alcotest.test_case "hold / stretch and HELD" `Quick test_hold
        ; Alcotest.test_case "follower window re-alignment" `Quick test_follower_window
        ; Alcotest.test_case "TAPMISS and host clear" `Quick test_tapmiss
        ; Alcotest.test_case "capture, snapshot, LUT input symbol" `Quick test_capture_lut
        ; Alcotest.test_case "FIRST and the D28 start commit" `Quick test_first_start_commit
        ; Alcotest.test_case "frz invariance" `Quick test_frz
        ; Alcotest.test_case "write precedence" `Quick test_precedence
        ] )
    ; ( "model"
      , [ Alcotest.test_case "directed replay vs line.py port" `Quick test_directed_vs_model
        ; Alcotest.test_case "random co-simulation vs line.py port" `Slow test_random_cosim
        ] )
    ]
;;
