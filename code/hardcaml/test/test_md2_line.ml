(* Cyclesim tests of the Hardcaml md2_line twin.

   Two layers:
   - directed tests with hand-derived expectations for each behaviour (reset, beat
     accumulator / wrap / SEG, hold, follower window, TAPMISS, capture / LUT symbol, FIRST and
     the D28 start commit, frz invariance, write precedence; v5: TMMASK, MOD2, direct stream
     TX / RX / duplex, the line-coding table for USB and CAN, LCTERR write-1-clear, freeze of
     the direct paths, a line built without the table). test/rtl/directed_tb.v replays the same
     stimulus and expectations on src/md2_line.v;
   - random co-simulation against [Model], an integer port of
     sim/reference/metronome2/line.py (comb + commit + fix_fired, v5 included) extended with
     what the RTL adds: the frz gating (SPEC v2 12.3) and the host writes of PHASE / CTL / STAT
     applied after the generator and the CTL move.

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
    ; i.tx_ok_s
    ; i.tx_end_s
    ; i.tx_bit_s
    ; i.rx_ok_s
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

(* a line-coding table: 16 entry bytes, index {state[2:0], d} *)
let zero_tab = Array.create ~len:16 0

let table f = Array.init 16 ~f:(fun k -> f (k / 2) (k % 2))

let tab_bits tab =
  Array.to_list tab |> List.map ~f:(Bits.of_int ~width:8) |> Bits.concat_lsb
;;

let make ?(has_lct = true) ?(tab = zero_tab) cfg =
  let sim = Sim.create (L.create ~has_lct) in
  let h =
    { sim
    ; i = Cyclesim.inputs sim
    ; ob = Cyclesim.outputs ~clock_edge:Side.Before sim
    ; oa = Cyclesim.outputs sim
    }
  in
  clear_inputs h;
  h.i.cfg := Cfg.to_bits cfg;
  h.i.lct_tab := tab_bits tab;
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
    ; mutable snap_d : int
    ; mutable lct_st : int
    ; mutable lct_q : int
    ; mutable lct_err : int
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
    ; snap_d = 0
    ; lct_st = 0
    ; lct_q = 0
    ; lct_err = 0
    }
  ;;

  type inp =
    { frz : bool
    ; lvl : int
    ; rise : int
    ; fall : int
    ; tx_ok_s : int (* stream status, bit k = stream k *)
    ; tx_end_s : int
    ; tx_bit_s : int
    ; rx_ok_s : int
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
    ; tx_ok_s = 0
    ; tx_end_s = 0
    ; tx_bit_s = 0
    ; rx_ok_s = 0
    ; ctl = None
    ; sym = None
    ; h_ph_we = 0
    ; h_ctl_we = false
    ; h_stat_we = false
    ; h_d = 0
    }
  ;;

  type comb =
    { auto_adv : int
    ; tx_sel : int
    ; rx_we : int
    ; rx_bit : int
    ; rx_sel : int
    ; beat : int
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

  (* one cycle: returns the combinational outputs and updates [s] to the post-edge state.
     [tab] is the line-coding table, unused unless [has_lct]. *)
  let step (c : Cfg.t) ~has_lct ~(tab : int array) s (x : inp) =
    let t = [| c.t0; c.t1; c.t2 |] in
    let e_pin = c.edge land 15
    and e_pol = (c.edge lsr 4) land 3
    and wen = bit c.edge 6 = 1
    and follow = bit c.edge 7 = 1 in
    let t0e_pin = c.t0edge land 15
    and t0e_pol = (c.t0edge lsr 4) land 3
    and t0src = bit c.t0edge 6 = 1
    and tmmask = bit c.t0edge 7 = 1 in
    let mod2_sel = c.v5 land 3
    and ser_tx = bit c.v5 2 = 1
    and ser_rx = bit c.v5 3 = 1
    and str_sel = bit c.v5 4
    and lct_en = has_lct && bit c.v5 5 = 1
    and lct_eq = bit c.v5 6 = 1
    and lct_rx_dir = bit c.v5 7 = 1 in
    (* MOD2 (D53): the modulus in force while [sym] is the committed symbol *)
    let mod_for sym =
      let sel =
        match mod2_sel with
        | 1 -> bit sym 0
        | 2 -> bit sym 1
        | 3 -> bit sym 3
        | _ -> 0
      in
      if sel = 1 then c.mod2 else c.mod_
    in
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
    let eff_mod = mod_for s.committed in
    let n = ph + c.inc in
    let over = n >= eff_mod in
    (* the next phase is 16 bits wide: the RTL keeps nxw[15:0] *)
    let nx = (if over then n - eff_mod else n) land 0xFFFF in
    let crossing tv = if over then tv > ph || tv <= nx else ph < tv && tv <= nx in
    let tlt k = t.(k) < eff_mod in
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
    (* direct stream paths (D54, D55), all from cycle-t state *)
    let rx_sel = str_sel lxor b2i (ser_tx && ser_rx) in
    let tx_ok = bit x.tx_ok_s str_sel = 1 && nf in
    let tx_end = bit x.tx_end_s str_sel = 1 in
    let tx_bit = if tx_ok then bit x.tx_bit_s str_sel else 0 in
    let rx_act = ser_rx && s.snap_d = 1 && bit x.rx_ok_s rx_sel = 1 && nf in
    let lct_tx = lct_en && not lct_rx_dir
    and lct_rx = lct_en && lct_rx_dir in
    let rx_in = bit in_sym 0 in
    let d_of v q = if lct_eq then b2i (v = q) else v in
    let step_in = if lct_rx_dir then rx_in else tx_bit in
    let step_e = tab.((s.lct_st lsl 1) lor d_of step_in s.lct_q) in
    let start_e = tab.(d_of tx_bit (bit staged_n 0)) in
    let tx_level e q =
      match e lsr 6 with
      | 0 -> bit e 3
      | 1 -> q lxor bit e 3
      | 2 -> tx_bit
      | _ -> q lxor 1
    in
    let q_step = tx_level step_e s.lct_q in
    let q_start = tx_level start_e (bit staged_n 0) in
    let hold_step = lct_tx && bit step_e 5 = 1
    and hold_start = lct_tx && bit start_e 5 = 1 in
    let tx_start = ser_tx && tx_ok && not tx_end in
    let tx_beat = ser_tx && tx_ok && ((not tx_end) || hold_step) in
    let auto_adv =
      (starting && tx_start && not hold_start)
      || (beat && tx_beat && (not hold_step) && not tx_end)
    in
    let rx_we = rx_act && not (lct_rx && bit step_e 5 = 1) in
    let rx_bit = if lct_rx && bit step_e 6 = 0 then bit step_e 3 else rx_in in
    let direct = staged_n land 0xE lor tx_bit in
    let lct_sym e q = staged_n land 0xC lor (bit e 4 lsl 1) lor q in
    let comm_start =
      if not tx_start then staged_n else if lct_tx then lct_sym start_e q_start else direct
    in
    let comm_beat =
      if not tx_beat then staged_n else if lct_tx then lct_sym step_e q_step else direct
    in
    let start_mod = mod_for comm_start in
    let start_bits =
      let b k = (not (k = 0 && t0src)) && t.(k) < start_mod && t.(k) <= ph_f in
      b2i (b 0) lor (b2i (b 1) lsl 1) lor (b2i (b 2) lsl 2)
    in
    let comb =
      { auto_adv = b2i auto_adv
      ; tx_sel = str_sel
      ; rx_we = b2i rx_we
      ; rx_bit
      ; rx_sel
      ; beat = b2i beat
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
    if starting then s.committed <- comm_start else if beat then s.committed <- comm_beat;
    s.tapmiss
    <- b2i
         ((!miss && not tmmask)
          || (s.tapmiss = 1 && not (x.h_stat_we && bit x.h_d 0 = 1)));
    if has_lct
    then (
      if starting
      then (
        let first_tx = tx_start && lct_tx in
        s.lct_st <- (if first_tx then start_e land 7 else 0);
        s.lct_q <- (if first_tx then q_start else bit staged_n 0))
      else if beat && tx_beat && lct_tx
      then (
        s.lct_st <- step_e land 7;
        s.lct_q <- q_step)
      else if rx_act && lct_rx
      then (
        s.lct_st <- step_e land 7;
        s.lct_q <- rx_in);
      s.lct_err
      <- b2i
           ((rx_act && lct_rx && bit step_e 7 = 1)
            || (s.lct_err = 1 && not (x.h_stat_we && bit x.h_d 1 = 1))));
    s.w <- w_next;
    if nf then s.snap_d <- b2i snap;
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
  set h.i.tx_ok_s x.tx_ok_s;
  set h.i.tx_end_s x.tx_end_s;
  set h.i.tx_bit_s x.tx_bit_s;
  set h.i.rx_ok_s x.rx_ok_s;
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
  chk "auto_adv" c.auto_adv h.ob.auto_adv;
  chk "tx_sel" c.tx_sel h.ob.tx_sel;
  chk "rx_we" c.rx_we h.ob.rx_we;
  chk "rx_bit" c.rx_bit h.ob.rx_bit;
  chk "rx_sel" c.rx_sel h.ob.rx_sel;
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
  chk "lct_err" s.lct_err h.oa.lct_err;
  chk "cap'" ((s.rem lsl 4) lor s.sn) h.oa.cap
;;

(* run the simulator and the model side by side on a list of inputs *)
let lockstep ?(ctx = "") ?(has_lct = true) ?(tab = zero_tab) cfg inputs =
  let h = make ~has_lct ~tab cfg in
  let s = Model.create () in
  List.iteri inputs ~f:(fun k x ->
    drive h x;
    cycle h;
    let c = Model.step cfg ~has_lct ~tab s x in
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

(* -------------------------------------------------------------------------------- directed v5 tests *)

let v5 ?(mod2_sel = 0) ?(ser = 0) ?(str_sel = 0) ?(lct_en = 0) ?(lct_mode = 0) () =
  mod2_sel
  lor (ser lsl 2)
  lor (str_sel lsl 4)
  lor (lct_en lsl 5)
  lor (lct_mode lsl 6)
;;

(* LCT entry bytes. TX: q_op 0 q := out0, 1 q ^= out0, 2 q := stream bit, 3 q := not q.
   RX: push out0 (or the raw bit) unless [hold]; [err] sets LCTERR. *)
let ent ?(out0 = 0) ?(hold = 0) ?(qop = 0) next =
  next lor (out0 lsl 3) lor (hold lsl 5) lor (qop lsl 6)
;;

let rent ?(out0 = 0) ?(hold = 0) ?(raw = 0) ?(err = 0) next =
  next lor (out0 lsl 3) lor (hold lsl 5) lor (raw lsl 6) lor (err lsl 7)
;;

(* USB full speed: NRZI (0 = transition) with a stuffed 0 after six 1s *)
let usb_tx =
  table (fun st d ->
    if st >= 6
    then ent 0 ~out0:1 ~hold:1 ~qop:1
    else if d = 1
    then ent (st + 1) ~qop:1
    else ent 0 ~out0:1 ~qop:1)
;;

let usb_rx =
  table (fun st d ->
    if st >= 6
    then if d = 1 then rent 0 ~hold:1 ~err:1 else rent 0 ~hold:1
    else if d = 1
    then rent (st + 1) ~out0:1
    else rent 0)
;;

(* CAN: a complementary stuff bit after five equal bits; stuff bits count in the next run *)
let can_tx =
  table (fun st d ->
    if st = 0
    then ent 1 ~qop:2
    else if st >= 5
    then ent 1 ~hold:1 ~qop:3
    else if d = 1
    then ent (st + 1) ~qop:2
    else ent 1 ~qop:2)
;;

let can_rx =
  table (fun st d ->
    if st = 0
    then rent 1 ~raw:1
    else if st >= 5
    then if d = 1 then rent 1 ~hold:1 ~err:1 else rent 1 ~hold:1
    else if d = 1
    then rent (st + 1) ~raw:1
    else rent 1 ~raw:1)
;;

let a0_lut = 0xAAAAAAAA (* LUT0[{REM, B1, A2, A1, A0}] = A0 *)

let tx_cfg v5 = { Cfg.zero with Cfg.inc = 1; mod_ = 4; t0 = off; t1 = off; t2 = off; v5 }

(* tap 0 at phase 1 snapshots P1, so the direct RX push comes one cycle later *)
let rx_cfg v5 =
  { Cfg.zero with Cfg.inc = 1; mod_ = 4; t0 = 1; t1 = off; t2 = off; pins = 0x01; lut0 = a0_lut; v5 }
;;

let stage h v =
  set h.i.sym_we 1;
  set h.i.sym_op 0;
  set h.i.sym_d v;
  cycle h;
  set h.i.sym_we 0;
  set h.i.sym_d 0
;;

(* A TX stream on stream [sel] behind a host start: returns the committed symbol of the start and
   of every beat, and the number of auto-advances. The other stream shows the complement. *)
let run_tx h ~sel ~bits ~cycles =
  let bits = Array.of_list bits in
  let pos = ref 0
  and commits = ref [] in
  let one ~starting =
    let ended = !pos >= Array.length bits in
    let b = if ended then 0 else bits.(!pos) in
    set h.i.tx_ok_s 3;
    set h.i.tx_end_s (if ended then 1 lsl sel else 2 lsr sel);
    set h.i.tx_bit_s (if b = 1 then 1 lsl sel else 2 lsr sel);
    if starting
    then (
      set h.i.h_ctl_we 1;
      set h.i.h_d 1);
    cycle h;
    set h.i.h_ctl_we 0;
    set h.i.h_d 0;
    if get h.ob.auto_adv = 1 then pos := !pos + 1;
    if starting || get h.ob.beat = 1 then commits := get h.oa.committed :: !commits
  in
  one ~starting:true;
  for _ = 1 to cycles do
    one ~starting:false
  done;
  List.rev !commits, !pos
;;

(* one 4-cycle bit period on P1 per entry of [wire]; returns the bits pushed into the stream *)
let run_rx h ~wire =
  let pushed = ref [] in
  List.iter wire ~f:(fun b ->
    set h.i.lvl (b lsl 1);
    for _ = 1 to 4 do
      cycle h;
      if get h.ob.rx_we = 1 then pushed := get h.ob.rx_bit :: !pushed
    done);
  List.rev !pushed
;;

let check_list msg expected actual = Alcotest.(check (list int)) msg expected actual

(* TMMASK: the TAPMISS scenario with T0EDGE bit 7 set never sets TAPMISS *)
let test_tmmask () =
  let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 4; t0 = 2; t1 = off; t2 = off; t0edge = 0x80 } in
  let h = make cfg in
  host_ctl h 0b001;
  set h.i.h_ph_we 0b01;
  set h.i.h_d 3;
  cycle h;
  set h.i.h_ph_we 0;
  set h.i.h_d 0;
  cycle h;
  check_int "beat" 1 (get h.ob.beat);
  check_int "TAPMISS masked" 0 (get h.oa.tapmiss)
;;

(* MOD 4, MOD2 9: the committed symbol bit 0 / 1 / 3 selects MOD2 *)
let test_mod2_select () =
  List.iter
    [ 1, 0; 2, 1; 3, 3 ]
    ~f:(fun (sel, b) ->
      let cfg = { (tx_cfg (v5 ~mod2_sel:sel ())) with Cfg.mod2 = 9 } in
      let h = make cfg in
      stage h (1 lsl b);
      host_ctl h 0b001;
      for k = 1 to 18 do
        cycle h;
        check_int
          (Printf.sprintf "sel %d cycle %d: beat" sel k)
          (if k % 9 = 0 then 1 else 0)
          (get h.ob.beat)
      done;
      (* staged 0 commits at the next beat, after which the period is MOD *)
      stage h 0;
      for _ = 1 to 8 do
        cycle h
      done;
      check_int "MOD2 beat" 1 (get h.ob.beat);
      for k = 1 to 8 do
        cycle h;
        check_int
          (Printf.sprintf "sel %d back to MOD %d: beat" sel k)
          (if k % 4 = 0 then 1 else 0)
          (get h.ob.beat)
      done)
;;

(* FIRED at a start is judged against the modulus of the symbol the start commits *)
let test_mod2_fired_at_start () =
  List.iter
    [ 0, 0b000; 1, 0b010 ]
    ~f:(fun (sym, fired) ->
      let cfg = { Cfg.zero with Cfg.inc = 1; mod_ = 4; mod2 = 8; t0 = off; t1 = 5; t2 = off; v5 = 1 } in
      let h = make cfg in
      stage h sym;
      set h.i.h_ph_we 0b01;
      set h.i.h_d 6;
      cycle h;
      set h.i.h_ph_we 0;
      host_ctl h 0b001;
      check_int (Printf.sprintf "sym %d: FIRED at start" sym) fired (get h.oa.fired))
;;

(* 0xA5, LSB first, from S1; STAGED 0xE gives the upper symbol bits and the idle symbol *)
let test_direct_tx () =
  let h = make (tx_cfg (v5 ~ser:1 ~str_sel:1 ())) in
  stage h 0xE;
  let commits, adv = run_tx h ~sel:1 ~bits:[ 1; 0; 1; 0; 0; 1; 0; 1 ] ~cycles:40 in
  check_list "committed" [ 15; 14; 15; 14; 14; 15; 14; 15; 14; 14; 14 ] commits;
  check_int "auto-advances" 8 adv;
  check_int "tx_sel" 1 (get h.ob.tx_sel);
  check_int "rx_sel follows tx_sel" 1 (get h.ob.rx_sel)
;;

let test_direct_rx () =
  let h = make (rx_cfg (v5 ~ser:2 ~str_sel:1 ())) in
  set h.i.rx_ok_s 0b10;
  host_ctl h 0b001;
  let wire = [ 1; 1; 0; 1; 0; 0; 1; 0 ] in
  check_list "pushed" wire (run_rx h ~wire);
  check_int "rx_sel" 1 (get h.ob.rx_sel);
  (* the other stream ready only: nothing is pushed *)
  set h.i.rx_ok_s 0b01;
  check_list "stream not ready" [] (run_rx h ~wire:[ 1; 0 ])
;;

(* duplex: TX from S0, RX into S1, with the committed bit looped back to P1 *)
let test_duplex () =
  let h = make { (rx_cfg (v5 ~ser:3 ())) with Cfg.t0 = 2 } in
  let bits = Array.of_list [ 1; 0; 0; 1; 1; 0; 1; 0 ] in
  let pos = ref 0
  and pushed = ref [] in
  let one ~starting =
    let ended = !pos >= Array.length bits in
    set h.i.tx_ok_s 1;
    set h.i.rx_ok_s 2;
    set h.i.tx_end_s (if ended then 1 else 0);
    set h.i.tx_bit_s (if (not ended) && bits.(!pos) = 1 then 1 else 0);
    set h.i.lvl ((get h.oa.committed land 1) lsl 1);
    if starting
    then (
      set h.i.h_ctl_we 1;
      set h.i.h_d 1);
    cycle h;
    set h.i.h_ctl_we 0;
    set h.i.h_d 0;
    if get h.ob.auto_adv = 1 then pos := !pos + 1;
    if get h.ob.rx_we = 1 then pushed := get h.ob.rx_bit :: !pushed
  in
  one ~starting:true;
  for _ = 1 to 31 do
    one ~starting:false
  done;
  check_list "received" (Array.to_list bits) (List.rev !pushed);
  check_int "tx_sel" 0 (get h.ob.tx_sel);
  check_int "rx_sel" 1 (get h.ob.rx_sel)
;;

(* 0xFC: two transitions, six 1s, and the stuffed transition after the stream has ended *)
let test_lct_usb_tx () =
  let h = make ~tab:usb_tx (tx_cfg (v5 ~ser:1 ~lct_en:1 ())) in
  let commits, adv = run_tx h ~sel:0 ~bits:[ 0; 0; 1; 1; 1; 1; 1; 1 ] ~cycles:44 in
  check_list "wire" [ 1; 0; 0; 0; 0; 0; 0; 0; 1; 0; 0; 0 ] commits;
  check_int "auto-advances (the stuff bit consumes nothing)" 8 adv
;;

(* a constant pin is a run of USB 1s: the seventh is a stuff violation. LCTERR is write-1-clear
   on STAT bit 1 *)
let test_lct_usb_rx_lcterr () =
  let h = make ~tab:usb_rx (rx_cfg (v5 ~ser:2 ~lct_en:1 ~lct_mode:3 ())) in
  set h.i.rx_ok_s 1;
  host_ctl h 0b001;
  check_list "six 1s accepted" [ 0; 1; 1; 1; 1; 1; 1 ] (run_rx h ~wire:(List.init 7 ~f:(fun _ -> 1)));
  check_int "no error yet" 0 (get h.oa.lct_err);
  check_list "seventh 1 is not pushed" [] (run_rx h ~wire:[ 1 ]);
  check_int "LCTERR" 1 (get h.oa.lct_err);
  set h.i.frz 1;
  set h.i.h_stat_we 1;
  set h.i.h_d 0b01;
  cycle h;
  check_int "STAT write without bit 1 keeps LCTERR" 1 (get h.oa.lct_err);
  set h.i.h_d 0b10;
  cycle h;
  check_int "LCTERR cleared" 0 (get h.oa.lct_err)
;;

(* every entry flags an error and STAT bit 1 is written every cycle: a same-cycle set wins *)
let test_lcterr_set_wins () =
  let tab = table (fun _ _ -> rent 0 ~err:1) in
  let h = make ~tab (rx_cfg (v5 ~ser:2 ~lct_en:1 ~lct_mode:2 ())) in
  set h.i.rx_ok_s 1;
  host_ctl h 0b001;
  set h.i.h_stat_we 1;
  set h.i.h_d 0b10;
  let sets = ref 0 in
  for k = 1 to 12 do
    cycle h;
    let we = get h.ob.rx_we in
    sets := !sets + we;
    check_int (Printf.sprintf "cycle %d: LCTERR = set this cycle" k) we (get h.oa.lct_err)
  done;
  check_int "three sets" 3 !sets
;;

let can_bits = [ 0; 0; 0; 0; 0; 1; 1; 1; 1; 0 ]
let can_wire = [ 0; 0; 0; 0; 0; 1; 1; 1; 1; 1; 0; 0 ] (* 00000 -> 1 -> 1111 -> 0 *)

let test_lct_can_tx () =
  let h = make ~tab:can_tx (tx_cfg (v5 ~ser:1 ~lct_en:1 ~lct_mode:1 ())) in
  let commits, adv = run_tx h ~sel:0 ~bits:can_bits ~cycles:52 in
  check_list "wire" (can_wire @ [ 0; 0 ]) commits;
  check_int "auto-advances" 10 adv
;;

let test_lct_can_rx () =
  let h = make ~tab:can_rx (rx_cfg (v5 ~ser:2 ~lct_en:1 ~lct_mode:3 ())) in
  set h.i.rx_ok_s 1;
  host_ctl h 0b001;
  check_list "stuff bits dropped" can_bits (run_rx h ~wire:can_wire);
  check_int "no error" 0 (get h.oa.lct_err)
;;

(* frozen cycles: no auto-advance or push; SNAP_D holds, so the push follows the thaw *)
let test_freeze_direct () =
  let h = make (rx_cfg (v5 ~ser:2 ())) in
  set h.i.rx_ok_s 1;
  host_ctl h 0b001;
  set h.i.lvl 0b10;
  cycle h;
  check_int "tap 0" 1 (get h.ob.tap);
  set h.i.frz 1;
  for _ = 1 to 3 do
    cycle h;
    check_int "frozen: no push" 0 (get h.ob.rx_we)
  done;
  set h.i.frz 0;
  cycle h;
  check_int "push after the thaw" 1 (get h.ob.rx_we);
  check_int "pushed bit" 1 (get h.ob.rx_bit);
  let h = make (tx_cfg (v5 ~ser:1 ())) in
  set h.i.tx_ok_s 1;
  set h.i.tx_bit_s 1;
  set h.i.frz 1;
  stage h 0xA;
  host_ctl h 0b001;
  check_int "frozen start: no advance" 0 (get h.ob.auto_adv);
  check_int "frozen start commits STAGED" 0xA (get h.oa.committed)
;;

(* HAS_LCT = 0 (lines 2, 3): LCT_EN is ignored and the stream bits go out unchanged *)
let test_no_lct () =
  let h = make ~has_lct:false ~tab:usb_tx (tx_cfg (v5 ~ser:1 ~lct_en:1 ())) in
  let commits, adv = run_tx h ~sel:0 ~bits:[ 1; 1; 1; 1; 1; 1; 1; 1 ] ~cycles:36 in
  check_list "plain bits" [ 1; 1; 1; 1; 1; 1; 1; 1; 0; 0 ] commits;
  check_int "auto-advances" 8 adv;
  check_int "no LCTERR" 0 (get h.oa.lct_err)
;;

(* the directed scenarios, replayed against the reference model *)
let test_directed_vs_model () =
  let cfg = { Cfg.zero with Cfg.inc = 3; mod_ = 10; t0 = 2; t1 = 5; t2 = 8; snap = 3; pins = 0x10 } in
  let start = { Model.idle with Model.h_ctl_we = true; h_d = 1 } in
  ignore (lockstep ~ctx:"accumulator" cfg (start :: List.init 30 ~f:(fun k -> { Model.idle with Model.lvl = k land 3 })) : h)
;;

(* Even after subtracting MOD, the 17-bit sum can exceed 0xffff. *)
let test_phase_word_wrap () =
  let cfg = { Cfg.zero with Cfg.inc = 3; mod_ = 1; t0 = off; t1 = off; t2 = off } in
  let low = { Model.idle with h_ph_we = 1; h_d = 0xff } in
  let high = { low with h_ph_we = 2 } in
  let start = { Model.idle with h_ctl_we = true; h_d = 1 } in
  let h = lockstep ~ctx:"16-bit phase wrap" cfg [ low; high; start; Model.idle ] in
  check_int "0xffff + 3 - 1 wraps to 1" 1 (get h.oa.ph)
;;

(* -------------------------------------------------------------------------------- random co-simulation *)

let random_cfg st : Cfg.t =
  let r n = Random.State.int st n in
  let word () = Random.State.bits st lor (Random.State.bits st lsl 30) land 0xFFFFFFFF in
  let md = if r 8 = 0 then r 0x10000 else 1 + r 24 in
  let near () = if r 10 = 0 then r 0x10000 else r (md + 3) in
  let md2 = if r 8 = 0 then r 0x10000 else 1 + r 24 in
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
  ; mod2 = md2
  ; v5 = r 256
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
    (* streams mostly ready and not at the end *)
    let tx_ok_s = if r 6 = 0 then r 4 else 3 in
    let tx_end_s = if r 8 = 0 then r 4 else 0 in
    let tx_bit_s = r 4 in
    let rx_ok_s = if r 6 = 0 then r 4 else 3 in
    { Model.frz = r 10 = 0
    ; lvl
    ; rise
    ; fall
    ; tx_ok_s
    ; tx_end_s
    ; tx_bit_s
    ; rx_ok_s
    ; ctl = (if r 25 = 0 then Some (r 8) else None)
    ; sym = (if r 5 = 0 then Some (r 4, r 16) else None)
    ; h_ph_we = (if r 40 = 0 then r 4 else 0)
    ; h_ctl_we = r 30 = 0
    ; h_stat_we = r 20 = 0
    ; h_d
    })
;;

let test_random_cosim () =
  (* seeds 1..40 with the line-coding table, 41..56 without; every fourth seed has v5 = 0 *)
  for seed = 1 to 56 do
    let st = Random.State.make [| seed |] in
    let has_lct = seed <= 40 in
    let cfg = random_cfg st in
    let cfg = if seed % 4 = 0 then { cfg with Cfg.v5 = 0 } else cfg in
    let tab = Array.init 16 ~f:(fun _ -> Random.State.int st 256) in
    let inputs = random_inputs st ~cycles:1500 in
    (* start the line early so most cycles exercise the running path *)
    let inputs = { Model.idle with Model.h_ctl_we = true; h_d = 0b111 } :: inputs in
    ignore (lockstep ~ctx:(Printf.sprintf "seed %d" seed) ~has_lct ~tab cfg inputs : h)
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
    ; ( "v5"
      , [ Alcotest.test_case "TMMASK" `Quick test_tmmask
        ; Alcotest.test_case "MOD2 selection by symbol bit" `Quick test_mod2_select
        ; Alcotest.test_case "MOD2 and FIRED at a start" `Quick test_mod2_fired_at_start
        ; Alcotest.test_case "direct TX" `Quick test_direct_tx
        ; Alcotest.test_case "direct RX" `Quick test_direct_rx
        ; Alcotest.test_case "duplex" `Quick test_duplex
        ; Alcotest.test_case "LCT USB TX, six ones and trailing stuff" `Quick test_lct_usb_tx
        ; Alcotest.test_case "LCT USB RX, LCTERR and W1C" `Quick test_lct_usb_rx_lcterr
        ; Alcotest.test_case "LCTERR set wins over clear" `Quick test_lcterr_set_wins
        ; Alcotest.test_case "LCT CAN TX, chained stuffing" `Quick test_lct_can_tx
        ; Alcotest.test_case "LCT CAN RX destuffing" `Quick test_lct_can_rx
        ; Alcotest.test_case "freeze of the direct paths" `Quick test_freeze_direct
        ; Alcotest.test_case "line without a table (HAS_LCT = 0)" `Quick test_no_lct
        ] )
    ; ( "model"
      , [ Alcotest.test_case "directed replay vs line.py port" `Quick test_directed_vs_model
        ; Alcotest.test_case "16-bit phase wrap" `Quick test_phase_word_wrap
        ; Alcotest.test_case "random co-simulation vs line.py port" `Slow test_random_cosim
        ] )
    ]
;;
