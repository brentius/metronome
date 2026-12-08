(** Hardcaml twin of [src/md2_line.v]: one Metronome v5 line.

    SPEC v2 sections 3.2-3.6: rational beat generator with hold/stretch (3.2, 3.2a), follower
    mode and the edge-sourced tap 0 (3.3), three taps with FIRED bits and TAPMISS (3.4),
    capture, snapshot and the LUT input symbol (3.5), and the staged/committed output symbol
    including FIRST and the start commit (D28, 3.6).

    v5 adds the TAPMISS mask TMMASK (D52), the second phase modulus MOD2 (D53), direct stream
    TX / RX / duplex (D54) and the loadable line-coding table LCT with its sticky LCTERR (D55).

    The circuit is meant to be cycle-for-cycle and port-for-port identical to the hand-written
    Verilog. Port names, widths, reset behaviour (synchronous, active-low [rst_n]) and the
    end-of-cycle write precedence (generator, then the [ctl_we] move, then the host writes
    [h_ph_we] / [h_ctl_we] / [h_stat_we]) all follow the Verilog. The internal registers
    [first], [sc], [w], [sn], [rem], [snap_d] and the main combinational nets keep their
    Verilog names for equivalence. The LCT state uses the Yosys-normalized names
    [g_lct_lct_st] and [g_lct_lct_q]. The Verilog parameter [HAS_LCT] is the [has_lct] argument. *)

open Hardcaml

(** Byte offsets of the line's configuration window (mirror of [HO_LINE_*] in
    [src/md2_map.vh], generated there from [code/md2/machine.py]). *)
module Map : sig
  val cfg_bits : int (** 256 = 8 * HS_LINE *)

  val lct_bits : int (** 128 = 8 * HS_LCT *)

  val ho_line_inc : int
  val ho_line_mod : int
  val ho_line_t0 : int
  val ho_line_t1 : int
  val ho_line_t2 : int
  val ho_line_pre : int
  val ho_line_wlo : int
  val ho_line_whi : int
  val ho_line_edge : int
  val ho_line_t0edge : int
  val ho_line_pins : int
  val ho_line_snap : int
  val ho_line_lut0 : int
  val ho_line_lut1 : int
  val ho_line_hold : int
  val ho_line_mod2 : int
  val ho_line_v5 : int
end

(** Software-side description of one line's configuration window, used by tests and tools
    to build the 256-bit [cfg] input. Fields hold the raw register values. *)
module Line_cfg : sig
  type t =
    { inc : int (** 16 bits *)
    ; mod_ : int (** 16 bits *)
    ; t0 : int
    ; t1 : int
    ; t2 : int
    ; pre : int
    ; wlo : int
    ; whi : int
    ; edge : int (** 8 bits: {FOLLOW, WEN, POL[1:0], PIN[3:0]} *)
    ; t0edge : int (** 8 bits: {TMMASK, T0SRC, POL[1:0], PIN[3:0]} *)
    ; pins : int (** 8 bits: {PINB, PINA} *)
    ; snap : int (** 2 bits: 0..2 tap k, 3 beat *)
    ; lut0 : int (** 32 bits *)
    ; lut1 : int (** 32 bits *)
    ; hold : int (** 8 bits: {HEN, HTAP[1:0], HLVL, HPIN[3:0]} *)
    ; mod2 : int (** 16 bits: second modulus *)
    ; v5 : int (** 8 bits: {LCT_MODE[1:0], LCT_EN, STR_SEL, SER_MODE[1:0], MOD2_SEL[1:0]} *)
    }

  (** All zero: TK = 0, MOD = 0 (no tap enabled), no edges. *)
  val zero : t

  (** The 32 host bytes of the window, byte [o] = host offset [o]. *)
  val to_bytes : t -> int array

  (** The [cfg] input value (byte [o] is bits [8o+7 .. 8o]). *)
  val to_bits : t -> Bits.t
end

module I : sig
  type 'a t =
    { clk : 'a
    ; rst_n : 'a
    ; frz : 'a
    ; cfg : 'a
    ; lvl : 'a
    ; rise : 'a
    ; fall : 'a
    ; tx_ok_s : 'a
    ; tx_end_s : 'a
    ; tx_bit_s : 'a
    ; rx_ok_s : 'a
    ; lct_tab : 'a
    ; ctl_we : 'a
    ; ctl_d : 'a
    ; sym_we : 'a
    ; sym_op : 'a
    ; sym_d : 'a
    ; h_ph_we : 'a
    ; h_ctl_we : 'a
    ; h_stat_we : 'a
    ; h_d : 'a
    }
  [@@deriving hardcaml]
end

module O : sig
  type 'a t =
    { auto_adv : 'a
    ; tx_sel : 'a
    ; rx_we : 'a
    ; rx_bit : 'a
    ; rx_sel : 'a
    ; beat : 'a
    ; tap : 'a
    ; in_sym : 'a
    ; cap : 'a
    ; sp : 'a
    ; ph : 'a
    ; run : 'a
    ; arm : 'a
    ; ren : 'a
    ; fired : 'a
    ; held : 'a
    ; staged : 'a
    ; committed : 'a
    ; tapmiss : 'a
    ; lct_err : 'a
    ; seg : 'a
    ; pina : 'a
    ; pinb : 'a
    ; pina_rise : 'a
    ; pina_fall : 'a
    }
  [@@deriving hardcaml]
end

(** The line logic. [has_lct] (default [true]) is the Verilog parameter [HAS_LCT]: the chip
    builds lines 0 and 1 with the line-coding table and lines 2 and 3 without it. *)
val create : ?has_lct:bool -> Signal.t I.t -> Signal.t O.t

(** The line as a circuit. [name] defaults to ["md2_line_hc"]. *)
val circuit : ?name:string -> ?has_lct:bool -> unit -> Circuit.t
