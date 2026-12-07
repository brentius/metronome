(** A small typed OCaml DSL for Metronome [.score] protocol specifications
    (wiki/SPEC_V2_SCORE.md part A; reference parser in [code/score/score/parser.py]).

    A score is built from typed OCaml values (wires, clock, symbols, recognisers, bit
    coding, CRCs, grammar productions, aborts, parameters), checked for the structural
    mistakes the type system cannot rule out ({!check}), and rendered as [.score] text
    ({!to_string}) that the Python reference parser accepts. Value expressions (the
    right-hand side of [=], [if], [until], defaults) stay as raw score-language strings.

    Rendering is deterministic: one blank line between sections, two-space indentation,
    top-level grammar sequences one item per line. *)

type role = string
type wire_name = string

type direction =
  | Out
  | In
  | Shared

type drive =
  | Push_pull
  | Open_drain

type level =
  | Low
  | High
  | Released

type edge =
  | Rise
  | Fall

type bit_order =
  | Msb_first
  | Lsb_first

type rate =
  | Hz of int
  | KHz of int
  | MHz of int
  | Free

(** {1 Wires} *)

type wire

(** [wire name dir] is [wire NAME DIR [DRIVE] [idle LEVEL] [by ROLE]]. *)
val wire : ?drive:drive -> ?idle:level -> ?by:role -> wire_name -> direction -> wire

(** {1 Clock} *)

type clock_mode

val generated : ?stretch_on:wire_name -> unit -> clock_mode
val started_by : wire_name -> edge -> clock_mode

(** [recovered w ~window:(a, b)]: re-aligned on edges of [w] inside [a%..b%]. *)
val recovered : wire_name -> window:int * int -> clock_mode

(** [follow ?capture w e]: [follow W E[, capture on W2 E2]]. *)
val follow : ?capture:wire_name * edge -> wire_name -> edge -> clock_mode

type clock

(** [split] and [tolerance] are whole percentages. *)
val clock : ?split:int list -> ?tolerance:int -> rate -> (role * clock_mode) list -> clock

(** {1 Symbols} *)

type sample_point =
  | At_percent of int
  | At_edge of wire_name * edge

type symbol

(** [symbol name waves]: [NAME[(PARAMS)] W "WAVE" ... [sample [W] at POINT]...]. A wave
    string has one character per segment of the beat, or a single character for the whole
    beat; a parameter name stands for its bit value. *)
val symbol
  :  ?params:string list
  -> ?samples:(wire_name option * sample_point) list
  -> string
  -> (wire_name * string) list
  -> symbol

(** {1 Recognisers} *)

type recognise

(** [edge_event name w e]: [NAME W rises|falls [while W2 high|low]]. *)
val edge_event : ?while_:wire_name * level -> string -> wire_name -> edge -> recognise

(** [no_edge name w ~beats]: [NAME no edge on W for N beats]. *)
val no_edge : string -> wire_name -> beats:int -> recognise

(** {1 Bit coding and CRCs} *)

type stuff_kind =
  | Ones
  | Zeros
  | Equal

type bits

(** [bits order]: [bits ORDER first[, stuff [B] after N KIND][, differential [on N]][, invert]].
    [~differential:None] is plain [differential]; [~differential:(Some n)] is [differential on n]. *)
val bits
  :  ?stuff:int option * int * stuff_kind
  -> ?differential:int option
  -> ?invert:bool
  -> bit_order
  -> bits

type crc

val crc
  :  ?refin:bool
  -> ?refout:bool
  -> name:string
  -> width:int
  -> poly:int
  -> init:int
  -> xorout:int
  -> unit
  -> crc

(** {1 Grammar} *)

module Grammar : sig
  type ty =
    | Bit
    | U of int
    | S of int
    | Bytes of int
    | Crc of
        { crc : string
        ; first : string
        ; last : string option
        ; order : bit_order option
        }

  type t

  (** A symbol or production reference: [NAME[(ARGS)] [by ROLE]]. *)
  val sym : ?args:string list -> ?by:role -> string -> t

  (** A field: [NAME:TYPE [by ROLE] [= EXPR]]. *)
  val field : ?by:role -> ?value:string -> string -> ty -> t

  (** [gap N beats] *)
  val gap_beats : int -> t

  val seq : t list -> t
  val alt : t list -> t

  (** [a || b]: full-duplex pairing *)
  val dup : t -> t -> t

  val star : t -> t
  val plus : t -> t
  val opt : t -> t
  val times : t -> int -> t
  val until : t -> string -> t
  val if_ : t -> string -> t

  type production

  (** [prod name body]; [params] are names or constants, as in [body(0) = ...]. *)
  val prod : ?params:string list -> string -> t -> production
end

(** {1 Aborts and parameters} *)

type abort

(** [abort ~on target]: [on EVENT [in PROD] -> TARGET]. *)
val abort : ?inside:string -> on:string -> string -> abort

type param

(** [param name ty]: [NAME : TYPE [= DEFAULT] [for ROLE]]. *)
val param : ?default:string -> ?for_role:role -> string -> string -> param

(** {1 Scores} *)

type t

val score
  :  ?uses:string list
  -> ?recognise:recognise list
  -> ?bits:bits
  -> ?crcs:crc list
  -> ?aborts:abort list
  -> ?params:param list
  -> name:string
  -> roles:role * role
  -> wires:wire list
  -> clock:clock
  -> symbols:symbol list
  -> grammar:Grammar.production list
  -> unit
  -> t

val name : t -> string

(** Structural checks the Python checker would also reject: distinct roles; every role,
    wire, symbol and production reference resolves; wave strings have 1 or (splits + 1)
    characters; CRC fields name a declared CRC; productions are defined once. Returns the
    list of problems (empty when the score is well formed). *)
val check : t -> string list

(** The [.score] text. *)
val to_string : t -> string
