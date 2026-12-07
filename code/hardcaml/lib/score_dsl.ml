(* Typed builder and renderer for Metronome .score files. See score_dsl.mli. *)

open! Base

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

(* ---------------------------------------------------------------------------- declarations *)

type wire =
  { w_name : wire_name
  ; dir : direction
  ; drive : drive option
  ; idle : level option
  ; w_by : role option
  }

let wire ?drive ?idle ?by w_name dir = { w_name; dir; drive; idle; w_by = by }

type clock_mode =
  | Generated of wire_name option
  | Started_by of wire_name * edge
  | Recovered of wire_name * (int * int)
  | Follow of wire_name * edge * (wire_name * edge) option

let generated ?stretch_on () = Generated stretch_on
let started_by w e = Started_by (w, e)
let recovered w ~window = Recovered (w, window)
let follow ?capture w e = Follow (w, e, capture)

type clock =
  { rate : rate
  ; modes : (role * clock_mode) list
  ; split : int list
  ; tolerance : int option
  }

let clock ?(split = []) ?tolerance rate modes = { rate; modes; split; tolerance }

type sample_point =
  | At_percent of int
  | At_edge of wire_name * edge

type symbol =
  { s_name : string
  ; s_params : string list
  ; waves : (wire_name * string) list
  ; samples : (wire_name option * sample_point) list
  }

let symbol ?(params = []) ?(samples = []) s_name waves =
  { s_name; s_params = params; waves; samples }
;;

type recognise =
  | Edge_event of string * wire_name * edge * (wire_name * level) option
  | No_edge of string * wire_name * int

let edge_event ?while_ name w e = Edge_event (name, w, e, while_)
let no_edge name w ~beats = No_edge (name, w, beats)

type stuff_kind =
  | Ones
  | Zeros
  | Equal

type bits =
  { order : bit_order
  ; stuff : (int option * int * stuff_kind) option
  ; differential : int option option
  ; invert : bool
  }

let bits ?stuff ?differential ?(invert = false) order = { order; stuff; differential; invert }

type crc =
  { c_name : string
  ; width : int
  ; poly : int
  ; init : int
  ; refin : bool
  ; refout : bool
  ; xorout : int
  }

let crc ?(refin = false) ?(refout = false) ~name ~width ~poly ~init ~xorout () =
  { c_name = name; width; poly; init; refin; refout; xorout }
;;

module Grammar = struct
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

  type post =
    | Star
    | Plus
    | Opt
    | Times of int
    | Until of string
    | If of string

  type t =
    | Sym of string * string list * role option
    | Field of string * ty * role option * string option
    | Gap of int
    | Seq of t list
    | Alt of t list
    | Dup of t * t
    | Post of t * post

  let sym ?(args = []) ?by name = Sym (name, args, by)
  let field ?by ?value name ty = Field (name, ty, by, value)
  let gap_beats n = Gap n
  let seq l = Seq l
  let alt l = Alt l
  let dup a b = Dup (a, b)
  let star t = Post (t, Star)
  let plus t = Post (t, Plus)
  let opt t = Post (t, Opt)
  let times t n = Post (t, Times n)
  let until t e = Post (t, Until e)
  let if_ t e = Post (t, If e)

  type production =
    { p_name : string
    ; p_params : string list
    ; body : t
    }

  let prod ?(params = []) p_name body = { p_name; p_params = params; body }
end

type abort =
  { on : string
  ; inside : string option
  ; target : string
  }

let abort ?inside ~on target = { on; inside; target }

type param =
  { pa_name : string
  ; pa_ty : string
  ; default : string option
  ; for_role : role option
  }

let param ?default ?for_role pa_name pa_ty = { pa_name; pa_ty; default; for_role }

type t =
  { name : string
  ; roles : role * role
  ; uses : string list
  ; wires : wire list
  ; clock : clock
  ; symbols : symbol list
  ; recognise : recognise list
  ; bits : bits option
  ; crcs : crc list
  ; grammar : Grammar.production list
  ; aborts : abort list
  ; params : param list
  }

let score
  ?(uses = [])
  ?(recognise = [])
  ?bits
  ?(crcs = [])
  ?(aborts = [])
  ?(params = [])
  ~name
  ~roles
  ~wires
  ~clock
  ~symbols
  ~grammar
  ()
  =
  { name; roles; uses; wires; clock; symbols; recognise; bits; crcs; grammar; aborts; params }
;;

let name t = t.name

(* ---------------------------------------------------------------------------- rendering *)

let s_dir = function
  | Out -> "out"
  | In -> "in"
  | Shared -> "shared"
;;

let s_drive = function
  | Push_pull -> "push-pull"
  | Open_drain -> "open-drain"
;;

let s_level = function
  | Low -> "low"
  | High -> "high"
  | Released -> "released"
;;

let s_edge = function
  | Rise -> "rise"
  | Fall -> "fall"
;;

let s_edge_verb = function
  | Rise -> "rises"
  | Fall -> "falls"
;;

let s_order = function
  | Msb_first -> "msb first"
  | Lsb_first -> "lsb first"
;;

let s_rate = function
  | Hz n -> Printf.sprintf "%d Hz" n
  | KHz n -> Printf.sprintf "%d kHz" n
  | MHz n -> Printf.sprintf "%d MHz" n
  | Free -> "free"
;;

let pct n = Printf.sprintf "%d%%" n
let hex n = Printf.sprintf "0x%X" n

(* join the non-empty words with single spaces *)
let words l = String.concat ~sep:" " (List.filter l ~f:(fun s -> not (String.is_empty s)))
let opt f = Option.value_map ~default:"" ~f
let paren l = if List.is_empty l then "" else "(" ^ String.concat ~sep:", " l ^ ")"

let render_wire w =
  words
    [ "wire"
    ; w.w_name
    ; s_dir w.dir
    ; opt s_drive w.drive
    ; opt (fun l -> "idle " ^ s_level l) w.idle
    ; opt (fun r -> "by " ^ r) w.w_by
    ]
;;

let render_mode = function
  | Generated None -> "generated"
  | Generated (Some w) -> "generated, stretch on " ^ w
  | Started_by (w, e) -> words [ "started by"; w; s_edge e ]
  | Recovered (w, (a, b)) -> Printf.sprintf "recovered from %s edges, window %s..%s" w (pct a) (pct b)
  | Follow (w, e, cap) ->
    words [ "follow"; w; s_edge e ]
    ^ opt (fun (w2, e2) -> words [ ", capture on"; w2; s_edge e2 ]) cap
;;

let render_clock c =
  (("clock " ^ s_rate c.rate)
   :: List.map c.modes ~f:(fun (r, m) -> Printf.sprintf "  %s: %s" r (render_mode m)))
  @ (if List.is_empty c.split
     then []
     else [ "  split " ^ String.concat ~sep:" " (List.map c.split ~f:pct) ])
  @ Option.value_map c.tolerance ~default:[] ~f:(fun t -> [ "  tolerance " ^ pct t ])
;;

let render_point = function
  | At_percent n -> pct n
  | At_edge (w, e) -> w ^ " " ^ s_edge e
;;

let render_symbol s =
  "  "
  ^ words
      ((s.s_name ^ paren s.s_params)
       :: List.map s.waves ~f:(fun (w, v) -> Printf.sprintf "%s \"%s\"" w v)
       @ List.map s.samples ~f:(fun (w, p) ->
         words [ "sample"; opt Fn.id w; "at"; render_point p ]))
;;

let render_recognise = function
  | Edge_event (n, w, e, wh) ->
    "  "
    ^ words
        [ n; w; s_edge_verb e; opt (fun (w2, l) -> words [ "while"; w2; s_level l ]) wh ]
  | No_edge (n, w, beats) -> Printf.sprintf "  %s no edge on %s for %d beats" n w beats
;;

let render_bits b =
  let stuff_kind = function
    | Ones -> "ones"
    | Zeros -> "zeros"
    | Equal -> "equal"
  in
  "bits "
  ^ s_order b.order
  ^ opt
      (fun (bit, n, k) ->
        Printf.sprintf
          ", stuff%s after %d %s"
          (opt (fun b -> " " ^ Int.to_string b) bit)
          n
          (stuff_kind k))
      b.stuff
  ^ opt (fun d -> ", differential" ^ opt (fun n -> " on " ^ Int.to_string n) d) b.differential
  ^ if b.invert then ", invert" else ""
;;

let render_crc c =
  words
    [ "crc"
    ; c.c_name
    ; "width"
    ; Int.to_string c.width
    ; "poly"
    ; hex c.poly
    ; "init"
    ; hex c.init
    ; (if c.refin then "refin" else "")
    ; (if c.refout then "refout" else "")
    ; "xorout"
    ; hex c.xorout
    ]
;;

let render_ty = function
  | Grammar.Bit -> "bit"
  | U n -> Printf.sprintf "u%d" n
  | S n -> Printf.sprintf "s%d" n
  | Bytes n -> Printf.sprintf "bytes[%d]" n
  | Crc { crc; first; last; order } ->
    words
      [ "crc"
      ; crc
      ; "over"
      ; (first ^ opt (fun l -> ".." ^ l) last)
      ; opt s_order order
      ]
;;

(* precedence: 0 alternative [|], 1 duplex [||], 2 sequence, 3 item / postfix *)
let rec norm = function
  | Grammar.Seq [ x ] -> norm x
  | t -> t
;;

let level t =
  match norm t with
  | Grammar.Alt _ -> 0
  | Dup _ -> 1
  | Seq _ -> 2
  | Sym _ | Field _ | Gap _ | Post _ -> 3
;;

let rec render_g ~min t =
  let t = norm t in
  let by_suffix = opt (fun r -> " by " ^ r) in
  let s =
    match t with
    | Grammar.Sym (n, args, by) -> n ^ paren args ^ by_suffix by
    | Field (n, ty, by, value) ->
      n ^ ":" ^ render_ty ty ^ by_suffix by ^ opt (fun v -> " = " ^ v) value
    | Gap n -> Printf.sprintf "gap %d beats" n
    | Seq l -> String.concat ~sep:" " (List.map l ~f:(render_g ~min:3))
    | Alt l -> String.concat ~sep:" | " (List.map l ~f:(render_g ~min:1))
    | Dup (a, b) -> render_g ~min:1 a ^ " || " ^ render_g ~min:2 b
    | Post (x, p) ->
      render_g ~min:3 x
      ^
        (match p with
        | Star -> "*"
        | Plus -> "+"
        | Opt -> "?"
        | Times n -> Printf.sprintf " x %d" n
        | Until e -> " until " ^ e
        | If e -> " if " ^ e)
  in
  if level t < min then "{ " ^ s ^ " }" else s
;;

let render_prod (p : Grammar.production) =
  let head = Printf.sprintf "  %s%s = " p.p_name (paren p.p_params) in
  match norm p.body with
  | Seq (x :: (_ :: _ as rest)) ->
    let pad = String.make (String.length head) ' ' in
    String.concat
      ~sep:"\n"
      ((head ^ render_g ~min:3 x) :: List.map rest ~f:(fun y -> pad ^ render_g ~min:3 y))
  | b -> head ^ render_g ~min:0 b
;;

let render_abort a =
  "  " ^ words [ "on"; a.on; opt (fun p -> "in " ^ p) a.inside; "->"; a.target ]
;;

let render_param p =
  "  "
  ^ words
      [ p.pa_name
      ; ":"
      ; p.pa_ty
      ; opt (fun d -> "= " ^ d) p.default
      ; opt (fun r -> "for " ^ r) p.for_role
      ]
;;

let header = "# Generated by code/hardcaml (Score_dsl): edit the OCaml source, not this file."

let to_string t =
  let r1, r2 = t.roles in
  let section_if l lines = if List.is_empty l then None else Some lines in
  let sections =
    [ Some
        ([ header; "protocol " ^ t.name; Printf.sprintf "roles %s, %s" r1 r2 ]
         @ List.map t.uses ~f:(fun u -> "use " ^ u))
    ; Some (List.map t.wires ~f:render_wire)
    ; Some (render_clock t.clock)
    ; Some ("symbols" :: List.map t.symbols ~f:render_symbol)
    ; section_if t.recognise ("recognise" :: List.map t.recognise ~f:render_recognise)
    ; Option.map t.bits ~f:(fun b -> [ render_bits b ])
    ; section_if t.crcs (List.map t.crcs ~f:render_crc)
    ; Some ("grammar" :: List.map t.grammar ~f:render_prod)
    ; section_if t.aborts ("abort" :: List.map t.aborts ~f:render_abort)
    ; section_if t.params ("param" :: List.map t.params ~f:render_param)
    ]
  in
  String.concat
    ~sep:"\n\n"
    (List.map (List.filter_opt sections) ~f:(String.concat ~sep:"\n"))
  ^ "\n"
;;

(* ---------------------------------------------------------------------------- checks *)

let check t =
  let errs = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  let r1, r2 = t.roles in
  let roles = [ r1; r2 ] in
  if String.equal r1 r2 then err "roles must differ (%s)" r1;
  let mem l x = List.mem l x ~equal:String.equal in
  let role_ok ctx r = if not (mem roles r) then err "%s: unknown role %s" ctx r in
  let wires = List.map t.wires ~f:(fun w -> w.w_name) in
  let wire_ok ctx w = if not (mem wires w) then err "%s: unknown wire %s" ctx w in
  let dups ctx l =
    match List.find_all_dups l ~compare:String.compare with
    | [] -> ()
    | d -> err "%s declared twice: %s" ctx (String.concat ~sep:", " d)
  in
  dups "wire" wires;
  List.iter t.wires ~f:(fun w -> Option.iter w.w_by ~f:(role_ok ("wire " ^ w.w_name)));
  (* clock *)
  dups "clock role" (List.map t.clock.modes ~f:fst);
  List.iter t.clock.modes ~f:(fun (r, m) ->
    role_ok "clock" r;
    match m with
    | Generated w -> Option.iter w ~f:(wire_ok "clock stretch")
    | Started_by (w, _) | Recovered (w, _) -> wire_ok "clock" w
    | Follow (w, _, cap) ->
      wire_ok "clock follow" w;
      Option.iter cap ~f:(fun (w2, _) -> wire_ok "clock capture" w2));
  let rec increasing = function
    | a :: (b :: _ as rest) -> a < b && increasing rest
    | _ -> true
  in
  if not (increasing t.clock.split && List.for_all t.clock.split ~f:(fun p -> 0 < p && p < 100))
  then err "split must be increasing and inside (0%%, 100%%)";
  Option.iter t.clock.tolerance ~f:(fun p ->
    if p < 0 || p >= 100 then err "tolerance %d%% out of range" p);
  (* symbols *)
  let segs = List.length t.clock.split + 1 in
  dups "symbol" (List.map t.symbols ~f:(fun s -> s.s_name));
  List.iter t.symbols ~f:(fun s ->
    let ctx = "symbol " ^ s.s_name in
    if List.is_empty s.waves then err "%s has no wave strings" ctx;
    List.iter s.waves ~f:(fun (w, v) ->
      wire_ok ctx w;
      let n = String.length v in
      if n <> 1 && n <> segs
      then err "%s: wave of %s has %d characters (1 or %d expected)" ctx w n segs);
    List.iter s.samples ~f:(fun (w, p) ->
      Option.iter w ~f:(wire_ok ctx);
      match p with
      | At_edge (w2, _) -> wire_ok ctx w2
      | At_percent _ -> ()));
  List.iter t.recognise ~f:(function
    | Edge_event (n, w, _, wh) ->
      wire_ok ("recognise " ^ n) w;
      Option.iter wh ~f:(fun (w2, _) -> wire_ok ("recognise " ^ n) w2)
    | No_edge (n, w, _) -> wire_ok ("recognise " ^ n) w);
  (* grammar *)
  let prods = List.map t.grammar ~f:(fun (p : Grammar.production) -> p.p_name) in
  dups "production" prods;
  if List.is_empty prods then err "no grammar productions";
  let syms = List.map t.symbols ~f:(fun s -> s.s_name) in
  let crcs = List.map t.crcs ~f:(fun c -> c.c_name) in
  let std = mem t.uses "std" in
  let rec walk ctx = function
    | Grammar.Sym (n, _, by) ->
      if not (mem syms n || mem prods n) then err "%s: unknown symbol or production %s" ctx n;
      Option.iter by ~f:(role_ok ctx)
    | Field (n, ty, by, _) ->
      Option.iter by ~f:(role_ok (ctx ^ " field " ^ n));
      (match ty with
       | Crc { crc; _ } ->
         if not (mem crcs crc || std) then err "%s: unknown crc %s" ctx crc
       | Bit | U _ | S _ | Bytes _ -> ())
    | Gap _ -> ()
    | Seq l | Alt l ->
      if List.is_empty l then err "%s: empty sequence or alternative" ctx;
      List.iter l ~f:(walk ctx)
    | Dup (a, b) ->
      walk ctx a;
      walk ctx b
    | Post (x, _) -> walk ctx x
  in
  List.iter t.grammar ~f:(fun (p : Grammar.production) ->
    walk ("production " ^ p.p_name) p.body);
  List.iter t.aborts ~f:(fun a ->
    if not (mem prods a.target || mem [ "idle"; "report" ] a.target)
    then err "abort on %s: unknown target %s" a.on a.target;
    Option.iter a.inside ~f:(fun p ->
      if not (mem prods p) then err "abort on %s: unknown production %s" a.on p));
  List.iter t.params ~f:(fun p -> Option.iter p.for_role ~f:(role_ok ("param " ^ p.pa_name)));
  List.rev !errs
;;
