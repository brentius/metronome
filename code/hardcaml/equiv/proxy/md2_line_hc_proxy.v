// NOT HARDCAML OUTPUT. A hand transcription of code/hardcaml/lib/md2_line.ml, written line by line from the
// OCaml (not from src/md2_line.v) in the style Hardcaml's Rtl.print produces: flat continuous assigns,
// mux trees from `mux`/`mux2`, bit selects for `.:()`/`.:[]`, one always block per register with the
// Always.compile reset branch, and port-driving registers under internal names (`ph_q`, ...) with the
// output ports assigned from them. Internal registers and the `named` nets keep the OCaml names.
//
// Purpose: a local, OCaml-free check that (a) the logic as written in md2_line.ml is equivalent to
// src/md2_line.v, and (b) the equiv_make name-matching strategy works for a gate whose port registers
// are named differently. It does not replace the CI check on the real Hardcaml output.
`default_nettype none
module md2_line_hc (
    input  wire         clk,
    input  wire         rst_n,
    input  wire         frz,
    input  wire [255:0] cfg,
    input  wire [15:0]  lvl,
    input  wire [15:0]  rise,
    input  wire [15:0]  fall,
    input  wire         ctl_we,
    input  wire [2:0]   ctl_d,
    input  wire         sym_we,
    input  wire [1:0]   sym_op,
    input  wire [3:0]   sym_d,
    input  wire [1:0]   h_ph_we,
    input  wire         h_ctl_we,
    input  wire         h_stat_we,
    input  wire [7:0]   h_d,
    output wire         beat,
    output wire [2:0]   tap,
    output wire [1:0]   in_sym,
    output wire [4:0]   cap,
    output wire         sp,
    output wire [15:0]  ph,
    output wire         run,
    output wire         arm,
    output wire         ren,
    output wire [2:0]   fired,
    output wire         held,
    output wire [3:0]   staged,
    output wire [3:0]   committed,
    output wire         tapmiss,
    output wire [1:0]   seg,
    output wire         pina,
    output wire         pinb,
    output wire         pina_rise,
    output wire         pina_fall
);
    // registers (Always.Variable.reg); port registers under internal names
    reg [15:0] ph_q;  reg run_q; reg arm_q; reg ren_q; reg sp_q; reg [2:0] fired_q; reg held_q;
    reg [3:0] staged_q; reg [3:0] committed_q; reg tapmiss_q;
    reg sc; reg first; reg [3:0] w; reg [3:0] sn; reg rem;

    // field off width = cfg[8*off + width - 1 : 8*off]   (Map: inc 0, mod 2, t0 4, t1 6, t2 8, pre 10,
    // wlo 12, whi 14, edge 16, t0edge 17, pins 18, snap 19, lut0 20, lut1 24, hold 28)
    wire [15:0] c_inc  = cfg[15:0];
    wire [15:0] c_mod  = cfg[31:16];
    wire [15:0] c_t0   = cfg[47:32];
    wire [15:0] c_t1   = cfg[63:48];
    wire [15:0] c_t2   = cfg[79:64];
    wire [15:0] c_pre  = cfg[95:80];
    wire [15:0] c_wlo  = cfg[111:96];
    wire [15:0] c_whi  = cfg[127:112];
    wire [7:0]  c_edge = cfg[135:128];
    wire [7:0]  c_t0e  = cfg[143:136];
    wire [7:0]  c_pins = cfg[151:144];
    wire [1:0]  c_snap = cfg[153:152];
    wire [31:0] c_lut0 = cfg[191:160];
    wire [31:0] c_lut1 = cfg[223:192];
    wire [7:0]  c_hold = cfg[231:224];
    wire c_wen = c_edge[6], c_follow = c_edge[7], c_t0src = c_t0e[6];
    wire [3:0] c_hpin = c_hold[3:0];
    wire c_hlvl = c_hold[4];
    wire [1:0] c_htap = c_hold[6:5];
    wire c_hen = c_hold[7];

    // esel pin pol = mux pol [gnd; r; f; r | f] with r = index rise pin, f = index fall pin
    wire r_e  = rise[c_edge[3:0]], f_e = fall[c_edge[3:0]];
    wire r_0  = rise[c_t0e[3:0]],  f_0 = fall[c_t0e[3:0]];
    wire esel_e = c_edge[5:4] == 2'd0 ? 1'b0 : c_edge[5:4] == 2'd1 ? r_e : c_edge[5:4] == 2'd2 ? f_e : (r_e | f_e);
    wire esel_0 = c_t0e[5:4]  == 2'd0 ? 1'b0 : c_t0e[5:4]  == 2'd1 ? r_0 : c_t0e[5:4]  == 2'd2 ? f_0 : (r_0 | f_0);

    wire nfrz = ~frz;
    wire edg  = esel_e & nfrz;
    wire e0   = esel_0 & nfrz;
    wire runa = run_q & nfrz;
    wire inwin = (c_wlo <= c_whi) ? ((c_wlo <= ph_q) & (ph_q <= c_whi)) : ((ph_q >= c_wlo) | (ph_q <= c_whi));
    wire start  = edg & arm_q & ~run_q;
    wire accept = edg & run_q & ren_q & (~c_wen | inwin);
    wire [16:0] n   = {1'b0, ph_q} + {1'b0, c_inc};
    wire over       = n >= {1'b0, c_mod};
    wire [16:0] nxw = n - {1'b0, c_mod};
    wire [15:0] nx  = over ? nxw[15:0] : n[15:0];

    // crossing t ~p ~x ~o = mux2 o ((t > p) | (t <= x)) ((p < t) & (t <= x))
    wire cr0 = over ? ((c_t0 > ph_q) | (c_t0 <= nx)) : ((ph_q < c_t0) & (c_t0 <= nx));
    wire cr1 = over ? ((c_t1 > ph_q) | (c_t1 <= nx)) : ((ph_q < c_t1) & (c_t1 <= nx));
    wire cr2 = over ? ((c_t2 > ph_q) | (c_t2 <= nx)) : ((ph_q < c_t2) & (c_t2 <= nx));
    wire [2:0] tlt = {c_t2 < c_mod, c_t1 < c_mod, c_t0 < c_mod};

    // th = mux c_htap [t0; t1; t2] (index 3 repeats t2)
    wire [15:0] th = (c_htap == 2'd0) ? c_t0 : (c_htap == 2'd1) ? c_t1 : c_t2;
    wire h_tok = (c_htap != 2'd3) & ~((c_htap == 2'd0) & c_t0src)
               & ((c_htap == 2'd0) ? tlt[0] : (c_htap == 2'd1) ? tlt[1] : tlt[2]);
    wire crh = over ? ((th > ph_q) | (th <= nx)) : ((ph_q < th) & (th <= nx));
    wire hold = c_hen & runa & ~accept & h_tok & crh & (lvl[c_hpin] ^ c_hlvl);
    wire adv  = runa & ~accept & ~hold;
    wire wrap = adv & over;
    assign beat = c_follow ? accept : wrap;

    wire ph_cross0 = adv & tlt[0] & cr0;
    wire ph_next0  = ph_cross0 & beat & over & (c_t0 <= nx);
    wire en0    = c_t0src ? (c_t0e[5:4] != 2'd0) : tlt[0];
    wire cross0 = c_t0src ? (run_q & e0) : ph_cross0;
    wire next0  = c_t0src ? (run_q & e0 & beat) : ph_next0;
    wire cross1 = adv & tlt[1] & cr1;
    wire next1  = cross1 & beat & over & (c_t1 <= nx);
    wire cross2 = adv & tlt[2] & cr2;
    wire next2  = cross2 & beat & over & (c_t2 <= nx);
    wire [2:0] en_k    = {tlt[2], tlt[1], en0};
    wire [2:0] cross_k = {cross2, cross1, cross0};
    wire [2:0] next_k  = {next2, next1, next0};
    wire [2:0] cur_k   = cross_k & ~next_k;
    assign tap = (cur_k & ~fired_q) | next_k;
    wire [2:0] miss_ok = {1'b1, 1'b1, ~(c_t0src & first)};
    wire miss_ev = beat & |(en_k & ~fired_q & ~cur_k & miss_ok);
    wire [2:0] fired_next = beat ? next_k : (fired_q | cur_k);
    assign seg = {1'b0, fired_q[0]} + {1'b0, fired_q[1]} + {1'b0, fired_q[2]};

    assign pina = lvl[c_pins[3:0]];
    assign pinb = lvl[c_pins[7:4]];
    assign pina_rise = rise[c_pins[3:0]];
    assign pina_fall = fall[c_pins[3:0]];
    wire [3:0] w_next = {tap[1] ? pinb : w[3], tap[2] ? pina : w[2], tap[1] ? pina : w[1], tap[0] ? pina : w[0]};
    wire snap = (c_snap == 2'd0) ? tap[0] : (c_snap == 2'd1) ? tap[1] : (c_snap == 2'd2) ? tap[2] : beat;
    assign cap = {rem, sn};
    assign in_sym = {c_lut1[cap], c_lut0[cap]};

    wire [15:0] ph_c = (start | accept) ? c_pre : (adv ? nx : ph_q);
    wire run_c = ctl_we ? ctl_d[0] : (run_q | start);
    wire arm_c = ctl_we ? ctl_d[1] : (arm_q & ~start);
    wire ren_c = ctl_we ? ctl_d[2] : ren_q;
    wire run_f = h_ctl_we ? h_d[0] : run_c;
    wire [15:0] ph_f = h_ph_we[0] ? {ph_c[15:8], h_d} : (h_ph_we[1] ? {h_d, ph_c[7:0]} : ph_c);
    wire starting = run_f & ~run_q;
    wire [3:0] staged_n = sym_we ? ((sym_op == 2'd0) ? sym_d : (sym_op == 2'd1) ? {staged_q[3:1], sym_d[0]}
                                                     : (staged_q ^ sym_d))
                                 : staged_q;
    wire [2:0] start_bits = {tlt[2] & (c_t2 <= ph_f), tlt[1] & (c_t1 <= ph_f), ~c_t0src & tlt[0] & (c_t0 <= ph_f)};

    // Always.compile: if_ ~rst_n [clear all] [ ... ]
    always @(posedge clk) begin
        if (~rst_n) begin
            ph_q <= 16'd0; run_q <= 1'b0; arm_q <= 1'b0; ren_q <= 1'b0; sc <= 1'b0; sp_q <= 1'b0;
            fired_q <= 3'd0; held_q <= 1'b0; first <= 1'b0; w <= 4'd0; sn <= 4'd0; rem <= 1'b0;
            staged_q <= 4'd0; committed_q <= 4'd0; tapmiss_q <= 1'b0;
        end else begin
            if (nfrz) held_q <= hold;
            ph_q  <= ph_f;
            run_q <= run_f;
            arm_q <= h_ctl_we ? h_d[1] : arm_c;
            ren_q <= h_ctl_we ? h_d[2] : ren_c;
            if (c_follow) begin
                sc <= 1'b0;
                sp_q <= beat ? 1'b1 : (wrap ? 1'b0 : sp_q);
            end else begin
                sp_q <= beat ? sc : sp_q;
                sc <= accept ? 1'b1 : (beat ? 1'b0 : sc);
            end
            fired_q <= starting ? start_bits : fired_next;
            first <= starting | (first & ~beat);
            staged_q <= staged_n;
            if (beat | starting) committed_q <= staged_n;
            tapmiss_q <= miss_ev | (tapmiss_q & ~(h_stat_we & h_d[0]));
            w <= w_next;
            if (snap) begin
                sn <= w_next;
                rem <= in_sym[1];
            end
        end
    end

    assign sp = sp_q;  assign ph = ph_q;  assign run = run_q;  assign arm = arm_q;  assign ren = ren_q;
    assign fired = fired_q;  assign held = held_q;  assign staged = staged_q;  assign committed = committed_q;
    assign tapmiss = tapmiss_q;
endmodule
`default_nettype wire
