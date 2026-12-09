// Hand transcription of code/hardcaml/lib/md2_line.ml with has_lct=true. It uses flat logic,
// muxes and bit selects, with port-driving registers under internal names (`ph_q`, ...).
// Internal registers and the `named` nets keep the OCaml names.
//
// This lets the local harness check the transcribed logic and exercise name matching through port
// aliases. CI checks the actual Hardcaml output.
`default_nettype none
module md2_line_hc (
    input  wire         clk,
    input  wire         rst_n,
    input  wire         frz,
    input  wire [255:0] cfg,
    input  wire [15:0]  lvl,
    input  wire [15:0]  rise,
    input  wire [15:0]  fall,
    input  wire [1:0]   tx_ok_s,
    input  wire [1:0]   tx_end_s,
    input  wire [1:0]   tx_bit_s,
    input  wire [1:0]   rx_ok_s,
    input  wire [127:0] lct_tab,
    input  wire         ctl_we,
    input  wire [2:0]   ctl_d,
    input  wire         sym_we,
    input  wire [1:0]   sym_op,
    input  wire [3:0]   sym_d,
    input  wire [1:0]   h_ph_we,
    input  wire         h_ctl_we,
    input  wire         h_stat_we,
    input  wire [7:0]   h_d,
    output wire         auto_adv,
    output wire         tx_sel,
    output wire         rx_we,
    output wire         rx_bit,
    output wire         rx_sel,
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
    output wire         lct_err,
    output wire [1:0]   seg,
    output wire         pina,
    output wire         pinb,
    output wire         pina_rise,
    output wire         pina_fall
);
    // registers (Always.Variable.reg); port registers under internal names
    reg [15:0] ph_q;  reg run_q; reg arm_q; reg ren_q; reg sp_q; reg [2:0] fired_q; reg held_q;
    reg [3:0] staged_q; reg [3:0] committed_q; reg tapmiss_q;
    reg sc; reg first; reg [3:0] w; reg [3:0] sn; reg rem; reg snap_d;
    reg [2:0] g_lct_lct_st; reg g_lct_lct_q; reg lct_err_q;

    // field off width = cfg[8*off + width - 1 : 8*off]   (Map: inc 0, mod 2, t0 4, t1 6, t2 8, pre 10,
    // wlo 12, whi 14, edge 16, t0edge 17, pins 18, snap 19, lut0 20, lut1 24, hold 28,
    // mod2 29, v5 31)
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
    wire [15:0] c_mod2 = cfg[247:232];
    wire [7:0]  c_v5   = cfg[255:248];
    wire c_wen = c_edge[6], c_follow = c_edge[7], c_t0src = c_t0e[6], c_tmmask = c_t0e[7];
    wire [3:0] c_hpin = c_hold[3:0];
    wire c_hlvl = c_hold[4];
    wire [1:0] c_htap = c_hold[6:5];
    wire c_hen = c_hold[7];

    // mod2_selected sym = mux c_v5[1:0] [0; sym[0]; sym[1]; sym[3]]
    function mod2_selected;
        input [1:0] sel;
        input [3:0] sym;
        begin
            case (sel)
                2'd0: mod2_selected = 1'b0;
                2'd1: mod2_selected = sym[0];
                2'd2: mod2_selected = sym[1];
                2'd3: mod2_selected = sym[3];
            endcase
        end
    endfunction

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
    wire        eff_m2  = mod2_selected(c_v5[1:0], committed_q);
    wire [15:0] eff_mod = eff_m2 ? c_mod2 : c_mod;
    wire over       = n >= {1'b0, eff_mod};
    wire [16:0] nxw = n - {1'b0, eff_mod};
    wire [15:0] nx  = over ? nxw[15:0] : n[15:0];

    // crossing t ~p ~x ~o = mux2 o ((t > p) | (t <= x)) ((p < t) & (t <= x))
    wire cr0 = over ? ((c_t0 > ph_q) | (c_t0 <= nx)) : ((ph_q < c_t0) & (c_t0 <= nx));
    wire cr1 = over ? ((c_t1 > ph_q) | (c_t1 <= nx)) : ((ph_q < c_t1) & (c_t1 <= nx));
    wire cr2 = over ? ((c_t2 > ph_q) | (c_t2 <= nx)) : ((ph_q < c_t2) & (c_t2 <= nx));
    // v5 timing (Option B): taps compared against both moduli, selected by eff_m2
    wire [2:0] tlt_m1 = {c_t2 < c_mod,  c_t1 < c_mod,  c_t0 < c_mod};
    wire [2:0] tlt_m2 = {c_t2 < c_mod2, c_t1 < c_mod2, c_t0 < c_mod2};
    wire [2:0] tlt = eff_m2 ? tlt_m2 : tlt_m1;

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
    wire tapmiss_ev = miss_ev & ~c_tmmask;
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

    wire ser_tx = c_v5[2];
    wire ser_rx = c_v5[3];
    assign tx_sel = c_v5[4];
    assign rx_sel = tx_sel ^ (ser_tx & ser_rx);
    wire tx_ok = tx_ok_s[tx_sel] & nfrz;
    wire tx_end = tx_end_s[tx_sel];
    wire tx_bit = tx_bit_s[tx_sel] & tx_ok;
    wire rx_act = ser_rx & snap_d & rx_ok_s[rx_sel] & nfrz;
    wire tx_start = ser_tx & tx_ok & ~tx_end;
    wire lct_tx = c_v5[5] & ~c_v5[7];
    wire lct_rx = c_v5[5] & c_v5[7];
    wire step_in = c_v5[7] ? in_sym[0] : tx_bit;
    wire step_d = c_v5[6] ? (step_in == g_lct_lct_q) : step_in;
    wire start_d = c_v5[6] ? (tx_bit == staged_n[0]) : tx_bit;
    // mux over the sixteen byte slices, with index {st_q, step_d} in LSB-first order.
    wire [7:0] entries [0:15];
    genvar e;
    for (e = 0; e < 16; e = e + 1) begin : g_entry
        assign entries[e] = lct_tab[8*e +: 8];
    end
    wire [7:0] step_e = entries[{g_lct_lct_st, step_d}];
    wire [7:0] start_e = start_d ? entries[1] : entries[0];

    function tx_level;
        input [1:0] op;
        input out0, q, tx_bit_in;
        begin
            case (op)
                2'd0: tx_level = out0;
                2'd1: tx_level = q ^ out0;
                2'd2: tx_level = tx_bit_in;
                2'd3: tx_level = ~q;
            endcase
        end
    endfunction

    wire q_step = tx_level(step_e[7:6], step_e[3], g_lct_lct_q, tx_bit);
    wire q_start = tx_level(start_e[7:6], start_e[3], staged_n[0], tx_bit);
    wire hold_start = start_e[5];
    wire hold_step = step_e[5];
    wire raw_rx = step_e[6];
    wire out0_step = step_e[3];
    wire [1:0] sym_start = {start_e[4], q_start};
    wire [1:0] sym_step = {step_e[4], q_step};
    wire tx_beat = ser_tx & tx_ok & (~tx_end | (lct_tx & hold_step));
    wire first_tx = tx_start & lct_tx;
    wire tx_step = beat & tx_beat & lct_tx;
    wire rx_step = rx_act & lct_rx;

    assign auto_adv = (starting & tx_start & ~(lct_tx & hold_start)) |
                      (beat & tx_beat & ~(lct_tx & hold_step) & ~tx_end);
    assign rx_we = rx_act & ~(lct_rx & hold_step);
    assign rx_bit = (lct_rx & ~raw_rx) ? out0_step : in_sym[0];
    wire [3:0] comm_direct = {staged_n[3:1], tx_bit};
    wire [3:0] comm_start = tx_start ? (lct_tx ? {staged_n[3:2], sym_start} : comm_direct) : staged_n;
    wire [3:0] comm_beat = tx_beat ? (lct_tx ? {staged_n[3:2], sym_step} : comm_direct) : staged_n;
    wire [2:0] start_tlt = mod2_selected(c_v5[1:0], comm_start) ? tlt_m2 : tlt_m1;
    wire [2:0] start_bits = {start_tlt[2] & (c_t2 <= ph_f), start_tlt[1] & (c_t1 <= ph_f),
                             ~c_t0src & start_tlt[0] & (c_t0 <= ph_f)};

    // LCT Always.compile: start has priority over a TX or RX step. Error updates independently.
    always @(posedge clk) begin
        if (~rst_n) begin
            g_lct_lct_st <= 3'd0;
            g_lct_lct_q <= 1'b0;
            lct_err_q <= 1'b0;
        end else begin
            if (starting) begin
                g_lct_lct_st <= first_tx ? start_e[2:0] : 3'd0;
                g_lct_lct_q <= first_tx ? q_start : staged_n[0];
            end else if (tx_step) begin
                g_lct_lct_st <= step_e[2:0];
                g_lct_lct_q <= q_step;
            end else if (rx_step) begin
                g_lct_lct_st <= step_e[2:0];
                g_lct_lct_q <= in_sym[0];
            end
            lct_err_q <= (rx_step & step_e[7]) | (lct_err_q & ~(h_stat_we & h_d[1]));
        end
    end

    // Always.compile: if_ ~rst_n [clear all] [ ... ]
    always @(posedge clk) begin
        if (~rst_n) begin
            ph_q <= 16'd0; run_q <= 1'b0; arm_q <= 1'b0; ren_q <= 1'b0; sc <= 1'b0; sp_q <= 1'b0;
            fired_q <= 3'd0; held_q <= 1'b0; first <= 1'b0; w <= 4'd0; sn <= 4'd0; rem <= 1'b0;
            staged_q <= 4'd0; committed_q <= 4'd0; tapmiss_q <= 1'b0; snap_d <= 1'b0;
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
            if (starting) committed_q <= comm_start;
            else if (beat) committed_q <= comm_beat;
            tapmiss_q <= tapmiss_ev | (tapmiss_q & ~(h_stat_we & h_d[0]));
            w <= w_next;
            if (nfrz) snap_d <= snap;
            if (snap) begin
                sn <= w_next;
                rem <= in_sym[1];
            end
        end
    end

    assign sp = sp_q;  assign ph = ph_q;  assign run = run_q;  assign arm = arm_q;  assign ren = ren_q;
    assign fired = fired_q;  assign held = held_q;  assign staged = staged_q;  assign committed = committed_q;
    assign tapmiss = tapmiss_q;
    assign lct_err = lct_err_q;
endmodule
`default_nettype wire
