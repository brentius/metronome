// Metronome v2 line l (wiki/SPEC_V2.md section 3): beat generator with hold (3.2, 3.2a), follower mode and the
// edge-sourced tap 0 (3.3), taps with fired bits and TAPMISS (3.4), capture, snapshot and input symbol (3.5), and
// the output symbol with its commit (3.6), including FIRST and the start commit (D28). Configuration arrives as the line's host-map window `cfg` (byte o of the
// window is host offset o, layout machine.LINE_REGS via md2_map.vh); runtime state is in flops here.
// Precedence at the end of a cycle: generator, then a move to Lk.CTL, then a host write of PHASE/CTL/STAT.
`timescale 1ns/1ps
`default_nettype none
module md2_line #(
    parameter integer CFGW = 256,                // 8 * HS_LINE
    parameter integer HAS_LCT = 0                // v5: lines 0 and 1 have a line-coding table
) (
    input  wire            clk,
    input  wire            rst_n,                // synchronous (rst_q)
    input  wire            frz,                  // v3: frozen cycle (SPEC v2 12.3): no edge, no advance, HELD holds
    input  wire [CFGW-1:0] cfg,
    input  wire [15:0]     lvl,                  // synchronised pin levels P0..P12 (bits 13..15 are 0)
    input  wire [15:0]     rise,
    input  wire [15:0]     fall,
    // v5: stream status from cycle-t state, independent of this cycle's requests
    input  wire [1:0]      tx_ok_s,
    input  wire [1:0]      tx_end_s,
    input  wire [1:0]      tx_bit_s,
    input  wire [1:0]      rx_ok_s,
    input  wire [127:0]    lct_tab,
    output wire            auto_adv,
    output wire            tx_sel,
    output wire            rx_we,
    output wire            rx_bit,
    output wire            rx_sel,
    // moves (winning write of the line's groups)
    input  wire            ctl_we,               // Lk.CTL
    input  wire [2:0]      ctl_d,
    input  wire            sym_we,               // L.SYM / L.DBIT / L.XOR of this line
    input  wire [1:0]      sym_op,               // 0 SYM, 1 DBIT, 2 XOR
    input  wire [3:0]      sym_d,
    // host writes of the line runtime registers
    input  wire [1:0]      h_ph_we,              // PHASE byte 0 / 1
    input  wire            h_ctl_we,
    input  wire            h_stat_we,
    input  wire [7:0]      h_d,
    // events and state
    output wire            beat,
    output wire [2:0]      tap,
    output wire [1:0]      in_sym,
    output wire [4:0]      cap,                  // {REM, SN}
    output reg             sp,                   // SYNC
    output reg  [15:0]     ph,
    output reg             run,
    output reg             arm,
    output reg             ren,
    output reg  [2:0]      fired,
    output reg             held,
    output reg  [3:0]      staged,
    output reg  [3:0]      committed,
    output reg             tapmiss,
    output wire            lct_err,
    output wire [1:0]      seg,
    output wire            pina,                 // PIN[PINA], PIN[PINB]
    output wire            pinb,
    output wire            pina_rise,
    output wire            pina_fall
);
/* verilator lint_off UNUSEDPARAM */
`undef MD2_MAP_VH
`include "md2_map.vh"
/* verilator lint_on UNUSEDPARAM */

    // ---------------------------------------------------------------- configuration fields
    wire [15:0] c_inc = cfg[8*HO_LINE_INC +: 16];
    wire [15:0] c_mod = cfg[8*HO_LINE_MOD +: 16];
    wire [15:0] c_t0  = cfg[8*HO_LINE_T0  +: 16];
    wire [15:0] c_t1  = cfg[8*HO_LINE_T1  +: 16];
    wire [15:0] c_t2  = cfg[8*HO_LINE_T2  +: 16];
    wire [15:0] c_pre = cfg[8*HO_LINE_PRE +: 16];
    wire [15:0] c_wlo = cfg[8*HO_LINE_WLO +: 16];
    wire [15:0] c_whi = cfg[8*HO_LINE_WHI +: 16];
    wire [7:0]  c_edge = cfg[8*HO_LINE_EDGE +: 8];
    wire [7:0]  c_t0e  = cfg[8*HO_LINE_T0EDGE +: 8];
    wire [7:0]  c_pins = cfg[8*HO_LINE_PINS +: 8];
    wire [1:0]  c_snap = cfg[8*HO_LINE_SNAP +: 2];
    wire [31:0] c_lut0 = cfg[8*HO_LINE_LUT0 +: 32];
    wire [31:0] c_lut1 = cfg[8*HO_LINE_LUT1 +: 32];
    wire [7:0]  c_hold = cfg[8*HO_LINE_HOLD +: 8];
    wire [15:0] c_mod2 = cfg[8*HO_LINE_MOD2 +: 16];
    wire [7:0]  c_v5   = cfg[8*HO_LINE_V5 +: 8];
    wire        c_wen    = c_edge[6];
    wire        c_follow = c_edge[7];
    wire        c_t0src  = c_t0e[6];
    wire        c_tmmask = c_t0e[7];
    wire        _unused_cfg = &{1'b0, cfg};
    wire [3:0]  c_hpin   = c_hold[3:0];
    wire        c_hlvl   = c_hold[4];
    wire [1:0]  c_htap   = c_hold[6:5];
    wire        c_hen    = c_hold[7];

    // polarity-selected edge of a pin (selects 13..15 have no edges: those bits of rise/fall are 0)
    function esel;
        input [3:0]  pin;
        input [1:0]  pol;
        input [15:0] r;
        input [15:0] f;
        begin
            case (pol)
                2'd1:    esel = r[pin];
                2'd2:    esel = f[pin];
                2'd3:    esel = r[pin] | f[pin];
                default: esel = 1'b0;
            endcase
        end
    endfunction

    // v5: select the modulus from a committed symbol (D53).
    function mod2_selected;
        input [1:0] sel;
        input [2:0] sym_310;
        begin
            mod2_selected = ((sel == 2'd1) & sym_310[0]) | ((sel == 2'd2) & sym_310[1]) |
                            ((sel == 2'd3) & sym_310[2]);
        end
    endfunction

    // ---------------------------------------------------------------- beat generator (3.2)
    wire        edg   = esel(c_edge[3:0], c_edge[5:4], rise, fall) & ~frz;
    wire        e0    = esel(c_t0e[3:0], c_t0e[5:4], rise, fall) & ~frz;
    wire        runa  = run & ~frz;                  // v3: a frozen line does not advance
    wire        inwin = (c_wlo <= c_whi) ? ((c_wlo <= ph) && (ph <= c_whi)) : ((ph >= c_wlo) || (ph <= c_whi));
    wire        start  = edg & arm & ~run;
    wire        accept = edg & run & ren & (~c_wen | inwin);
    wire [16:0] n      = {1'b0, ph} + {1'b0, c_inc};
    wire        eff_m2  = mod2_selected(c_v5[1:0], {committed[3], committed[1:0]});
    wire [15:0] eff_mod = eff_m2 ? c_mod2 : c_mod;
    wire        over   = (n >= {1'b0, eff_mod});
    wire [16:0] nxw    = n - {1'b0, eff_mod};
    wire [15:0] nx     = over ? nxw[15:0] : n[15:0];
    wire        _unused_nx = nxw[16];

    // crossing test of a phase tap at T in this cycle's advance (3.4, without the adv term)
    function crossing;
        input [15:0] t;
        input [15:0] p;
        input [15:0] x;
        input        o;
        begin
            crossing = o ? ((t > p) || (t <= x)) : ((p < t) && (t <= x));
        end
    endfunction

    wire [15:0] tk [0:2];
    assign tk[0] = c_t0;
    assign tk[1] = c_t1;
    assign tk[2] = c_t2;
    // v5 timing: tap-below-modulus compares use configuration only, so compare against both moduli and
    // select afterwards (the start path's symbol-dependent select no longer feeds 16-bit comparators).
    wire [2:0] tlt_m1 = {c_t2 < c_mod,  c_t1 < c_mod,  c_t0 < c_mod};
    wire [2:0] tlt_m2 = {c_t2 < c_mod2, c_t1 < c_mod2, c_t0 < c_mod2};
    wire [2:0] tlt = eff_m2 ? tlt_m2 : tlt_m1;

    // hold (3.2a): stall while tap HTAP would be crossed and the pin does not read HLVL
    wire [15:0] th     = (c_htap == 2'd0) ? c_t0 : ((c_htap == 2'd1) ? c_t1 : c_t2);
    wire        h_tok  = (c_htap != 2'd3) & ~((c_htap == 2'd0) & c_t0src) &
                         ((c_htap == 2'd0) ? tlt[0] : ((c_htap == 2'd1) ? tlt[1] : tlt[2]));
    wire        hold   = c_hen & runa & ~accept & h_tok & crossing(th, ph, nx, over) & (lvl[c_hpin] != c_hlvl);
    wire        adv    = runa & ~accept & ~hold;
    wire        wrap   = adv & over;
    assign beat = c_follow ? accept : wrap;

    // ---------------------------------------------------------------- taps (3.4)
    wire [2:0] en_k, cross_k, next_k, cur_k;
    genvar k;
    generate
        for (k = 0; k < 3; k = k + 1) begin : g_tap
            if (k == 0) begin : g_t0
                wire ph_cross = adv & tlt[0] & crossing(c_t0, ph, nx, over);
                wire ph_next  = ph_cross & beat & over & (c_t0 <= nx);
                assign en_k[0]    = c_t0src ? (c_t0e[5:4] != 2'd0) : tlt[0];
                assign cross_k[0] = c_t0src ? (run & e0) : ph_cross;
                assign next_k[0]  = c_t0src ? (run & e0 & beat) : ph_next;
            end else begin : g_tk
                assign en_k[k]    = tlt[k];
                assign cross_k[k] = adv & tlt[k] & crossing(tk[k], ph, nx, over);
                assign next_k[k]  = cross_k[k] & beat & over & (tk[k] <= nx);
            end
            assign cur_k[k] = cross_k[k] & ~next_k[k];
            assign tap[k]   = (cur_k[k] & ~fired[k]) | next_k[k];
        end
    endgenerate
    reg        first;                             // no boundary yet since the line started (D28)
    // an edge-sourced tap 0 does not count as missed in the starting beat (FIRST, D28)
    wire [2:0] miss_ok    = {2'b11, ~(c_t0src & first)};
    wire       miss_ev    = beat & |(en_k & ~fired & ~cur_k & miss_ok);
    wire       tapmiss_ev = miss_ev & ~c_tmmask;
    wire [2:0] fired_next = beat ? next_k : (fired | cur_k);
    assign seg = {1'b0, fired[0]} + {1'b0, fired[1]} + {1'b0, fired[2]};

    // taps counted as fired when RUN rises (enabled phase taps at or behind the starting phase)
    function [2:0] start_bits;
        input [15:0] p;
        input [47:0] t;
        input [2:0]  lt;
        input        t0src;
        begin
            start_bits[0] = ~t0src & lt[0] & (t[15:0]  <= p);
            start_bits[1] = lt[1] & (t[31:16] <= p);
            start_bits[2] = lt[2] & (t[47:32] <= p);
        end
    endfunction

    // ---------------------------------------------------------------- capture, snapshot, input symbol (3.5)
    reg  [3:0] w;          // {B1, A2, A1, A0}
    reg  [3:0] sn;
    reg        rem;
    assign pina = lvl[c_pins[3:0]];
    assign pinb = lvl[c_pins[7:4]];
    assign pina_rise = rise[c_pins[3:0]];
    assign pina_fall = fall[c_pins[3:0]];
    wire [3:0] w_next = {tap[1] ? pinb : w[3], tap[2] ? pina : w[2], tap[1] ? pina : w[1], tap[0] ? pina : w[0]};
    wire       snap   = (c_snap == 2'd3) ? beat : tap[c_snap];
    assign cap    = {rem, sn};
    assign in_sym = {c_lut1[cap], c_lut0[cap]};

    // ---------------------------------------------------------------- next state and direct stream paths (D54, D55)
    reg sc;
    wire       starting;
    wire [15:0] ph_c  = (start | accept) ? c_pre : (adv ? nx : ph);
    wire        run_c = ctl_we ? ctl_d[0] : (run | start);
    wire        arm_c = ctl_we ? ctl_d[1] : (arm & ~start);
    wire        ren_c = ctl_we ? ctl_d[2] : ren;
    wire        run_f = h_ctl_we ? h_d[0] : run_c;
    wire [15:0] ph_f  = h_ph_we[0] ? {ph_c[15:8], h_d} : (h_ph_we[1] ? {h_d, ph_c[7:0]} : ph_c);
    assign starting = run_f & ~run;             // final RUN rises after host/move priority (3.2, 3.4)
    reg  [3:0]  staged_n;
    always @* begin
        staged_n = staged;
        if (sym_we) begin
            case (sym_op)
                2'd0:    staged_n = sym_d;
                2'd1:    staged_n = {staged[3:1], sym_d[0]};
                default: staged_n = staged ^ sym_d;
            endcase
        end
    end

    reg         snap_d;
    wire        ser_tx = c_v5[2];
    wire        ser_rx = c_v5[3];
    assign tx_sel = c_v5[4];
    assign rx_sel = tx_sel ^ (ser_tx & ser_rx);
    wire        tx_ok  = tx_ok_s[tx_sel] & ~frz;
    wire        tx_end = tx_end_s[tx_sel];
    wire        tx_bit = tx_bit_s[tx_sel] & tx_ok;
    wire        rx_act = ser_rx & snap_d & rx_ok_s[rx_sel] & ~frz;
    wire        lct_tx, lct_rx, hold_start, hold_step, raw_rx, out0_step;
    wire [1:0]  sym_start, sym_step;
    wire        tx_start = ser_tx & tx_ok & ~tx_end;
    // A hold entry can emit a final stuff bit or biphase half even after the stream reaches END.
    wire        tx_beat = ser_tx & tx_ok & (~tx_end | (lct_tx & hold_step));

    function tx_level;
        input [1:0] q_op;
        input       out0, q, bit_in;
        begin
            case (q_op)
                2'd0: tx_level = out0;
                2'd1: tx_level = q ^ out0;
                2'd2: tx_level = bit_in;
                default: tx_level = ~q;
            endcase
        end
    endfunction

    generate
        if (HAS_LCT != 0) begin : g_lct
            reg [2:0] lct_st;
            reg       lct_q, err;
            assign lct_tx = c_v5[5] & ~c_v5[7];
            assign lct_rx = c_v5[5] & c_v5[7];
            // Beat TX and snapshot RX share the full lookup. Starts only read the state-zero entries.
            wire step_in = c_v5[7] ? in_sym[0] : tx_bit;
            wire step_d  = c_v5[6] ? (step_in == lct_q) : step_in;
            wire start_d = c_v5[6] ? (tx_bit == staged_n[0]) : tx_bit;
            wire [7:0] step_e  = lct_tab[8*{lct_st, step_d} +: 8];
            wire [7:0] start_e = start_d ? lct_tab[15:8] : lct_tab[7:0];
            wire       q_step  = tx_level(step_e[7:6], step_e[3], lct_q, tx_bit);
            wire       q_start = tx_level(start_e[7:6], start_e[3], staged_n[0], tx_bit);
            assign hold_start = start_e[5];
            assign hold_step  = step_e[5];
            assign raw_rx     = step_e[6];
            assign out0_step  = step_e[3];
            assign sym_start  = {start_e[4], q_start};
            assign sym_step   = {step_e[4], q_step};
            assign lct_err    = err;

            always @(posedge clk) begin
                if (!rst_n) begin
                    lct_st <= 3'd0;
                    lct_q <= 1'b0;
                    err <= 1'b0;
                end else begin
                    if (starting) begin
                        lct_st <= (tx_start & lct_tx) ? start_e[2:0] : 3'd0;
                        lct_q  <= (tx_start & lct_tx) ? q_start : staged_n[0];
                    end else if (beat & tx_beat & lct_tx) begin
                        lct_st <= step_e[2:0];
                        lct_q  <= q_step;
                    end else if (rx_act & lct_rx) begin
                        lct_st <= step_e[2:0];
                        lct_q  <= in_sym[0];
                    end
                    err <= (rx_act & lct_rx & step_e[7]) | (err & ~(h_stat_we & h_d[1]));
                end
            end
        end else begin : g_no_lct
            assign {lct_tx, lct_rx, hold_start, hold_step, raw_rx, out0_step, lct_err, sym_start, sym_step} = 11'd0;
            wire _unused_lct = &{1'b0, lct_tab, c_v5[7:5]};
        end
    endgenerate

    assign auto_adv = (starting & tx_start & ~(lct_tx & hold_start)) |
                      (beat & tx_beat & ~(lct_tx & hold_step) & ~tx_end);
    assign rx_we  = rx_act & ~(lct_rx & hold_step);
    assign rx_bit = (lct_rx & ~raw_rx) ? out0_step : in_sym[0];
    wire [3:0] comm_direct = {staged_n[3:1], tx_bit};
    wire [3:0] comm_start = !tx_start ? staged_n : lct_tx ? {staged_n[3:2], sym_start} : comm_direct;
    wire [3:0] comm_beat  = !tx_beat  ? staged_n : lct_tx ? {staged_n[3:2], sym_step}  : comm_direct;
    wire [2:0] start_tlt = mod2_selected(c_v5[1:0], {comm_start[3], comm_start[1:0]}) ? tlt_m2 : tlt_m1;

    always @(posedge clk) begin
        if (!rst_n) begin
            ph <= 16'd0; run <= 1'b0; arm <= 1'b0; ren <= 1'b0; sc <= 1'b0; sp <= 1'b0; fired <= 3'd0;
            held <= 1'b0; first <= 1'b0; w <= 4'd0; sn <= 4'd0; rem <= 1'b0; staged <= 4'd0; committed <= 4'd0; tapmiss <= 1'b0;
            snap_d <= 1'b0;
        end else begin
            if (!frz) held <= hold;
            ph   <= ph_f;
            run  <= run_f;
            arm  <= h_ctl_we ? h_d[1] : arm_c;
            ren  <= h_ctl_we ? h_d[2] : ren_c;
            if (c_follow) begin
                sc <= 1'b0;
                sp <= beat ? 1'b1 : (wrap ? 1'b0 : sp);
            end else begin
                sp <= beat ? sc : sp;
                sc <= accept ? 1'b1 : (beat ? 1'b0 : sc);
            end
            fired <= starting ? start_bits(ph_f, {c_t2, c_t1, c_t0}, start_tlt, c_t0src) : fired_next;
            first <= starting | (first & ~beat);
            staged <= staged_n;
            if (starting)  committed <= comm_start;
            else if (beat) committed <= comm_beat;
            tapmiss <= tapmiss_ev | (tapmiss & ~(h_stat_we & h_d[0]));
            w <= w_next;
            if (!frz) snap_d <= snap;
            if (snap) begin
                sn  <= w_next;
                rem <= in_sym[1];
            end
        end
    end
endmodule
`default_nettype wire
