// The directed scenarios of test/test_md2_line.ml, replayed on the gold RTL src/md2_line.v with Icarus.
// Purpose: confirm that the hand-derived expectations in the OCaml tests are the real RTL behaviour, so a
// failure of the Hardcaml Cyclesim tests in CI points at the twin and not at the test. Same stimulus, same
// expected values, same sampling: "b_" values are the combinational outputs before the clock edge
// (Cyclesim ~clock_edge:Before), plain outputs are read after the edge.
//   iverilog -g2012 -I src -o build/directed_tb.vvp code/hardcaml/test/rtl/directed_tb.v src/md2_line.v
//   vvp build/directed_tb.vvp
`timescale 1ns/1ps
`default_nettype none
module directed_tb;
    reg clk = 0, rst_n = 1, frz = 0;
    reg [255:0] cfg = 0;
    reg [15:0] lvl = 0, rise = 0, fall = 0;
    reg ctl_we = 0; reg [2:0] ctl_d = 0;
    reg sym_we = 0; reg [1:0] sym_op = 0; reg [3:0] sym_d = 0;
    reg [1:0] h_ph_we = 0; reg h_ctl_we = 0, h_stat_we = 0; reg [7:0] h_d = 0;
    reg [1:0] tx_ok_s = 0, tx_end_s = 0, tx_bit_s = 0, rx_ok_s = 0;
    reg [127:0] lct_tab = 0;
    wire auto_adv, tx_sel, rx_we, rx_bit, rx_sel, lct_err;
    // a second line without the table (HAS_LCT = 0, as lines 2 and 3), on the same inputs
    wire n_auto_adv, n_lct_err; wire [3:0] n_committed; wire n_beat;
    wire beat; wire [2:0] tap; wire [1:0] in_sym; wire [4:0] cap; wire sp; wire [15:0] ph;
    wire run, arm, ren; wire [2:0] fired; wire held; wire [3:0] staged, committed; wire tapmiss;
    wire [1:0] seg; wire pina, pinb, pina_rise, pina_fall;

    md2_line #(.HAS_LCT(1)) dut (.clk(clk), .rst_n(rst_n), .frz(frz), .cfg(cfg), .lvl(lvl), .rise(rise), .fall(fall),
        .tx_ok_s(tx_ok_s), .tx_end_s(tx_end_s), .tx_bit_s(tx_bit_s), .rx_ok_s(rx_ok_s), .lct_tab(lct_tab),
        .auto_adv(auto_adv), .tx_sel(tx_sel), .rx_we(rx_we), .rx_bit(rx_bit), .rx_sel(rx_sel), .lct_err(lct_err),
        .ctl_we(ctl_we), .ctl_d(ctl_d), .sym_we(sym_we), .sym_op(sym_op), .sym_d(sym_d),
        .h_ph_we(h_ph_we), .h_ctl_we(h_ctl_we), .h_stat_we(h_stat_we), .h_d(h_d),
        .beat(beat), .tap(tap), .in_sym(in_sym), .cap(cap), .sp(sp), .ph(ph), .run(run), .arm(arm), .ren(ren),
        .fired(fired), .held(held), .staged(staged), .committed(committed), .tapmiss(tapmiss), .seg(seg),
        .pina(pina), .pinb(pinb), .pina_rise(pina_rise), .pina_fall(pina_fall));

    md2_line #(.HAS_LCT(0)) dut_nolct (.clk(clk), .rst_n(rst_n), .frz(frz), .cfg(cfg), .lvl(lvl), .rise(rise),
        .fall(fall), .tx_ok_s(tx_ok_s), .tx_end_s(tx_end_s), .tx_bit_s(tx_bit_s), .rx_ok_s(rx_ok_s),
        .lct_tab(lct_tab), .auto_adv(n_auto_adv), .tx_sel(), .rx_we(), .rx_bit(), .rx_sel(), .lct_err(n_lct_err),
        .ctl_we(ctl_we), .ctl_d(ctl_d), .sym_we(sym_we), .sym_op(sym_op), .sym_d(sym_d), .h_ph_we(h_ph_we),
        .h_ctl_we(h_ctl_we), .h_stat_we(h_stat_we), .h_d(h_d), .beat(n_beat), .tap(), .in_sym(), .cap(), .sp(),
        .ph(), .run(), .arm(), .ren(), .fired(), .held(), .staged(), .committed(n_committed), .tapmiss(), .seg(),
        .pina(), .pinb(), .pina_rise(), .pina_fall());

    integer errors = 0, checks = 0;
    reg b_beat; reg [2:0] b_tap; reg b_pina, b_pinb;
    reg b_auto_adv, b_rx_we, b_rx_bit, b_n_auto_adv, b_n_beat;

    task chk(input [8*48-1:0] what, input integer got, input integer exp);
        begin
            checks = checks + 1;
            if (got !== exp) begin
                errors = errors + 1;
                $display("FAIL %0s: got %0d expected %0d", what, got, exp);
            end
        end
    endtask

    task cycle;
        begin
            #1 b_beat = beat; b_tap = tap; b_pina = pina; b_pinb = pinb;
            b_auto_adv = auto_adv; b_rx_we = rx_we; b_rx_bit = rx_bit; b_n_auto_adv = n_auto_adv; b_n_beat = n_beat;
            clk = 1; #1 clk = 0; #1;
        end
    endtask

    // Line_cfg.to_bytes: little-endian fields at the HO_LINE_* offsets
    task put(input integer off, input integer nbytes, input [31:0] v);
        integer k;
        begin
            for (k = 0; k < nbytes; k = k + 1) cfg[8*(off+k) +: 8] = v[8*k +: 8];
        end
    endtask

    task cfg_line(input [15:0] inc, input [15:0] md, input [15:0] t0, input [15:0] t1, input [15:0] t2,
                  input [15:0] pre, input [15:0] wlo, input [15:0] whi, input [7:0] edge_, input [7:0] t0edge,
                  input [7:0] pins, input [1:0] snap, input [31:0] lut0, input [31:0] lut1, input [7:0] hold);
        begin
            cfg = 0;
            put(0, 2, inc); put(2, 2, md); put(4, 2, t0); put(6, 2, t1); put(8, 2, t2); put(10, 2, pre);
            put(12, 2, wlo); put(14, 2, whi); put(16, 1, edge_); put(17, 1, t0edge); put(18, 1, pins);
            put(19, 1, snap); put(20, 4, lut0); put(24, 4, lut1); put(28, 1, hold);
        end
    endtask

    // the v5 fields, added after cfg_line
    task cfg_v5(input [15:0] mod2, input [7:0] v5);
        begin put(29, 2, mod2); put(31, 1, v5); end
    endtask

    task make_line;            // clear_inputs, reset for one cycle
        begin
            frz = 0; lvl = 0; rise = 0; fall = 0; ctl_we = 0; ctl_d = 0; sym_we = 0; sym_op = 0; sym_d = 0;
            h_ph_we = 0; h_ctl_we = 0; h_stat_we = 0; h_d = 0;
            tx_ok_s = 0; tx_end_s = 0; tx_bit_s = 0; rx_ok_s = 0;
            rst_n = 0; cycle; rst_n = 1;
        end
    endtask

    task host_ctl(input [7:0] v);
        begin h_ctl_we = 1; h_d = v; cycle; h_ctl_we = 0; h_d = 0; end
    endtask

    localparam [15:0] OFF = 16'hFFFF;
    integer k, p;
    integer exp_ph [0:9], exp_beat [0:9], exp_tap [0:9], exp_fired [0:9];
    reg [15:0] s_ph; reg [2:0] s_fired; reg [3:0] s_staged, s_committed; reg [4:0] s_cap;
    reg s_run, s_arm, s_ren, s_sp, s_held, s_tapmiss;

    task snapshot;
        begin s_ph = ph; s_run = run; s_arm = arm; s_ren = ren; s_sp = sp; s_fired = fired; s_held = held;
              s_staged = staged; s_committed = committed; s_tapmiss = tapmiss; s_cap = cap; end
    endtask

    task start_cycle(input use_ctl, input [2:0] ctl, input use_host, input [7:0] host, input [1:0] phwe,
                     input [7:0] phd);
        begin
            cfg_line(1, 16'h4000, OFF, OFF, OFF, 16'h1200, 0, 0, 8'h10, 0, 0, 0, 0, 0, 0);
            make_line; host_ctl(8'b010);
            rise = 1;
            if (use_ctl) begin ctl_we = 1; ctl_d = ctl; end
            if (use_host) begin h_ctl_we = 1; h_d = host; end
            if (phwe != 0) begin h_ph_we = phwe; h_d = phd; end
            cycle;
            rise = 0; ctl_we = 0; h_ctl_we = 0; h_ph_we = 0; h_d = 0;
        end
    endtask

    // ---------------------------------------------------------------- v5 helpers (as in test_md2_line.ml)
    localparam [31:0] A0_LUT = 32'hAAAAAAAA;
    localparam integer USB_TX = 0, USB_RX = 1, CAN_TX = 2, CAN_RX = 3, ERR_ALL = 4;

    function [7:0] v5(input integer mod2_sel, input integer ser, input integer str_sel, input integer lct_en,
                      input integer lct_mode);
        v5 = mod2_sel | (ser << 2) | (str_sel << 4) | (lct_en << 5) | (lct_mode << 6);
    endfunction

    function [7:0] ent(input integer nxt, input integer out0, input integer hold_, input integer qop);
        ent = nxt | (out0 << 3) | (hold_ << 5) | (qop << 6);
    endfunction

    function [7:0] rent(input integer nxt, input integer out0, input integer hold_, input integer raw,
                        input integer err);
        rent = nxt | (out0 << 3) | (hold_ << 5) | (raw << 6) | (err << 7);
    endfunction

    function [7:0] entry_of(input integer which, input integer st, input integer d);
        case (which)
            USB_TX:  entry_of = (st >= 6) ? ent(0, 1, 1, 1) : d ? ent(st + 1, 0, 0, 1) : ent(0, 1, 0, 1);
            USB_RX:  entry_of = (st >= 6) ? (d ? rent(0, 0, 1, 0, 1) : rent(0, 0, 1, 0, 0))
                                          : d ? rent(st + 1, 1, 0, 0, 0) : rent(0, 0, 0, 0, 0);
            CAN_TX:  entry_of = (st == 0) ? ent(1, 0, 0, 2) : (st >= 5) ? ent(1, 0, 1, 3)
                                          : d ? ent(st + 1, 0, 0, 2) : ent(1, 0, 0, 2);
            CAN_RX:  entry_of = (st == 0) ? rent(1, 0, 0, 1, 0)
                                          : (st >= 5) ? (d ? rent(1, 0, 1, 0, 1) : rent(1, 0, 1, 0, 0))
                                          : d ? rent(st + 1, 0, 0, 1, 0) : rent(1, 0, 0, 1, 0);
            default: entry_of = rent(0, 0, 0, 0, 1);
        endcase
    endfunction

    task load_tab(input integer which);
        integer i;
        begin
            for (i = 0; i < 16; i = i + 1) lct_tab[8*i +: 8] = entry_of(which, i / 2, i % 2);
        end
    endtask

    task tx_line(input [7:0] v);
        begin cfg_line(1, 4, OFF, OFF, OFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0); cfg_v5(0, v); end
    endtask

    task rx_line(input [7:0] v, input [15:0] t0);
        begin cfg_line(1, 4, t0, OFF, OFF, 0, 0, 0, 0, 0, 8'h01, 0, A0_LUT, 0, 0); cfg_v5(0, v); end
    endtask

    task stage(input [3:0] v);
        begin sym_we = 1; sym_op = 0; sym_d = v; cycle; sym_we = 0; sym_d = 0; end
    endtask

    // streams of bits and results; element 0 is the first on the wire
    integer q_bits [0:63], q_nbits, q_commits [0:63], q_ncommits, q_pos, q_pushed [0:63], q_npushed;

    // vector literal, LSB = element 0
    task load_bits(input integer n, input [63:0] v);
        integer i;
        begin q_nbits = n; for (i = 0; i < n; i = i + 1) q_bits[i] = v[i]; end
    endtask

    task tx_one(input integer sel, input starting, input integer use_nolct);
        reg ended; integer b;
        begin
            ended = q_pos >= q_nbits;
            b = ended ? 0 : q_bits[q_pos];
            tx_ok_s = 2'b11;
            tx_end_s = ended ? (2'b01 << sel) : (2'b10 >> sel);
            tx_bit_s = (b == 1) ? (2'b01 << sel) : (2'b10 >> sel);
            if (starting) begin h_ctl_we = 1; h_d = 1; end
            cycle;
            h_ctl_we = 0; h_d = 0;
            if (use_nolct ? b_n_auto_adv : b_auto_adv) q_pos = q_pos + 1;
            if (starting || (use_nolct ? b_n_beat : b_beat)) begin
                q_commits[q_ncommits] = use_nolct ? n_committed : committed;
                q_ncommits = q_ncommits + 1;
            end
        end
    endtask

    task run_tx(input integer sel, input integer cycles, input integer use_nolct);
        integer i;
        begin
            q_pos = 0; q_ncommits = 0;
            tx_one(sel, 1, use_nolct);
            for (i = 0; i < cycles; i = i + 1) tx_one(sel, 0, use_nolct);
        end
    endtask

    // one 4-cycle bit period on P1 per bit; collects what is pushed into the stream
    task run_rx(input integer n, input [63:0] wire_);
        integer i, j;
        begin
            q_npushed = 0;
            for (i = 0; i < n; i = i + 1) begin
                lvl = wire_[i] ? 16'b10 : 16'b0;
                for (j = 0; j < 4; j = j + 1) begin
                    cycle;
                    if (b_rx_we) begin q_pushed[q_npushed] = b_rx_bit; q_npushed = q_npushed + 1; end
                end
            end
        end
    endtask

    task chk_pushed(input [8*48-1:0] what, input integer n, input [63:0] v);
        integer i;
        begin
            chk(what, q_npushed, n);
            for (i = 0; i < n; i = i + 1) chk(what, q_pushed[i], v[i]);
        end
    endtask

    // expected 4-bit symbols, element 0 in the lowest nibble
    task chk_commits(input [8*48-1:0] what, input integer n, input [63:0] v);
        integer i;
        begin
            chk(what, q_ncommits, n);
            for (i = 0; i < n; i = i + 1) chk(what, q_commits[i], v[4*i +: 4]);
        end
    endtask

    integer sel, b, sets, i;

    initial begin
        // ---------------------------------------------------------------- test_reset
        cfg_line(1, 4, 1, 0, 0, 0, 0, 0, 8'h10, 0, 0, 3, 0, 32'h0000FFFF, 0);
        make_line;
        sym_we = 1; sym_d = 4'hA; host_ctl(8'b111); sym_we = 0;
        lvl = 16'h1FFF;
        for (k = 0; k < 9; k = k + 1) cycle;
        chk("reset: running before reset", run, 1);
        chk("reset: committed before reset", committed, 10);
        rst_n = 0; cycle; rst_n = 1;
        chk("reset: ph", ph, 0); chk("reset: run", run, 0); chk("reset: arm", arm, 0); chk("reset: ren", ren, 0);
        chk("reset: sp", sp, 0); chk("reset: fired", fired, 0); chk("reset: held", held, 0);
        chk("reset: staged", staged, 0); chk("reset: committed", committed, 0); chk("reset: tapmiss", tapmiss, 0);
        chk("reset: cap", cap, 0); chk("reset: seg", seg, 0);

        // ---------------------------------------------------------------- test_beat_accumulator
        cfg_line(3, 10, 2, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        make_line; lvl = 0;
        host_ctl(8'b001);
        chk("acc: run after host start", run, 1);
        chk("acc: ph unchanged in starting cycle", ph, 0);
        chk("acc: no tap behind phase 0", fired, 0);
        exp_ph[0]=3; exp_ph[1]=6; exp_ph[2]=9; exp_ph[3]=2; exp_ph[4]=5; exp_ph[5]=8; exp_ph[6]=1; exp_ph[7]=4; exp_ph[8]=7; exp_ph[9]=0;
        exp_beat[0]=0; exp_beat[1]=0; exp_beat[2]=0; exp_beat[3]=1; exp_beat[4]=0; exp_beat[5]=0; exp_beat[6]=1; exp_beat[7]=0; exp_beat[8]=0; exp_beat[9]=1;
        exp_tap[0]=1; exp_tap[1]=2; exp_tap[2]=4; exp_tap[3]=1; exp_tap[4]=2; exp_tap[5]=4; exp_tap[6]=0; exp_tap[7]=1; exp_tap[8]=2; exp_tap[9]=4;
        exp_fired[0]=1; exp_fired[1]=3; exp_fired[2]=7; exp_fired[3]=1; exp_fired[4]=3; exp_fired[5]=7; exp_fired[6]=0; exp_fired[7]=1; exp_fired[8]=3; exp_fired[9]=0;
        for (k = 0; k < 10; k = k + 1) begin
            cycle;
            chk("acc: beat", b_beat, exp_beat[k]); chk("acc: tap", b_tap, exp_tap[k]);
            chk("acc: ph", ph, exp_ph[k]); chk("acc: fired", fired, exp_fired[k]);
            chk("acc: seg", seg, exp_fired[k][0] + exp_fired[k][1] + exp_fired[k][2]);
            chk("acc: tapmiss", tapmiss, 0);
        end

        // ---------------------------------------------------------------- test_phase_word_wrap
        cfg_line(3, 1, OFF, OFF, OFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        make_line;
        h_d = 8'hff; h_ph_we = 2'b01; cycle; h_ph_we = 2'b10; cycle; h_ph_we = 0;
        host_ctl(8'b001);
        cycle;
        chk("0xffff + 3 - 1 wraps to 1", ph, 1);

        // ---------------------------------------------------------------- test_hold
        cfg_line(1, 8, OFF, 4, OFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8'h80 | (1 << 5) | (1 << 4) | 2);
        make_line;
        host_ctl(8'b001);
        for (p = 1; p <= 3; p = p + 1) begin cycle; chk("hold: advance", ph, p); end
        for (k = 1; k <= 4; k = k + 1) begin
            cycle; chk("hold: ph", ph, 3); chk("hold: HELD", held, 1); chk("hold: no tap", b_tap, 0);
        end
        frz = 1; lvl = 16'b100; cycle;
        chk("hold frz: ph", ph, 3); chk("hold frz: HELD kept", held, 1);
        frz = 0; cycle;
        chk("hold released: ph", ph, 4); chk("hold released: HELD", held, 0); chk("hold released: tap1", b_tap, 2);

        // ---------------------------------------------------------------- test_follower_window
        cfg_line(1, 10, OFF, OFF, OFF, 5, 8, 2, 8'h80 | 8'h40 | (1 << 4), 0, 0, 0, 0, 0, 0);
        make_line;
        host_ctl(8'b110);
        rise = 1; lvl = 1; cycle; rise = 0; lvl = 0;
        chk("fol: start run", run, 1); chk("fol: arm cleared", arm, 0); chk("fol: ph = PRE", ph, 5);
        chk("fol: start is not a beat", b_beat, 0);
        cycle; cycle; chk("fol: ph 7", ph, 7);
        rise = 1; lvl = 1; cycle; rise = 0; lvl = 0;
        chk("fol: edge at 7 outside: no beat", b_beat, 0); chk("fol: free-running to 8", ph, 8);
        cycle; chk("fol: ph 9", ph, 9);
        rise = 1; lvl = 1; cycle; rise = 0; lvl = 0;
        chk("fol: edge at 9 inside: beat", b_beat, 1); chk("fol: re-aligned to PRE", ph, 5);
        chk("fol: SYNC", sp, 1);

        // ---------------------------------------------------------------- test_tapmiss
        cfg_line(1, 4, 2, OFF, OFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        make_line;
        host_ctl(8'b001);
        h_ph_we = 2'b01; h_d = 3; cycle; h_ph_we = 0; h_d = 0;
        chk("miss: host PHASE write", ph, 3); chk("miss: tap0 not fired", fired, 0);
        cycle; chk("miss: beat", b_beat, 1); chk("miss: TAPMISS set", tapmiss, 1);
        cycle; chk("miss: sticky", tapmiss, 1);
        h_stat_we = 1; h_d = 8'b10; cycle; chk("miss: STAT without bit 0", tapmiss, 1);
        h_d = 8'b01; cycle; h_stat_we = 0; h_d = 0; chk("miss: cleared", tapmiss, 0);

        // ---------------------------------------------------------------- test_capture_lut
        cfg_line(1, 4, 1, 2, 3, 0, 0, 0, 0, 0, 8'h31, 3, 32'hAAAAAAAA, 32'h0000FFFF, 0);
        make_line;
        host_ctl(8'b001);
        lvl = 16'b0010; cycle; chk("cap: tap0", b_tap, 1); chk("cap: pina", b_pina, 1);
        lvl = 16'b1000; cycle; chk("cap: tap1", b_tap, 2); chk("cap: pinb", b_pinb, 1);
        lvl = 16'b0010; cycle; chk("cap: tap2", b_tap, 4); chk("cap: cap before beat", cap, 0);
        lvl = 0; cycle; chk("cap: beat", b_beat, 1);
        chk("cap: {REM, SN}", cap, 16 + 13); chk("cap: in_sym", in_sym, 1);

        // ---------------------------------------------------------------- test_first_start_commit
        cfg_line(1, 3, 0, OFF, OFF, 0, 0, 0, 0, 8'h40 | (1 << 4), 0, 0, 0, 0, 0);
        make_line;
        sym_we = 1; sym_op = 0; sym_d = 6; cycle;
        chk("d28: staged", staged, 6); chk("d28: not committed while stopped", committed, 0);
        sym_op = 1; sym_d = 1; host_ctl(8'b001); sym_we = 0;
        chk("d28: DBIT", staged, 7); chk("d28: start commit", committed, 7);
        sym_we = 1; sym_op = 2; sym_d = 4'hF; cycle; sym_we = 0;
        chk("d28: XOR", staged, 8); chk("d28: committed holds", committed, 7);
        cycle; cycle;
        chk("d28: first beat", b_beat, 1); chk("d28: beat commits", committed, 8);
        chk("d28: edge tap0 forgiven", tapmiss, 0);
        cycle; cycle; cycle;
        chk("d28: second beat", b_beat, 1); chk("d28: edge tap0 missed later", tapmiss, 1);

        // ---------------------------------------------------------------- test_frz
        cfg_line(5, 7, 1, 3, 6, 0, 0, 0, 8'h80 | 8'h40 | 8'h30, 8'h40 | 8'h30 | 1, 0, 3, 32'h12345678,
                 32'h0F0F0F0F, 8'h80 | 2);
        make_line;
        host_ctl(8'b111);
        for (k = 0; k < 5; k = k + 1) cycle;
        snapshot;
        frz = 1;
        for (k = 1; k <= 6; k = k + 1) begin
            lvl = (k % 2 == 0) ? 16'h1FFF : 0; rise = (k % 2 == 0) ? 16'h1FFF : 0; fall = (k % 2 == 1) ? 16'h1FFF : 0;
            cycle;
            chk("frz: beat", b_beat, 0); chk("frz: tap", b_tap, 0);
            chk("frz: ph", ph, s_ph); chk("frz: run", run, s_run); chk("frz: arm", arm, s_arm);
            chk("frz: ren", ren, s_ren); chk("frz: sp", sp, s_sp); chk("frz: fired", fired, s_fired);
            chk("frz: held", held, s_held); chk("frz: staged", staged, s_staged);
            chk("frz: committed", committed, s_committed); chk("frz: tapmiss", tapmiss, s_tapmiss);
            chk("frz: cap", cap, s_cap);
        end
        frz = 0; lvl = 0; rise = 0; fall = 0;

        // ---------------------------------------------------------------- test_precedence
        start_cycle(0, 0, 0, 0, 0, 0);
        chk("prec gen: run", run, 1); chk("prec gen: arm", arm, 0); chk("prec gen: ren", ren, 0);
        chk("prec gen: ph = PRE", ph, 16'h1200);
        start_cycle(1, 3'b010, 0, 0, 0, 0);
        chk("prec move: run", run, 0); chk("prec move: arm", arm, 1); chk("prec move: ren", ren, 0);
        start_cycle(1, 3'b010, 1, 8'b101, 0, 0);
        chk("prec host: run", run, 1); chk("prec host: arm", arm, 0); chk("prec host: ren", ren, 1);
        start_cycle(0, 0, 0, 0, 2'b01, 8'h34); chk("prec PHASE byte 0", ph, 16'h1234);
        start_cycle(0, 0, 0, 0, 2'b10, 8'h34); chk("prec PHASE byte 1", ph, 16'h3400);
        start_cycle(0, 0, 0, 0, 2'b11, 8'h34); chk("prec PHASE byte 0 wins", ph, 16'h1234);

        // ================================================================ v5
        // ---------------------------------------------------------------- test_tmmask
        cfg_line(1, 4, 2, OFF, OFF, 0, 0, 0, 0, 8'h80, 0, 0, 0, 0, 0);
        make_line;
        host_ctl(8'b001);
        h_ph_we = 2'b01; h_d = 3; cycle; h_ph_we = 0; h_d = 0;
        cycle; chk("tmmask: beat", b_beat, 1); chk("tmmask: TAPMISS masked", tapmiss, 0);

        // ---------------------------------------------------------------- test_mod2_select
        for (sel = 1; sel <= 3; sel = sel + 1) begin
            b = (sel == 1) ? 0 : (sel == 2) ? 1 : 3;
            tx_line(v5(sel, 0, 0, 0, 0)); cfg_v5(9, v5(sel, 0, 0, 0, 0));
            make_line;
            stage(4'd1 << b);
            host_ctl(8'b001);
            for (k = 1; k <= 18; k = k + 1) begin cycle; chk("mod2: beat", b_beat, k % 9 == 0); end
            stage(0);
            for (k = 0; k < 8; k = k + 1) cycle;
            chk("mod2: MOD2 beat", b_beat, 1);
            for (k = 1; k <= 8; k = k + 1) begin cycle; chk("mod2: back to MOD", b_beat, k % 4 == 0); end
        end

        // ---------------------------------------------------------------- test_mod2_fired_at_start
        for (k = 0; k < 2; k = k + 1) begin
            cfg_line(1, 4, OFF, 5, OFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0); cfg_v5(8, 8'd1);
            make_line;
            stage(k);
            h_ph_we = 2'b01; h_d = 6; cycle; h_ph_we = 0;
            host_ctl(8'b001);
            chk("mod2: FIRED at start", fired, k ? 3'b010 : 3'b000);
        end

        // ---------------------------------------------------------------- test_direct_tx
        tx_line(v5(0, 1, 1, 0, 0));
        make_line;
        stage(4'hE);
        load_bits(8, 64'hA5);
        run_tx(1, 40, 0);
        chk_commits("tx: committed", 11, 64'hEEE_FEFEEFEF);
        chk("tx: auto-advances", q_pos, 8);
        chk("tx: tx_sel", tx_sel, 1); chk("tx: rx_sel", rx_sel, 1);

        // ---------------------------------------------------------------- test_direct_rx
        rx_line(v5(0, 2, 1, 0, 0), 1);
        make_line;
        rx_ok_s = 2'b10;
        host_ctl(8'b001);
        run_rx(8, 64'b01001011);              // wire 1,1,0,1,0,0,1,0
        chk_pushed("rx: pushed", 8, 64'b01001011);
        chk("rx: rx_sel", rx_sel, 1);
        rx_ok_s = 2'b01;
        run_rx(2, 64'b01);
        chk("rx: stream not ready", q_npushed, 0);

        // ---------------------------------------------------------------- test_duplex
        rx_line(v5(0, 3, 0, 0, 0), 2);
        make_line;
        load_bits(8, 64'b01011001);           // 1,0,0,1,1,0,1,0
        q_pos = 0; q_npushed = 0;
        for (k = 0; k <= 31; k = k + 1) begin
            tx_ok_s = 2'b01; rx_ok_s = 2'b10;
            tx_end_s = (q_pos >= q_nbits) ? 2'b01 : 2'b00;
            tx_bit_s = (q_pos < q_nbits && q_bits[q_pos] == 1) ? 2'b01 : 2'b00;
            lvl = committed[0] ? 16'b10 : 16'b0;
            if (k == 0) begin h_ctl_we = 1; h_d = 1; end
            cycle;
            h_ctl_we = 0; h_d = 0;
            if (b_auto_adv) q_pos = q_pos + 1;
            if (b_rx_we) begin q_pushed[q_npushed] = b_rx_bit; q_npushed = q_npushed + 1; end
        end
        chk_pushed("duplex: received", 8, 64'b01011001);
        chk("duplex: tx_sel", tx_sel, 0); chk("duplex: rx_sel", rx_sel, 1);

        // ---------------------------------------------------------------- test_lct_usb_tx
        load_tab(USB_TX);
        tx_line(v5(0, 1, 0, 1, 0));
        make_line;
        load_bits(8, 64'hFC);                 // 0,0,1,1,1,1,1,1
        run_tx(0, 44, 0);
        chk_commits("usb tx: wire", 12, 64'h0001_0000_0001);
        chk("usb tx: auto-advances", q_pos, 8);

        // ---------------------------------------------------------------- test_lct_usb_rx_lcterr
        load_tab(USB_RX);
        rx_line(v5(0, 2, 0, 1, 3), 1);
        make_line;
        rx_ok_s = 2'b01;
        host_ctl(8'b001);
        run_rx(7, 64'h7F);
        chk_pushed("usb rx: six 1s accepted", 7, 64'b1111110);
        chk("usb rx: no error yet", lct_err, 0);
        run_rx(1, 64'b1);
        chk("usb rx: seventh 1 not pushed", q_npushed, 0);
        chk("usb rx: LCTERR", lct_err, 1);
        frz = 1; h_stat_we = 1; h_d = 8'b01; cycle; chk("usb rx: STAT bit 0 keeps LCTERR", lct_err, 1);
        h_d = 8'b10; cycle; chk("usb rx: LCTERR cleared", lct_err, 0);
        frz = 0; h_stat_we = 0; h_d = 0;

        // ---------------------------------------------------------------- test_lcterr_set_wins
        load_tab(ERR_ALL);
        rx_line(v5(0, 2, 0, 1, 2), 1);
        make_line;
        rx_ok_s = 2'b01;
        host_ctl(8'b001);
        h_stat_we = 1; h_d = 8'b10; sets = 0;
        for (k = 1; k <= 12; k = k + 1) begin
            cycle;
            sets = sets + b_rx_we;
            chk("lcterr: set wins over clear", lct_err, b_rx_we);
        end
        chk("lcterr: three sets", sets, 3);
        h_stat_we = 0; h_d = 0;

        // ---------------------------------------------------------------- test_lct_can_tx
        load_tab(CAN_TX);
        tx_line(v5(0, 1, 0, 1, 1));
        make_line;
        load_bits(10, 64'b0111100000);        // 0,0,0,0,0,1,1,1,1,0
        run_tx(0, 52, 0);
        chk_commits("can tx: wire", 14, 64'h00_0011_1110_0000);
        chk("can tx: auto-advances", q_pos, 10);

        // ---------------------------------------------------------------- test_lct_can_rx
        load_tab(CAN_RX);
        rx_line(v5(0, 2, 0, 1, 3), 1);
        make_line;
        rx_ok_s = 2'b01;
        host_ctl(8'b001);
        run_rx(12, 64'b001111100000);         // wire 0,0,0,0,0,1,1,1,1,1,0,0
        chk_pushed("can rx: stuff bits dropped", 10, 64'b0111100000);
        chk("can rx: no error", lct_err, 0);

        // ---------------------------------------------------------------- test_freeze_direct
        lct_tab = 0;
        rx_line(v5(0, 2, 0, 0, 0), 1);
        make_line;
        rx_ok_s = 2'b01;
        host_ctl(8'b001);
        lvl = 16'b10; cycle; chk("frz rx: tap 0", b_tap, 1);
        frz = 1;
        for (i = 0; i < 3; i = i + 1) begin cycle; chk("frz rx: no push", b_rx_we, 0); end
        frz = 0; cycle;
        chk("frz rx: push after thaw", b_rx_we, 1); chk("frz rx: bit", b_rx_bit, 1);
        tx_line(v5(0, 1, 0, 0, 0));
        make_line;
        tx_ok_s = 2'b01; tx_bit_s = 2'b01; frz = 1;
        stage(4'hA);
        host_ctl(8'b001);
        chk("frz tx: no advance", b_auto_adv, 0); chk("frz tx: start commits STAGED", committed, 10);
        frz = 0;

        // ---------------------------------------------------------------- test_no_lct
        load_tab(USB_TX);
        tx_line(v5(0, 1, 0, 1, 0));
        make_line;
        load_bits(8, 64'hFF);
        run_tx(0, 36, 1);
        chk_commits("no lct: plain bits", 10, 64'h00_1111_1111);
        chk("no lct: auto-advances", q_pos, 8);
        chk("no lct: no LCTERR", n_lct_err, 0);

        $display("directed_tb: %0d checks, %0d errors", checks, errors);
        if (errors == 0) $display("PASS"); else $display("FAIL");
        $finish;
    end
endmodule
`default_nettype wire
