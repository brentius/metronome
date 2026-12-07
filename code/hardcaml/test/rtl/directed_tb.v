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
    wire beat; wire [2:0] tap; wire [1:0] in_sym; wire [4:0] cap; wire sp; wire [15:0] ph;
    wire run, arm, ren; wire [2:0] fired; wire held; wire [3:0] staged, committed; wire tapmiss;
    wire [1:0] seg; wire pina, pinb, pina_rise, pina_fall;

    md2_line dut (.clk(clk), .rst_n(rst_n), .frz(frz), .cfg(cfg), .lvl(lvl), .rise(rise), .fall(fall),
        .ctl_we(ctl_we), .ctl_d(ctl_d), .sym_we(sym_we), .sym_op(sym_op), .sym_d(sym_d),
        .h_ph_we(h_ph_we), .h_ctl_we(h_ctl_we), .h_stat_we(h_stat_we), .h_d(h_d),
        .beat(beat), .tap(tap), .in_sym(in_sym), .cap(cap), .sp(sp), .ph(ph), .run(run), .arm(arm), .ren(ren),
        .fired(fired), .held(held), .staged(staged), .committed(committed), .tapmiss(tapmiss), .seg(seg),
        .pina(pina), .pinb(pinb), .pina_rise(pina_rise), .pina_fall(pina_fall));

    integer errors = 0, checks = 0;
    reg b_beat; reg [2:0] b_tap; reg b_pina, b_pinb;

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

    task make_line;            // clear_inputs, reset for one cycle
        begin
            frz = 0; lvl = 0; rise = 0; fall = 0; ctl_we = 0; ctl_d = 0; sym_we = 0; sym_op = 0; sym_d = 0;
            h_ph_we = 0; h_ctl_we = 0; h_stat_we = 0; h_d = 0;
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

        $display("directed_tb: %0d checks, %0d errors", checks, errors);
        if (errors == 0) $display("PASS"); else $display("FAIL");
        $finish;
    end
endmodule
`default_nettype wire
