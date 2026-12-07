`timescale 1ns/1ps
// Full-chip pin capture: replay a per-cycle input file into tt_um_brentius_metronome and log output changes.
// +STIM=<file> lines "count ui_in uio_in rst_n" (count decimal, rest hex).
// +OUT=<file>  lines "cycle uo_out uio_out uio_oe" (binary) on every change, then "END <cycles>".
module sigrok_capture_tb;
  reg        clk = 1'b0;
  reg        rst_n = 1'b1;
  reg        ena = 1'b1;
  reg  [7:0] ui_in = 8'h01;
  reg  [7:0] uio_in = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;

  tt_um_brentius_metronome dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n));

  // 60 MHz nominal: 16667 ps period.
  initial forever begin
    #8.333 clk = 1'b1;
    #8.334 clk = 1'b0;
  end

  integer      fi, fo, i, k, count, cycle;
  reg [8191:0] stim_path, out_path;
  reg [7:0]    s_ui, s_uio, s_rst;
  reg [23:0]   prev;

  initial begin
    // The IHP SRAM models start as X; the reference model's memories start at 0 (as lockstep_tb.zero_srams).
    for (i = 0; i < 256; i = i + 1) begin
      dut.u_pmem0.u_sram.i_SRAM_1P_behavioral_bm_bist.memory[i] = 0;
      dut.u_pmem1.u_sram.i_SRAM_1P_behavioral_bm_bist.memory[i] = 0;
    end
    for (i = 0; i < 512; i = i + 1)
      dut.u_dmem.u_sram.i_SRAM_1P_behavioral_bm_bist.memory[i] = 0;

    if (!$value$plusargs("STIM=%s", stim_path) || !$value$plusargs("OUT=%s", out_path)) $fatal(1, "missing plusargs");
    fi = $fopen(stim_path, "r");
    fo = $fopen(out_path, "w");
    if (fi == 0 || fo == 0) $fatal(1, "cannot open files");
    cycle = 0;
    while ($fscanf(fi, "%d %h %h %h", count, s_ui, s_uio, s_rst) == 4) begin
      for (k = 0; k < count; k = k + 1) begin
        @(negedge clk);
        ui_in = s_ui;
        uio_in = s_uio;
        rst_n = s_rst[0];
        @(posedge clk);
        #8.000;
        if (cycle == 0 || {uo_out, uio_out, uio_oe} !== prev) begin
          $fwrite(fo, "%0d %b %b %b\n", cycle, uo_out, uio_out, uio_oe);
          prev = {uo_out, uio_out, uio_oe};
        end
        cycle = cycle + 1;
      end
    end
    $fwrite(fo, "END %0d\n", cycle);
    $fclose(fo);
    $finish;
  end
endmodule
