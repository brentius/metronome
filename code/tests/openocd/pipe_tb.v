`timescale 1ps/1ps
`default_nettype none

module openocd_pipe;
    localparam STDIN = 32'h8000_0000;
    reg clk = 0;
    reg rst_n;
    reg [7:0] ui_in, uio_in;
    wire [7:0] uo_out, uio_out, uio_oe;

    tt_um_brentius_metronome dut (
        .clk(clk), .rst_n(rst_n), .ena(1'b1), .ui_in(ui_in), .uio_in(uio_in),
        .uo_out(uo_out), .uio_out(uio_out), .uio_oe(uio_oe)
    );

    integer runs, cycles;
    initial begin
        // A batch consists of a run count followed by (UI, UIO, reset, cycles) runs.
        // Return every post-rising-edge output as six hex characters, even when it is unchanged.
        while ($fscanf(STDIN, "%d", runs) == 1) begin
            repeat (runs) begin
                if ($fscanf(STDIN, "%h %h %b %d", ui_in, uio_in, rst_n, cycles) != 4)
                    $fatal(1, "truncated pin batch");
                repeat (cycles) begin
                    #8333 clk = 1;
                    #1 $write("%02x%02x%02x", uo_out, uio_out, uio_oe);
                    #8332 clk = 0;
                end
            end
            $fflush();
        end
        $finish(0);
    end
endmodule

`default_nettype wire
