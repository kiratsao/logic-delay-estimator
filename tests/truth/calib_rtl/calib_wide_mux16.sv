module calib_wide_mux16 (
  input  logic clk,
  input  logic rst_n,
  input  logic [15:0] sel,
  input  logic [255:0] ways,
  output logic [15:0] mux_q
);
  logic [15:0] mux_d;
  assign mux_d =
    (sel[0] ? ways[0 +: 16] : 16'd0) |
    (sel[1] ? ways[16 +: 16] : 16'd0) |
    (sel[2] ? ways[32 +: 16] : 16'd0) |
    (sel[3] ? ways[48 +: 16] : 16'd0) |
    (sel[4] ? ways[64 +: 16] : 16'd0) |
    (sel[5] ? ways[80 +: 16] : 16'd0) |
    (sel[6] ? ways[96 +: 16] : 16'd0) |
    (sel[7] ? ways[112 +: 16] : 16'd0) |
    (sel[8] ? ways[128 +: 16] : 16'd0) |
    (sel[9] ? ways[144 +: 16] : 16'd0) |
    (sel[10] ? ways[160 +: 16] : 16'd0) |
    (sel[11] ? ways[176 +: 16] : 16'd0) |
    (sel[12] ? ways[192 +: 16] : 16'd0) |
    (sel[13] ? ways[208 +: 16] : 16'd0) |
    (sel[14] ? ways[224 +: 16] : 16'd0) |
    (sel[15] ? ways[240 +: 16] : 16'd0);
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) mux_q <= '0;
    else mux_q <= mux_d;
  end
endmodule
