module t09_reconv_loop (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] a,
  input  logic [7:0] b,
  input  logic [7:0] c,
  input  logic       sel,
  output logic [7:0] out_0,
  output logic [7:0] out_1,
  output logic [7:0] out_2,
  output logic [7:0] out_loop
);
  logic [7:0] s0, s1, s2, s3;
  logic [7:0] lp_a, lp_b;

  // Shared reconvergent diamond driving multiple terminals
  assign s0 = (a & b) ^ c;
  assign s1 = (s0 + a) ^ (s0 >> 1);
  assign s2 = sel ? (s1 | b) : (s1 & c);
  assign s3 = (s2 + s0) ^ (~s1);

  // Combinational loop cut (exercises LOOPBRK guard)
  assign lp_a = sel ? lp_b : (s0 ^ a);
  assign lp_b = sel ? (lp_a | b) : s1;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      out_0    <= 8'd0;
      out_1    <= 8'd0;
      out_2    <= 8'd0;
      out_loop <= 8'd0;
    end else begin
      out_0    <= s2;
      out_1    <= s3;
      out_2    <= s3 ^ s0;
      out_loop <= lp_b;
    end
  end
endmodule
