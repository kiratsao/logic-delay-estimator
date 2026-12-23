module t01_basic_comb (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [7:0]  in_a,
  input  logic [7:0]  in_b,
  input  logic [2:0]  shamt,
  input  logic        sel,
  output logic [7:0]  out_comb,
  output logic [7:0]  out_reg,
  output logic        out_red
);
  logic [7:0] q_a, q_b;
  logic [7:0] r_and, r_xor, r_shl, r_mix;
  logic [7:0] d_reg, d_in2reg;
  logic       red_or;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      q_a     <= 8'd0;
      q_b     <= 8'd0;
      out_reg <= 8'd0;
    end else begin
      q_a     <= d_in2reg;
      q_b     <= in_b;
      out_reg <= d_reg;
    end
  end

  // in2reg path
  assign d_in2reg = (in_a & in_b) ^ (in_a >> shamt);

  // reg2reg path
  assign r_and = q_a & q_b;
  assign r_xor = q_a ^ (~q_b);
  assign r_shl = (sel ? r_and : r_xor) << shamt[1:0];
  assign r_mix = r_shl | {4'b0, r_and[7:4]};
  assign d_reg = r_mix;

  // reg2out path
  assign red_or  = |(q_a ^ q_b);
  assign out_red = red_or & sel;

  // in2out path
  assign out_comb = (in_a | in_b) & ({8{sel}} ^ in_b);
endmodule
