module t03_arith_param #(
  parameter int W = 16,
  parameter int N = 12
) (
  input  logic                  clk,
  input  logic                  rst_n,
  input  logic [W-1:0]          a,
  input  logic [W-1:0]          b,
  input  logic [W-1:0]          c,
  input  logic signed [W-1:0]   sa,
  input  logic signed [W-1:0]   sb,
  output logic [W-1:0]          sum_q,
  output logic                  cout_q,
  output logic [$clog2(N)-1:0]  idx_q,
  output logic                  cmp_q,
  output logic [W-1:0]          mul_q
);
  localparam int IDX_W = $clog2(N);

  logic [W-1:0]         sum_d, diff_d, mul_d;
  logic                 cout_d, cmp_d;
  logic [IDX_W-1:0]     idx_d;
  logic signed [W:0]    s_add;
  logic [W-1:0]         u_cast;

  // Concatenation LHS preserving carry-out
  assign {cout_d, sum_d} = {1'b0, a} + {1'b0, b};
  assign diff_d          = sum_d - c;

  // Signed vs unsigned casts and comparisons
  assign s_add  = $signed(sa) + $signed(sb);
  assign u_cast = W'(s_add[W-1:0]);
  assign cmp_d  = (sa < sb) ? (u_cast > c) : (diff_d >= a);

  assign mul_d = a[7:0] * b[7:0];
  assign idx_d = IDX_W'(a[IDX_W-1:0] + b[IDX_W-1:0]);

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      sum_q  <= '0;
      cout_q <= 1'b0;
      idx_q  <= '0;
      cmp_q  <= 1'b0;
      mul_q  <= '0;
    end else begin
      sum_q  <= diff_d;
      cout_q <= cout_d;
      idx_q  <= idx_d;
      cmp_q  <= cmp_d;
      mul_q  <= mul_d;
    end
  end
endmodule
