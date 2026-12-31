module calib_alu_mix (
  input  logic clk,
  input  logic rst_n,
  input  logic [1:0] sel,
  input  logic [31:0] x,
  input  logic [31:0] y,
  input  logic [31:0] z,
  output logic [7:0] xor_q,
  output logic [7:0] mux4_q,
  output logic [7:0] add8_q,
  output logic addcmp16_q,
  output logic [15:0] mul8_q,
  output logic [31:0] deep32_q
);
  logic [7:0] xor_d, mux4_d, add8_d;
  logic addcmp16_d;
  logic [15:0] mul8_d;
  logic [31:0] s1, s2, s3, deep32_d;
  assign xor_d = x[7:0] ^ y[7:0];
  assign mux4_d = (sel == 2'd0) ? x[7:0] :
                  (sel == 2'd1) ? y[7:0] :
                  (sel == 2'd2) ? z[7:0] : (x[7:0] & y[7:0]);
  assign add8_d = x[7:0] + y[7:0];
  assign addcmp16_d = (x[15:0] + y[15:0]) > z[15:0];
  assign mul8_d = x[7:0] * y[7:0];
  assign s1 = x + y;
  assign s2 = (s1 + z) ^ {s1[15:0], s1[31:16]};
  assign s3 = s2 + (x ^ z);
  assign deep32_d = (s3 + y) ^ (s2 + {s3[7:0], s3[31:8]});
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      xor_q <= '0;
      mux4_q <= '0;
      add8_q <= '0;
      addcmp16_q <= 1'b0;
      mul8_q <= '0;
      deep32_q <= '0;
    end else begin
      xor_q <= xor_d;
      mux4_q <= mux4_d;
      add8_q <= add8_d;
      addcmp16_q <= addcmp16_d;
      mul8_q <= mul8_d;
      deep32_q <= deep32_d;
    end
  end
endmodule
