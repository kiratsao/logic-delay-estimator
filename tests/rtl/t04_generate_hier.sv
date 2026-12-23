module t04_lane_unit #(
  parameter int W = 8,
  parameter bit USE_XOR = 1'b0
) (
  input  logic         clk,
  input  logic         rst_n,
  input  logic [W-1:0] a,
  input  logic [W-1:0] b,
  output logic [W-1:0] y
);
  logic [W-1:0] stage [0:1];

  generate
    if (USE_XOR) begin : gen_op
      for (genvar g = 0; g < W; g++) begin : gen_bit
        assign stage[0][g] = a[g] ^ b[g];
      end
    end else begin : gen_op
      for (genvar g = 0; g < W; g++) begin : gen_bit
        assign stage[0][g] = a[g] & b[g];
      end
    end
  endgenerate

  assign stage[1] = stage[0] + {{(W-1){1'b0}}, 1'b1};

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) y <= '0;
    else        y <= stage[1];
  end
endmodule

module t04_generate_hier (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [7:0]  na,
  input  logic [7:0]  nb,
  input  logic [31:0] wa,
  input  logic [31:0] wb,
  output logic [7:0]  ny,
  output logic [31:0] wy
);
  t04_lane_unit #(.W(8),  .USE_XOR(1'b0)) u_narrow (
    .clk(clk), .rst_n(rst_n), .a(na), .b(nb), .y(ny)
  );

  t04_lane_unit #(.W(32), .USE_XOR(1'b1)) u_wide (
    .clk(clk), .rst_n(rst_n), .a(wa), .b(wb), .y(wy)
  );
endmodule
