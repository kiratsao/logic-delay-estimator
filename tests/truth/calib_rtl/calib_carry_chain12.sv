module calib_carry_chain12 (
  input  logic clk,
  input  logic rst_n,
  input  logic [7:0] seed_val,
  input  logic [95:0] in_vec,
  output logic [7:0] chain_q
);
  logic [7:0] st [13];
  assign st[0] = seed_val;
  assign st[1] = (st[0] + in_vec[0 +: 8]) ^ {st[0][6:0], st[0][7]};
  assign st[2] = (st[1] + in_vec[8 +: 8]) ^ {st[1][6:0], st[1][7]};
  assign st[3] = (st[2] + in_vec[16 +: 8]) ^ {st[2][6:0], st[2][7]};
  assign st[4] = (st[3] + in_vec[24 +: 8]) ^ {st[3][6:0], st[3][7]};
  assign st[5] = (st[4] + in_vec[32 +: 8]) ^ {st[4][6:0], st[4][7]};
  assign st[6] = (st[5] + in_vec[40 +: 8]) ^ {st[5][6:0], st[5][7]};
  assign st[7] = (st[6] + in_vec[48 +: 8]) ^ {st[6][6:0], st[6][7]};
  assign st[8] = (st[7] + in_vec[56 +: 8]) ^ {st[7][6:0], st[7][7]};
  assign st[9] = (st[8] + in_vec[64 +: 8]) ^ {st[8][6:0], st[8][7]};
  assign st[10] = (st[9] + in_vec[72 +: 8]) ^ {st[9][6:0], st[9][7]};
  assign st[11] = (st[10] + in_vec[80 +: 8]) ^ {st[10][6:0], st[10][7]};
  assign st[12] = (st[11] + in_vec[88 +: 8]) ^ {st[11][6:0], st[11][7]};
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) chain_q <= '0;
    else chain_q <= st[12];
  end
endmodule
