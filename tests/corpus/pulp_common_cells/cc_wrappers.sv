module wrap_cc_lzc32 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [31:0] in_i,
  output logic [4:0]  cnt_q,
  output logic        empty_q
);
  logic [4:0] cnt_d;
  logic       empty_d;

  cc_lzc #(
    .Width(32),
    .Mode (cc_pkg::LZC_LEADING_ZERO_CNT)
  ) u_dut (
    .in_i   (in_i),
    .cnt_o  (cnt_d),
    .empty_o(empty_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      cnt_q   <= '0;
      empty_q <= 1'b0;
    end else begin
      cnt_q   <= cnt_d;
      empty_q <= empty_d;
    end
  end
endmodule

module wrap_cc_popcount32 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [31:0] data_i,
  output logic [5:0]  popcount_q
);
  logic [5:0] popcount_d;

  cc_popcount #(
    .InputWidth(32)
  ) u_dut (
    .data_i    (data_i),
    .popcount_o(popcount_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) popcount_q <= '0;
    else        popcount_q <= popcount_d;
  end
endmodule

module wrap_cc_rr_arb8 (
  input  logic              clk,
  input  logic              rst_n,
  input  logic              clr_i,
  input  logic [7:0]        req_i,
  input  logic [7:0][15:0]  data_i,
  input  logic              gnt_i,
  output logic [7:0]        gnt_q,
  output logic              req_q,
  output logic [15:0]       data_q,
  output logic [2:0]        idx_q
);
  logic [7:0]  gnt_d;
  logic        req_d;
  logic [15:0] data_d;
  logic [2:0]  idx_d;

  cc_rr_arb_tree #(
    .NumIn    (8),
    .DataWidth(16),
    .ExtPrio  (1'b0),
    .AxiVldRdy(1'b0),
    .LockIn   (1'b0),
    .FairArb  (1'b1)
  ) u_dut (
    .clk_i (clk),
    .rst_ni(rst_n),
    .clr_i (clr_i),
    .rr_i  (3'd0),
    .req_i (req_i),
    .gnt_o (gnt_d),
    .data_i(data_i),
    .req_o (req_d),
    .gnt_i (gnt_i),
    .data_o(data_d),
    .idx_o (idx_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      gnt_q  <= '0;
      req_q  <= 1'b0;
      data_q <= '0;
      idx_q  <= '0;
    end else begin
      gnt_q  <= gnt_d;
      req_q  <= req_d;
      data_q <= data_d;
      idx_q  <= idx_d;
    end
  end
endmodule

module wrap_cc_ecc_enc32 (
  input  logic                                    clk,
  input  logic                                    rst_n,
  input  logic [31:0]                             data_i,
  output logic [cc_pkg::ecc_get_cw_width(32):0]   data_q
);
  logic [cc_pkg::ecc_get_cw_width(32):0] data_d;

  cc_ecc_encode #(
    .DataWidth(32)
  ) u_dut (
    .data_i(data_i),
    .data_o(data_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) data_q <= '0;
    else        data_q <= data_d;
  end
endmodule

module wrap_cc_onehot_to_bin16 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [15:0] onehot_i,
  output logic [3:0]  bin_q
);
  logic [3:0] bin_d;

  cc_onehot_to_bin #(
    .OnehotWidth(16)
  ) u_dut (
    .onehot_i(onehot_i),
    .bin_o   (bin_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) bin_q <= '0;
    else        bin_q <= bin_d;
  end
endmodule

module wrap_cc_counter16 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        clr_i,
  input  logic        en_i,
  input  logic        load_i,
  input  logic        down_i,
  input  logic [15:0] d_i,
  output logic [15:0] q_o,
  output logic        overflow_o
);
  cc_counter #(
    .Width         (16),
    .StickyOverflow(1'b0)
  ) u_dut (
    .clk_i     (clk),
    .rst_ni    (rst_n),
    .clr_i     (clr_i),
    .en_i      (en_i),
    .load_i    (load_i),
    .down_i    (down_i),
    .d_i       (d_i),
    .q_o       (q_o),
    .overflow_o(overflow_o)
  );
endmodule

module wrap_cc_fifo8 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        clr_i,
  input  logic        flush_i,
  input  logic [31:0] data_i,
  input  logic        push_i,
  input  logic        pop_i,
  output logic        full_q,
  output logic        empty_q,
  output logic [3:0]  usage_q,
  output logic [31:0] data_q
);
  logic        full_d;
  logic        empty_d;
  logic [3:0]  usage_d;
  logic [31:0] data_d;

  cc_fifo #(
    .FallThrough(1'b0),
    .DataWidth  (32),
    .Depth      (8)
  ) u_dut (
    .clk_i  (clk),
    .rst_ni (rst_n),
    .clr_i  (clr_i),
    .flush_i(flush_i),
    .full_o (full_d),
    .empty_o(empty_d),
    .usage_o(usage_d),
    .data_i (data_i),
    .push_i (push_i),
    .data_o (data_d),
    .pop_i  (pop_i)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      full_q  <= 1'b0;
      empty_q <= 1'b1;
      usage_q <= '0;
      data_q  <= '0;
    end else begin
      full_q  <= full_d;
      empty_q <= empty_d;
      usage_q <= usage_d;
      data_q  <= data_d;
    end
  end
endmodule

module wrap_cc_gray2bin16 (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [15:0] a_i,
  output logic [15:0] z_q
);
  logic [15:0] z_d;

  cc_gray_to_binary #(
    .Width(16)
  ) u_dut (
    .a_i(a_i),
    .z_o(z_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) z_q <= '0;
    else        z_q <= z_d;
  end
endmodule
