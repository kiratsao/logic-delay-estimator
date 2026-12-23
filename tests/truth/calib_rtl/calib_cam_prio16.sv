module calib_cam_prio16 (
  input  logic clk,
  input  logic rst_n,
  input  logic [15:0] valid,
  input  logic [127:0] tags,
  input  logic [127:0] datas,
  input  logic [7:0] key,
  output logic hit_v_q,
  output logic [3:0] hit_idx_q,
  output logic [7:0] hit_data_q
);
  logic [15:0] match_vec;
  logic hit_v_d;
  logic [3:0] hit_idx_d;
  logic [7:0] hit_data_d;
  genvar gi;
  generate
    for (gi = 0; gi < 16; gi = gi + 1) begin : g_cmp
      assign match_vec[gi] = valid[gi] && (tags[gi * 8 +: 8] == key);
    end
  endgenerate
  integer i;
  always_comb begin
    hit_v_d = 1'b0;
    hit_idx_d = '0;
    hit_data_d = '0;
    for (i = 15; i >= 0; i = i - 1) begin
      if (match_vec[i]) begin
        hit_v_d = 1'b1;
        hit_idx_d = i[3:0];
        hit_data_d = datas[i * 8 +: 8];
      end
    end
  end
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      hit_v_q <= 1'b0;
      hit_idx_q <= '0;
      hit_data_q <= '0;
    end else begin
      hit_v_q <= hit_v_d;
      hit_idx_q <= hit_idx_d;
      hit_data_q <= hit_data_d;
    end
  end
endmodule
