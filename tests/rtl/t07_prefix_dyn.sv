module t07_find_first #(
  parameter int N = 64
) (
  input  logic [N-1:0]         cand,
  input  logic                 en,
  output logic [N-1:0]         hit_vec,
  output logic [$clog2(N)-1:0] hit_idx
);
  logic [N-1:0] accum_or;
  logic [N-1:0] out_int;

  always_comb begin
    accum_or[0] = cand[0];
    for (int i = 1; i < N; i++) begin
      accum_or[i] = accum_or[i-1] | cand[i];
    end
  end

  assign out_int[0] = cand[0] & en;
  for (genvar g = 1; g < N; g++) begin : gen_hit
    assign out_int[g] = cand[g] & (~accum_or[g-1]) & en;
  end

  always_comb begin
    hit_idx = '0;
    for (int i = 0; i < N; i++) begin
      if (out_int[i]) hit_idx = i[$clog2(N)-1:0];
    end
  end

  assign hit_vec = out_int;
endmodule

module t07_prefix_dyn (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [63:0] cand,
  input  logic        en,
  input  logic [5:0]  dyn_sel,
  input  logic [7:0]  dyn_data [0:15],
  input  logic [3:0]  arr_idx,
  output logic [63:0] hit_q,
  output logic [5:0]  idx_q,
  output logic        bit_q,
  output logic [7:0]  elem_q
);
  logic [63:0] hit_d;
  logic [5:0]  idx_d;

  t07_find_first #(.N(64)) u_find (
    .cand(cand), .en(en), .hit_vec(hit_d), .hit_idx(idx_d)
  );

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      hit_q  <= '0;
      idx_q  <= '0;
      bit_q  <= 1'b0;
      elem_q <= 8'd0;
    end else begin
      hit_q  <= hit_d;
      idx_q  <= idx_d;
      bit_q  <= cand[dyn_sel];
      elem_q <= dyn_data[arr_idx];
    end
  end
endmodule
