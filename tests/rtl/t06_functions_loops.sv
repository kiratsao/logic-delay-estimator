package t06_pkg;
  typedef struct packed {
    logic       hit;
    logic [7:0] payload;
  } res_t;
endpackage

module t06_functions_loops import t06_pkg::*; (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] vec,
  input  logic [7:0] mask,
  input  logic [7:0] vals [0:3],
  output logic [2:0] out_early,
  output logic [7:0] out_imp,
  output res_t       out_res,
  output logic       out_or,
  output logic [9:0] out_sum
);
  function automatic logic [2:0] find_first_early(input logic [7:0] v);
    for (int i = 0; i < 8; i++) begin
      if (v[i]) return i[2:0];
    end
    return 3'd0;
  endfunction

  function automatic logic [7:0] fn_imp(input logic [7:0] a, input logic [7:0] m);
    fn_imp = (a & m) | (~m & {a[3:0], a[7:4]});
  endfunction

  function automatic res_t make_res(input logic [7:0] a, input logic [7:0] m);
    res_t tmp;
    tmp.hit     = |(a & m);
    tmp.payload = a ^ m;
    return tmp;
  endfunction

  logic       or_acc;
  logic [9:0] sum_acc;

  always_comb begin
    or_acc = 1'b0;
    for (int i = 0; i < 8; i++) begin
      or_acc = or_acc | (vec[i] & mask[i]);
    end
    sum_acc = 10'd0;
    for (int j = 0; j < 4; j++) begin
      sum_acc = sum_acc + {2'b0, vals[j]};
    end
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      out_early <= 3'd0;
      out_imp   <= 8'd0;
      out_res   <= '0;
      out_or    <= 1'b0;
      out_sum   <= 10'd0;
    end else begin
      out_early <= find_first_early(vec & mask);
      out_imp   <= fn_imp(vec, mask);
      out_res   <= make_res(vec, mask);
      out_or    <= or_acc;
      out_sum   <= sum_acc;
    end
  end
endmodule
