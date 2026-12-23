package t05_pkg;
  typedef enum logic [1:0] {
    OP_NOP = 2'd0,
    OP_ADD = 2'd1,
    OP_SUB = 2'd2,
    OP_XOR = 2'd3
  } op_e;

  typedef struct packed {
    logic        valid;
    op_e         op;
    logic [3:0]  tag;
    logic [15:0] data;
  } pkt_t;
endpackage

module t05_packed_struct import t05_pkg::*; (
  input  logic       clk,
  input  logic       rst_n,
  input  pkt_t [3:0] in_pkts,
  input  logic [1:0] idx,
  input  logic [3:0] new_tag,
  input  logic [1:0] slice_sel,
  output pkt_t       out_pkt,
  output logic [3:0] out_nibble,
  output logic [3:0] out_desc_nibble
);
  pkt_t nxt_pkt;
  logic [15:0] flat_data;

  always_comb begin
    nxt_pkt       = in_pkts[idx];
    nxt_pkt.valid = (in_pkts[idx].op != OP_NOP) & in_pkts[idx].valid;
    nxt_pkt.tag   = new_tag ^ in_pkts[0].tag;
    if (in_pkts[idx].op == OP_ADD)
      nxt_pkt.data = in_pkts[idx].data + 16'd1;
    else if (in_pkts[idx].op == OP_SUB)
      nxt_pkt.data = in_pkts[idx].data - 16'd1;
  end

  assign flat_data = nxt_pkt.data;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      out_pkt         <= '0;
      out_nibble      <= 4'd0;
      out_desc_nibble <= 4'd0;
    end else begin
      out_pkt         <= nxt_pkt;
      out_nibble      <= flat_data[slice_sel * 4 +: 4];
      out_desc_nibble <= flat_data[(slice_sel * 4 + 3) -: 4];
    end
  end
endmodule
