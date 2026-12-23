package t08_pkg;
  typedef struct packed {
    logic        vld;
    logic [7:0]  addr;
    logic [15:0] data;
  } msg_t;
endpackage

module t08_autobind_child #(
  parameter type pkt_t = logic
) (
  input  logic clk,
  input  logic rst_n,
  input  pkt_t in_msg,
  input  logic en,
  output pkt_t out_msg
);
  pkt_t nxt;

  always_comb begin
    nxt = in_msg;
    if (en) nxt = in_msg;
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) out_msg <= '0;
    else        out_msg <= nxt;
  end
endmodule

module t08_autobind_parent import t08_pkg::*; (
  input  logic clk,
  input  logic rst_n,
  input  msg_t in_msg,
  input  logic en,
  output msg_t out_msg
);
  t08_autobind_child #(.pkt_t(msg_t)) u_child (
    .clk(clk), .rst_n(rst_n), .in_msg(in_msg), .en(en), .out_msg(out_msg)
  );
endmodule
