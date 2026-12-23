module t02_mux_priority (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] req,
  input  logic [7:0] d0,
  input  logic [7:0] d1,
  input  logic [7:0] d2,
  input  logic [7:0] d3,
  input  logic [7:0] d4,
  input  logic [7:0] d5,
  input  logic [2:0] mode,
  output logic [7:0] out_prio,
  output logic [7:0] out_case,
  output logic [7:0] out_casez,
  output logic [7:0] out_onehot
);
  logic [7:0] prio_q, case_q, casez_q, oh_q;
  logic [7:0] prio_d, case_d, casez_d, oh_d;
  logic [7:0] if_d;

  assign prio_d = req[0] ? d0 :
                  req[1] ? d1 :
                  req[2] ? d2 :
                  req[3] ? d3 :
                  req[4] ? d4 :
                  req[5] ? d5 : 8'h00;

  always_comb begin
    if (req[0])      if_d = d0 ^ d1;
    else if (req[1]) if_d = d1 & d2;
    else if (req[2]) if_d = d2 | d3;
    else if (req[3]) if_d = d3 + d4;
    else             if_d = d5;
  end

  always_comb begin
    case (mode)
      3'd0: case_d = d0;
      3'd1: case_d = d1;
      3'd2: case_d = d2;
      3'd3: case_d = d3;
      3'd4: case_d = d4;
      default: case_d = d5;
    endcase
  end

  always_comb begin
    casez (req[3:0])
      4'b1???: casez_d = d0;
      4'b01??: casez_d = d1;
      4'b001?: casez_d = d2;
      4'b0001: casez_d = d3;
      default: casez_d = if_d;
    endcase
  end

  assign oh_d = ({8{req[0]}} & d0) |
                ({8{req[1]}} & d1) |
                ({8{req[2]}} & d2) |
                ({8{req[3]}} & d3) |
                ({8{req[4]}} & d4) |
                ({8{req[5]}} & d5);

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      prio_q  <= 8'd0;
      case_q  <= 8'd0;
      casez_q <= 8'd0;
      oh_q    <= 8'd0;
    end else begin
      prio_q  <= prio_d;
      case_q  <= case_d;
      casez_q <= casez_d;
      oh_q    <= oh_d;
    end
  end

  assign out_prio   = prio_q;
  assign out_case   = case_q;
  assign out_casez  = casez_q;
  assign out_onehot = oh_q;
endmodule
