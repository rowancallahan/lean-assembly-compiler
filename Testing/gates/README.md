# A sorting function as gates: a first try

`Gates.lean` (core Lean only; `lean Gates.lean`, 4.35.0-rc3, 10 s): a circuit of AND and XOR gates for `count` bytes, written by hand, and
* `circuit_sorts`: for every input the output wires say what the Lean function `sort` says, for every `count`;
* `sort_ok`: `sort` gives the same elements in order.
Four bytes need 390 gates. The printed Verilog is not proved; for four bytes it sorted 20,000 random lists right in Icarus Verilog.
Not here: a translator from Lean functions to gates, a clock, memory, an FPGA.
