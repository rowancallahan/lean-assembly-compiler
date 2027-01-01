# SPDX-License-Identifier: Apache-2.0
"""gen_csr_rw.py OUT: window.bin, one `csrrw t0, N, t1; ecall` per CSR number (the write form,
x0 left out of it: t1 holds 0, an ordinary value that should never itself be the reason for a
fault)."""
import struct, sys
O = sys.argv[1]
def enc_csrrw(csr, rd=5, rs1=6):
    return struct.pack("<I", (csr << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x73)
LI_T1_0 = struct.pack("<I", (0 << 20) | (0 << 15) | (0 << 12) | (6 << 7) | 0x13)  # addi t1,x0,0
ECALL = struct.pack("<I", 0x00000073)
out = bytearray(0x10000)
for csr in range(4096):
    chunk = LI_T1_0 + enc_csrrw(csr) + ECALL
    out[16 * csr:16 * csr + len(chunk)] = chunk
open(O, "wb").write(out)
