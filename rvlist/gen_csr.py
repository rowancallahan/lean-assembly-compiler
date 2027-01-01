# SPDX-License-Identifier: Apache-2.0
"""gen_csr.py OUT: window.bin, 4096 16-byte slots, one `csrr t0, N; ecall` per CSR number."""
import struct, sys
O = sys.argv[1]
def enc_csrr(csr, rd=5):       # csrrs rd, csr, x0
    return struct.pack("<I", (csr << 20) | (0 << 15) | (2 << 12) | (rd << 7) | 0x73)
ECALL = struct.pack("<I", 0x00000073)
out = bytearray(0x10000)
for csr in range(4096):
    chunk = enc_csrr(csr) + ECALL
    out[16 * csr:16 * csr + len(chunk)] = chunk
open(O, "wb").write(out)
