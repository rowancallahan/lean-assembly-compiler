# SPDX-License-Identifier: Apache-2.0
"""gen_priv.py OUT NAMES: privileged instructions, float (FS=0 expected to block it), and
compressed forms (the chip has 'C'; nothing in down() turns it off), each run from U-mode."""
import struct, sys

def enc(opcode, rd=0, funct3=0, rs1=0, rs2=0, funct7=0):
    return struct.pack("<I", (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode)

ECALL = struct.pack("<I", 0x00000073)
MRET = struct.pack("<I", 0x30200073)
SRET = struct.pack("<I", 0x10200073)
WFI = struct.pack("<I", 0x10500073)
SFENCE_VMA = enc(0x73, rd=0, funct3=0, rs1=0, rs2=0, funct7=0b0001001)   # sfence.vma x0,x0
FADD_S = enc(0x53, rd=5, funct3=7, rs1=5, rs2=5, funct7=0b0000000)      # fadd.s f5,f5,f5 (rm=7, dyn)
FMV_X_W = enc(0x53, rd=5, funct3=0, rs1=5, rs2=0, funct7=0b1110000)     # fmv.x.w t0,f5
FENCE_I = struct.pack("<I", 0x0000100f)

def rvc_li(rd, imm):   # c.li rd, imm (CI format)
    imm = imm & 0x3f
    bit5 = (imm >> 5) & 1
    lo5 = imm & 0x1f
    return struct.pack("<H", 0b010 << 13 | bit5 << 12 | rd << 7 | lo5 << 2 | 0b01)
RVC_LI_T0_5 = rvc_li(5, 5)
RVC_NOP = struct.pack("<H", 0x0001)
RVC_EBREAK = struct.pack("<H", 0x9002)   # c.ebreak

cases = {
    "mret_u": MRET + ECALL,
    "sret_u": SRET + ECALL,
    "wfi_u": WFI + ECALL,
    "sfence_vma_u": SFENCE_VMA + ECALL,
    "fadd_s_u": FADD_S + ECALL,
    "fmv_x_w_u": FMV_X_W + ECALL,
    "compressed_li_then_ecall": RVC_LI_T0_5 + RVC_NOP + ECALL,
    "compressed_ebreak": RVC_EBREAK + ECALL,
}
names = sorted(cases.keys())
out = bytearray(0x10000)
for i, name in enumerate(names):
    chunk = cases[name]
    assert len(chunk) <= 32, (name, len(chunk))
    out[32 * i:32 * i + len(chunk)] = chunk
open(sys.argv[1], "wb").write(out)
open(sys.argv[2], "w").write("\n".join(names) + "\n")
