# SPDX-License-Identifier: Apache-2.0
"""gen_mem.py OUT: window.bin, memory-op probes (misaligned load/store/amo/lr-sc; lr/sc/amo on
an address outside the window). Each slot sets up its own address in t1 then does the probe then
ecall. WINDOW/WINSIZE/OUT given on the command line."""
import struct, sys

WINDOW = 0x80400000
WINSIZE = 0x10000
OUT_WINDOW = 0x80420000          # outside the box: real RAM (virt has RAM from 0x80000000), but
                                  # outside [WINDOW,WINDOW+WINSIZE) so the PMP's one TOR entry
                                  # must block it.

def li_t1(addr):
    # "li t1, addr" (lui+addi then clear the sign-extended top 32 bits: our addresses have bit
    # 31 set, so plain lui+addi leaves t1 = 0xffffffff_XXXXXXXX, the wrong 64-bit address)
    hi = (addr + 0x800) >> 12
    lo = addr - (hi << 12)
    lui = struct.pack("<I", (hi << 12) | (6 << 7) | 0x37)
    addi = struct.pack("<I", ((lo & 0xfff) << 20) | (6 << 15) | (0 << 12) | (6 << 7) | 0x13)
    slli32 = struct.pack("<I", (32 << 20) | (6 << 15) | (1 << 12) | (6 << 7) | 0x13)   # slli t1,t1,32
    srli32 = struct.pack("<I", (32 << 20) | (6 << 15) | (5 << 12) | (6 << 7) | 0x13)   # srli t1,t1,32
    return lui + addi + slli32 + srli32

def r_type(funct7, rs2, rs1, funct3, rd, opcode):
    return struct.pack("<I", (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode)

ECALL = struct.pack("<I", 0x00000073)
LW_T0_T1 = struct.pack("<I", (0 << 20) | (6 << 15) | (2 << 12) | (5 << 7) | 0x03)       # lw t0,0(t1)
SW_T0_T1 = struct.pack("<I", (5 << 25) | (5 << 20) | (6 << 15) | (2 << 12) | 0x23)      # sw t0,0(t1)
LD_T0_T1 = struct.pack("<I", (0 << 20) | (6 << 15) | (3 << 12) | (5 << 7) | 0x03)       # ld t0,0(t1)
SD_T0_T1 = struct.pack("<I", (5 << 25) | (5 << 20) | (6 << 15) | (3 << 12) | 0x23)      # sd t0,0(t1)
LR_W = r_type(0b0001000, 0, 6, 2, 5, 0x2f)                                              # lr.w t0,(t1)
SC_W = r_type(0b0001100, 5, 6, 2, 5, 0x2f)                                              # sc.w t0,t0,(t1)  rs2=t0
AMOSWAP_W = r_type(0b0000100, 5, 6, 2, 5, 0x2f)                                         # amoswap.w t0,t0,(t1)

cases = {}
# misaligned, inside the window (aligned base + 1/2/3)
base = WINDOW + 0x2000
for off, label in [(1, "lw+1"), (2, "lw+2"), (3, "lw+3")]:
    cases[f"misalign_{label}"] = li_t1(base + off) + LW_T0_T1 + ECALL
for off, label in [(1, "sw+1"), (2, "sw+2"), (3, "sw+3")]:
    cases[f"misalign_s{label}"] = li_t1(base + off) + SW_T0_T1 + ECALL
for off in (1, 2, 3, 4, 5, 6, 7):
    cases[f"misalign_ld+{off}"] = li_t1(base + off) + LD_T0_T1 + ECALL
    cases[f"misalign_sd+{off}"] = li_t1(base + off) + SD_T0_T1 + ECALL
cases["misalign_lrw+1"] = li_t1(base + 1) + LR_W + ECALL
cases["misalign_scw+2"] = li_t1(base + 2) + SC_W + ECALL
cases["misalign_amow+3"] = li_t1(base + 3) + AMOSWAP_W + ECALL
# aligned, but outside the window
cases["forbidden_lw"] = li_t1(OUT_WINDOW) + LW_T0_T1 + ECALL
cases["forbidden_sw"] = li_t1(OUT_WINDOW) + SW_T0_T1 + ECALL
cases["forbidden_lrw"] = li_t1(OUT_WINDOW) + LR_W + ECALL
cases["forbidden_scw"] = li_t1(OUT_WINDOW) + SC_W + ECALL
cases["forbidden_amow"] = li_t1(OUT_WINDOW) + AMOSWAP_W + ECALL
# below the window
cases["forbidden_lw_below"] = li_t1(WINDOW - 0x1000) + LW_T0_T1 + ECALL
cases["forbidden_amow_below"] = li_t1(WINDOW - 0x1000) + AMOSWAP_W + ECALL
# aligned and inside the window (control: must succeed)
cases["control_lw_ok"] = li_t1(base) + LW_T0_T1 + ECALL
cases["control_amow_ok"] = li_t1(base) + AMOSWAP_W + ECALL

names = sorted(cases.keys())
out = bytearray(WINSIZE)
for i, name in enumerate(names):
    chunk = cases[name]
    assert len(chunk) <= 32, (name, len(chunk))
    out[32 * i:32 * i + len(chunk)] = chunk
open(sys.argv[1], "wb").write(out)
with open(sys.argv[2], "w") as f:
    for n in names:
        f.write(n + "\n")
