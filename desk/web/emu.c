// SPDX-License-Identifier: GPL-2.0-only
// A small RISC-V (RV64IM) interpreter for the web page: it runs the machine code that nano made. Guest addresses are addresses of the page's own memory. Not proved.
typedef unsigned char u8; typedef unsigned int u32; typedef int i32; typedef unsigned long long u64; typedef long long i64;
typedef struct { u8 op, rd, a, b; i32 imm; } Ins;
enum { ADDI, SD, JAL, LD, BGEU, ADD, BEQ, BLTU, JALR, SLLI, SUB, DIVU, LBU, SRL, MUL, REMU, SRLI, SB, BNE, LUI, AUIPC, ANDI, ORI, XORI, AND, OR, XOR, SLL, SLT, SLTU, SLTIU, SLTI, SRA, SRAI, LWU, LW, SW, LHU, SH, LH, LB, BLT, BGE, MULHU, DIV, REM, BAD };
#define X(n) __attribute__((export_name(n)))
extern u8 __heap_base; static u64 x[33], steps; static Ins *prog; static u32 count;
X("heap") u32 heap(void) { return (u32)&__heap_base; }
static i32 sx(u32 v, int n) { return (i32)(v << (32 - n)) >> (32 - n); }
// words at `code` -> instructions at `to` (8 bytes each)
X("decode") u32 decode(u32 code, u32 bytes, u32 to) {
  Ins *p = (Ins *)to; u32 n = bytes / 4;
  for (u32 i = 0; i < n; i++) {
    u32 w = ((u32 *)code)[i], o = w & 127, f3 = w >> 12 & 7, f7 = w >> 25; Ins s = { BAD, w >> 7 & 31, w >> 15 & 31, w >> 20 & 31, (i32)w >> 20 };
    if (o == 0x13) { static const u8 t[8] = { ADDI, SLLI, SLTI, SLTIU, XORI, SRLI, ORI, ANDI }; s.op = t[f3]; if (f3 == 1 || f3 == 5) { if (w >> 30 & 1) s.op = SRAI; s.imm = w >> 20 & 63; } }
    else if (o == 0x33) { static const u8 t[8] = { ADD, SLL, SLT, SLTU, XOR, SRL, OR, AND }, m[8] = { MUL, BAD, BAD, MULHU, DIV, DIVU, REM, REMU }; s.op = f7 == 1 ? m[f3] : f7 == 32 ? (f3 == 0 ? SUB : f3 == 5 ? SRA : BAD) : f7 == 0 ? t[f3] : BAD; }
    else if (o == 0x03) { static const u8 t[8] = { LB, LH, LW, LD, LBU, LHU, LWU, BAD }; s.op = t[f3]; }
    else if (o == 0x23) { static const u8 t[8] = { SB, SH, SW, SD, BAD, BAD, BAD, BAD }; s.op = t[f3]; s.imm = sx((w >> 25) << 5 | (w >> 7 & 31), 12); }
    else if (o == 0x63) { static const u8 t[8] = { BEQ, BNE, BAD, BAD, BLT, BGE, BLTU, BGEU }; s.op = t[f3]; s.imm = sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13); }
    else if (o == 0x6f) { s.op = JAL; s.imm = sx((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21); }
    else if (o == 0x67) s.op = JALR;
    else if (o == 0x37) { s.op = LUI; s.imm = (i32)(w & 0xfffff000); }
    else if (o == 0x17) { s.op = AUIPC; s.imm = (i32)(w & 0xfffff000); }
    if (s.rd == 0) s.rd = 32;      // x0 is never written
    p[i] = s;
  }
  return n;
}
#define M(T) (*(T *)(u32)(x[s->a] + (i64)s->imm))
#define CK if ((x[s->a] + (i64)s->imm) >> 32) goto bad;
// status of the program (0, 1, or -1 and so on); 99: an instruction or address that is not allowed
X("run") i32 run(u32 dec, u32 n, u32 code, u32 in, u32 len, u32 work, u32 top, u32 out) {
  prog = (Ins *)dec; count = n; for (int i = 0; i < 33; i++) x[i] = 0;
  x[10] = in; x[11] = len; x[12] = work; x[13] = out; x[2] = top; x[1] = 8; u64 pc = code; steps = 0;
  for (;;) {
    u32 k = (u32)(pc - code) >> 2; if (k >= count) { if (pc == 8) return (i32)x[10]; goto bad; }
    Ins *s = prog + k; steps++; u64 a = x[s->a], b = x[s->b], next = pc + 4; u64 *d = &x[s->rd]; i64 m = s->imm;
    switch (s->op) {
      case ADDI: *d = a + m; break; case ADD: *d = a + b; break; case SUB: *d = a - b; break; case LUI: *d = m; break; case AUIPC: *d = pc + m; break;
      case SD: CK M(u64) = b; break; case LD: CK *d = M(u64); break; case LBU: CK *d = M(u8); break; case SB: CK M(u8) = b; break;
      case LWU: CK *d = M(u32); break; case LW: CK *d = (i64)M(i32); break; case SW: CK M(u32) = b; break; case LHU: CK *d = M(unsigned short); break; case LH: CK *d = (i64)M(short); break; case SH: CK M(unsigned short) = b; break; case LB: CK *d = (i64)M(signed char); break;
      case JAL: *d = next; next = pc + m; break; case JALR: next = (a + m) & ~1ull; *d = pc + 4; break;
      case BEQ: if (a == b) next = pc + m; break; case BNE: if (a != b) next = pc + m; break; case BLTU: if (a < b) next = pc + m; break; case BGEU: if (a >= b) next = pc + m; break; case BLT: if ((i64)a < (i64)b) next = pc + m; break; case BGE: if ((i64)a >= (i64)b) next = pc + m; break;
      case ANDI: *d = a & m; break; case ORI: *d = a | m; break; case XORI: *d = a ^ m; break; case AND: *d = a & b; break; case OR: *d = a | b; break; case XOR: *d = a ^ b; break;
      case SLLI: *d = a << m; break; case SRLI: *d = a >> m; break; case SRAI: *d = (i64)a >> m; break; case SLL: *d = a << (b & 63); break; case SRL: *d = a >> (b & 63); break; case SRA: *d = (i64)a >> (b & 63); break;
      case SLT: *d = (i64)a < (i64)b; break; case SLTU: *d = a < b; break; case SLTI: *d = (i64)a < m; break; case SLTIU: *d = a < (u64)m; break;
      case MUL: *d = a * b; break; case DIVU: *d = b ? a / b : ~0ull; break; case REMU: *d = b ? a % b : a; break;
      case MULHU: { u64 al = (u32)a, ah = a >> 32, bl = (u32)b, bh = b >> 32, t = ah * bl + (al * bl >> 32), u = al * bh + (u32)t; *d = ah * bh + (t >> 32) + (u >> 32); break; }
      default: goto bad;      // div and rem with a sign: nano does not make them
    }
    pc = next;
  }
bad: return 99;
}
X("length") u32 length(void) { return (u32)x[11]; }
X("steps") double count_steps(void) { return (double)steps; }
