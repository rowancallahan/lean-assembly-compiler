/* box: runs a program that nobody has proved, in ring 3, with page tables of its own. UNPROVEN GLUE around nano/boxtables (what the program may touch) and nano/boxend (what its end means).
   From the Intel 64 and IA-32 Architectures Software Developer's Manual, volume 3: 3.4.5 and 8.2 (segments), 6.14 (traps), 7.7 (TSS), 4.5 (page tables), 10 (local APIC), 13 (XSAVE).
   The program is a flat binary for address 0x80000000 and starts as cli_x86.c starts nano's code: rdi input, rsi its length, rdx work, r8 output, rax and rsp the end of work, r15 where to jump at the end.
   Its only call is `int $0x80`, "I am finished": rdi status (0 to 255), rsi bytes of output. r15 points to this instruction, so code made by nano runs here as it is. */
enum { WORK = 32, SEGS = 0x8000, TSS = 0x8100, GATES = 0x9000, TABLES = 0x10000, STACK = 0x20000, STUB = 2 * MB - 16 };      /* WORK in pages of 2 MiB; places in the supervisor's page */
#ifndef BOXMS
#define BOXMS 3000      /* a program is ended after this time */
#endif
/* box_go(page tables rcx, cr4 rdx, stack r8, input length r9): returns when the program has ended, for whatever reason. It is copied into the supervisor's page, which lies at the same address in both page tables. */
extern u8 b0[], b1[], b_stubs[], b_new[], b_got[];
__asm__(".text\n.balign 64\nb0:\n"
  " push %rbx\n push %rbp\n push %rdi\n push %rsi\n push %r12\n push %r13\n push %r14\n push %r15\n pushfq\n"      /* what C wants back */
  " cli\n"                                    /* no interrupt before the program runs */
  " mov %rsp, b_sp(%rip)\n"                   /* our stack */
  " mov %cr3, %rax\n mov %rax, b_cr3(%rip)\n" /* our page tables */
  " mov %cr4, %rax\n mov %rax, b_cr4(%rip)\n" /* our switches */
  " sgdt b_gdt(%rip)\n sidt b_idt(%rip)\n"    /* our segments and gates */
  " mov %cs, b_cs(%rip)\n mov %ss, b_ss(%rip)\n"
  " mov %r8, %rsp\n"                          /* the supervisor's stack */
  " mov %rcx, %cr3\n"                         /* the program's page tables */
  " mov %rdx, %cr4\n"                         /* no global pages: everything old leaves the TLB; SMEP, SMAP, UMIP */
  " lgdt b_new(%rip)\n lidt b_new+16(%rip)\n" /* the box's segments and gates */
  " mov $0x28, %eax\n ltr %ax\n"              /* its TSS: the stack for traps, no ports */
  " xor %eax, %eax\n lldt %ax\n"              /* no local segments */
  " mov $0x1b, %eax\n mov %eax, %ds\n mov %eax, %es\n mov %eax, %fs\n mov %eax, %gs\n"      /* data segments of ring 3 */
  " push %rax\n mov $0x8C000000, %eax\n push %rax\n"      /* for iretq: stack segment and stack: the end of work */
  " push $0x202\n push $0x23\n mov $0x80000000, %eax\n push %rax\n"  /* flags: interrupts on, IOPL 0; code segment of ring 3; the first instruction */
  " mov $7, %eax\n xor %edx, %edx\n xrstor b_x(%rip)\n"      /* x87, SSE and AVX registers as after a reset */
  " mov %r9, %rsi\n mov $0x81000000, %edi\n mov $0x88000000, %edx\n mov $0x82000000, %r8d\n mov $0x801ffff0, %r15d\n mov $0x8C000000, %eax\n"      /* the registers with a meaning */
  " xor %ebx, %ebx\n xor %ecx, %ecx\n xor %ebp, %ebp\n xor %r9d, %r9d\n xor %r10d, %r10d\n xor %r11d, %r11d\n xor %r12d, %r12d\n xor %r13d, %r13d\n xor %r14d, %r14d\n"      /* the others */
  " iretq\n"                                  /* to ring 3 */
  "b_trap:\n"                                 /* every trap and interrupt comes here, with number and error code on the stack */
  " mov %rdi, b_got+24(%rip)\n mov %rsi, b_got+32(%rip)\n"      /* status and length */
  " popq b_got(%rip)\n popq b_got+8(%rip)\n popq b_got+40(%rip)\n popq b_got+16(%rip)\n"      /* number, error code, address, code segment */
  " cld\n mov $7, %eax\n xor %edx, %edx\n xrstor b_x(%rip)\n"      /* the program may have changed how numbers are rounded */
  " mov b_cr4(%rip), %rax\n mov %rax, %cr4\n mov b_cr3(%rip), %rax\n mov %rax, %cr3\n"      /* our switches and page tables */
  " lgdt b_gdt(%rip)\n lidt b_idt(%rip)\n"    /* our segments and gates */
  " mov b_ss(%rip), %eax\n mov %eax, %ds\n mov %eax, %es\n mov %eax, %fs\n mov %eax, %gs\n"
  " mov b_sp(%rip), %rsp\n mov %rsp, %rcx\n"  /* our stack */
  " push %rax\n push %rcx\n push $2\n pushq b_cs(%rip)\n lea 1f(%rip), %rax\n push %rax\n iretq\n"      /* our code segment; iretq also lets the next NMI through */
  "1: popfq\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rsi\n pop %rdi\n pop %rbp\n pop %rbx\n ret\n"
  ".balign 16\nb_stubs:\n.set n, 0\n.rept 256\n .if n == 8 || (n >= 10 && n <= 14) || n == 17 || n == 21 || n == 29 || n == 30\n .else\n push $0\n .endif\n"      /* 16 bytes for each number: an error code if the processor gives none */
  " push $n\n jmp b_trap\n .balign 16\n.set n, n + 1\n.endr\n"
  ".balign 64\nb_x: .fill 24, 1, 0\n .long 0x1f80\n .fill 804, 1, 0\n"      /* for xrstor: everything as after a reset, MXCSR at its default */
  "b_sp: .quad 0\nb_cr3: .quad 0\nb_cr4: .quad 0\nb_cs: .quad 0\nb_ss: .quad 0\nb_gdt: .quad 0, 0\nb_idt: .quad 0, 0\nb_new: .quad 0, 0, 0, 0\nb_got: .quad 0, 0, 0, 0, 0, 0\nb1:\n");
static struct { u8 *boss, *code, *in, *out, *work; u64 cr4, tsc; u32 tick; int x2; } box;
static u64 rdmsr(u32 r) { u32 a, d; __asm__ volatile("rdmsr" : "=a"(a), "=d"(d) : "c"(r)); return (u64)d << 32 | a; }
static void wrmsr(u32 r, u64 x) { __asm__ volatile("wrmsr" : : "c"(r), "a"((u32)x), "d"((u32)(x >> 32))); }
static u64 tsc(void) { u32 a, d; __asm__ volatile("lfence\n rdtsc" : "=a"(a), "=d"(d)); return (u64)d << 32 | a; }
static void zero(u8 *p, u64 n) { u64 k = n / 8; MUST(n % 8 == 0); __asm__ volatile("rep stosq" : "+D"(p), "+c"(k) : "a"(0ULL) : "memory"); }
static u32 apic(u32 r) { return box.x2 ? rdmsr(0x800 + r / 16) : R32((rdmsr(0x1B) & 0xffffff000) + r); }
static void apicw(u32 r, u32 x) { if (box.x2) wrmsr(0x800 + r / 16, x); else R32((rdmsr(0x1B) & 0xffffff000) + r) = x; }
static void box_memory(void) {      /* while the firmware is there: memory, and how fast the clock is */
  box.boss = (u8 *)(take(1024, 0x7fffffff) + 2 * MB - 1 & ~(2ULL * MB - 1)); box.code = (u8 *)(take((11 + WORK) * 512, ~0ULL) + 2 * MB - 1 & ~(2ULL * MB - 1));
  box.in = box.code + 2 * MB; box.out = box.in + 2 * MB; box.work = box.out + 16 * MB;
  u64 t = tsc(); MUST(BOOTFN(248, u64)(50000) == 0); box.tsc = (tsc() - t) / 50; MUST(box.tsc > 1000);      /* Stall, 50 ms */
}
static void box_start(void) {
  u32 a = 0x80000001, b, c, d; __asm__("cpuid" : "+a"(a), "=b"(b), "=c"(c), "=d"(d)); MUST(d >> 20 & 1);      /* pages can be not executable */
  a = 7; c = 0; __asm__("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
  u64 cr0, cr4; __asm__("mov %%cr0, %0\n mov %%cr4, %1" : "=r"(cr0), "=r"(cr4)); MUST(!(cr4 >> 17 & 1)); __asm__("mov %0, %%cr0" : : "r"(cr0 & ~12ULL | 0x10022));      /* no PCID; pages that are not writable are so for ring 0, too; no trap at the first x87 or SSE instruction */
  box.cr4 = cr4 & 64 | 1 << 2 | 1 << 5 | 1 << 9 | 1 << 10 | 1 << 18 | (c >> 2 & 1) << 11 | (b >> 7 & 1) << 20 | (b >> 20 & 1) << 21;      /* machine checks as they are; no rdtsc in ring 3, PAE, SSE, XSAVE; UMIP, SMEP, SMAP if the processor has them */
  wrmsr(0xC0000080, rdmsr(0xC0000080) & ~1ULL | 1 << 11); wrmsr(0x174, 0);      /* EFER: no syscall, pages can be not executable; no sysenter */
  u8 *s = box.boss; u64 at = (u64)s; memset(s, 0, STACK + 4096); MUST(b1 - b0 < SEGS); memcpy(s, b0, b1 - b0);
  u64 *g = (u64 *)(s + SEGS), t = at + TSS; g[1] = 0x00af9a000000ffff; g[2] = 0x00cf92000000ffff; g[3] = 0x00cff2000000ffff; g[4] = 0x00affa000000ffff;      /* code and data of ring 0, data and code of ring 3 */
  *(u64 *)(s + TSS + 4) = at + STACK + 4096; *(u16 *)(s + TSS + 102) = 104;      /* the stack for traps; no list of ports, so no port is allowed */
  for (int i = 0; i < 256; i++) { u64 f = at + (b_stubs - b0) + 16 * i, *e = (u64 *)(s + GATES) + 2 * i; e[0] = f & 0xffff | 8 << 16 | (i == 0x80 ? 0xEEULL : 0x8EULL) << 40 | (f >> 16 & 0xffff) << 48; e[1] = f >> 32; }      /* interrupts off on entry; only 0x80 may be called from ring 3 */
  u8 *n = s + (b_new - b0); *(u16 *)n = 7 * 8 - 1; *(u64 *)(n + 2) = at + SEGS; *(u16 *)(n + 16) = 4095; *(u64 *)(n + 18) = at + GATES;
  outb(0x21, 0xff); outb(0xA1, 0xff);      /* no interrupts from the old controllers */
  MUST(rdmsr(0x1B) >> 11 & 1); box.x2 = rdmsr(0x1B) >> 10 & 1; apicw(0xF0, 0x1ff); apicw(0x80, 0); apicw(0x320, 0x10000); apicw(0x350, 0x10000); apicw(0x370, 0x10000); apicw(0x3E0, 3);      /* on; timer, old controllers and errors masked; the clock divided by 16 */
  apicw(0x380, ~0u); for (u64 t = tsc(); tsc() - t < 10 * box.tsc;); u32 k = ~0u - apic(0x390); apicw(0x380, 0); box.tick = k / 10; MUST(box.tick > 10 && box.tick < ~0u / BOXMS);
  hex("BOX ", (u8 *)&at, 8);
}
static u64 *go(u64 n, u32 time) {      /* -> number, error code, code segment, status, length, address */
  u8 *s = box.boss, *p = DIN; u64 a[6] = {(u64)s + TABLES, (u64)s, (u64)box.code, (u64)box.in, (u64)box.out, (u64)box.work}, *g = (u64 *)(s + SEGS), t = (u64)s + TSS, *got = (u64 *)(s + (b_got - b0));
  for (int i = 0; i < 6; i++) for (int j = 0; j < 8; j++) *p++ = a[i] >> 56 - 8 * j;
  *p++ = WORK >> 8; *p++ = WORK; MUST(NANO(boxtables, 50) == 16384); memcpy(s + TABLES, DOUT, 16384);
  g[5] = 103 | (t & 0xffffff) << 16 | 0x89ULL << 40 | (t >> 24 & 0xff) << 56; g[6] = t >> 32;      /* the TSS, not busy */
  apicw(0x320, 0x20); apicw(0x380, time); ((u64 (E *)(u64, u64, u64, u64))s)((u64)s + TABLES, box.cr4, (u64)s + STACK + 4096, n); apicw(0x320, 0x10000); apicw(0x380, 0);
  if (got[0] >= 32 && got[0] != 128) apicw(0xB0, 0);      /* an interrupt has been dealt with */
  return got;
}
static int waiting(void) { u32 r = 0; for (int i = 0; i < 8; i++) r |= apic(0x200 + 16 * i); return r != 0; }
static int box_run(int argc, char **argv, const char *from, int piped, int show) {
  static const char *why[] = {0, "a status above 255 or a length above 15 MiB", "time is over", "it read what it may not read", "it wrote what it may not write", "it jumped where there is no code", "a forbidden instruction or address", "no such instruction", "a division", "another trap"};
  u64 n = 0, k, *g;
  for (int i = 0; waiting(); i++) { MUST(i < 256); box.code[0] = 0xEB; box.code[1] = 0xFE; go(0, 0); }      /* an interrupt that came too late for the last program: a program that does nothing takes it */
  zero(box.code, (11 + WORK - 1) * 2ULL * MB);
  if (argc < 2) return say("box FILE WORDS [< FILE]\n"), -1;
  if (!load(argv[1], box.code, STUB, &k)) return say(argv[1]), say(": cannot read, or too long\n"), -1;
  box.code[STUB] = 0xCD; box.code[STUB + 1] = 0x80;
  for (int i = 2; i < argc; i++) { char *a = argv[i]; do box.in[n++] = *a; while (*a++); }
  if (from) { if (!load(from, box.in + n, IN + 1 - n, &k)) return say(from), say(": cannot read, or over 1 MiB\n"), -1; n += k; }
  else if (piped) { if (n + lastn > IN) return say("input over 1 MiB\n"), -1; memcpy(box.in + n, last, lastn); n += lastn; }
  g = go(n, box.tick * BOXMS); u64 a[6] = {g[0], g[1], g[2], g[3], g[4], OUT}; for (int i = 0; i < 48; i++) DIN[i] = a[i / 8] >> 56 - i % 8 * 8;
  k = NANO(boxend, 48); MUST(k == (DOUT[0] ? 6 : 2)); if (!DOUT[0]) { MUST(DOUT[1] >= 1 && DOUT[1] <= 9); return say("the box stopped the program: "), say(why[DOUT[1]]), ch(10), -1; }
  int rc = DOUT[1]; k = big(DOUT + 2); MUST(k <= OUT);
  if (show) for (u64 i = 0; i < k; i++) ch(box.out[i]); else { if (k > IN) return say("output over 1 MiB in a pipe\n"), -1; memcpy(last, box.out, k); lastn = k; }
  return rc;
}
