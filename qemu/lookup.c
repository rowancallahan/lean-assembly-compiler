// SPDX-License-Identifier: GPL-2.0-only
// Not a port: calls the code that nano made from Bytes/Lookup.lean, on each case, without operating system. Unproved.
#include "print.h"

enum { SIZE = 16 + 32 + 32 * 32, WORK = 32 << 20 };
extern uint8_t heap_start[];   // work memory: 16 MiB are not enough, the program's one output buffer takes that much
extern const uint8_t code[], cases[], cases_end[];
static uint8_t out[4096];
uint64_t regs[35];
void ktrap(uint64_t cause) { (void)cause; stop("no user mode here"); }

// nano's convention: a0 input, a1 its length, a2 work base, a3 output, sp = work top; back: a0 status, a1 output length
static uint64_t call(const uint8_t *in, uint64_t *length) {
    register uint64_t a0 __asm__("a0") = (uint64_t)in, a1 __asm__("a1") = SIZE;
    register uint64_t a2 __asm__("a2") = (uint64_t)heap_start, a3 __asm__("a3") = (uint64_t)out;
    __asm__ volatile("mv s1, sp\n mv sp, %[top]\n jalr ra, %[code], 0\n mv sp, s1"
        : "+r"(a0), "+r"(a1), "+r"(a2), "+r"(a3) : [top] "r"((uint64_t)heap_start + WORK), [code] "r"(code)
        : "ra", "s1", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a4", "a5", "a6", "a7", "memory");
    *length = a1;
    return a0;
}

void kmain(void) {
    uint64_t n = 0, sum = 0;
    for (const uint8_t *c = cases; c < cases_end; c += SIZE, n++) {
        uint64_t length, start = instret();
        if (call(c, &length) != 0 || length != 32) stop("lookup: status or length");
        sum += instret() - start;
        for (int i = 0; i < 4; i++) { if (i) put(' '); hex(((uint64_t *)out)[i]); }
        put('\n');
    }
    puts_("# lookups "); number(n, 10); puts_(", instructions per lookup "); number(sum / n, 10); put('\n');
    off(0x5555);
}
