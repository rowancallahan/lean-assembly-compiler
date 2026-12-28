// SPDX-License-Identifier: GPL-2.0-only
// Not a port: between the trap entry and the Lean functions of SEL4/Entry.lean; prints the simulator's trace. Unproved.
#include <lean/lean.h>
#include "machine.h"

#ifndef ENTRIES
#define ENTRIES 60
#endif
enum { NREGS = 35, A0 = 15, T0 = 23, NEXTIP = 34 };
uint64_t regs[NREGS];

lean_object *initialize_sel4slice_SEL4_Entry(uint8_t builtin);
lean_object *sel4_start(uint64_t system);
lean_object *sel4_entry(lean_object *s, uint64_t kind, uint64_t w, lean_object *regs);
uint64_t sel4_current(lean_object *s);
lean_object *sel4_registers(lean_object *s);

static lean_object *state;
static uint64_t entries, instructions, heap_after_first;

static void put(char c) { *(volatile uint8_t *)0x10000000 = (uint8_t)c; }
static void puts_(const char *s) { while (*s) put(*s++); }
static void number(uint64_t w, unsigned base) {
    char b[21]; int i = 20; b[20] = 0;
    do { b[--i] = "0123456789abcdef"[w % base]; w /= base; } while (w);
    puts_(b + i);
}
static void hex(uint64_t w) { puts_("0x"); number(w, 16); }
static _Noreturn void off(uint32_t code) { *(volatile uint32_t *)0x100000 = code; for (;;); }
_Noreturn void stop(const char *text) { puts_("STOP "); puts_(text); put('\n'); off(0x13333); }
_Noreturn void lean_internal_panic_out_of_memory(void) { stop("rt: out of memory"); }
_Noreturn void lean_internal_panic_overflow(void) { stop("rt: overflow"); }
_Noreturn void lean_internal_panic_rc_overflow(void) { stop("rt: rc overflow"); }
_Noreturn void lean_internal_panic_unreachable(void) { stop("rt: unreachable"); }
_Noreturn void kdead(uint64_t cause, uint64_t pc, uint64_t value) {
    puts_("kernel trap "); hex(cause); put(' '); hex(pc); put(' '); hex(value); put('\n');
    stop("trap in the kernel");
}

// Except String KernelState
static void accept(lean_object *r) {
    if (lean_ptr_tag(r) == 0) stop(lean_string_cstr(lean_ctor_get(r, 0)));
    state = lean_ctor_get(r, 1);
    lean_inc(state);
    lean_dec(r);
    lean_inc(state);
    lean_object *a = sel4_registers(state);
    if (lean_array_size(a) != NREGS) stop("glue: registers");
    for (int i = 0; i < NREGS; i++) regs[i] = lean_unbox_uint64(lean_array_get_core(a, i));
    lean_dec(a);
}
static uint64_t current(void) { lean_inc(state); return sel4_current(state); }
static void thread_line(void) {
    hex(current());
    puts_(" pc="); hex(regs[NEXTIP]);
    for (int i = 0; i < 6; i++) { puts_(" a"); put('0' + i); put('='); hex(regs[A0 + i]); }
    puts_(" t0="); hex(regs[T0]); put('\n');
}
static uint64_t instret(void) { uint64_t n; asm volatile("csrr %0, minstret" : "=r"(n)); return n; }

static void set_timer(void) {
    *(volatile uint64_t *)0x02004000 = *(volatile uint64_t *)0x0200bff8 + 10000;  // 1 ms
}

void kmain(void) {
    lean_dec(initialize_sel4slice_SEL4_Entry(1));
    accept(sel4_start(SYSTEM));
    puts_("boot -> "); thread_line();
    if (SYSTEM == 1) { set_timer(); asm volatile("csrw mie, %0" :: "r"(1ul << 7)); }
}

static void end(void) {
    // statistics; not part of the trace
    puts_("# entries "); number(entries, 10);
    puts_(", instructions per entry "); number(instructions / entries, 10);
    puts_(", heap after the first entry "); number(heap_after_first, 10);
    puts_(", at the end "); number(heap_used(), 10); put('\n');
    off(0x5555);
}

void ktrap(uint64_t cause) {
    uint64_t kind, w = regs[A0 + 7];
    if (cause == 8) {                                  // ecall
        kind = 0;
        regs[NEXTIP] += 4;
        if (w == (uint64_t)-9) { puts_("U "); hex(regs[A0]); put('\n'); return; }   // SysDebugPutChar
    } else if (cause == (1ul << 63 | 7)) { kind = 1; w = 0; set_timer(); }
    else { kind = 2; w = cause; }
    if (SYSTEM == 1) {                                 // for the simulator's replay
        puts_("R "); number(kind, 10); put(' '); number(w, 10);
        for (int i = 0; i < NREGS; i++) { put(' '); number(regs[i], 10); }
        put('\n');
    }
    uint64_t start = instret();
    lean_object *a = lean_alloc_array(NREGS, NREGS);
    for (int i = 0; i < NREGS; i++) lean_array_set_core(a, i, lean_box_uint64(regs[i]));
    accept(sel4_entry(state, kind, w, a));
    instructions += instret() - start;
    if (entries++ == 0) heap_after_first = heap_used();
    puts_("K "); number(kind, 10); put(' '); hex(w); puts_(" -> "); thread_line();
    if (current() == 0x10000) { puts_("idle\n"); end(); }
    if (SYSTEM == 1 && entries == ENTRIES) end();
}
