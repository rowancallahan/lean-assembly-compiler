// SPDX-License-Identifier: GPL-2.0-only
// Serial port and power switch of the QEMU machine "virt".
#pragma once
#include <stdint.h>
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
_Noreturn void kdead(uint64_t cause, uint64_t pc, uint64_t value) {
    puts_("kernel trap "); hex(cause); put(' '); hex(pc); put(' '); hex(value); put('\n');
    stop("trap in the kernel");
}
static uint64_t instret(void) { uint64_t n; __asm__ volatile("csrr %0, minstret" : "=r"(n)); return n; }
