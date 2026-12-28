// SPDX-License-Identifier: GPL-2.0-only
// Numbers of 2^63 and more: the port has none; if one appears after all, the machine stops with its place.
#include "machine.h"
#define BIG(name) void name(void) { stop("rt: big number, " #name); }
BIG(lean_nat_big_add) BIG(lean_nat_big_sub) BIG(lean_nat_big_mul) BIG(lean_nat_overflow_mul)
BIG(lean_nat_big_eq) BIG(lean_nat_big_le) BIG(lean_nat_big_lt)
BIG(lean_big_size_t_to_int) BIG(lean_big_uint64_to_nat) BIG(lean_big_usize_to_nat)
BIG(lean_uint64_of_big_nat) BIG(lean_uint8_of_big_nat)
