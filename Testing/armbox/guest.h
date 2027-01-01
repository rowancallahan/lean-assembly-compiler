/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* The box's requests, as a program makes them: x17 the request, x10.. its words, x10 the answer. */
#define CALL(n, ...) __VA_ARGS__; ldr x17, =(n); svc #0
#define END(n) CALL(93, ldr x10, =(n))
#define SAY(s, len) CALL(64, mov x10, #1; adr x11, s; mov x12, #(len))
