/* every function that runs, and every sum, product, shift or power with a result outside 64 bits: who asked for it */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <sys/syscall.h>
#define NI __attribute__((no_instrument_function))
#define N (1u<<20)
static void *fn[N], *big[N]; extern char __executable_start;
NI static void put(void **t, void *p) { size_t h = ((size_t)p * 0x9E3779B97F4A7C15ull) >> 44; for (;; h = (h + 1) & (N - 1)) { void *q = __atomic_load_n(&t[h], __ATOMIC_RELAXED); if (q == p) return; if (!q) { void *e = 0; if (__atomic_compare_exchange_n(&t[h], &e, p, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED) || e == p) return; } } }
NI void __cyg_profile_func_enter(void *f, void *c) { put(fn, f); }
NI void __cyg_profile_func_exit(void *f, void *c) {}
NI __attribute__((destructor)) static void out(void) { const char *o = getenv("HOOK"); if (!o) return; FILE *f = fopen(o, "w"); assert(f);
  for (unsigned i = 0; i < N; i++) { if (fn[i]) fprintf(f, "F %lx\n", (long)((char *)fn[i] - &__executable_start)); if (big[i]) fprintf(f, "B %lx\n", (long)((char *)big[i] - &__executable_start)); } assert(!fclose(f)); }
/* LeanMPZ object: header (8 bytes), then GMP's { int alloc; int size; limb *d } */
NI static lean_object *ck(lean_object *r, void *ra, int isInt) { if (!lean_is_scalar(r) && lean_is_mpz(r)) { int s = ((int *)((char *)r + 8))[1]; unsigned long *d = *(unsigned long **)((char *)r + 16); int n = s < 0 ? -s : s; if (n > 1 || (isInt && n == 1 && (d[0] >> 63) && !(s < 0 && d[0] == 1ul << 63))) put(big, ra); } return r; }
#define W2(f, i) lean_object *__real_##f(lean_object *a, lean_object *b); NI lean_object *__wrap_##f(lean_object *a, lean_object *b) { return ck(__real_##f(a, b), __builtin_return_address(0), i); }
W2(lean_nat_big_add, 0) W2(lean_nat_big_mul, 0) W2(lean_nat_shiftl, 0) W2(lean_nat_pow, 0) W2(lean_int_big_add, 1) W2(lean_int_big_sub, 1) W2(lean_int_big_mul, 1)
lean_object *__real_lean_nat_overflow_mul(size_t a, size_t b); NI lean_object *__wrap_lean_nat_overflow_mul(size_t a, size_t b) { return ck(__real_lean_nat_overflow_mul(a, b), __builtin_return_address(0), 0); }
