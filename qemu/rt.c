// SPDX-License-Identifier: GPL-2.0-only
// Not a port: what Lean's C output needs from a runtime, without an operating system. Unproved.
// One hart, no threads. Numbers of 2^63 and more, long closures and everything else that is missing stop the machine.
#include <lean/lean.h>
#include "machine.h"

// Memory: blocks of 2^k bytes, one free list for each k. A block's first word is k.
enum { MAXK = 24 };
extern char heap_start[], heap_end[];
static char *heap_next = heap_start;
static void *free_list[MAXK];
uint64_t heap_used(void) { return heap_next - heap_start; }

// Lean writes its size word at the start of the block: put k two words before the object's memory (16-byte aligned).
void *malloc(size_t n) {
    unsigned k = 5;
    while ((1ul << k) < n + 16) k++;
    if (k >= MAXK) stop("rt: block too large");
    char *p = free_list[k];
    if (p) free_list[k] = *(void **)(p + 16);
    else {
        p = heap_next;
        heap_next += 1ul << k;
        if (heap_next > heap_end) stop("rt: out of memory");
        *(size_t *)p = k;
    }
    return p + 16;
}
void free(void *q) {
    char *p = (char *)q - 16;
    size_t k = *(size_t *)p;
    if (k < 5 || k >= MAXK) stop("rt: free of a bad block");
    *(void **)q = free_list[k];
    free_list[k] = p;
}
void free_sized(void *q, size_t n) { (void)n; free(q); }
void *memcpy(void *d, const void *s, size_t n) { char *a = d; const char *b = s; while (n--) *a++ = *b++; return d; }
void *memset(void *d, int c, size_t n) { char *a = d; while (n--) *a++ = (char)c; return d; }

lean_object *lean_alloc_object(size_t n) { return lean_alloc_small_object((unsigned)n); }
void lean_free_object(lean_object *o) { lean_free_small_object(o); }

void lean_dec_ref_cold(lean_object *o) {
    if (o->m_rc != 1) stop("rt: reference count");
    unsigned tag = lean_ptr_tag(o);
    if (tag <= LeanMaxCtorTag)
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) lean_dec(lean_ctor_get(o, i));
    else if (tag == LeanClosure)
        for (unsigned i = 0; i < lean_closure_num_fixed(o); i++) lean_dec(lean_closure_get(o, i));
    else if (tag == LeanArray)
        for (size_t i = 0; i < lean_array_size(o); i++) lean_dec(lean_array_get_core(o, i));
    else if (tag != LeanScalarArray && tag != LeanString) stop("rt: object of another kind");
    lean_free_object(o);
}
// Constants: count 0, which Lean's code never changes. It relies on that: it does not count references to them.
void lean_mark_persistent(lean_object *o) {
    if (lean_is_scalar(o) || o->m_rc == 0) return;
    o->m_rc = 0;
    unsigned tag = lean_ptr_tag(o);
    if (tag <= LeanMaxCtorTag)
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) lean_mark_persistent(lean_ctor_get(o, i));
    else if (tag == LeanClosure)
        for (unsigned i = 0; i < lean_closure_num_fixed(o); i++) lean_mark_persistent(lean_closure_get(o, i));
    else if (tag == LeanArray)
        for (size_t i = 0; i < lean_array_size(o); i++) lean_mark_persistent(lean_array_get_core(o, i));
    else if (tag != LeanScalarArray && tag != LeanString) stop("rt: constant of another kind");
}

// Constants that are made when first used.
lean_object *lean_obj_once_cold(lean_object **loc, lean_once_cell_t *tok, lean_object *(*init)(void)) {
    *loc = init(); lean_mark_persistent(*loc); tok->state = 1; return *loc;
}
uint64_t lean_uint64_once_cold(uint64_t *loc, lean_once_cell_t *tok, uint64_t (*init)(void)) {
    *loc = init(); tok->state = 1; return *loc;
}

// Closures. The arguments are owned, and so is the closure.
typedef lean_object *O;
static O call(void *f, unsigned n, O *a) {
#define F(...) ((O(*)(__VA_ARGS__))f)
    switch (n) {
    case 1: return F(O)(a[0]);
    case 2: return F(O,O)(a[0],a[1]);
    case 3: return F(O,O,O)(a[0],a[1],a[2]);
    case 4: return F(O,O,O,O)(a[0],a[1],a[2],a[3]);
    case 5: return F(O,O,O,O,O)(a[0],a[1],a[2],a[3],a[4]);
    case 6: return F(O,O,O,O,O,O)(a[0],a[1],a[2],a[3],a[4],a[5]);
    case 7: return F(O,O,O,O,O,O,O)(a[0],a[1],a[2],a[3],a[4],a[5],a[6]);
    case 8: return F(O,O,O,O,O,O,O,O)(a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7]);
    }
    stop("rt: function with more than 8 arguments");
}
static O apply(O f, unsigned n, O *a) {
    unsigned fixed = lean_closure_num_fixed(f), arity = lean_closure_arity(f), take = arity - fixed;
    if (fixed + n < arity) {
        O r = lean_alloc_closure(lean_closure_fun(f), arity, fixed + n);
        for (unsigned i = 0; i < fixed; i++) { O x = lean_closure_get(f, i); lean_inc(x); lean_closure_set(r, i, x); }
        for (unsigned i = 0; i < n; i++) lean_closure_set(r, fixed + i, a[i]);
        lean_dec_ref(f);
        return r;
    }
    O all[8];
    if (arity > 8) stop("rt: closure with more than 8 arguments");
    for (unsigned i = 0; i < fixed; i++) { all[i] = lean_closure_get(f, i); lean_inc(all[i]); }
    for (unsigned i = 0; i < take; i++) all[fixed + i] = a[i];
    void *fun = lean_closure_fun(f);
    lean_dec_ref(f);
    O r = call(fun, arity, all);
    return n == take ? r : apply(r, n - take, a + take);
}
O lean_apply_1(O f, O a) { return apply(f, 1, (O[]){a}); }
O lean_apply_2(O f, O a, O b) { return apply(f, 2, (O[]){a,b}); }
O lean_apply_3(O f, O a, O b, O c) { return apply(f, 3, (O[]){a,b,c}); }
O lean_apply_4(O f, O a, O b, O c, O d) { return apply(f, 4, (O[]){a,b,c,d}); }
O lean_apply_5(O f, O a, O b, O c, O d, O e) { return apply(f, 5, (O[]){a,b,c,d,e}); }
O lean_apply_6(O f, O a, O b, O c, O d, O e, O g) { return apply(f, 6, (O[]){a,b,c,d,e,g}); }

// Arrays
static O array_copy(O a, size_t capacity) {
    size_t n = lean_array_size(a);
    O r = lean_alloc_array(n, capacity);
    for (size_t i = 0; i < n; i++) { O x = lean_array_get_core(a, i); lean_inc(x); lean_array_set_core(r, i, x); }
    lean_dec(a);
    return r;
}
O lean_copy_expand_array_nonlinear(O a, bool expand) {
    size_t c = lean_array_capacity(a);
    return array_copy(a, expand ? 2 * c + 4 : c);
}
O lean_array_push(O a, O x) {
    size_t n = lean_array_size(a);
    if (!lean_is_exclusive(a) || n == lean_array_capacity(a)) a = array_copy(a, 2 * n + 4);
    lean_array_set_core(a, n, x);
    lean_array_set_size(a, n + 1);
    return a;
}
O lean_mk_array(O n, O x) {
    size_t k = lean_unbox(n);
    O r = lean_alloc_array(k, k);
    for (size_t i = 0; i < k; i++) { lean_inc(x); lean_array_set_core(r, i, x); }
    lean_dec(x);
    return r;
}

// Numbers: only small ones.
O lean_nat_pow(O a, O b) {
    if (!lean_is_scalar(a) || !lean_is_scalar(b)) stop("rt: big number");
    O r = lean_box(1);
    for (size_t i = lean_unbox(b); i > 0; i--) r = lean_nat_mul(r, a);
    return r;
}
O init_nothing(uint8_t builtin) { (void)builtin; return lean_io_result_mk_ok(lean_box(0)); }
void lean_initialize_runtime_module(void) {}
void lean_inc_heartbeat(void) {}
O lean_array_to_list(O a) {
    O r = lean_box(0);
    for (size_t i = lean_array_size(a); i > 0; i--) {
        O c = lean_alloc_ctor(1, 2, 0), x = lean_array_get_core(a, i - 1);
        lean_inc(x);
        lean_ctor_set(c, 0, x); lean_ctor_set(c, 1, r);
        r = c;
    }
    lean_dec(a);
    return r;
}
