#include "type1.h"
#include "skiplog.h"
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAX_T1_GLYPHS 1024
#define MAX_T1_SUBRS 2048
#define MAX_T1_OPSTACK 48
#define MAX_T1_PSSTACK 32
#define MAX_T1_CALL_DEPTH 32
#define MAX_T1_CONTOURS 256
#define MAX_T1_POINTS_PER_CONTOUR 4096
#define MAX_T1_STEPS 200000

/* ---------------- eexec / charstring decryption ---------------- */
static uint8_t *t1_decrypt(const uint8_t *cipher, int len, uint16_t r, uint16_t c1, uint16_t c2, int skip, int *outlen) {
    if (len < 0) len = 0;
    uint8_t *plain = (uint8_t *)malloc((size_t)len + 1);
    if (!plain) { *outlen = 0; return NULL; }
    for (int i = 0; i < len; i++) {
        uint8_t c = cipher[i];
        uint8_t p = (uint8_t)(c ^ (r >> 8));
        r = (uint16_t)((((unsigned)c + (unsigned)r) * (unsigned)c1) + (unsigned)c2);
        plain[i] = p;
    }
    if (skip > len) skip = len;
    *outlen = len - skip;
    memmove(plain, plain + skip, (size_t)(*outlen));
    return plain;
}

/* ---------------- cleartext scanning helpers ---------------- */
static int ct_is_ws(int c) { return c==' '||c=='\t'||c=='\r'||c=='\n'; }
static size_t ct_skip_ws(const uint8_t *b, size_t n, size_t p) { while (p < n && ct_is_ws(b[p])) p++; return p; }
static size_t ct_find(const uint8_t *b, size_t n, size_t from, const char *needle) {
    size_t nl = strlen(needle);
    if (nl == 0 || from >= n) return n;
    for (size_t i = from; i + nl <= n; i++) if (memcmp(b + i, needle, nl) == 0) return i;
    return n;
}
static long ct_parse_int(const uint8_t *b, size_t n, size_t *pp) {
    size_t p = ct_skip_ws(b, n, *pp);
    int neg = 0;
    if (p < n && (b[p] == '-' || b[p] == '+')) { neg = (b[p]=='-'); p++; }
    long v = 0; int any = 0;
    while (p < n && b[p] >= '0' && b[p] <= '9') { v = v*10 + (b[p]-'0'); p++; any = 1; }
    *pp = p;
    return any ? (neg ? -v : v) : -1;
}

/* Parses the font's own built-in /Encoding array: "dup <code> /<name> put" */
static void parse_encoding(Type1Font *f, const uint8_t *b, size_t n) {
    size_t enc_start = ct_find(b, n, 0, "/Encoding");
    if (enc_start >= n) return;
    size_t eexec_at = ct_find(b, n, enc_start, "eexec");
    size_t limit = eexec_at < n ? eexec_at : n;
    size_t p = enc_start;
    for (;;) {
        size_t d = ct_find(b, limit, p, "dup ");
        if (d >= limit) break;
        p = d + 4;
        long code = ct_parse_int(b, limit, &p);
        p = ct_skip_ws(b, limit, p);
        if (code < 0 || code > 255 || p >= limit || b[p] != '/') { p = d + 4; continue; }
        p++;
        size_t ns = p;
        while (p < limit && !ct_is_ws(b[p]) && b[p] != '/') p++;
        size_t nl = p - ns;
        if (nl > 0 && nl < 64) {
            char *name = (char *)malloc(nl + 1);
            memcpy(name, b + ns, nl); name[nl] = 0;
            free(f->encoding[code]);
            f->encoding[code] = name;
        }
    }
}

/* Parses "/Subrs N array  dup <idx> <len> RD <bytes> NP ..." from the
 * decrypted private dict. RD/NP can be spelled anything (fonts define
 * their own names for these); we don't care what the token text is,
 * only that: int, int, <token>, exactly one space, then <len> raw bytes. */
static void parse_subrs(Type1Font *f, const uint8_t *b, size_t n) {
    size_t s = ct_find(b, n, 0, "/Subrs");
    if (s >= n) return;
    size_t p = s + 6;
    long count = ct_parse_int(b, n, &p);
    if (count < 0 || count > MAX_T1_SUBRS) count = MAX_T1_SUBRS;
    f->subrs = (uint8_t **)calloc((size_t)count, sizeof(uint8_t *));
    f->subr_len = (int *)calloc((size_t)count, sizeof(int));
    f->nsubrs = (int)count;
    for (int k = 0; k < count; k++) {
        size_t d = ct_find(b, n, p, "dup ");
        if (d >= n) break;
        p = d + 4;
        long idx = ct_parse_int(b, n, &p);
        long len = ct_parse_int(b, n, &p);
        if (idx < 0 || len < 0) { p = d + 4; continue; }
        /* skip one token (the RD-like operator), then exactly one space */
        p = ct_skip_ws(b, n, p);
        while (p < n && !ct_is_ws(b[p])) p++;
        if (p < n) p++; /* the single separating space */
        if (p + (size_t)len > n) break;
        if (idx >= 0 && idx < count) {
            uint8_t *copy = (uint8_t *)malloc((size_t)len);
            memcpy(copy, b + p, (size_t)len);
            f->subrs[idx] = copy;
            f->subr_len[idx] = (int)len;
        }
        p += (size_t)len;
    }
}

static void parse_charstrings(Type1Font *f, const uint8_t *b, size_t n) {
    size_t s = ct_find(b, n, 0, "/CharStrings");
    if (s >= n) { skip_note("type1-no-charstrings"); return; }
    size_t beg = ct_find(b, n, s, "begin");
    size_t p = beg < n ? beg + 5 : s;
    f->glyphs = (T1Glyph *)calloc(MAX_T1_GLYPHS, sizeof(T1Glyph));
    f->nglyphs = 0;
    for (;;) {
        p = ct_skip_ws(b, n, p);
        if (p >= n) break;
        if (p + 3 <= n && memcmp(b + p, "end", 3) == 0) break;
        if (b[p] != '/') { /* resync: look for next slash or bail at "end" */
            size_t nextslash = ct_find(b, n, p, "/");
            size_t nextend = ct_find(b, n, p, "end");
            if (nextend <= nextslash) break;
            p = nextslash;
            if (p >= n) break;
        }
        p++;
        size_t ns = p;
        while (p < n && !ct_is_ws(b[p]) && b[p] != '/' && b[p] != '{') p++;
        size_t nl = p - ns;
        long len = ct_parse_int(b, n, &p);
        if (len < 0) continue;
        p = ct_skip_ws(b, n, p);
        while (p < n && !ct_is_ws(b[p])) p++; /* the RD-like token */
        if (p < n) p++; /* single separating space */
        if (p + (size_t)len > n) break;
        if (f->nglyphs < MAX_T1_GLYPHS && nl > 0 && nl < 64) {
            T1Glyph *g = &f->glyphs[f->nglyphs++];
            g->name = (char *)malloc(nl + 1);
            memcpy(g->name, b + ns, nl); g->name[nl] = 0;
            g->data = (uint8_t *)malloc((size_t)len);
            memcpy(g->data, b + p, (size_t)len);
            g->len = (int)len;
        }
        p += (size_t)len;
    }
}

Type1Font *type1_parse(const uint8_t *data, size_t len, int length1, int length2) {
    if (!data || len == 0 || length1 < 0 || length1 > (long)len) { skip_note("type1-bad-lengths"); return NULL; }
    Type1Font *f = (Type1Font *)calloc(1, sizeof(Type1Font));
    f->font_matrix[0] = 0.001; f->font_matrix[3] = 0.001; /* default */
    parse_encoding(f, data, (size_t)length1);

    size_t eexec_at = ct_find(data, len, 0, "eexec");
    if (eexec_at >= len) { skip_note("type1-no-eexec"); type1_free(f); return NULL; }
    size_t bin_start = eexec_at + 5;
    bin_start = ct_skip_ws(data, len, bin_start);
    long avail = (long)len - (long)bin_start;
    long l2 = length2 > 0 && length2 <= avail ? length2 : avail;
    if (l2 <= 0) { skip_note("type1-empty-private"); type1_free(f); return NULL; }
    int plen = 0;
    uint8_t *priv = t1_decrypt(data + bin_start, (int)l2, 55665, 52845, 22719, 4, &plen);
    if (!priv) { skip_note("type1-eexec-failed"); type1_free(f); return NULL; }

    parse_subrs(f, priv, (size_t)plen);
    parse_charstrings(f, priv, (size_t)plen);

    /* decrypt each charstring in place (lenIV default 4; per-font override ignored for time) */
    for (int i = 0; i < f->nglyphs; i++) {
        int olen = 0;
        uint8_t *dec = t1_decrypt(f->glyphs[i].data, f->glyphs[i].len, 4330, 52845, 22719, 4, &olen);
        free(f->glyphs[i].data);
        f->glyphs[i].data = dec;
        f->glyphs[i].len = olen;
    }
    for (int i = 0; i < f->nsubrs; i++) {
        if (!f->subrs[i]) continue;
        int olen = 0;
        uint8_t *dec = t1_decrypt(f->subrs[i], f->subr_len[i], 4330, 52845, 22719, 4, &olen);
        free(f->subrs[i]);
        f->subrs[i] = dec;
        f->subr_len[i] = olen;
    }
    free(priv);
    if (f->nglyphs == 0) { skip_note("type1-no-glyphs"); type1_free(f); return NULL; }
    return f;
}

void type1_free(Type1Font *f) {
    if (!f) return;
    for (int i = 0; i < f->nglyphs; i++) { free(f->glyphs[i].name); free(f->glyphs[i].data); }
    free(f->glyphs);
    for (int i = 0; i < f->nsubrs; i++) free(f->subrs[i]);
    free(f->subrs); free(f->subr_len);
    for (int i = 0; i < 256; i++) free(f->encoding[i]);
    free(f);
}

/* ---------------- Type 1 charstring interpreter ---------------- */
typedef struct {
    Type1Font *f;
    double stack[MAX_T1_OPSTACK]; int sp;
    double ps_stack[MAX_T1_PSSTACK]; int ps_n, ps_pos;
    double x, y;
    Path *path;
    int in_flex;
    double flex[7][2];
    int nflex;
    int steps;
    int ok;
} T1VM;

static void vm_push(T1VM *vm, double v) { if (vm->sp < MAX_T1_OPSTACK) vm->stack[vm->sp++] = v; }
static void vm_clear(T1VM *vm) { vm->sp = 0; }

static void vm_moveto(T1VM *vm, double x, double y) {
    vm->x = x; vm->y = y;
    if (vm->in_flex) {
        if (vm->nflex < 7) { vm->flex[vm->nflex][0] = x; vm->flex[vm->nflex][1] = y; vm->nflex++; }
        return;
    }
    path_move(vm->path, (float)x, (float)y);
}
static void vm_lineto(T1VM *vm, double x, double y) {
    vm->x = x; vm->y = y;
    path_line(vm->path, (float)x, (float)y);
}
static void vm_curveto(T1VM *vm, double x1,double y1,double x2,double y2,double x3,double y3) {
    path_cubic(vm->path, (float)x1, (float)y1, (float)x2, (float)y2, (float)x3, (float)y3);
    vm->x = x3; vm->y = y3;
}

static void run_charstring(T1VM *vm, const uint8_t *cs, int len, int depth);

static void do_callothersubr(T1VM *vm) {
    if (vm->sp < 2) { vm->sp = 0; return; }
    int othersubr = (int)vm->stack[--vm->sp];
    int nargs = (int)vm->stack[--vm->sp];
    if (nargs < 0) nargs = 0;
    if (nargs > vm->sp) nargs = vm->sp;
    if (othersubr == 1) { /* flex start */
        vm->in_flex = 1;
        vm->nflex = 0;
        vm->sp -= nargs;
    } else if (othersubr == 0) { /* flex end: 3 args (flex height, x, y) */
        vm->sp -= nargs;
        vm->in_flex = 0;
        if (vm->nflex == 7) {
            for (int k = 1; k < 7; k += 3)
                vm_curveto(vm, vm->flex[k][0], vm->flex[k][1], vm->flex[k+1][0], vm->flex[k+1][1],
                           vm->flex[k+2][0], vm->flex[k+2][1]);
        }
        vm->ps_n = 2; vm->ps_pos = 0;
        vm->ps_stack[0] = vm->x; vm->ps_stack[1] = vm->y;
    } else if (othersubr == 3) { /* hint replacement: 1 arg, the subr# to call */
        double v = vm->sp > 0 ? vm->stack[vm->sp - 1] : 3;
        vm->sp -= nargs;
        vm->ps_n = 1; vm->ps_pos = 0;
        vm->ps_stack[0] = v;
    } else { /* unknown: pass args through unchanged */
        int n = nargs; if (n > MAX_T1_PSSTACK) n = MAX_T1_PSSTACK;
        for (int i = 0; i < n; i++) vm->ps_stack[i] = vm->stack[vm->sp - nargs + i];
        vm->ps_n = n; vm->ps_pos = 0;
        vm->sp -= nargs;
    }
}

static void run_charstring(T1VM *vm, const uint8_t *cs, int len, int depth) {
    if (depth > MAX_T1_CALL_DEPTH || !vm->ok) return;
    int p = 0;
    while (p < len) {
        if (++vm->steps > MAX_T1_STEPS) { vm->ok = 0; return; }
        int v = cs[p++];
        if (v >= 32) {
            int num;
            if (v <= 246) num = v - 139;
            else if (v <= 250) { if (p>=len) break; num = (v-247)*256 + cs[p++] + 108; }
            else if (v <= 254) { if (p>=len) break; num = -((v-251)*256) - cs[p++] - 108; }
            else {
                if (p + 4 > len) break;
                int32_t iv = (int32_t)((uint32_t)cs[p]<<24 | (uint32_t)cs[p+1]<<16 | (uint32_t)cs[p+2]<<8 | (uint32_t)cs[p+3]);
                p += 4; num = iv;
            }
            vm_push(vm, num);
            continue;
        }
        switch (v) {
            case 1: /* hstem */ case 3: /* vstem */ vm_clear(vm); break;
            case 4: /* vmoveto */
                if (vm->sp >= 1) vm_moveto(vm, vm->x, vm->y + vm->stack[vm->sp-1]);
                vm_clear(vm); break;
            case 5: /* rlineto */
                if (vm->sp >= 2) vm_lineto(vm, vm->x + vm->stack[vm->sp-2], vm->y + vm->stack[vm->sp-1]);
                vm_clear(vm); break;
            case 6: /* hlineto */
                if (vm->sp >= 1) vm_lineto(vm, vm->x + vm->stack[vm->sp-1], vm->y);
                vm_clear(vm); break;
            case 7: /* vlineto */
                if (vm->sp >= 1) vm_lineto(vm, vm->x, vm->y + vm->stack[vm->sp-1]);
                vm_clear(vm); break;
            case 8: /* rrcurveto */
                if (vm->sp >= 6) {
                    double x0=vm->x,y0=vm->y;
                    double x1=x0+vm->stack[vm->sp-6], y1=y0+vm->stack[vm->sp-5];
                    double x2=x1+vm->stack[vm->sp-4], y2=y1+vm->stack[vm->sp-3];
                    double x3=x2+vm->stack[vm->sp-2], y3=y2+vm->stack[vm->sp-1];
                    vm_curveto(vm, x1,y1,x2,y2,x3,y3);
                }
                vm_clear(vm); break;
            case 9: /* closepath */ path_close(vm->path); vm_clear(vm); break;
            case 10: { /* callsubr */
                if (vm->sp >= 1) {
                    int idx = (int)vm->stack[--vm->sp];
                    if (idx >= 0 && idx < vm->f->nsubrs && vm->f->subrs[idx])
                        run_charstring(vm, vm->f->subrs[idx], vm->f->subr_len[idx], depth + 1);
                }
                break;
            }
            case 11: /* return */ return;
            case 13: /* hsbw: sbx wx hsbw */
                if (vm->sp >= 2) { vm->x = vm->stack[vm->sp-2]; vm->y = 0; }
                vm_clear(vm); break;
            case 14: /* endchar */ vm_clear(vm); return;
            case 21: /* rmoveto */
                if (vm->sp >= 2) vm_moveto(vm, vm->x + vm->stack[vm->sp-2], vm->y + vm->stack[vm->sp-1]);
                vm_clear(vm); break;
            case 22: /* hmoveto */
                if (vm->sp >= 1) vm_moveto(vm, vm->x + vm->stack[vm->sp-1], vm->y);
                vm_clear(vm); break;
            case 30: /* vhcurveto: dy1 dx2 dy2 dx3 */
                if (vm->sp >= 4) {
                    double x0=vm->x,y0=vm->y;
                    double x1=x0, y1=y0+vm->stack[vm->sp-4];
                    double x2=x1+vm->stack[vm->sp-3], y2=y1+vm->stack[vm->sp-2];
                    double x3=x2+vm->stack[vm->sp-1], y3=y2;
                    vm_curveto(vm, x1,y1,x2,y2,x3,y3);
                }
                vm_clear(vm); break;
            case 31: /* hvcurveto: dx1 dx2 dy2 dy3 */
                if (vm->sp >= 4) {
                    double x0=vm->x,y0=vm->y;
                    double x1=x0+vm->stack[vm->sp-4], y1=y0;
                    double x2=x1+vm->stack[vm->sp-3], y2=y1+vm->stack[vm->sp-2];
                    double x3=x2, y3=y2+vm->stack[vm->sp-1];
                    vm_curveto(vm, x1,y1,x2,y2,x3,y3);
                }
                vm_clear(vm); break;
            case 12: { /* escape */
                if (p >= len) return;
                int v2 = cs[p++];
                switch (v2) {
                    case 0: case 1: case 2: vm_clear(vm); break; /* dotsection, vstem3, hstem3 */
                    case 6: /* seac */ skip_note("type1-seac"); vm_clear(vm); return;
                    case 7: /* sbw: sbx sby wx wy */
                        if (vm->sp >= 4) { vm->x = vm->stack[vm->sp-4]; vm->y = vm->stack[vm->sp-3]; }
                        vm_clear(vm); break;
                    case 12: /* div */
                        if (vm->sp >= 2) { double b2=vm->stack[--vm->sp], a2=vm->stack[--vm->sp]; vm_push(vm, b2!=0?a2/b2:0); }
                        break;
                    case 16: /* callothersubr */ do_callothersubr(vm); break;
                    case 17: /* pop */
                        if (vm->ps_pos < vm->ps_n) vm_push(vm, vm->ps_stack[vm->ps_pos++]);
                        else vm_push(vm, 0);
                        break;
                    case 33: /* setcurrentpoint */
                        if (vm->sp >= 2) { vm->x = vm->stack[vm->sp-2]; vm->y = vm->stack[vm->sp-1]; }
                        vm_clear(vm); break;
                    default: vm_clear(vm); break;
                }
                break;
            }
            default: vm_clear(vm); break;
        }
    }
}

int type1_glyph_index(const Type1Font *f, const char *name) {
    for (int i = 0; i < f->nglyphs; i++)
        if (!strcmp(f->glyphs[i].name, name)) return i;
    return -1;
}

void type1_outline(Type1Font *f, int gid, Path *path) {
    if (gid < 0 || gid >= f->nglyphs || !f->glyphs[gid].data) return;
    T1VM vm; memset(&vm, 0, sizeof(vm));
    vm.f = f; vm.ok = 1; vm.path = path;
    run_charstring(&vm, f->glyphs[gid].data, f->glyphs[gid].len, 0);
    path_close(path);
}
