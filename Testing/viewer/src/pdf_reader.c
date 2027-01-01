/* pdf_reader.c -- a small PDF reader: bytes in, DrawList out.
 *
 * Supports (see Testing/viewer/README.md for the intentional limits):
 * classic xref tables and xref streams (with /Prev chains and a brute
 * force fallback scan), object streams, FlateDecode (+ PNG predictors),
 * the page tree with inherited attributes, embedded Type 1 and TrueType
 * fonts (simple, and Type0 with Identity encoding), path fill/stroke, and Image/Form
 * XObjects placed through the CTM. Anything else is skipped and noted
 * via skip_note() -- never a silent gap.
 *
 * Every safety limit the file touches is named NO_* or MAX_* below.
 * No file I/O anywhere in this file.
 */
#include "pdf_reader.h"
#include "skiplog.h"
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
#include <assert.h>

#define STBI_NO_STDIO
#include "../third_party/stb_image.h"
#include "type1.h"
#include "glyphnames.h"

/* ---------------- safety limits ---------------- */
#define MAX_OBJECTS 200000          /* distinct object numbers we'll resolve */
#define MAX_XREF_CHAIN 64           /* /Prev chain length */
#define MAX_NEST_DEPTH 64           /* object/array/dict nesting */
#define MAX_PAGE_TREE_DEPTH 64
#define MAX_PAGE_TREE_NODES 100000
#define MAX_INFLATE_BYTES (64u * 1024 * 1024)
#define MAX_CONTENT_STEPS 20000000  /* content-stream op budget */
#define MAX_OPERAND_STACK 256
#define MAX_PATH_POINTS 200000
#define MAX_GSTATE_DEPTH 64
#define MAX_FORM_DEPTH 8
#define MAX_IMAGE_DIM 8192
#define MAX_STRING_LEN (1 << 20)
#define MAX_ARENA_BYTES (256u * 1024 * 1024)

/* ---------------- arena allocator ---------------- */
typedef struct ArenaBlock {
    struct ArenaBlock *next;
    size_t used, cap;
    uint8_t data[1];
} ArenaBlock;

typedef struct {
    ArenaBlock *head;
    size_t total;
} Arena;

static void arena_init(Arena *a) { a->head = NULL; a->total = 0; }

static void *arena_alloc(Arena *a, size_t n) {
    n = (n + 15) & ~(size_t)15;
    if (a->total + n > MAX_ARENA_BYTES) return NULL;
    if (a->head && a->head->used + n <= a->head->cap) {
        void *p = a->head->data + a->head->used;
        a->head->used += n;
        a->total += n;
        return p;
    }
    size_t blk = n > 65536 ? n : 65536;
    ArenaBlock *b = (ArenaBlock *)malloc(sizeof(ArenaBlock) + blk);
    if (!b) return NULL;
    b->cap = blk;
    b->used = n;
    b->next = a->head;
    a->head = b;
    a->total += n;
    return b->data;
}

static void arena_free(Arena *a) {
    ArenaBlock *b = a->head;
    while (b) { ArenaBlock *nx = b->next; free(b); b = nx; }
    a->head = NULL;
}

/* ---------------- PDF object model ---------------- */
typedef enum { PO_NULL, PO_BOOL, PO_NUM, PO_STR, PO_NAME, PO_ARR, PO_DICT, PO_REF, PO_STREAM } PoType;

typedef struct PdfObj PdfObj;
struct PdfObj {
    PoType type;
    double num;
    int boolean;
    uint8_t *sbuf; int slen; /* PO_STR / PO_NAME */
    PdfObj **items; int n;   /* PO_ARR, and dict values (parallel to keys) */
    char **keys;             /* PO_DICT / PO_STREAM */
    int refnum, refgen;      /* PO_REF */
    const uint8_t *stream_raw; size_t stream_raw_len; /* PO_STREAM, undecoded */
};

static PdfObj g_null_obj = { PO_NULL, 0, 0, NULL, 0, NULL, 0, NULL, 0, 0, NULL, 0 };

static PdfObj *new_obj(Arena *a, PoType t) {
    PdfObj *o = (PdfObj *)arena_alloc(a, sizeof(PdfObj));
    if (!o) return &g_null_obj;
    memset(o, 0, sizeof(*o));
    o->type = t;
    return o;
}

/* ---------------- lexer helpers ---------------- */
static int is_ws(int c) { return c == 0 || c == 9 || c == 10 || c == 12 || c == 13 || c == 32; }
static int is_delim(int c) {
    return c == '(' || c == ')' || c == '<' || c == '>' || c == '[' || c == ']' ||
           c == '{' || c == '}' || c == '/' || c == '%';
}

typedef struct {
    const uint8_t *buf;
    size_t len;
} Buf;

static int at(const Buf *b, size_t p) { return (p < b->len) ? b->buf[p] : -1; }

static size_t skip_ws(const Buf *b, size_t p) {
    for (;;) {
        while (p < b->len && is_ws(b->buf[p])) p++;
        if (p < b->len && b->buf[p] == '%') {
            while (p < b->len && b->buf[p] != '\n' && b->buf[p] != '\r') p++;
            continue;
        }
        break;
    }
    return p;
}

static int match_kw(const Buf *b, size_t p, const char *kw) {
    size_t n = strlen(kw);
    if (p + n > b->len) return 0;
    if (memcmp(b->buf + p, kw, n) != 0) return 0;
    int after = at(b, p + n);
    return after == -1 || is_ws(after) || is_delim(after);
}

/* ---------------- value parser (shared by file objects and content streams) ---------------- */
static PdfObj *parse_value(Arena *a, const Buf *b, size_t *pp, int depth);

static PdfObj *parse_number(Arena *a, const Buf *b, size_t *pp) {
    size_t p = *pp;
    size_t start = p;
    if (at(b, p) == '+' || at(b, p) == '-') p++;
    while (p < b->len && ((b->buf[p] >= '0' && b->buf[p] <= '9') || b->buf[p] == '.')) p++;
    char tmp[64];
    size_t n = p - start;
    if (n >= sizeof(tmp)) n = sizeof(tmp) - 1;
    memcpy(tmp, b->buf + start, n);
    tmp[n] = 0;
    *pp = p;
    PdfObj *o = new_obj(a, PO_NUM);
    o->num = atof(tmp);
    return o;
}

static PdfObj *parse_name(Arena *a, const Buf *b, size_t *pp) {
    size_t p = *pp + 1; /* skip '/' */
    uint8_t tmp[256];
    int n = 0;
    while (p < b->len && !is_ws(b->buf[p]) && !is_delim(b->buf[p])) {
        int c = b->buf[p];
        if (c == '#' && p + 2 < b->len) {
            int h1 = b->buf[p + 1], h2 = b->buf[p + 2];
            int v1 = (h1 >= '0' && h1 <= '9') ? h1 - '0' : (h1 | 32) - 'a' + 10;
            int v2 = (h2 >= '0' && h2 <= '9') ? h2 - '0' : (h2 | 32) - 'a' + 10;
            if (v1 >= 0 && v1 < 16 && v2 >= 0 && v2 < 16) {
                c = v1 * 16 + v2;
                p += 3;
            } else { p++; }
        } else p++;
        if (n < (int)sizeof(tmp) - 1) tmp[n++] = (uint8_t)c;
    }
    *pp = p;
    PdfObj *o = new_obj(a, PO_NAME);
    o->sbuf = (uint8_t *)arena_alloc(a, (size_t)n + 1);
    if (o->sbuf) { memcpy(o->sbuf, tmp, (size_t)n); o->sbuf[n] = 0; }
    o->slen = n;
    return o;
}

static PdfObj *parse_literal_string(Arena *a, const Buf *b, size_t *pp) {
    size_t p = *pp + 1;
    int depth = 1;
    uint8_t *out = (uint8_t *)arena_alloc(a, 256);
    size_t cap = out ? 256 : 0, n = 0;
    while (p < b->len && depth > 0 && n < MAX_STRING_LEN) {
        int c = b->buf[p++];
        if (c == '\\') {
            if (p >= b->len) break;
            int e = b->buf[p++];
            switch (e) {
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                case '(': c = '('; break;
                case ')': c = ')'; break;
                case '\\': c = '\\'; break;
                case '\r': if (p < b->len && b->buf[p] == '\n') p++; continue;
                case '\n': continue;
                default:
                    if (e >= '0' && e <= '7') {
                        int v = e - '0';
                        for (int k = 0; k < 2 && p < b->len && b->buf[p] >= '0' && b->buf[p] <= '7'; k++)
                            v = v * 8 + (b->buf[p++] - '0');
                        c = v & 0xff;
                    } else c = e;
            }
        } else if (c == '(') { depth++; }
        else if (c == ')') { depth--; if (depth == 0) break; }
        if (n >= cap) {
            size_t ncap = cap ? cap * 2 : 256;
            uint8_t *no = (uint8_t *)arena_alloc(a, ncap);
            if (!no) break;
            if (out) memcpy(no, out, n);
            out = no; cap = ncap;
        }
        if (out) out[n++] = (uint8_t)c;
    }
    *pp = p;
    PdfObj *o = new_obj(a, PO_STR);
    o->sbuf = out; o->slen = (int)n;
    return o;
}

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static PdfObj *parse_hex_string(Arena *a, const Buf *b, size_t *pp) {
    size_t p = *pp + 1;
    uint8_t *out = (uint8_t *)arena_alloc(a, 256);
    size_t cap = out ? 256 : 0, n = 0;
    int hi = -1;
    while (p < b->len && b->buf[p] != '>' && n < MAX_STRING_LEN) {
        int c = b->buf[p++];
        int v = hexval(c);
        if (v < 0) continue;
        if (hi < 0) hi = v;
        else {
            int byte = hi * 16 + v; hi = -1;
            if (n >= cap) {
                size_t ncap = cap ? cap * 2 : 256;
                uint8_t *no = (uint8_t *)arena_alloc(a, ncap);
                if (!no) break;
                if (out) memcpy(no, out, n);
                out = no; cap = ncap;
            }
            if (out) out[n++] = (uint8_t)byte;
        }
    }
    if (hi >= 0 && n < cap) out[n++] = (uint8_t)(hi * 16);
    if (p < b->len && b->buf[p] == '>') p++;
    *pp = p;
    PdfObj *o = new_obj(a, PO_STR);
    o->sbuf = out; o->slen = (int)n;
    return o;
}

static PdfObj *parse_array(Arena *a, const Buf *b, size_t *pp, int depth) {
    size_t p = *pp + 1;
    PdfObj *o = new_obj(a, PO_ARR);
    int cap = 0;
    for (;;) {
        p = skip_ws(b, p);
        if (p >= b->len || b->buf[p] == ']') { if (p < b->len) p++; break; }
        PdfObj *v = parse_value(a, b, &p, depth + 1);
        if (!v) { p++; continue; }          /* a stray byte */
        if (o->n >= cap) {
            int ncap = cap ? cap * 2 : 8;
            PdfObj **ni = (PdfObj **)arena_alloc(a, (size_t)ncap * sizeof(PdfObj *));
            if (!ni) break;
            if (o->items) memcpy(ni, o->items, (size_t)o->n * sizeof(PdfObj *));
            o->items = ni; cap = ncap;
        }
        o->items[o->n++] = v;
        if (o->n > 1000000) break; /* safety */
    }
    *pp = p;
    return o;
}

static PdfObj *parse_dict_or_hex(Arena *a, const Buf *b, size_t *pp, int depth) {
    size_t p = *pp;
    if (at(b, p + 1) != '<') { /* hex string */
        return parse_hex_string(a, b, pp);
    }
    p += 2;
    PdfObj *o = new_obj(a, PO_DICT);
    int cap = 0;
    for (;;) {
        p = skip_ws(b, p);
        if (p + 1 < b->len && b->buf[p] == '>' && b->buf[p + 1] == '>') { p += 2; break; }
        if (p >= b->len || b->buf[p] != '/') { if (p >= b->len) break; p++; continue; }
        PdfObj *key = parse_name(a, b, &p);
        p = skip_ws(b, p);
        PdfObj *val = parse_value(a, b, &p, depth + 1);
        if (!val) val = &g_null_obj;
        if (o->n >= cap) {
            int ncap = cap ? cap * 2 : 8;
            char **nk = (char **)arena_alloc(a, (size_t)ncap * sizeof(char *));
            PdfObj **ni = (PdfObj **)arena_alloc(a, (size_t)ncap * sizeof(PdfObj *));
            if (!nk || !ni) break;
            if (o->keys) memcpy(nk, o->keys, (size_t)o->n * sizeof(char *));
            if (o->items) memcpy(ni, o->items, (size_t)o->n * sizeof(PdfObj *));
            o->keys = nk; o->items = ni; cap = ncap;
        }
        o->keys[o->n] = (char *)key->sbuf;
        o->items[o->n] = val;
        o->n++;
        if (o->n > 100000) break;
    }
    *pp = p;
    /* check for a following "stream" keyword -> this dict belongs to a stream object */
    size_t q = skip_ws(b, p);
    if (match_kw(b, q, "stream")) {
        q += 6;
        if (at(b, q) == '\r') q++;
        if (at(b, q) == '\n') q++;
        o->type = PO_STREAM;
        o->stream_raw = b->buf + q; /* length fixed up by caller once /Length is known */
        o->stream_raw_len = (size_t)-1; /* sentinel: caller must resolve */
        *pp = q;
    }
    return o;
}

static PdfObj *parse_value(Arena *a, const Buf *b, size_t *pp, int depth) {
    if (depth > MAX_NEST_DEPTH) { PdfObj *o = new_obj(a, PO_NULL); return o; }
    size_t p = skip_ws(b, *pp);
    int c = at(b, p);
    if (c == -1) { *pp = p; return new_obj(a, PO_NULL); }
    if (c == '/') { PdfObj *o = parse_name(a, b, &p); *pp = p; return o; }
    if (c == '(') { PdfObj *o = parse_literal_string(a, b, &p); *pp = p; return o; }
    if (c == '<') { PdfObj *o = parse_dict_or_hex(a, b, &p, depth); *pp = p; return o; }
    if (c == '[') { PdfObj *o = parse_array(a, b, &p, depth); *pp = p; return o; }
    if (match_kw(b, p, "true")) { PdfObj *o = new_obj(a, PO_BOOL); o->boolean = 1; *pp = p + 4; return o; }
    if (match_kw(b, p, "false")) { PdfObj *o = new_obj(a, PO_BOOL); o->boolean = 0; *pp = p + 5; return o; }
    if (match_kw(b, p, "null")) { *pp = p + 4; return new_obj(a, PO_NULL); }
    if (c == '+' || c == '-' || c == '.' || (c >= '0' && c <= '9')) {
        /* could be a number, or "N G R" indirect reference */
        size_t save = p;
        PdfObj *num1 = parse_number(a, b, &p);
        if (num1->num == floor(num1->num) && num1->num >= 0) {
            size_t p2 = skip_ws(b, p);
            if (at(b, p2) >= '0' && at(b, p2) <= '9') {
                size_t p3 = p2;
                PdfObj *num2 = parse_number(a, b, &p3);
                size_t p4 = skip_ws(b, p3);
                if (match_kw(b, p4, "R")) {
                    PdfObj *ref = new_obj(a, PO_REF);
                    ref->refnum = (int)num1->num;
                    ref->refgen = (int)num2->num;
                    *pp = p4 + 1;
                    return ref;
                }
            }
        }
        p = save;
        PdfObj *o = parse_number(a, b, &p);
        *pp = p;
        return o;
    }
    /* unknown token (likely an operator keyword in a content stream, or junk) */
    *pp = p;
    return NULL;
}

static PdfObj *dict_get(PdfObj *d, const char *key) {
    if (!d || (d->type != PO_DICT && d->type != PO_STREAM)) return NULL;
    for (int i = 0; i < d->n; i++) if (d->keys[i] && strcmp(d->keys[i], key) == 0) return d->items[i];
    return NULL;
}

/* ---------------- xref + object resolution ---------------- */
typedef enum { XE_FREE = 0, XE_OFFSET = 1, XE_INSTREAM = 2, XE_UNSET = 3 } XType;
typedef struct {
    XType type;
    long a, b; /* OFFSET: a=file offset. INSTREAM: a=stream obj num, b=index */
} XEntry;

typedef struct {
    Buf buf;
    Arena arena;
    XEntry *xref; int xref_size;
    PdfObj **cache; int objs_resolved;
    PdfObj *trailer;
    struct FontInfo **fonts; int nfonts, cfonts;
    int path_points;
    int content_steps; /* shared budget across recursive content execution */
} PdfCtx;

static PdfObj *resolve(PdfCtx *ctx, PdfObj *o, int depth);
static PdfObj *get_object(PdfCtx *ctx, int num, int depth);

static void ensure_xref_size(PdfCtx *ctx, int need) {
    if (need < ctx->xref_size) return;
    int ncap = ctx->xref_size ? ctx->xref_size : 64;
    while (ncap <= need) ncap *= 2;
    if (ncap > MAX_OBJECTS) ncap = MAX_OBJECTS;
    if (need >= ncap) return; /* cannot grow further; entry silently unset */
    XEntry *nx = (XEntry *)realloc(ctx->xref, (size_t)ncap * sizeof(XEntry));
    PdfObj **nc = (PdfObj **)realloc(ctx->cache, (size_t)ncap * sizeof(PdfObj *));
    if (!nx || !nc) return;
    for (int i = ctx->xref_size; i < ncap; i++) { nx[i].type = XE_UNSET; nc[i] = NULL; }
    ctx->xref = nx; ctx->cache = nc; ctx->xref_size = ncap;
}

static void set_xref(PdfCtx *ctx, int num, XEntry e) {
    if (num < 0 || num >= MAX_OBJECTS) return;
    ensure_xref_size(ctx, num);
    if (num >= ctx->xref_size) return;
    if (ctx->xref[num].type == XE_UNSET) ctx->xref[num] = e; /* first writer wins (most recent table) */
}

/* ---------------- Flate + predictors ---------------- */
static uint8_t *inflate_capped(const uint8_t *data, size_t len, size_t *outlen) {
    if (len == 0) return NULL;
    size_t cap = len * 4 + 1024;
    if (cap > MAX_INFLATE_BYTES) cap = MAX_INFLATE_BYTES;
    uint8_t *obuf = (uint8_t *)malloc(cap);
    if (!obuf) return NULL;
    int got = stbi_zlib_decode_buffer((char *)obuf, (int)cap, (const char *)data, (int)len);
    if (got < 0) {
        /* try growing once up to the cap, in case our guess was small */
        if (cap < MAX_INFLATE_BYTES) {
            free(obuf);
            cap = MAX_INFLATE_BYTES;
            obuf = (uint8_t *)malloc(cap);
            if (!obuf) return NULL;
            got = stbi_zlib_decode_buffer((char *)obuf, (int)cap, (const char *)data, (int)len);
        }
        if (got < 0) { free(obuf); return NULL; }
    }
    *outlen = (size_t)got;
    return obuf;
}

/* Applies a PNG-style predictor (10-15) in place; returns new length. */
static size_t apply_png_predictor(uint8_t *data, size_t len, int colors, int bpc, int columns) {
    int bpp = (colors * bpc + 7) / 8; if (bpp < 1) bpp = 1;
    int rowbytes = (colors * bpc * columns + 7) / 8;
    if (rowbytes <= 0) return len;
    size_t stride = (size_t)rowbytes + 1;
    size_t nrows = len / stride;
    uint8_t *prev = (uint8_t *)calloc((size_t)rowbytes, 1);
    uint8_t *out = data;
    size_t outp = 0;
    if (!prev) return 0;
    for (size_t r = 0; r < nrows; r++) {
        uint8_t *row = data + r * stride;
        int ft = row[0];
        uint8_t *cur = row + 1;
        for (int i = 0; i < rowbytes; i++) {
            int a = (i >= bpp) ? cur[i - bpp] : 0;
            int bb = prev[i];
            int c = (i >= bpp) ? prev[i - bpp] : 0;
            int v = cur[i];
            switch (ft) {
                case 1: v = (v + a) & 0xff; break;
                case 2: v = (v + bb) & 0xff; break;
                case 3: v = (v + (a + bb) / 2) & 0xff; break;
                case 4: {
                    int p = a + bb - c;
                    int pa = abs(p - a), pb = abs(p - bb), pc = abs(p - c);
                    int pr = (pa <= pb && pa <= pc) ? a : (pb <= pc ? bb : c);
                    v = (v + pr) & 0xff;
                    break;
                }
                default: break;
            }
            cur[i] = (uint8_t)v;
        }
        memmove(out + outp, cur, (size_t)rowbytes);
        outp += (size_t)rowbytes;
        memcpy(prev, out + outp - rowbytes, (size_t)rowbytes);
    }
    free(prev);
    return outp;
}

static uint8_t *ascii_85(const uint8_t *in, size_t len, size_t *outlen) {
    if (len > MAX_INFLATE_BYTES / 4) return NULL;
    uint8_t *out = (uint8_t *)malloc(len * 4 + 4); /* a 'z' is four bytes */
    if (!out) return NULL;
    size_t o = 0, i = 0;
    uint32_t v = 0;
    int n = 0;
    if (len >= 2 && in[0] == '<' && in[1] == '~') i = 2;
    for (; i < len && in[i] != '~'; i++) {
        int c = in[i];
        if (is_ws(c)) continue;
        if (c == 'z' && n == 0) { memset(out + o, 0, 4); o += 4; continue; }
        if (c < '!' || c > 'u') { free(out); return NULL; }
        v = v * 85 + (uint32_t)(c - '!');
        if (++n == 5) {
            for (int k = 0; k < 4; k++) out[o++] = (uint8_t)(v >> (24 - 8 * k));
            v = 0; n = 0;
        }
    }
    if (n == 1) { free(out); return NULL; }
    if (n) {
        for (int k = n; k < 5; k++) v = v * 85 + 84;
        for (int k = 0; k < n - 1; k++) out[o++] = (uint8_t)(v >> (24 - 8 * k));
    }
    *outlen = o;
    return out;
}

static int hexval(int c);

static uint8_t *ascii_hex(const uint8_t *in, size_t len, size_t *outlen) {
    uint8_t *out = (uint8_t *)malloc(len / 2 + 1);
    if (!out) return NULL;
    size_t o = 0;
    int hi = -1;
    for (size_t i = 0; i < len && in[i] != '>'; i++) {
        int v = hexval(in[i]);
        if (v < 0) continue;
        if (hi < 0) hi = v;
        else { out[o++] = (uint8_t)(hi * 16 + v); hi = -1; }
    }
    if (hi >= 0) out[o++] = (uint8_t)(hi * 16);
    *outlen = o;
    return out;
}

/* Decodes a stream object fully, applying /Filter (+ /DecodeParms). On any
 * unsupported filter, notes it skipped and returns what was decoded so far
 * (possibly NULL). Caller owns the returned buffer (malloc'd). */
static uint8_t *decode_stream(PdfCtx *ctx, PdfObj *so, size_t *outlen, int depth) {
    *outlen = 0;
    if (!so || so->type != PO_STREAM) return NULL;
    if (so->stream_raw_len == (size_t)-1) {
        /* fix up raw length from /Length now that we can resolve refs */
        PdfObj *lenobj = resolve(ctx, dict_get(so, "Length"), depth);
        long L = (lenobj && lenobj->type == PO_NUM) ? (long)lenobj->num : -1;
        const uint8_t *start = so->stream_raw;
        size_t avail = (size_t)(ctx->buf.buf + ctx->buf.len - start);
        if (L < 0 || (size_t)L > avail) {
            /* bad/missing Length: scan for "endstream" */
            size_t i = 0;
            while (i + 9 <= avail && memcmp(start + i, "endstream", 9) != 0) i++;
            L = (long)i;
        }
        so->stream_raw_len = (size_t)L;
    }
    uint8_t *cur = (uint8_t *)malloc(so->stream_raw_len ? so->stream_raw_len : 1);
    if (!cur) return NULL;
    memcpy(cur, so->stream_raw, so->stream_raw_len);
    size_t curlen = so->stream_raw_len;

    PdfObj *filt = resolve(ctx, dict_get(so, "Filter"), depth);
    PdfObj *parms = resolve(ctx, dict_get(so, "DecodeParms"), depth);
    if (!filt) { *outlen = curlen; return cur; }
    PdfObj *filts[8]; PdfObj *pms[8]; int nf = 0;
    if (filt->type == PO_NAME) { filts[nf] = filt; pms[nf] = parms; nf++; }
    else if (filt->type == PO_ARR) {
        for (int i = 0; i < filt->n && nf < 8; i++) {
            filts[nf] = resolve(ctx, filt->items[i], depth);
            pms[nf] = (parms && parms->type == PO_ARR && i < parms->n) ? resolve(ctx, parms->items[i], depth)
                      : (nf == 0 ? parms : NULL);
            nf++;
        }
    }
    for (int i = 0; i < nf; i++) {
        PdfObj *fo = filts[i];
        const char *name = (fo && fo->type == PO_NAME) ? (const char *)fo->sbuf : "";
        if (strcmp(name, "FlateDecode") == 0 || strcmp(name, "Fl") == 0) {
            size_t declen = 0;
            uint8_t *dec = inflate_capped(cur, curlen, &declen);
            free(cur);
            if (!dec) { skip_note("flate-corrupt"); *outlen = 0; return NULL; }
            cur = dec; curlen = declen;
            PdfObj *pm = pms[i];
            if (pm && pm->type == PO_DICT) {
                PdfObj *pred = resolve(ctx, dict_get(pm, "Predictor"), depth);
                int predv = pred ? (int)pred->num : 1;
                if (predv >= 10) {
                    PdfObj *co = resolve(ctx, dict_get(pm, "Colors"), depth);
                    PdfObj *bp = resolve(ctx, dict_get(pm, "BitsPerComponent"), depth);
                    PdfObj *cl = resolve(ctx, dict_get(pm, "Columns"), depth);
                    int colors = co ? (int)co->num : 1;
                    int bpc = bp ? (int)bp->num : 8;
                    int columns = cl ? (int)cl->num : 1;
                    curlen = apply_png_predictor(cur, curlen, colors, bpc, columns);
                } else if (predv >= 2) {
                    skip_note("tiff-predictor");
                }
            }
        } else if (strcmp(name, "ASCII85Decode") == 0 || strcmp(name, "A85") == 0 ||
                   strcmp(name, "ASCIIHexDecode") == 0 || strcmp(name, "AHx") == 0) {
            size_t declen = 0;
            uint8_t *dec = (name[0] == 'A' && (name[5] == 'H' || name[1] == 'H'))
                               ? ascii_hex(cur, curlen, &declen) : ascii_85(cur, curlen, &declen);
            free(cur);
            if (!dec) { skip_note("ascii-filter-corrupt"); *outlen = 0; return NULL; }
            cur = dec; curlen = declen;
        } else if (strcmp(name, "DCTDecode") == 0 && i == nf - 1) {
            /* left as JPEG: the image path hands it to stb_image */
            *outlen = curlen;
            return cur;
        } else {
            skip_note(name[0] ? name : "unknown-filter");
            *outlen = curlen;
            return cur;
        }
    }
    *outlen = curlen;
    return cur;
}

/* Parses one indirect object's body starting right after "N G obj". */
static PdfObj *parse_indirect_body(PdfCtx *ctx, size_t p) {
    PdfObj *o = parse_value(&ctx->arena, &ctx->buf, &p, 0);
    return o;
}

static PdfObj *load_from_offset(PdfCtx *ctx, long offset, int want_num) {
    if (offset < 0 || (size_t)offset >= ctx->buf.len) return NULL;
    size_t p = (size_t)offset;
    p = skip_ws(&ctx->buf, p);
    /* "N G obj" */
    size_t save = p;
    PdfObj *n1 = parse_number(&ctx->arena, &ctx->buf, &p);
    p = skip_ws(&ctx->buf, p);
    PdfObj *n2 = parse_number(&ctx->arena, &ctx->buf, &p);
    (void)n2;
    p = skip_ws(&ctx->buf, p);
    if (!match_kw(&ctx->buf, p, "obj") || (int)n1->num != want_num) { (void)save; return NULL; }
    p += 3;
    return parse_indirect_body(ctx, p);
}

static PdfObj *load_objstm_member(PdfCtx *ctx, int stm_num, int idx, int depth) {
    PdfObj *stm = get_object(ctx, stm_num, depth + 1);
    if (!stm || stm->type != PO_STREAM) return NULL;
    size_t declen = 0;
    uint8_t *dec = decode_stream(ctx, stm, &declen, depth + 1);
    if (!dec) return NULL;
    PdfObj *Nobj = resolve(ctx, dict_get(stm, "N"), depth + 1);
    PdfObj *Fobj = resolve(ctx, dict_get(stm, "First"), depth + 1);
    int N = Nobj ? (int)Nobj->num : 0;
    int First = Fobj ? (int)Fobj->num : 0;
    if (idx < 0 || idx >= N || First < 0 || (size_t)First > declen) { free(dec); return NULL; }
    Buf hb = { dec, (size_t)First };
    size_t hp = 0;
    long off = -1;
    for (int i = 0; i <= idx; i++) {
        hp = skip_ws(&hb, hp);
        PdfObj *onum = parse_number(&ctx->arena, &hb, &hp);
        hp = skip_ws(&hb, hp);
        PdfObj *ooff = parse_number(&ctx->arena, &hb, &hp);
        (void)onum;
        if (i == idx) off = (long)ooff->num;
    }
    if (off < 0) { free(dec); return NULL; }
    size_t objstart = (size_t)First + (size_t)off;
    if (objstart >= declen) { free(dec); return NULL; }
    /* copy the member's bytes into the arena so the value tree can outlive `dec` */
    uint8_t *copy = (uint8_t *)arena_alloc(&ctx->arena, declen - objstart);
    PdfObj *result = NULL;
    if (copy) {
        memcpy(copy, dec + objstart, declen - objstart);
        Buf sub = { copy, declen - objstart };
        size_t sp = 0;
        result = parse_value(&ctx->arena, &sub, &sp, 0);
    }
    free(dec);
    return result;
}

static PdfObj *get_object(PdfCtx *ctx, int num, int depth) {
    if (depth > MAX_NEST_DEPTH) return NULL;
    if (num < 0 || num >= ctx->xref_size) return NULL;
    if (ctx->cache[num]) return ctx->cache[num] == &g_null_obj ? NULL : ctx->cache[num];
    if (ctx->objs_resolved > MAX_OBJECTS) return NULL;
    ctx->objs_resolved++;
    XEntry e = ctx->xref[num];
    PdfObj *o = NULL;
    if (e.type == XE_OFFSET) o = load_from_offset(ctx, e.a, num);
    else if (e.type == XE_INSTREAM) o = load_objstm_member(ctx, (int)e.a, (int)e.b, depth);
    ctx->cache[num] = o ? o : &g_null_obj;
    return o;
}

static PdfObj *resolve(PdfCtx *ctx, PdfObj *o, int depth) {
    if (!o) return NULL;
    if (depth > MAX_NEST_DEPTH) return NULL;
    if (o->type == PO_REF) return resolve(ctx, get_object(ctx, o->refnum, depth + 1), depth + 1);
    return o;
}

static double num_or(PdfCtx *ctx, PdfObj *d, const char *key, double def, int depth) {
    PdfObj *v = resolve(ctx, dict_get(d, key), depth);
    return (v && v->type == PO_NUM) ? v->num : def;
}

/* ---------------- xref loading ---------------- */
static int parse_classic_xref_at(PdfCtx *ctx, long offset, int chain_depth, long *seen, int *nseen);
static int parse_xref_stream_at(PdfCtx *ctx, long offset, int chain_depth, long *seen, int *nseen);

static int already_seen(long *seen, int nseen, long off) {
    for (int i = 0; i < nseen; i++) if (seen[i] == off) return 1;
    return 0;
}

static int parse_any_xref_at(PdfCtx *ctx, long offset, int chain_depth, long *seen, int *nseen) {
    if (chain_depth > MAX_XREF_CHAIN) return 1;
    if (offset < 0 || (size_t)offset >= ctx->buf.len) return 1;
    if (already_seen(seen, *nseen, offset)) return 0;
    if (*nseen < MAX_XREF_CHAIN) seen[(*nseen)++] = offset;
    size_t p = skip_ws(&ctx->buf, (size_t)offset);
    if (match_kw(&ctx->buf, p, "xref")) return parse_classic_xref_at(ctx, offset, chain_depth, seen, nseen);
    return parse_xref_stream_at(ctx, offset, chain_depth, seen, nseen);
}

static int parse_classic_xref_at(PdfCtx *ctx, long offset, int chain_depth, long *seen, int *nseen) {
    size_t p = skip_ws(&ctx->buf, (size_t)offset);
    if (!match_kw(&ctx->buf, p, "xref")) return 1;
    p += 4;
    for (;;) {
        p = skip_ws(&ctx->buf, p);
        if (match_kw(&ctx->buf, p, "trailer")) break;
        if (!(at(&ctx->buf, p) >= '0' && at(&ctx->buf, p) <= '9')) break;
        PdfObj *startn = parse_number(&ctx->arena, &ctx->buf, &p);
        p = skip_ws(&ctx->buf, p);
        PdfObj *cntn = parse_number(&ctx->arena, &ctx->buf, &p);
        int start = (int)startn->num, cnt = (int)cntn->num;
        if (cnt < 0 || cnt > MAX_OBJECTS) break;
        for (int i = 0; i < cnt; i++) {
            p = skip_ws(&ctx->buf, p);
            if (p + 18 > ctx->buf.len) break;
            char offs[11] = {0}, gens[6] = {0};
            memcpy(offs, ctx->buf.buf + p, 10);
            memcpy(gens, ctx->buf.buf + p + 11, 5);
            char type = (char)at(&ctx->buf, p + 17);
            p += 18;
            while (p < ctx->buf.len && (ctx->buf.buf[p] == ' ' || ctx->buf.buf[p] == '\r' || ctx->buf.buf[p] == '\n')) p++;
            if (type == 'n') {
                XEntry e; e.type = XE_OFFSET; e.a = atol(offs); e.b = 0;
                set_xref(ctx, start + i, e);
            }
        }
    }
    p = skip_ws(&ctx->buf, p);
    if (!match_kw(&ctx->buf, p, "trailer")) return 0;
    p += 7;
    PdfObj *trailer = parse_value(&ctx->arena, &ctx->buf, &p, 0);
    if (!ctx->trailer && trailer && trailer->type == PO_DICT) ctx->trailer = trailer;
    else if (ctx->trailer && trailer) {
        /* merge missing keys (Root/Info) from an older trailer, oldest loses ties */
        for (int i = 0; i < trailer->n; i++) if (!dict_get(ctx->trailer, trailer->keys[i])) {
            /* append */
        }
    }
    PdfObj *xrs = dict_get(trailer, "XRefStm");
    if (xrs && xrs->type == PO_NUM) parse_any_xref_at(ctx, (long)xrs->num, chain_depth + 1, seen, nseen);
    PdfObj *prev = dict_get(trailer, "Prev");
    if (prev && prev->type == PO_NUM) parse_any_xref_at(ctx, (long)prev->num, chain_depth + 1, seen, nseen);
    return 0;
}

static int parse_xref_stream_at(PdfCtx *ctx, long offset, int chain_depth, long *seen, int *nseen) {
    size_t p = skip_ws(&ctx->buf, (size_t)offset);
    size_t save = p;
    PdfObj *n1 = parse_number(&ctx->arena, &ctx->buf, &p);
    p = skip_ws(&ctx->buf, p);
    PdfObj *n2 = parse_number(&ctx->arena, &ctx->buf, &p);
    (void)n1; (void)n2; (void)save;
    p = skip_ws(&ctx->buf, p);
    if (!match_kw(&ctx->buf, p, "obj")) return 1;
    p += 3;
    PdfObj *so = parse_indirect_body(ctx, p);
    if (!so || so->type != PO_STREAM) return 1;
    size_t declen = 0;
    uint8_t *dec = decode_stream(ctx, so, &declen, 0);
    if (!dec) return 1;
    PdfObj *Warr = dict_get(so, "W");
    if (!Warr || Warr->type != PO_ARR || Warr->n < 3) { free(dec); return 1; }
    int w0 = (int)Warr->items[0]->num, w1 = (int)Warr->items[1]->num, w2 = (int)Warr->items[2]->num;
    int recsize = w0 + w1 + w2;
    if (recsize <= 0 || recsize > 64) { free(dec); return 1; }
    PdfObj *Index = dict_get(so, "Index");
    long pairs[2] = { 0, 0 };
    int npairs = 1;
    long *idxlist = NULL; int nidx = 0;
    if (Index && Index->type == PO_ARR) {
        nidx = Index->n / 2;
        idxlist = (long *)malloc(sizeof(long) * (size_t)Index->n);
        for (int i = 0; i < Index->n; i++) idxlist[i] = (long)Index->items[i]->num;
    } else {
        PdfObj *sz = dict_get(so, "Size");
        pairs[0] = 0; pairs[1] = sz ? (long)sz->num : 0;
        npairs = 1;
    }
    size_t pos = 0;
    int pc = idxlist ? nidx : npairs;
    for (int pi = 0; pi < pc; pi++) {
        long start = idxlist ? idxlist[pi * 2] : pairs[0];
        long count = idxlist ? idxlist[pi * 2 + 1] : pairs[1];
        for (long i = 0; i < count; i++) {
            if (pos + (size_t)recsize > declen) break;
            const uint8_t *rec = dec + pos;
            pos += (size_t)recsize;
            long f0 = w0 ? 0 : 1, f1 = 0, f2 = 0;
            size_t o = 0;
            if (w0) { for (int k = 0; k < w0; k++) f0 = (f0 << 8) | rec[o++]; }
            for (int k = 0; k < w1; k++) f1 = (f1 << 8) | rec[o++];
            for (int k = 0; k < w2; k++) f2 = (f2 << 8) | rec[o++];
            XEntry e;
            if (f0 == 0) { e.type = XE_FREE; e.a = e.b = 0; }
            else if (f0 == 1) { e.type = XE_OFFSET; e.a = f1; e.b = f2; }
            else { e.type = XE_INSTREAM; e.a = f1; e.b = f2; }
            set_xref(ctx, (int)(start + i), e);
        }
    }
    free(idxlist);
    free(dec);
    if (!ctx->trailer) ctx->trailer = so;
    PdfObj *prev = dict_get(so, "Prev");
    if (prev && prev->type == PO_NUM) parse_any_xref_at(ctx, (long)prev->num, chain_depth + 1, seen, nseen);
    return 0;
}

/* Fallback for broken/missing xref: scan the whole file for "N G obj". */
static void brute_force_scan(PdfCtx *ctx) {
    const Buf *b = &ctx->buf;
    for (size_t p = 0; p + 3 < b->len; p++) {
        if (b->buf[p] == 'o' && b->buf[p + 1] == 'b' && b->buf[p + 2] == 'j' &&
            (p + 3 >= b->len || is_ws(b->buf[p + 3]) || is_delim(b->buf[p + 3]))) {
            /* walk backwards over "N G " */
            size_t q = p;
            while (q > 0 && is_ws(b->buf[q - 1])) q--;
            size_t genend = q;
            while (q > 0 && b->buf[q - 1] >= '0' && b->buf[q - 1] <= '9') q--;
            size_t genstart = q;
            if (genstart == genend) continue;
            while (q > 0 && is_ws(b->buf[q - 1])) q--;
            size_t numend = q;
            while (q > 0 && b->buf[q - 1] >= '0' && b->buf[q - 1] <= '9') q--;
            size_t numstart = q;
            if (numstart == numend) continue;
            char tmp[16]; size_t n = numend - numstart;
            if (n >= sizeof(tmp)) continue;
            memcpy(tmp, b->buf + numstart, n); tmp[n] = 0;
            int num = atoi(tmp);
            if (num < 0 || num >= MAX_OBJECTS) continue;
            XEntry e; e.type = XE_OFFSET; e.a = (long)numstart; e.b = 0;
            ensure_xref_size(ctx, num);
            if (num < ctx->xref_size) ctx->xref[num] = e; /* last writer wins: prefer later (more recent) defs */
        }
    }
    /* also look for a trailer dict if we don't have one yet */
    if (!ctx->trailer) {
        size_t tp = b->len;
        for (;;) {
            size_t found = (size_t)-1;
            for (size_t i = tp > 7 ? tp - 7 : 0; i + 7 <= b->len && i != (size_t)-1; ) {
                /* linear scan backward is slow; do a simple forward scan once instead */
                break;
            }
            (void)found;
            break;
        }
        for (size_t i = 0; i + 7 <= b->len; i++) {
            if (memcmp(b->buf + i, "trailer", 7) == 0) {
                size_t p = i + 7;
                PdfObj *t = parse_value(&ctx->arena, b, &p, 0);
                if (t && t->type == PO_DICT) ctx->trailer = t;
            }
        }
        if (!ctx->trailer) {
            /* look for any object that is itself a Catalog, or a /Root-bearing dict via xref stream */
            for (int i = 0; i < ctx->xref_size; i++) {
                if (ctx->xref[i].type != XE_OFFSET) continue;
                PdfObj *o = get_object(ctx, i, 0);
                if (o && (o->type == PO_DICT || o->type == PO_STREAM)) {
                    PdfObj *t = dict_get(o, "Type");
                    if (t && t->type == PO_NAME && strcmp((char *)t->sbuf, "Catalog") == 0) {
                        PdfObj *fake = new_obj(&ctx->arena, PO_DICT);
                        fake->n = 1;
                        fake->keys = (char **)arena_alloc(&ctx->arena, sizeof(char *));
                        fake->items = (PdfObj **)arena_alloc(&ctx->arena, sizeof(PdfObj *));
                        fake->keys[0] = "Root";
                        PdfObj *ref = new_obj(&ctx->arena, PO_REF);
                        ref->refnum = i;
                        fake->items[0] = ref;
                        ctx->trailer = fake;
                        break;
                    }
                }
            }
        }
    }
}

/* ---------------- page tree ---------------- */
typedef struct {
    PdfObj *resources;
    double mediabox[4]; /* llx lly urx ury */
    int have_mediabox;
} Inherited;

static PdfObj *find_page_rec(PdfCtx *ctx, PdfObj *node, int *remaining, int depth, int *visited,
                              Inherited inh, Inherited *out_inh) {
    if (!node || depth > MAX_PAGE_TREE_DEPTH) return NULL;
    if (*visited > MAX_PAGE_TREE_NODES) return NULL;
    (*visited)++;
    PdfObj *res = resolve(ctx, dict_get(node, "Resources"), depth);
    if (res) inh.resources = res;
    PdfObj *mb = resolve(ctx, dict_get(node, "MediaBox"), depth);
    if (mb && mb->type == PO_ARR && mb->n == 4) {
        for (int i = 0; i < 4; i++) { PdfObj *v = resolve(ctx, mb->items[i], depth); inh.mediabox[i] = v ? v->num : 0; }
        inh.have_mediabox = 1;
    }
    PdfObj *type = dict_get(node, "Type");
    PdfObj *kids = resolve(ctx, dict_get(node, "Kids"), depth);
    if (kids && kids->type == PO_ARR && (!type || (type->type == PO_NAME && strcmp((char *)type->sbuf, "Pages") == 0) || !dict_get(node, "Contents"))) {
        for (int i = 0; i < kids->n; i++) {
            PdfObj *kid = resolve(ctx, kids->items[i], depth + 1);
            if (!kid) continue;
            PdfObj *r = find_page_rec(ctx, kid, remaining, depth + 1, visited, inh, out_inh);
            if (r) return r;
        }
        return NULL;
    }
    /* leaf page */
    if (*remaining == 1) { *out_inh = inh; return node; }
    (*remaining)--;
    return NULL;
}

/* ---------------- content-stream execution ---------------- */
typedef struct { double a, b, c, d, e, f; } Mat;
static Mat mat_identity(void) { Mat m = {1,0,0,1,0,0}; return m; }
static Mat mat_mul(Mat m1, Mat m2) {
    Mat r;
    r.a = m1.a*m2.a + m1.b*m2.c;
    r.b = m1.a*m2.b + m1.b*m2.d;
    r.c = m1.c*m2.a + m1.d*m2.c;
    r.d = m1.c*m2.b + m1.d*m2.d;
    r.e = m1.e*m2.a + m1.f*m2.c + m2.e;
    r.f = m1.e*m2.b + m1.f*m2.d + m2.f;
    return r;
}
static void mat_apply(Mat m, double x, double y, double *ox, double *oy) {
    *ox = m.a*x + m.c*y + m.e;
    *oy = m.b*x + m.d*y + m.f;
}

typedef struct {
    Mat ctm;
    double fill_r, fill_g, fill_b;
    double stroke_r, stroke_g, stroke_b;
    int fill_pattern, stroke_pattern;   /* set: such paths are not painted */
    double line_width;
    double Tc, Tw, Tz, TL, Tfs, Trise;
    int Tr;
    PdfObj *font; /* resolved font dict */
    double font_default_w;
    /* Clip region, in page space (same coordinates DrawOps use), as an
     * axis-aligned bounding box -- see drawlist.h's DrawOp.has_clip for why
     * a bbox rather than an exact path. Part of the graphics state, so q/Q
     * save/restore it like everything else here. */
    int has_clip;
    double clip_x0, clip_y0, clip_x1, clip_y1;
} GState;

typedef struct FontInfo {
    PdfObj *key;
    Face *face;                 /* NULL: no outlines, boxes are drawn */
    int first_char;
    double *widths; int nwidths;
    double default_width;
    int two_byte;               /* Type0, Identity encoding */
    int gid[256];               /* simple fonts: glyph per code, -1 none */
    uint16_t *cid_gid; int ncid_gid;
    double *cid_w;              /* 65536 entries, or NULL */
} FontInfo;

#define MAX_FONTS 512

static int name_to_unicode(const char *n) {
    int lo = 0, hi = (int)(sizeof(glyph_names) / sizeof(glyph_names[0]));
    while (lo < hi) {
        int m = (lo + hi) / 2, c = strcmp(n, glyph_names[m].name);
        if (c == 0) return glyph_names[m].uni;
        if (c < 0) hi = m; else lo = m + 1;
    }
    if (strncmp(n, "uni", 3) == 0 && strlen(n) == 7) return (int)strtol(n + 3, NULL, 16);
    return 0;
}

static const char *unicode_to_name(int u) {
    if (u == 0x20) return "space";
    for (size_t i = 0; i < sizeof(glyph_names) / sizeof(glyph_names[0]); i++)
        if (glyph_names[i].uni == u) return glyph_names[i].name;
    return NULL;
}

/* The decoded font program of a /FontFile* entry, as a face owned by the list. */
static Face *load_face(PdfCtx *ctx, DrawList *dl, PdfObj *fdesc, int depth) {
    if (!fdesc) return NULL;
    PdfObj *ff1 = resolve(ctx, dict_get(fdesc, "FontFile"), depth);
    PdfObj *ff2 = resolve(ctx, dict_get(fdesc, "FontFile2"), depth);
    PdfObj *ff3 = resolve(ctx, dict_get(fdesc, "FontFile3"), depth);
    PdfObj *ff = ff1 ? ff1 : ff2 ? ff2 : ff3;
    if (!ff) {
        skip_note("font-not-embedded");
        return NULL;
    }
    size_t len = 0;
    uint8_t *dec = decode_stream(ctx, ff, &len, depth);
    if (!dec) return NULL;
    Face *f = ff1 ? face_new_type1(dec, len, (int)num_or(ctx, ff1, "Length1", -1, depth),
                                   (int)num_or(ctx, ff1, "Length2", -1, depth))
                  : ff2 ? face_new_ttf(dec, len) : face_new_cff(dec, len);
    free(dec);
    if (!f) { skip_note(ff1 ? "type1-parse-failed" : ff2 ? "truetype-parse-failed" : "cff-parse-failed"); return NULL; }
    f->next = dl->faces;
    dl->faces = f;
    return f;
}

static void load_simple_font(PdfCtx *ctx, DrawList *dl, PdfObj *font, FontInfo *fi, int depth) {
    PdfObj *fc = resolve(ctx, dict_get(font, "FirstChar"), depth);
    PdfObj *wa = resolve(ctx, dict_get(font, "Widths"), depth);
    if (fc && fc->type == PO_NUM && fc->num >= 0 && fc->num < 65536) fi->first_char = (int)fc->num;
    if (wa && wa->type == PO_ARR) {
        int n = wa->n > 256 ? 256 : wa->n;
        fi->widths = (double *)arena_alloc(&ctx->arena, sizeof(double) * (size_t)(n > 0 ? n : 1));
        if (fi->widths) {
            fi->nwidths = n;
            for (int i = 0; i < n; i++) {
                PdfObj *v = resolve(ctx, wa->items[i], depth);
                fi->widths[i] = (v && v->type == PO_NUM) ? v->num : 0;
            }
        }
    }
    PdfObj *fdesc = resolve(ctx, dict_get(font, "FontDescriptor"), depth);
    int flags = 0;
    if (fdesc) {
        fi->default_width = num_or(ctx, fdesc, "MissingWidth", 0, depth);
        flags = (int)num_or(ctx, fdesc, "Flags", 0, depth);
    }
    fi->face = load_face(ctx, dl, fdesc, depth);
    if (!fi->face) {
        PdfObj *base = dict_get(font, "BaseFont");
        if (!fdesc && base && base->type == PO_NAME && base->sbuf) {
            char m[64];
            snprintf(m, sizeof(m), "font-not-embedded:%.40s", (char *)base->sbuf);
            skip_note(m);
        }
        return;
    }

    /* /Encoding: a base name, or a dictionary with /BaseEncoding and /Differences */
    PdfObj *enc = resolve(ctx, dict_get(font, "Encoding"), depth);
    PdfObj *base = enc, *diff = NULL;
    if (enc && (enc->type == PO_DICT || enc->type == PO_STREAM)) {
        base = resolve(ctx, dict_get(enc, "BaseEncoding"), depth);
        diff = resolve(ctx, dict_get(enc, "Differences"), depth);
    }
    const uint16_t *table = NULL;
    if (base && base->type == PO_NAME && base->sbuf) {
        const char *n = (const char *)base->sbuf;
        if (!strcmp(n, "WinAnsiEncoding")) table = enc_winansi;
        else if (!strcmp(n, "MacRomanEncoding")) table = enc_macroman;
        else if (!strcmp(n, "StandardEncoding")) table = enc_standard;
        else skip_note("encoding-unknown");
    }
    const char *dname[256] = {0};
    if (diff && diff->type == PO_ARR) {
        int code = 0;
        for (int i = 0; i < diff->n; i++) {
            PdfObj *v = resolve(ctx, diff->items[i], depth);
            if (v && v->type == PO_NUM) code = v->num >= 0 && v->num < 256 ? (int)v->num : 256;
            else if (v && v->type == PO_NAME && code >= 0 && code < 256) dname[code++] = (const char *)v->sbuf;
        }
    }
    Face *f = fi->face;
    for (int c = 0; c < 256; c++) {
        int g = -1;
        if (f->kind == FACE_TYPE1) {
            const char *n = dname[c];
            if (!n && table && table[c]) n = unicode_to_name(table[c]);
            if (!n) n = f->t1->encoding[c];
            if (!n && enc_standard[c]) n = unicode_to_name(enc_standard[c]);
            if (n) g = type1_glyph_index(f->t1, n);
        } else if (f->kind == FACE_CFF) {
            const char *n = dname[c];
            if (!n && table && table[c]) n = unicode_to_name(table[c]);
            if (n) g = cff_gid_for_name(&f->cff, n);
            else {
                g = cff_gid_for_code(&f->cff, c);
                if (g < 0 && enc_standard[c] && (n = unicode_to_name(enc_standard[c])))
                    g = cff_gid_for_name(&f->cff, n);
            }
        } else {
            const Ttf *t = &f->ttf;
            int u = dname[c] ? name_to_unicode(dname[c]) : table ? table[c] : 0;
            if (flags & 4) { /* symbolic: the font's own code map comes first */
                g = ttf_glyph_symbol(t, c);
                if (!g) g = ttf_glyph_mac(t, c);
            }
            if (g <= 0 && u) g = ttf_glyph_unicode(t, (uint32_t)u);
            if (g <= 0) g = ttf_glyph_symbol(t, c);
            if (g <= 0) g = ttf_glyph_mac(t, c);
            if (g <= 0 && !u) g = ttf_glyph_unicode(t, (uint32_t)c);
            if (g <= 0) g = -1;
        }
        fi->gid[c] = g;
    }
}

static void load_cid_font(PdfCtx *ctx, DrawList *dl, PdfObj *font, FontInfo *fi, int depth) {
    fi->two_byte = 1;
    fi->default_width = 1000;
    PdfObj *enc = resolve(ctx, dict_get(font, "Encoding"), depth);
    if (!enc || enc->type != PO_NAME || !enc->sbuf || strncmp((char *)enc->sbuf, "Identity", 8) != 0)
        skip_note("cid-encoding-not-identity");
    PdfObj *desc = resolve(ctx, dict_get(font, "DescendantFonts"), depth);
    PdfObj *d = desc && desc->type == PO_ARR && desc->n > 0 ? resolve(ctx, desc->items[0], depth) : NULL;
    if (!d) return;
    fi->default_width = num_or(ctx, d, "DW", 1000, depth);
    PdfObj *sub = dict_get(d, "Subtype");
    PdfObj *fdesc = resolve(ctx, dict_get(d, "FontDescriptor"), depth);
    if (sub && sub->type == PO_NAME && sub->sbuf && !strcmp((char *)sub->sbuf, "CIDFontType2"))
        fi->face = load_face(ctx, dl, fdesc, depth);
    else if (sub && sub->type == PO_NAME && sub->sbuf && !strcmp((char *)sub->sbuf, "CIDFontType0"))
        fi->face = load_face(ctx, dl, fdesc, depth);
    if (fi->face && fi->face->kind == FACE_TYPE1) fi->face = NULL;

    PdfObj *map = resolve(ctx, dict_get(d, "CIDToGIDMap"), depth);
    if (map && map->type == PO_STREAM) {
        size_t len = 0;
        uint8_t *dec = decode_stream(ctx, map, &len, depth);
        if (dec) {
            if (len > 131072) len = 131072;
            fi->cid_gid = (uint16_t *)arena_alloc(&ctx->arena, len + 2);
            if (fi->cid_gid) {
                fi->ncid_gid = (int)(len / 2);
                for (int i = 0; i < fi->ncid_gid; i++)
                    fi->cid_gid[i] = (uint16_t)(dec[2 * i] << 8 | dec[2 * i + 1]);
            }
            free(dec);
        }
    }

    /* /W: c [w w ...]  or  c1 c2 w */
    PdfObj *w = resolve(ctx, dict_get(d, "W"), depth);
    if (w && w->type == PO_ARR) {
        fi->cid_w = (double *)arena_alloc(&ctx->arena, 65536 * sizeof(double));
        if (!fi->cid_w) return;
        for (int i = 0; i < 65536; i++) fi->cid_w[i] = fi->default_width;
        for (int i = 0; i + 1 < w->n;) {
            PdfObj *a = resolve(ctx, w->items[i], depth), *b = resolve(ctx, w->items[i + 1], depth);
            if (!a || !b || a->type != PO_NUM || a->num < 0 || a->num > 65535) break;
            int c = (int)a->num;
            if (b->type == PO_ARR) {
                for (int k = 0; k < b->n && c + k < 65536; k++) {
                    PdfObj *v = resolve(ctx, b->items[k], depth);
                    if (v && v->type == PO_NUM) fi->cid_w[c + k] = v->num;
                }
                i += 2;
            } else {
                PdfObj *v = i + 2 < w->n ? resolve(ctx, w->items[i + 2], depth) : NULL;
                if (!v || b->type != PO_NUM || v->type != PO_NUM) break;
                for (int k = c; k <= (int)fmin(b->num, 65535); k++) fi->cid_w[k] = v->num;
                i += 3;
            }
        }
    }
}

static FontInfo *get_font_info(PdfCtx *ctx, DrawList *dl, PdfObj *font, int depth) {
    for (int i = 0; i < ctx->nfonts; i++) if (ctx->fonts[i]->key == font) return ctx->fonts[i];
    if (ctx->nfonts >= MAX_FONTS) { skip_note("too-many-fonts"); return NULL; }
    FontInfo *fi = (FontInfo *)arena_alloc(&ctx->arena, sizeof(FontInfo));
    if (!fi) return NULL;
    memset(fi, 0, sizeof(*fi));
    fi->key = font;
    fi->default_width = 500;
    PdfObj *subtype = dict_get(font, "Subtype");
    const char *st = subtype && subtype->type == PO_NAME && subtype->sbuf ? (char *)subtype->sbuf : "";
    if (!strcmp(st, "Type0")) load_cid_font(ctx, dl, font, fi, depth);
    else if (!strcmp(st, "Type3")) skip_note("type3-font");
    else load_simple_font(ctx, dl, font, fi, depth);
    if (ctx->nfonts >= ctx->cfonts) {
        int c = ctx->cfonts ? ctx->cfonts * 2 : 16;
        FontInfo **n = (FontInfo **)realloc(ctx->fonts, (size_t)c * sizeof(*n));
        assert(n);
        ctx->fonts = n; ctx->cfonts = c;
    }
    ctx->fonts[ctx->nfonts++] = fi;
    return fi;
}

static double glyph_width_1000(const FontInfo *fi, int code) {
    if (fi->two_byte) return fi->cid_w ? fi->cid_w[code & 0xffff] : fi->default_width;
    int idx = code - fi->first_char;
    if (fi->widths && idx >= 0 && idx < fi->nwidths) return fi->widths[idx];
    return fi->default_width;
}

typedef struct { double x, y; int ctrl; } PPt; /* ctrl: a cubic control point */
typedef struct { PPt *pts; int n, cap; int closed; } SubPathBuilder;

typedef struct {
    SubPathBuilder subs[256];
    int nsubs;
    double curx, cury;
    double startx, starty;
} PathBuilder;

static void path_reset(PathBuilder *pb) { pb->nsubs = 0; pb->curx = pb->cury = 0; }

static void path_new_sub(PathBuilder *pb) {
    if (pb->nsubs >= 256) return;
    pb->subs[pb->nsubs].pts = NULL;
    pb->subs[pb->nsubs].n = 0;
    pb->subs[pb->nsubs].cap = 0;
    pb->subs[pb->nsubs].closed = 0;
    pb->nsubs++;
}

static void path_add_pt(PdfCtx *ctx, PathBuilder *pb, double x, double y, int ctrl) {
    if (pb->nsubs == 0) path_new_sub(pb);
    SubPathBuilder *s = &pb->subs[pb->nsubs - 1];
    if (ctx->path_points >= MAX_PATH_POINTS) { skip_note("path-too-long"); return; }
    if (s->n >= s->cap) {
        int ncap = s->cap ? s->cap * 2 : 16;
        PPt *np = (PPt *)realloc(s->pts, (size_t)ncap * sizeof(PPt));
        if (!np) return;
        s->pts = np; s->cap = ncap;
    }
    s->pts[s->n].x = x; s->pts[s->n].y = y; s->pts[s->n].ctrl = ctrl; s->n++;
    ctx->path_points++;
}

static void path_moveto(PdfCtx *ctx, PathBuilder *pb, double x, double y) {
    path_new_sub(pb);
    path_add_pt(ctx, pb, x, y, 0);
    pb->curx = pb->startx = x; pb->cury = pb->starty = y;
}
static void path_lineto(PdfCtx *ctx, PathBuilder *pb, double x, double y) {
    if (pb->nsubs == 0) path_moveto(ctx, pb, pb->curx, pb->cury);
    path_add_pt(ctx, pb, x, y, 0);
    pb->curx = x; pb->cury = y;
}
static void path_curveto(PdfCtx *ctx, PathBuilder *pb, double x1,double y1,double x2,double y2,double x3,double y3) {
    if (pb->nsubs == 0) path_moveto(ctx, pb, pb->curx, pb->cury);
    path_add_pt(ctx, pb, x1, y1, 1);
    path_add_pt(ctx, pb, x2, y2, 1);
    path_add_pt(ctx, pb, x3, y3, 0);
    pb->curx = x3; pb->cury = y3;
}
static void path_rect(PdfCtx *ctx, PathBuilder *pb, double x, double y, double w, double h) {
    path_moveto(ctx, pb, x, y);
    path_lineto(ctx, pb, x + w, y);
    path_lineto(ctx, pb, x + w, y + h);
    path_lineto(ctx, pb, x, y + h);
    pb->curx = x; pb->cury = y;
}
static void path_free(PathBuilder *pb) {
    for (int i = 0; i < pb->nsubs; i++) free(pb->subs[i].pts);
    pb->nsubs = 0;
}

typedef struct {
    PdfCtx *ctx;
    DrawList *dl;
    double page_h;
    PdfObj *resources;
    int depth;
} ExecCtx;

static uint8_t col255(double v) { return (uint8_t)(v >= 1 ? 255 : v > 0 ? v * 255 + 0.5 : 0); }

static DrawOp new_op(DrawOpType type, double r, double g, double b, const GState *gs) {
    DrawOp op;
    memset(&op, 0, sizeof(op));
    op.type = (uint8_t)type;
    op.r = col255(r); op.g = col255(g); op.b = col255(b);
    op.has_clip = (uint8_t)gs->has_clip;
    op.clip_x0 = (float)gs->clip_x0; op.clip_y0 = (float)gs->clip_y0;
    op.clip_x1 = (float)gs->clip_x1; op.clip_y1 = (float)gs->clip_y1;
    return op;
}

static void page_xy(ExecCtx *ec, Mat ctm, double x, double y, float *out) {
    double dx, dy;
    mat_apply(ctm, x, y, &dx, &dy);
    dy = ec->page_h - dy;
    out[0] = (float)(fabs(dx) < 1e7 ? dx : 0);
    out[1] = (float)(fabs(dy) < 1e7 ? dy : 0);
}

static void path_to_fillop(ExecCtx *ec, PathBuilder *pb, Mat ctm, double r, double g, double b, int evenodd,
                            const GState *gs) {
    DrawList *dl = ec->dl;
    DrawOp op = new_op(DRAW_FILL, r, g, b, gs);
    op.evenodd = (uint8_t)evenodd;
    op.u.path.verb0 = dl->nverbs;
    op.u.path.xy0 = dl->nxy;
    for (int i = 0; i < pb->nsubs; i++) {
        SubPathBuilder *s = &pb->subs[i];
        if (s->n < 2) continue;
        float q[6];
        page_xy(ec, ctm, s->pts[0].x, s->pts[0].y, q);
        drawlist_verb(dl, V_MOVE, q);
        for (int j = 1; j < s->n;) {
            if (s->pts[j].ctrl && j + 2 < s->n) {
                for (int k = 0; k < 3; k++) page_xy(ec, ctm, s->pts[j + k].x, s->pts[j + k].y, q + 2 * k);
                drawlist_verb(dl, V_CUBIC, q);
                j += 3;
            } else {
                page_xy(ec, ctm, s->pts[j].x, s->pts[j].y, q);
                drawlist_verb(dl, V_LINE, q);
                j++;
            }
        }
    }
    op.u.path.nverb = dl->nverbs - op.u.path.verb0;
    if (op.u.path.nverb) drawlist_push(dl, op);
}

/* One quad per straight segment.  At a joint of the chain the segment is made
 * half a width longer, which fills the corners of boxes; there are no round or
 * pointed joins otherwise. */
static void stroke_segment(ExecCtx *ec, Mat ctm, double x0, double y0, double x1, double y1,
                           double half, int joint0, int joint1,
                           double r, double g, double b, const GState *gs) {
    double dx = x1 - x0, dy = y1 - y0, len = sqrt(dx*dx+dy*dy);
    if (!(len > 1e-9)) return;
    double ux = dx / len, uy = dy / len;
    if (joint0 && (fabs(dx) < 1e-9 || fabs(dy) < 1e-9)) { x0 -= ux * half; y0 -= uy * half; }
    if (joint1 && (fabs(dx) < 1e-9 || fabs(dy) < 1e-9)) { x1 += ux * half; y1 += uy * half; }
    double nx = -uy*half, ny = ux*half;
    PathBuilder quad; path_reset(&quad);
    path_moveto(ec->ctx, &quad, x0+nx, y0+ny);
    path_lineto(ec->ctx, &quad, x1+nx, y1+ny);
    path_lineto(ec->ctx, &quad, x1-nx, y1-ny);
    path_lineto(ec->ctx, &quad, x0-nx, y0-ny);
    path_to_fillop(ec, &quad, ctm, r, g, b, 0, gs);
    path_free(&quad);
}

static void path_to_strokeops(ExecCtx *ec, PathBuilder *pb, Mat ctm, double lw, double r, double g, double b,
                               const GState *gs) {
    if (lw <= 0) lw = 0.1; /* zero width: the thinnest line the device has */
    double half = lw / 2.0;
    for (int i = 0; i < pb->nsubs; i++) {
        SubPathBuilder *s = &pb->subs[i];
        if (s->n < 2) continue;
        int closed = fabs(s->pts[0].x - s->pts[s->n-1].x) < 1e-9 && fabs(s->pts[0].y - s->pts[s->n-1].y) < 1e-9;
        for (int j = 0; j + 1 < s->n;) {
            if (s->pts[j+1].ctrl && j + 3 < s->n) {
                PPt *p = &s->pts[j];
                double px = p[0].x, py = p[0].y;
                for (int k = 1; k <= 16; k++) {
                    double t = k / 16.0, u = 1 - t;
                    double x = u*u*u*p[0].x + 3*u*u*t*p[1].x + 3*u*t*t*p[2].x + t*t*t*p[3].x;
                    double y = u*u*u*p[0].y + 3*u*u*t*p[1].y + 3*u*t*t*p[2].y + t*t*t*p[3].y;
                    stroke_segment(ec, ctm, px, py, x, y, half, 0, 0, r, g, b, gs);
                    px = x; py = y;
                }
                j += 3;
            } else {
                stroke_segment(ec, ctm, s->pts[j].x, s->pts[j].y, s->pts[j+1].x, s->pts[j+1].y, half,
                               j > 0 || closed, j + 2 < s->n || closed, r, g, b, gs);
                j++;
            }
        }
    }
}

/* forward decl for Form XObject recursion */
static void exec_content(ExecCtx *ec, const uint8_t *data, size_t len, GState gs);

/* Is the current path (in device/page space, after ctm) a single axis-
 * aligned rectangle? If so, bbox-clipping against it is exact; if not, it's
 * only an approximation and callers should note that. */
static int path_is_axis_rect(PathBuilder *pb, Mat ctm) {
    if (pb->nsubs != 1) return 0;
    SubPathBuilder *sp = &pb->subs[0];
    int n = sp->n;
    if (n < 4 || n > 5) return 0;
    if (n == 5) {
        if (fabs(sp->pts[4].x - sp->pts[0].x) > 1e-6 || fabs(sp->pts[4].y - sp->pts[0].y) > 1e-6) return 0;
        n = 4;
    }
    for (int i = 0; i < 4; i++) {
        double ax, ay, bx, by;
        mat_apply(ctm, sp->pts[i].x, sp->pts[i].y, &ax, &ay);
        mat_apply(ctm, sp->pts[(i + 1) % 4].x, sp->pts[(i + 1) % 4].y, &bx, &by);
        int horiz = fabs(by - ay) < 1e-6;
        int vert = fabs(bx - ax) < 1e-6;
        if (!horiz && !vert) return 0;
    }
    return 1;
}

/* Intersects gs->clip with the bounding box of the current path (mapped
 * through ctm into page space) -- called right after a path-painting
 * operator for a pending W/W*, per the spec's "clip takes effect after the
 * next painting op" rule. Approximates a non-rectangular clip path by its
 * bounding box (noted, since it can let through area a real clip would not;
 * a rectangular clip, by far the common case -- \includegraphics, table
 * rules, figure boxes -- is handled exactly). */
static void apply_pending_clip(ExecCtx *ec, GState *gs, PathBuilder *pb) {
    if (pb->nsubs == 0) return;
    if (!path_is_axis_rect(pb, gs->ctm)) skip_note("non-rect-clip-approx");
    double minx = 1e30, miny = 1e30, maxx = -1e30, maxy = -1e30;
    for (int s = 0; s < pb->nsubs; s++) {
        SubPathBuilder *sp = &pb->subs[s];
        for (int j = 0; j < sp->n; j++) {
            double dx, dy; mat_apply(gs->ctm, sp->pts[j].x, sp->pts[j].y, &dx, &dy);
            dy = ec->page_h - dy; /* match emit_pt_device's y-flip into page space */
            if (dx < minx) minx = dx;
            if (dx > maxx) maxx = dx;
            if (dy < miny) miny = dy;
            if (dy > maxy) maxy = dy;
        }
    }
    if (maxx <= minx || maxy <= miny) return;
    if (gs->has_clip) {
        if (minx < gs->clip_x0) minx = gs->clip_x0;
        if (miny < gs->clip_y0) miny = gs->clip_y0;
        if (maxx > gs->clip_x1) maxx = gs->clip_x1;
        if (maxy > gs->clip_y1) maxy = gs->clip_y1;
    }
    gs->has_clip = 1;
    gs->clip_x0 = minx; gs->clip_y0 = miny; gs->clip_x1 = maxx; gs->clip_y1 = maxy;
}

/* Components per sample of a colour space that is not Indexed; 0 if unknown. */
static int space_components(PdfCtx *ctx, PdfObj *cs, int depth) {
    cs = resolve(ctx, cs, depth);
    if (!cs) return 0;
    PdfObj *name = cs;
    if (cs->type == PO_ARR && cs->n > 0) name = resolve(ctx, cs->items[0], depth);
    if (!name || name->type != PO_NAME || !name->sbuf) return 0;
    const char *n = (const char *)name->sbuf;
    if (!strcmp(n, "DeviceGray") || !strcmp(n, "CalGray")) return 1;
    if (!strcmp(n, "DeviceRGB") || !strcmp(n, "CalRGB")) return 3;
    if (!strcmp(n, "DeviceCMYK")) return 4;
    if (!strcmp(n, "ICCBased") && cs->type == PO_ARR && cs->n > 1) {
        /* the profile is not applied: its component count picks the space */
        int k = (int)num_or(ctx, resolve(ctx, cs->items[1], depth), "N", 0, depth);
        return k == 1 || k == 3 || k == 4 ? k : 0;
    }
    return 0;
}

static void to_rgb(const uint8_t *s, int ncomp, uint8_t *out) {
    if (ncomp == 3) { out[0] = s[0]; out[1] = s[1]; out[2] = s[2]; }
    else if (ncomp == 1) { out[0] = out[1] = out[2] = s[0]; }
    else for (int k = 0; k < 3; k++) out[k] = (uint8_t)(s[k] + s[3] > 255 ? 0 : 255 - s[k] - s[3]);
}

/* Samples of a non-JPEG image as malloc'd RGB, or NULL (named). */
static uint8_t *image_to_rgb(ExecCtx *ec, PdfObj *xobj, const uint8_t *dec, size_t declen, int w, int h) {
    PdfCtx *ctx = ec->ctx;
    int depth = ec->depth;
    int bpc = (int)num_or(ctx, xobj, "BitsPerComponent", 8, depth);
    PdfObj *cs = resolve(ctx, dict_get(xobj, "ColorSpace"), depth);
    if (cs && cs->type == PO_NAME && ec->resources) { /* a name from the resources */
        PdfObj *all = resolve(ctx, dict_get(ec->resources, "ColorSpace"), depth);
        PdfObj *named = resolve(ctx, dict_get(all, (char *)cs->sbuf), depth);
        if (named) cs = named;
    }
    uint8_t palette[256 * 3];
    int ncomp = space_components(ctx, cs, depth), indexed = 0, entries = 0;
    if (!ncomp && cs && cs->type == PO_ARR && cs->n == 4) {
        PdfObj *n0 = resolve(ctx, cs->items[0], depth);
        int base = space_components(ctx, cs->items[1], depth);
        PdfObj *hival = resolve(ctx, cs->items[2], depth), *look = resolve(ctx, cs->items[3], depth);
        if (n0 && n0->type == PO_NAME && n0->sbuf && !strcmp((char *)n0->sbuf, "Indexed") && base &&
            hival && hival->type == PO_NUM && hival->num >= 0 && hival->num <= 255 && look) {
            size_t n = 0;
            uint8_t *own = NULL;
            const uint8_t *p = NULL;
            if (look->type == PO_STR) { p = look->sbuf; n = (size_t)look->slen; }
            else if (look->type == PO_STREAM) { own = decode_stream(ctx, look, &n, depth); p = own; }
            entries = (int)hival->num + 1;
            memset(palette, 0, sizeof(palette));
            for (int i = 0; i < entries && p && (size_t)(i + 1) * (size_t)base <= n; i++)
                to_rgb(p + (size_t)i * (size_t)base, base, palette + 3 * i);
            free(own);
            indexed = 1;
            ncomp = 1;
        }
    }
    if (!ncomp) { skip_note("image-colorspace"); return NULL; }
    if (!(bpc == 8 || (ncomp == 1 && (bpc == 1 || bpc == 2 || bpc == 4)))) { skip_note("image-bitdepth"); return NULL; }
    size_t row = ((size_t)w * (size_t)ncomp * (size_t)bpc + 7) / 8;
    if (w <= 0 || h <= 0 || row * (size_t)h > declen) { skip_note("image-truncated"); return NULL; }
    uint8_t *rgb = (uint8_t *)malloc((size_t)w * (size_t)h * 3);
    if (!rgb) { skip_note("image-too-large"); return NULL; }
    for (int y = 0; y < h; y++) {
        const uint8_t *s = dec + (size_t)y * row;
        for (int x = 0; x < w; x++) {
            uint8_t *out = rgb + ((size_t)y * (size_t)w + (size_t)x) * 3;
            if (bpc == 8 && !indexed) { to_rgb(s + (size_t)x * (size_t)ncomp, ncomp, out); continue; }
            int bit = x * bpc, v = (s[bit / 8] >> (8 - bpc - bit % 8)) & ((1 << bpc) - 1);
            if (indexed) memcpy(out, palette + 3 * (v < entries ? v : 0), 3);
            else out[0] = out[1] = out[2] = (uint8_t)(v * 255 / ((1 << bpc) - 1));
        }
    }
    return rgb;
}

static void draw_image_xobject(ExecCtx *ec, PdfObj *xobj, GState gs) {
    PdfCtx *ctx = ec->ctx;
    double w = num_or(ctx, xobj, "Width", 0, ec->depth);
    double h = num_or(ctx, xobj, "Height", 0, ec->depth);
    if (w <= 0 || h <= 0 || w > MAX_IMAGE_DIM || h > MAX_IMAGE_DIM) { skip_note("image-bad-dims"); return; }
    PdfObj *filt = resolve(ctx, dict_get(xobj, "Filter"), ec->depth);
    const char *fname = "";
    if (filt && filt->type == PO_NAME) fname = (const char *)filt->sbuf;
    else if (filt && filt->type == PO_ARR && filt->n > 0) {
        PdfObj *last = resolve(ctx, filt->items[filt->n - 1], ec->depth);
        if (last && last->type == PO_NAME) fname = (const char *)last->sbuf;
    }
    uint8_t *rgb = NULL; int iw = (int)w, ih = (int)h;
    PdfObj *mask = resolve(ctx, dict_get(xobj, "ImageMask"), ec->depth);
    if (mask && mask->type == PO_BOOL && mask->boolean) { skip_note("image-mask"); return; }
    if (dict_get(xobj, "SMask") || dict_get(xobj, "Mask")) skip_note("transparency");
    size_t declen = 0;
    uint8_t *dec = decode_stream(ctx, xobj, &declen, ec->depth);   /* DCT is left as JPEG */
    if (!dec) { skip_note("image-decode-failed"); return; }
    if (strcmp(fname, "DCTDecode") == 0) {
        int comp;
        rgb = declen <= 0x7fffffff ? stbi_load_from_memory(dec, (int)declen, &iw, &ih, &comp, 3) : NULL;
        free(dec);
        if (!rgb) { skip_note("jpeg-decode-failed"); return; }
        if (iw > MAX_IMAGE_DIM || ih > MAX_IMAGE_DIM) { free(rgb); skip_note("image-bad-dims"); return; }
    } else {
        rgb = image_to_rgb(ec, xobj, dec, declen, iw, ih);
        free(dec);
        if (!rgb) return;
    }
    /* unit square corners through CTM -> axis-aligned bbox (exact for translate+scale, approximate under rotation) */
    double xs[4], ys[4];
    mat_apply(gs.ctm, 0, 0, &xs[0], &ys[0]);
    mat_apply(gs.ctm, 1, 0, &xs[1], &ys[1]);
    mat_apply(gs.ctm, 1, 1, &xs[2], &ys[2]);
    mat_apply(gs.ctm, 0, 1, &xs[3], &ys[3]);
    double x0=xs[0],x1=xs[0],y0=ys[0],y1=ys[0];
    for (int i=1;i<4;i++){ if(xs[i]<x0)x0=xs[i]; if(xs[i]>x1)x1=xs[i]; if(ys[i]<y0)y0=ys[i]; if(ys[i]>y1)y1=ys[i]; }
    DrawOp op = new_op(DRAW_IMAGE, 0, 0, 0, &gs);
    op.u.image.x0 = (float)x0; op.u.image.x1 = (float)x1;
    op.u.image.y0 = (float)(ec->page_h - y1); op.u.image.y1 = (float)(ec->page_h - y0);
    op.u.image.w = iw; op.u.image.h = ih; op.u.image.rgb = rgb;
    drawlist_push(ec->dl, op);
}

static void draw_form_xobject(ExecCtx *ec, PdfObj *xobj, GState gs) {
    if (ec->depth + 1 > MAX_FORM_DEPTH) { skip_note("form-too-deep"); return; }
    PdfCtx *ctx = ec->ctx;
    PdfObj *mtxo = resolve(ctx, dict_get(xobj, "Matrix"), ec->depth);
    if (mtxo && mtxo->type == PO_ARR && mtxo->n == 6) {
        Mat m = { mtxo->items[0]->num, mtxo->items[1]->num, mtxo->items[2]->num,
                  mtxo->items[3]->num, mtxo->items[4]->num, mtxo->items[5]->num };
        gs.ctm = mat_mul(m, gs.ctm);
    }
    PdfObj *res = resolve(ctx, dict_get(xobj, "Resources"), ec->depth);
    PdfObj *saved_res = ec->resources;
    if (res) ec->resources = res;
    size_t declen = 0;
    uint8_t *dec = decode_stream(ctx, xobj, &declen, ec->depth);
    if (dec) {
        ec->depth++;
        exec_content(ec, dec, declen, gs);
        ec->depth--;
        free(dec);
    }
    ec->resources = saved_res;
}

static void show_text(ExecCtx *ec, GState *gs, Mat *Tm, const uint8_t *s, int slen) {
    if (!gs->font) { skip_note("text-no-font"); return; }
    FontInfo *fi = get_font_info(ec->ctx, ec->dl, gs->font, ec->depth);
    if (!fi) return;
    if (gs->Tr == 1 || gs->Tr == 2) skip_note("text-outline-stroke");
    int step = fi->two_byte ? 2 : 1;
    for (int i = 0; i + step <= slen; i += step) {
        int code = fi->two_byte ? s[i] << 8 | s[i + 1] : s[i];
        double w0 = glyph_width_1000(fi, code) / 1000.0;
        if (gs->Tr != 3 /* invisible */) {
            Mat scale = { gs->Tfs * gs->Tz, 0, 0, gs->Tfs, 0, gs->Trise };
            Mat trm = mat_mul(scale, mat_mul(*Tm, gs->ctm));
            if (fi->face) {
                int gid = !fi->two_byte ? fi->gid[code]
                          : fi->face->kind == FACE_CFF ? cff_gid_for_cid(&fi->face->cff, code)
                          : fi->cid_gid ? (code < fi->ncid_gid ? fi->cid_gid[code] : 0) : code;
                if (gid >= 0) {
                    DrawOp op = new_op(DRAW_GLYPH, gs->fill_r, gs->fill_g, gs->fill_b, gs);
                    op.u.glyph.face = fi->face;
                    op.u.glyph.gid = gid;
                    float *m = op.u.glyph.m;
                    m[0] = (float)trm.a; m[1] = (float)-trm.b; m[2] = (float)trm.c; m[3] = (float)-trm.d;
                    m[4] = (float)trm.e; m[5] = (float)(ec->page_h - trm.f);
                    drawlist_push(ec->dl, op);
                }
            } else if (code != 32 && w0 > 0.0005) {
                /* no outlines: a box shows where the letter belongs */
                PathBuilder pb; path_reset(&pb);
                path_rect(ec->ctx, &pb, 0.08 * w0, 0.0, 0.78 * w0, 0.62);
                path_to_fillop(ec, &pb, trm, gs->fill_r, gs->fill_g, gs->fill_b, 0, gs);
                path_free(&pb);
            }
        }
        double tx = (w0 * gs->Tfs + gs->Tc + (!fi->two_byte && code == 32 ? gs->Tw : 0)) * gs->Tz;
        Mat adv = { 1, 0, 0, 1, tx, 0 };
        *Tm = mat_mul(adv, *Tm);
    }
}

#define MAX_OPS 48
typedef struct { PdfObj *vals[MAX_OPERAND_STACK]; int n; } OpStack;
static void opstack_push(OpStack *s, PdfObj *v) { if (s->n < MAX_OPERAND_STACK) s->vals[s->n++] = v; }
static double opnum(OpStack *s, int idx_from_end) {
    int i = s->n - 1 - idx_from_end;
    if (i < 0 || i >= s->n || !s->vals[i] || s->vals[i]->type != PO_NUM) return 0;
    return s->vals[i]->num;
}

static void exec_content(ExecCtx *ec, const uint8_t *data, size_t len, GState gs0) {
    Buf b = { data, len };
    size_t p = 0;
    GState stack[MAX_GSTATE_DEPTH];
    int sp = 0;
    GState gs = gs0;
    Mat Tm = mat_identity(), Tlm = mat_identity();
    PathBuilder pb; path_reset(&pb);
    OpStack ops; ops.n = 0;
    int pending_clip = 0;

    while (p < b.len) {
        if (++ec->ctx->content_steps > MAX_CONTENT_STEPS) { skip_note("content-step-limit"); break; }
        size_t before = p;
        PdfObj *val = parse_value(&ec->ctx->arena, &b, &p, 0);
        if (val) { opstack_push(&ops, val); continue; }
        /* operator keyword */
        p = skip_ws(&b, before);
        size_t kstart = p;
        while (p < b.len && !is_ws(b.buf[p]) && !is_delim(b.buf[p])) p++;
        if (p == kstart) { p = kstart + 1; continue; } /* stray delimiter; skip a byte */
        char kw[8]; size_t kn = p - kstart; if (kn >= sizeof(kw)) kn = sizeof(kw) - 1;
        memcpy(kw, b.buf + kstart, kn); kw[kn] = 0;

        if (!strcmp(kw, "q")) { if (sp < MAX_GSTATE_DEPTH) stack[sp++] = gs; }
        else if (!strcmp(kw, "Q")) { if (sp > 0) gs = stack[--sp]; }
        else if (!strcmp(kw, "cm")) {
            Mat m = { opnum(&ops,5), opnum(&ops,4), opnum(&ops,3), opnum(&ops,2), opnum(&ops,1), opnum(&ops,0) };
            gs.ctm = mat_mul(m, gs.ctm);
        }
        else if (!strcmp(kw, "w")) { gs.line_width = opnum(&ops,0); }
        else if (!strcmp(kw, "g")) { gs.fill_pattern = 0; gs.fill_r=gs.fill_g=gs.fill_b=opnum(&ops,0); }
        else if (!strcmp(kw, "G")) { gs.stroke_pattern = 0; gs.stroke_r=gs.stroke_g=gs.stroke_b=opnum(&ops,0); }
        else if (!strcmp(kw, "rg")) { gs.fill_pattern = 0; gs.fill_r=opnum(&ops,2); gs.fill_g=opnum(&ops,1); gs.fill_b=opnum(&ops,0); }
        else if (!strcmp(kw, "RG")) { gs.stroke_pattern = 0; gs.stroke_r=opnum(&ops,2); gs.stroke_g=opnum(&ops,1); gs.stroke_b=opnum(&ops,0); }
        else if (!strcmp(kw, "k")) { gs.fill_pattern = 0;
            double c=opnum(&ops,3),m=opnum(&ops,2),y=opnum(&ops,1),kk=opnum(&ops,0);
            gs.fill_r=1-(c>1-kk?1:c+kk); gs.fill_g=1-(m>1-kk?1:m+kk); gs.fill_b=1-(y>1-kk?1:y+kk);
        }
        else if (!strcmp(kw, "K")) { gs.stroke_pattern = 0;
            double c=opnum(&ops,3),m=opnum(&ops,2),y=opnum(&ops,1),kk=opnum(&ops,0);
            gs.stroke_r=1-(c>1-kk?1:c+kk); gs.stroke_g=1-(m>1-kk?1:m+kk); gs.stroke_b=1-(y>1-kk?1:y+kk);
        }
        else if (!strcmp(kw, "sc") || !strcmp(kw, "scn") || !strcmp(kw, "SC") || !strcmp(kw, "SCN")) {
            int stroke = kw[0] == 'S';
            double *r = stroke ? &gs.stroke_r : &gs.fill_r, *g = stroke ? &gs.stroke_g : &gs.fill_g;
            double *bl = stroke ? &gs.stroke_b : &gs.fill_b;
            int *pattern = stroke ? &gs.stroke_pattern : &gs.fill_pattern;
            *pattern = 0;
            if (ops.n >= 1 && ops.vals[ops.n-1]->type == PO_NAME) { *pattern = 1; skip_note("pattern-color"); }
            else if (ops.n >= 4) { /* CMYK */
                double k = opnum(&ops,0);
                *r = 1 - fmin(1, opnum(&ops,3) + k); *g = 1 - fmin(1, opnum(&ops,2) + k); *bl = 1 - fmin(1, opnum(&ops,1) + k);
            }
            else if (ops.n == 3) { *r = opnum(&ops,2); *g = opnum(&ops,1); *bl = opnum(&ops,0); }
            else if (ops.n >= 1) { *r = *g = *bl = opnum(&ops,0); }
        }
        else if (!strcmp(kw, "cs")) { gs.fill_pattern = 0; }
        else if (!strcmp(kw, "CS")) { gs.stroke_pattern = 0; }
        else if (!strcmp(kw, "m")) { path_moveto(ec->ctx, &pb, opnum(&ops,1), opnum(&ops,0)); }
        else if (!strcmp(kw, "l")) { path_lineto(ec->ctx, &pb, opnum(&ops,1), opnum(&ops,0)); }
        else if (!strcmp(kw, "c")) { path_curveto(ec->ctx, &pb, opnum(&ops,5),opnum(&ops,4),opnum(&ops,3),opnum(&ops,2),opnum(&ops,1),opnum(&ops,0)); }
        else if (!strcmp(kw, "v")) { path_curveto(ec->ctx, &pb, pb.curx,pb.cury,opnum(&ops,3),opnum(&ops,2),opnum(&ops,1),opnum(&ops,0)); }
        else if (!strcmp(kw, "y")) { path_curveto(ec->ctx, &pb, opnum(&ops,3),opnum(&ops,2),opnum(&ops,1),opnum(&ops,0),opnum(&ops,1),opnum(&ops,0)); }
        else if (!strcmp(kw, "h")) { if (pb.nsubs>0) path_lineto(ec->ctx, &pb, pb.startx, pb.starty); }
        else if (!strcmp(kw, "re")) {
            path_rect(ec->ctx, &pb, opnum(&ops,3), opnum(&ops,2), opnum(&ops,1), opnum(&ops,0));
        }
        else if (!strcmp(kw, "f") || !strcmp(kw, "F") || !strcmp(kw, "f*")) {
            if (!gs.fill_pattern) path_to_fillop(ec, &pb, gs.ctm, gs.fill_r, gs.fill_g, gs.fill_b, kw[strlen(kw)-1]=='*', &gs);
            if (pending_clip) { apply_pending_clip(ec, &gs, &pb); pending_clip = 0; }
            path_free(&pb); path_reset(&pb);
        }
        else if (!strcmp(kw, "S") || !strcmp(kw, "s")) {
            if (kw[0]=='s' && pb.nsubs>0) path_lineto(ec->ctx, &pb, pb.startx, pb.starty);
            if (!gs.stroke_pattern) path_to_strokeops(ec, &pb, gs.ctm, gs.line_width, gs.stroke_r, gs.stroke_g, gs.stroke_b, &gs);
            if (pending_clip) { apply_pending_clip(ec, &gs, &pb); pending_clip = 0; }
            path_free(&pb); path_reset(&pb);
        }
        else if (!strcmp(kw, "B") || !strcmp(kw, "B*") || !strcmp(kw, "b") || !strcmp(kw, "b*")) {
            if (kw[0]=='b' && pb.nsubs>0) path_lineto(ec->ctx, &pb, pb.startx, pb.starty);
            if (!gs.fill_pattern) path_to_fillop(ec, &pb, gs.ctm, gs.fill_r, gs.fill_g, gs.fill_b, strchr(kw,'*')!=NULL, &gs);
            if (!gs.stroke_pattern) path_to_strokeops(ec, &pb, gs.ctm, gs.line_width, gs.stroke_r, gs.stroke_g, gs.stroke_b, &gs);
            if (pending_clip) { apply_pending_clip(ec, &gs, &pb); pending_clip = 0; }
            path_free(&pb); path_reset(&pb);
        }
        else if (!strcmp(kw, "n")) {
            if (pending_clip) { apply_pending_clip(ec, &gs, &pb); pending_clip = 0; }
            path_free(&pb); path_reset(&pb);
        }
        else if (!strcmp(kw, "W") || !strcmp(kw, "W*")) { pending_clip = 1; }
        else if (!strcmp(kw, "gs")) {
            PdfObj *name = ops.n >= 1 ? ops.vals[ops.n-1] : NULL;
            PdfObj *all = resolve(ec->ctx, dict_get(ec->resources, "ExtGState"), ec->depth);
            PdfObj *g = name && name->type == PO_NAME ? resolve(ec->ctx, dict_get(all, (char *)name->sbuf), ec->depth) : NULL;
            PdfObj *bm = resolve(ec->ctx, dict_get(g, "BM"), ec->depth);
            PdfObj *sm = resolve(ec->ctx, dict_get(g, "SMask"), ec->depth);
            if (!g) skip_note("ext-gstate-missing");
            if (num_or(ec->ctx, g, "ca", 1, ec->depth) < 1 || num_or(ec->ctx, g, "CA", 1, ec->depth) < 1 ||
                (bm && bm->type == PO_NAME && strcmp((char *)bm->sbuf, "Normal") && strcmp((char *)bm->sbuf, "Compatible")) ||
                (sm && !(sm->type == PO_NAME && !strcmp((char *)sm->sbuf, "None"))))
                skip_note("transparency");
        }
        else if (!strcmp(kw, "sh")) { skip_note("shading"); }
        else if (!strcmp(kw, "BT")) { Tm = mat_identity(); Tlm = mat_identity(); }
        else if (!strcmp(kw, "ET")) { }
        else if (!strcmp(kw, "Tc")) { gs.Tc = opnum(&ops,0); }
        else if (!strcmp(kw, "Tw")) { gs.Tw = opnum(&ops,0); }
        else if (!strcmp(kw, "Tz")) { gs.Tz = opnum(&ops,0) / 100.0; }
        else if (!strcmp(kw, "TL")) { gs.TL = opnum(&ops,0); }
        else if (!strcmp(kw, "Ts")) { gs.Trise = opnum(&ops,0); }
        else if (!strcmp(kw, "Tr")) { gs.Tr = (int)opnum(&ops,0); }
        else if (!strcmp(kw, "Tf")) {
            gs.Tfs = opnum(&ops,0);
            PdfObj *nameobj = ops.n >= 2 ? ops.vals[ops.n-2] : NULL;
            PdfObj *fontdict = NULL;
            if (nameobj && nameobj->type == PO_NAME) {
                PdfObj *fonts = resolve(ec->ctx, dict_get(ec->resources, "Font"), ec->depth);
                PdfObj *fo = fonts ? dict_get(fonts, (char *)nameobj->sbuf) : NULL;
                fontdict = resolve(ec->ctx, fo, ec->depth);
            }
            gs.font = fontdict;
        }
        else if (!strcmp(kw, "Td")) {
            Mat tr = {1,0,0,1, opnum(&ops,1), opnum(&ops,0)};
            Tlm = mat_mul(tr, Tlm); Tm = Tlm;
        }
        else if (!strcmp(kw, "TD")) {
            gs.TL = -opnum(&ops,0);
            Mat tr = {1,0,0,1, opnum(&ops,1), opnum(&ops,0)};
            Tlm = mat_mul(tr, Tlm); Tm = Tlm;
        }
        else if (!strcmp(kw, "Tm")) {
            Tlm.a=opnum(&ops,5); Tlm.b=opnum(&ops,4); Tlm.c=opnum(&ops,3);
            Tlm.d=opnum(&ops,2); Tlm.e=opnum(&ops,1); Tlm.f=opnum(&ops,0);
            Tm = Tlm;
        }
        else if (!strcmp(kw, "T*")) {
            Mat tr = {1,0,0,1, 0, -gs.TL};
            Tlm = mat_mul(tr, Tlm); Tm = Tlm;
        }
        else if (!strcmp(kw, "Tj")) {
            if (ops.n >= 1 && ops.vals[ops.n-1]->type == PO_STR)
                show_text(ec, &gs, &Tm, ops.vals[ops.n-1]->sbuf, ops.vals[ops.n-1]->slen);
        }
        else if (!strcmp(kw, "'") || !strcmp(kw, "\"")) {
            Mat tr = {1,0,0,1, 0, -gs.TL};
            Tlm = mat_mul(tr, Tlm); Tm = Tlm;
            PdfObj *str = ops.n >= 1 ? ops.vals[ops.n-1] : NULL;
            if (!strcmp(kw, "\"") && ops.n >= 3) {
                gs.Tw = opnum(&ops,2); gs.Tc = opnum(&ops,1);
            }
            if (str && str->type == PO_STR) show_text(ec, &gs, &Tm, str->sbuf, str->slen);
        }
        else if (!strcmp(kw, "TJ")) {
            PdfObj *arr = ops.n >= 1 ? ops.vals[ops.n-1] : NULL;
            if (arr && arr->type == PO_ARR) {
                for (int i = 0; i < arr->n; i++) {
                    PdfObj *it = arr->items[i];
                    if (it->type == PO_STR) show_text(ec, &gs, &Tm, it->sbuf, it->slen);
                    else if (it->type == PO_NUM) {
                        double tx = (-it->num / 1000.0) * gs.Tfs * gs.Tz;
                        Mat adv = {1,0,0,1, tx, 0};
                        Tm = mat_mul(adv, Tm);
                    }
                }
            }
        }
        else if (!strcmp(kw, "Do")) {
            PdfObj *nameobj = ops.n >= 1 ? ops.vals[ops.n-1] : NULL;
            if (nameobj && nameobj->type == PO_NAME) {
                PdfObj *xobjs = resolve(ec->ctx, dict_get(ec->resources, "XObject"), ec->depth);
                PdfObj *xo = xobjs ? resolve(ec->ctx, dict_get(xobjs, (char*)nameobj->sbuf), ec->depth) : NULL;
                if (xo && xo->type == PO_STREAM) {
                    PdfObj *st = dict_get(xo, "Subtype");
                    if (st && st->type == PO_NAME && !strcmp((char*)st->sbuf, "Image")) draw_image_xobject(ec, xo, gs);
                    else if (st && st->type == PO_NAME && !strcmp((char*)st->sbuf, "Form")) draw_form_xobject(ec, xo, gs);
                    else skip_note("xobject-subtype");
                } else skip_note("xobject-missing");
            }
        }
        else if (!strcmp(kw, "BI")) {
            skip_note("inline-image");
            /* scan past "ID ... EI" conservatively */
            size_t q = p;
            while (q + 2 <= b.len && !(b.buf[q]=='I' && b.buf[q+1]=='D')) q++;
            q += 2;
            while (q + 2 <= b.len && !(b.buf[q]=='E' && b.buf[q+1]=='I' && (q==0 || is_ws(b.buf[q-1])))) q++;
            p = q + 2 <= b.len ? q + 2 : b.len;
        }
        else if (!strcmp(kw, "BMC") || !strcmp(kw, "BDC") || !strcmp(kw, "EMC") || !strcmp(kw, "MP") || !strcmp(kw, "DP")) { }
        else if (!strcmp(kw, "d")) {
            if (ops.n >= 2 && ops.vals[ops.n-2]->type == PO_ARR && ops.vals[ops.n-2]->n > 0) skip_note("dash-pattern");
        }
        else if (!strcmp(kw, "J") || !strcmp(kw, "j") || !strcmp(kw, "M") ||
                 !strcmp(kw, "ri") || !strcmp(kw, "i") || !strcmp(kw, "d0") || !strcmp(kw, "d1")) { }
        else { skip_note(kw); }
        ops.n = 0;
    }
    path_free(&pb);
}

/* ---------------- top-level entry ---------------- */
int pdf_read_page(const uint8_t *buf, size_t len, int page_num, DrawList *out) {
    PdfCtx ctx; memset(&ctx, 0, sizeof(ctx));
    ctx.buf.buf = buf; ctx.buf.len = len;
    arena_init(&ctx.arena);

    size_t tail = len > 2048 ? len - 2048 : 0;
    long startxref = -1;
    for (size_t i = len; i-- > tail; ) {
        if (i + 9 <= len && memcmp(buf + i, "startxref", 9) == 0) {
            size_t p = skip_ws(&ctx.buf, i + 9);
            startxref = atol((const char *)buf + p);
            break;
        }
    }
    long seen[MAX_XREF_CHAIN]; int nseen = 0;
    int ok = 0;
    if (startxref >= 0) ok = (parse_any_xref_at(&ctx, startxref, 0, seen, &nseen) == 0);
    PdfObj *root = ctx.trailer ? resolve(&ctx, dict_get(ctx.trailer, "Root"), 0) : NULL;
    if (!ok || !root) {
        brute_force_scan(&ctx);
        root = ctx.trailer ? resolve(&ctx, dict_get(ctx.trailer, "Root"), 0) : NULL;
    }

    drawlist_init(out, 612, 792); /* US Letter default until we know better */
    if (!root) { skip_note("pdf-structure-unreadable"); arena_free(&ctx.arena); free(ctx.xref); free(ctx.cache); return 1; }
    PdfObj *pages = resolve(&ctx, dict_get(root, "Pages"), 0);
    if (!pages) { skip_note("pdf-no-pages"); arena_free(&ctx.arena); free(ctx.xref); free(ctx.cache); return 1; }

    int remaining = page_num;
    int visited = 0;
    Inherited inh; memset(&inh, 0, sizeof(inh));
    Inherited found_inh; memset(&found_inh, 0, sizeof(found_inh));
    PdfObj *page = find_page_rec(&ctx, pages, &remaining, 0, &visited, inh, &found_inh);
    if (!page) { skip_note("page-not-found"); arena_free(&ctx.arena); free(ctx.xref); free(ctx.cache); return 1; }

    double mb[4] = {0,0,612,792};
    if (found_inh.have_mediabox) memcpy(mb, found_inh.mediabox, sizeof(mb));
    double pw = mb[2]-mb[0], ph = mb[3]-mb[1];
    if (pw <= 0 || pw > 20000) pw = 612;
    if (ph <= 0 || ph > 20000) ph = 792;
    out->page_w = (float)pw; out->page_h = (float)ph;

    PdfObj *contents = resolve(&ctx, dict_get(page, "Contents"), 0);
    uint8_t *combined = NULL; size_t combined_len = 0, combined_cap = 0;
    PdfObj *carr[1]; carr[0] = contents;
    PdfObj **list = carr; int nlist = 1;
    if (contents && contents->type == PO_ARR) { list = contents->items; nlist = contents->n; }
    for (int i = 0; i < nlist; i++) {
        PdfObj *so = resolve(&ctx, list[i], 0);
        if (!so || so->type != PO_STREAM) continue;
        size_t dl2 = 0;
        uint8_t *dec = decode_stream(&ctx, so, &dl2, 0);
        if (!dec) continue;
        size_t need = combined_len + dl2 + 1;
        if (need > combined_cap) {
            size_t ncap = need * 2;
            uint8_t *nb = (uint8_t *)realloc(combined, ncap);
            if (!nb) { free(dec); continue; }
            combined = nb; combined_cap = ncap;
        }
        memcpy(combined + combined_len, dec, dl2);
        combined_len += dl2;
        combined[combined_len++] = '\n';
        free(dec);
    }

    ExecCtx ec; ec.ctx = &ctx; ec.dl = out; ec.page_h = ph;
    ec.resources = found_inh.resources; ec.depth = 0;
    GState gs; memset(&gs, 0, sizeof(gs));
    gs.ctm = mat_identity();
    if (mb[0] != 0 || mb[1] != 0) gs.ctm = mat_mul((Mat){1,0,0,1,-mb[0],-mb[1]}, gs.ctm);
    gs.fill_r = gs.fill_g = gs.fill_b = 0;
    gs.stroke_r = gs.stroke_g = gs.stroke_b = 0;
    gs.line_width = 1; gs.Tz = 1;

    if (combined) exec_content(&ec, combined, combined_len, gs);
    else skip_note("page-no-content");

    free(combined);
    free(ctx.fonts);
    arena_free(&ctx.arena);
    free(ctx.xref);
    free(ctx.cache);
    return 0;
}
