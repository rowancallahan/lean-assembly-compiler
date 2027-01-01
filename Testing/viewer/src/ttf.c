#include "ttf.h"
#include <string.h>

static uint32_t u8(const Ttf *t, size_t o) { return o < t->n ? t->d[o] : 0; }
static uint32_t u16(const Ttf *t, size_t o) { return (u8(t, o) << 8) | u8(t, o + 1); }
static uint32_t u32(const Ttf *t, size_t o) { return (u16(t, o) << 16) | u16(t, o + 2); }
static int s16(const Ttf *t, size_t o) { return (int16_t)u16(t, o); }

static uint32_t table(const Ttf *t, const char *tag) {
    uint32_t n = u16(t, 4);
    for (uint32_t i = 0; i < n; i++) {
        size_t rec = 12 + 16 * (size_t)i;
        if (rec + 16 > t->n) break;
        if (memcmp(t->d + rec, tag, 4) == 0) {
            uint32_t off = u32(t, rec + 8);
            return off < t->n ? off : 0;
        }
    }
    return 0;
}

int ttf_open(Ttf *t, const uint8_t *data, size_t len) {
    memset(t, 0, sizeof(*t));
    t->d = data; t->n = len;
    if (len < 12) return 1;
    uint32_t head = table(t, "head"), maxp = table(t, "maxp"), hhea = table(t, "hhea");
    t->glyf = table(t, "glyf");
    t->loca = table(t, "loca");
    t->hmtx = table(t, "hmtx");
    if (!head || !maxp || !t->glyf || !t->loca) return 1;
    t->units = (int)u16(t, head + 18);
    t->long_loca = s16(t, head + 50) != 0;
    t->nglyphs = (int)u16(t, maxp + 4);
    if (hhea) {
        t->ascent = s16(t, hhea + 4);
        t->descent = s16(t, hhea + 6);
        t->linegap = s16(t, hhea + 8);
        t->nhmetrics = (int)u16(t, hhea + 34);
    }
    if (t->units <= 0) return 1;
    uint32_t cmap = table(t, "cmap");
    if (cmap) {
        uint32_t n = u16(t, cmap + 2);
        for (uint32_t i = 0; i < n && i < 64; i++) {
            size_t rec = cmap + 4 + 8 * (size_t)i;
            uint32_t pid = u16(t, rec), eid = u16(t, rec + 2);
            uint32_t off = cmap + u32(t, rec + 4);
            if (off >= t->n) continue;
            if (pid == 3 && eid == 0) t->cmap_sym = off;
            else if (pid == 1 && eid == 0) t->cmap_mac = off;
            else if ((pid == 3 && eid == 10) || (pid == 0 && !t->cmap_uni) ||
                     (pid == 3 && eid == 1 && (!t->cmap_uni || u16(t, t->cmap_uni) != 12)))
                t->cmap_uni = off;
        }
    }
    return 0;
}

static int lookup(const Ttf *t, uint32_t sub, uint32_t cp) {
    if (!sub) return 0;
    uint32_t fmt = u16(t, sub), gid = 0;
    if (fmt == 0) {
        gid = cp < 256 ? u8(t, sub + 6 + cp) : 0;
    } else if (fmt == 6) {
        uint32_t first = u16(t, sub + 6), count = u16(t, sub + 8);
        if (cp >= first && cp - first < count) gid = u16(t, sub + 10 + 2 * (size_t)(cp - first));
    } else if (fmt == 4 && cp <= 0xffff) {
        uint32_t segs = u16(t, sub + 6) / 2;
        size_t ends = sub + 14, starts = ends + 2 * (size_t)segs + 2;
        size_t deltas = starts + 2 * (size_t)segs, ranges = deltas + 2 * (size_t)segs;
        for (uint32_t i = 0; i < segs; i++) {
            if (u16(t, ends + 2 * (size_t)i) < cp) continue;
            uint32_t start = u16(t, starts + 2 * (size_t)i);
            if (cp < start) break;
            uint32_t delta = u16(t, deltas + 2 * (size_t)i);
            uint32_t ro = u16(t, ranges + 2 * (size_t)i);
            if (ro == 0) {
                gid = (cp + delta) & 0xffff;
            } else {
                gid = u16(t, ranges + 2 * (size_t)i + ro + 2 * (size_t)(cp - start));
                if (gid) gid = (gid + delta) & 0xffff;
            }
            break;
        }
    } else if (fmt == 12) {
        uint32_t n = u32(t, sub + 12);
        if (n > 100000) n = 100000;
        for (uint32_t i = 0; i < n; i++) {
            size_t g = sub + 16 + 12 * (size_t)i;
            if (g + 12 > t->n) break;
            uint32_t a = u32(t, g), b = u32(t, g + 4);
            if (cp >= a && cp <= b) { gid = u32(t, g + 8) + (cp - a); break; }
        }
    }
    return gid < (uint32_t)t->nglyphs ? (int)gid : 0;
}

int ttf_glyph_unicode(const Ttf *t, uint32_t cp) { return lookup(t, t->cmap_uni, cp); }
int ttf_glyph_mac(const Ttf *t, int code) { return lookup(t, t->cmap_mac, (uint32_t)code); }
int ttf_glyph_symbol(const Ttf *t, int code) {
    int g = lookup(t, t->cmap_sym, 0xf000u + (uint32_t)code);
    return g ? g : lookup(t, t->cmap_sym, (uint32_t)code);
}

int ttf_advance(const Ttf *t, int gid) {
    if (!t->hmtx || t->nhmetrics <= 0 || gid < 0) return 0;
    int i = gid < t->nhmetrics ? gid : t->nhmetrics - 1;
    return (int)u16(t, t->hmtx + 4 * (size_t)i);
}

/* ---- glyf ---- */

#define MAX_POINTS 4000
#define MAX_DEPTH 6

static int glyph_span(const Ttf *t, int gid, size_t *start, size_t *end) {
    if (gid < 0 || gid >= t->nglyphs) return 0;
    uint32_t a, b;
    if (t->long_loca) {
        a = u32(t, t->loca + 4 * (size_t)gid);
        b = u32(t, t->loca + 4 * (size_t)gid + 4);
    } else {
        a = 2 * u16(t, t->loca + 2 * (size_t)gid);
        b = 2 * u16(t, t->loca + 2 * (size_t)gid + 2);
    }
    if (b <= a || (size_t)t->glyf + b > t->n) return 0;
    *start = t->glyf + a;
    *end = t->glyf + b;
    return 1;
}

typedef struct { float a, b, c, d, e, f; } M;

/* One contour in on/off-curve points; two off points have an on point
 * halfway between them. */
static void contour(Path *p, const float *x, const float *y, const uint8_t *on, int n) {
    if (n < 2) return;
    int first = -1;
    for (int i = 0; i < n; i++) if (on[i]) { first = i; break; }
    float sx, sy;
    int i0, count;
    if (first >= 0) { sx = x[first]; sy = y[first]; i0 = first + 1; count = n - 1; }
    else { sx = (x[0] + x[n - 1]) / 2; sy = (y[0] + y[n - 1]) / 2; i0 = 0; count = n; }
    path_move(p, sx, sy);
    int have = 0;
    float cx = 0, cy = 0;
    for (int k = 0; k < count; k++) {
        int i = (i0 + k) % n;
        if (on[i]) {
            if (have) path_quad(p, cx, cy, x[i], y[i]);
            else path_line(p, x[i], y[i]);
            have = 0;
        } else {
            if (have) path_quad(p, cx, cy, (cx + x[i]) / 2, (cy + y[i]) / 2);
            cx = x[i]; cy = y[i]; have = 1;
        }
    }
    if (have) path_quad(p, cx, cy, sx, sy);
    path_close(p);
}

/* Apart from outline(), so that the point arrays are on the stack only once. */
static __attribute__((noinline)) void simple(const Ttf *t, size_t s, size_t end, int nc, Path *p, M m);

static void outline(const Ttf *t, int gid, Path *p, M m, int depth, int *budget) {
    size_t s, end;
    if (depth > MAX_DEPTH || (*budget)-- <= 0 || !glyph_span(t, gid, &s, &end)) return;
    int nc = s16(t, s);
    size_t o = s + 10;
    if (nc < 0) { /* composite */
        for (;;) {
            if (o + 4 > end) return;
            uint32_t fl = u16(t, o), sub = u16(t, o + 2);
            o += 4;
            float dx = 0, dy = 0;
            if (fl & 1) {
                if (fl & 2) { dx = (float)s16(t, o); dy = (float)s16(t, o + 2); }
                o += 4;
            } else {
                if (fl & 2) { dx = (int8_t)u8(t, o); dy = (int8_t)u8(t, o + 1); }
                o += 2;
            }
            M c = {1, 0, 0, 1, dx, dy};
            if (fl & 8) { c.a = c.d = s16(t, o) / 16384.0f; o += 2; }
            else if (fl & 64) { c.a = s16(t, o) / 16384.0f; c.d = s16(t, o + 2) / 16384.0f; o += 4; }
            else if (fl & 128) {
                c.a = s16(t, o) / 16384.0f; c.b = s16(t, o + 2) / 16384.0f;
                c.c = s16(t, o + 4) / 16384.0f; c.d = s16(t, o + 6) / 16384.0f; o += 8;
            }
            M r = {m.a * c.a + m.c * c.b, m.b * c.a + m.d * c.b,
                   m.a * c.c + m.c * c.d, m.b * c.c + m.d * c.d,
                   m.a * c.e + m.c * c.f + m.e, m.b * c.e + m.d * c.f + m.f};
            outline(t, (int)sub, p, r, depth + 1, budget);
            if (!(fl & 32)) return;
        }
    }
    simple(t, s, end, nc, p, m);
}

static void simple(const Ttf *t, size_t s, size_t end, int nc, Path *p, M m) {
    size_t o = s + 10;
    if (nc == 0 || o + 2 * (size_t)nc + 2 > end) return;
    int np = (int)u16(t, o + 2 * (size_t)(nc - 1)) + 1;
    if (np > MAX_POINTS) return;
    size_t ends = o;
    o += 2 * (size_t)nc;
    o += 2 + u16(t, o); /* instructions: not run */

    uint8_t flags[MAX_POINTS];
    uint8_t on[MAX_POINTS];
    float x[MAX_POINTS], y[MAX_POINTS];
    for (int i = 0; i < np;) {
        if (o >= end) return;
        uint8_t f = (uint8_t)u8(t, o++);
        flags[i++] = f;
        if (f & 8) {
            int rep = (int)u8(t, o++);
            while (rep-- > 0 && i < np) flags[i++] = f;
        }
    }
    int v = 0;
    for (int i = 0; i < np; i++) {
        if (flags[i] & 2) { int d = (int)u8(t, o++); v += (flags[i] & 16) ? d : -d; }
        else if (!(flags[i] & 16)) { v += s16(t, o); o += 2; }
        x[i] = (float)v;
    }
    v = 0;
    for (int i = 0; i < np; i++) {
        if (flags[i] & 4) { int d = (int)u8(t, o++); v += (flags[i] & 32) ? d : -d; }
        else if (!(flags[i] & 32)) { v += s16(t, o); o += 2; }
        y[i] = (float)v;
    }
    if (o > end) return;
    for (int i = 0; i < np; i++) {
        float px = x[i], py = y[i];
        x[i] = m.a * px + m.c * py + m.e;
        y[i] = m.b * px + m.d * py + m.f;
        on[i] = flags[i] & 1;
    }
    int start = 0;
    for (int c = 0; c < nc; c++) {
        int last = (int)u16(t, ends + 2 * (size_t)c);
        if (last < start || last >= np) return;
        contour(p, x + start, y + start, on + start, last - start + 1);
        start = last + 1;
    }
}

void ttf_outline(const Ttf *t, int gid, Path *p) {
    M id = {1, 0, 0, 1, 0, 0};
    int budget = 64;
    outline(t, gid, p, id, 0, &budget);
}
