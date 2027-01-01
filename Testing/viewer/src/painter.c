#include "painter.h"
#include <assert.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#define STRIP 64                 /* paths are rasterized in rows of this many */
#define SUB 4                    /* horizontal sub-pixel positions */
#define SLOTS (1u << 14)         /* cache slots */
#ifdef VIEW_BOX                  /* LeanBox: about 55 MiB in all */
#define CACHE_BYTES (4u << 20)
#else
#define CACHE_BYTES (16u << 20)  /* coverage bytes before the cache is emptied */
#endif
#define MAX_GLYPH_PX 512         /* larger letters are not cached */

typedef struct {
    const Face *face;
    int gid;
    float a, b, c, d;
    uint8_t fx, fy;
    int16_t left, top, w, h;
    uint32_t off;
} Glyph;

struct Painter {
    PaintOptions opt;
    uint16_t to[256];
    uint8_t from[4096];
    Glyph slot[SLOTS];
    uint8_t *bytes;
    size_t used;
    unsigned count;
    float *acc;
    size_t nacc;
    uint8_t *cov;
    size_t ncov;
};

Painter *painter_new(PaintOptions o) {
    assert(o.gamma >= 1.0f && o.gamma <= 3.0f);
    Painter *p = calloc(1, sizeof(Painter));
    assert(p);
    p->opt = o;
    p->bytes = malloc(CACHE_BYTES);
    assert(p->bytes);
    for (int i = 0; i < 256; i++)
        p->to[i] = (uint16_t)lrintf(4095.0f * powf((float)i / 255.0f, o.gamma));
    for (int i = 0; i < 4096; i++)
        p->from[i] = (uint8_t)lrintf(255.0f * powf((float)i / 4095.0f, 1.0f / o.gamma));
    return p;
}

void painter_free(Painter *p) {
    if (!p) return;
    free(p->bytes); free(p->acc); free(p->cov); free(p);
}

void painter_flush(Painter *p) {
    memset(p->slot, 0, sizeof(p->slot));
    p->used = 0;
    p->count = 0;
}

static void scratch(Painter *p, int w, int h) {
    size_t na = raster_cells(w, h), nc = (size_t)w * (size_t)h;
    if (na > p->nacc) { p->acc = realloc(p->acc, na * sizeof(float)); assert(p->acc); p->nacc = na; }
    if (nc > p->ncov) { p->cov = realloc(p->cov, nc); assert(p->cov); p->ncov = nc; }
}

/* Lays coverage `cov` (w x h, its top left at x, y) in colour over the picture. */
static void composite(const Painter *p, uint8_t *rgb, int W, PixRect clip,
                      const uint8_t *cov, int x, int y, int w, int h, const uint8_t *col) {
    int x0 = x > clip.x0 ? x : clip.x0, x1 = x + w < clip.x1 ? x + w : clip.x1;
    int y0 = y > clip.y0 ? y : clip.y0, y1 = y + h < clip.y1 ? y + h : clip.y1;
    uint32_t fr = p->to[col[0]], fg = p->to[col[1]], fb = p->to[col[2]];
    for (int j = y0; j < y1; j++) {
        const uint8_t *c = cov + (size_t)(j - y) * (size_t)w + (x0 - x);
        uint8_t *d = rgb + ((size_t)j * (size_t)W + (size_t)x0) * 3;
        for (int i = x0; i < x1; i++, c++, d += 3) {
            uint32_t a = *c;
            if (a == 0) continue;
            if (a == 255) { d[0] = col[0]; d[1] = col[1]; d[2] = col[2]; continue; }
            uint32_t na = 255 - a;
            d[0] = p->from[(p->to[d[0]] * na + fr * a + 127) / 255];
            d[1] = p->from[(p->to[d[1]] * na + fg * a + 127) / 255];
            d[2] = p->from[(p->to[d[2]] * na + fb * a + 127) / 255];
        }
    }
}

/* ---- letters ---- */

static uint32_t hash(const Glyph *k) {
    uint32_t h = 2166136261u;
    uint32_t w[7];
    w[0] = (uint32_t)(uintptr_t)k->face;
    w[1] = (uint32_t)k->gid;
    memcpy(&w[2], &k->a, 4); memcpy(&w[3], &k->b, 4);
    memcpy(&w[4], &k->c, 4); memcpy(&w[5], &k->d, 4);
    w[6] = (uint32_t)k->fx | (uint32_t)k->fy << 8;
    for (int i = 0; i < 7; i++) h = (h ^ w[i]) * 16777619u;
    return h;
}

static int same(const Glyph *s, const Glyph *k) {
    return s->face == k->face && s->gid == k->gid && s->a == k->a && s->b == k->b &&
           s->c == k->c && s->d == k->d && s->fx == k->fx && s->fy == k->fy;
}

static void draw_glyph(Painter *p, uint8_t *rgb, int W, PixRect clip,
                       const Face *face, int gid, const float *m, int dx, int dy,
                       const uint8_t *col) {
    Glyph k;
    memset(&k, 0, sizeof(k));
    k.face = face; k.gid = gid;
    k.a = m[0]; k.b = m[1]; k.c = m[2]; k.d = m[3];
    float e = m[4], f = m[5];
    if (!(fabsf(k.a) < 1e5f && fabsf(k.b) < 1e5f && fabsf(k.c) < 1e5f && fabsf(k.d) < 1e5f &&
          fabsf(e) < 1e6f && fabsf(f) < 1e6f)) return;
    int upright = fabsf(k.b) < 1e-4f && fabsf(k.c) < 1e-4f;
    float qx = floorf(e * SUB + 0.5f);
    int px = (int)floorf(qx / SUB);
    k.fx = (uint8_t)((int)qx - px * SUB);
    int py;
    if (upright) {                 /* baseline on a whole pixel row */
        py = (int)floorf(f + 0.5f);
    } else {
        float qy = floorf(f * SUB + 0.5f);
        py = (int)floorf(qy / SUB);
        k.fy = (uint8_t)((int)qy - py * SUB);
    }

    px -= dx;                      /* whole pixels: the shape does not change */
    py -= dy;
    uint32_t h = hash(&k) & (SLOTS - 1);
    while (p->slot[h].face) {
        Glyph *s = &p->slot[h];
        if (same(s, &k)) {
            composite(p, rgb, W, clip, p->bytes + s->off, px + s->left, py + s->top, s->w, s->h, col);
            return;
        }
        h = (h + 1) & (SLOTS - 1);
    }

    float ox = (float)k.fx / SUB, oy = (float)k.fy / SUB;
    Path path;
    /* em units are y up, pixels y down: the matrix already flips */
    int fit = upright && p->opt.hint;
    face_outline(face, gid, k.a, k.b, k.c, k.d, ox, oy, fit, NULL, &path);
    if (!(path.x1 > path.x0) || !(path.y1 > path.y0)) return;
    float fl = floorf(path.x0), ft = floorf(path.y0);
    float fw = ceilf(path.x1) - fl, fh = ceilf(path.y1) - ft;
    if (!(fw <= 4 * MAX_GLYPH_PX && fh <= 4 * MAX_GLYPH_PX && fabsf(fl) < 30000 && fabsf(ft) < 30000))
        return;
    int w = (int)fw, gh = (int)fh;
    scratch(p, w, gh);
    Raster r;
    raster_init(&r, p->acc, w, gh);
    face_outline(face, gid, k.a, k.b, k.c, k.d, ox - fl, oy - ft, fit, &r, &path);
    raster_resolve(&r, p->cov, w, 0);
    composite(p, rgb, W, clip, p->cov, px + (int)fl, py + (int)ft, w, gh, col);

    if (w > MAX_GLYPH_PX || gh > MAX_GLYPH_PX) return;
    size_t n = (size_t)w * (size_t)gh;
    if (p->used + n > CACHE_BYTES || p->count > SLOTS / 2) {
        painter_flush(p);
        h = hash(&k) & (SLOTS - 1);
    }
    k.left = (int16_t)fl; k.top = (int16_t)ft; k.w = (int16_t)w; k.h = (int16_t)gh;
    k.off = (uint32_t)p->used;
    memcpy(p->bytes + p->used, p->cov, n);
    p->used += n;
    p->count++;
    p->slot[h] = k;
}

/* ---- paths ---- */

/* Page unit u is at page pixel u * s + o; buffer pixel 0 is page pixel d. */
typedef struct { float s, ox, oy; int dx, dy; } View;

/* A path that is one axis-aligned rectangle: its corners. */
static int as_rect(const DrawList *dl, const DrawOp *op, float *x0, float *y0, float *x1, float *y1) {
    int nv = op->u.path.nverb;
    if (nv != 4 && nv != 5) return 0;
    const uint8_t *v = dl->verbs + op->u.path.verb0;
    const float *q = dl->xy + op->u.path.xy0;
    if (v[0] != V_MOVE) return 0;
    for (int i = 1; i < nv; i++) if (v[i] != V_LINE) return 0;
    if (nv == 5 && (fabsf(q[8] - q[0]) > 1e-3f || fabsf(q[9] - q[1]) > 1e-3f)) return 0;
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) % 4;
        if (fabsf(q[2 * i] - q[2 * j]) > 1e-3f && fabsf(q[2 * i + 1] - q[2 * j + 1]) > 1e-3f) return 0;
    }
    *x0 = fminf(fminf(q[0], q[2]), fminf(q[4], q[6]));
    *x1 = fmaxf(fmaxf(q[0], q[2]), fmaxf(q[4], q[6]));
    *y0 = fminf(fminf(q[1], q[3]), fminf(q[5], q[7]));
    *y1 = fmaxf(fmaxf(q[1], q[3]), fmaxf(q[5], q[7]));
    return 1;
}

/* A thin side becomes a whole number of pixels, at least one. */
static void snap_thin(float *a, float *b) {
    float t = *b - *a;
    if (t >= 2.5f) return;
    float n = fmaxf(1.0f, roundf(t));
    float start = roundf((*a + *b - n) / 2);
    *a = start; *b = start + n;
}

/* The part of a path inside the box at page pixel (x, y). */
static void fill_strip(Painter *p, uint8_t *rgb, int W, PixRect clip, const DrawList *dl,
                       const DrawOp *op, View vw, const uint8_t *col, int rect,
                       float lo_x, float lo_y, float hi_x, float hi_y,
                       int x, int y, int w, int h) {
    const uint8_t *v = dl->verbs + op->u.path.verb0;
    scratch(p, w, h);
    Raster r;
    raster_init(&r, p->acc, w, h);
    Path path;
    path_begin(&path, &r, vw.s, 0, 0, vw.s, vw.ox - (float)x, vw.oy - (float)y);
    if (rect) {
        path_begin(&path, &r, 1, 0, 0, 1, -(float)x, -(float)y);
        path_move(&path, lo_x, lo_y);
        path_line(&path, hi_x, lo_y);
        path_line(&path, hi_x, hi_y);
        path_line(&path, lo_x, hi_y);
    } else {
        const float *q = dl->xy + op->u.path.xy0;
        for (int i = 0; i < op->u.path.nverb; i++) {
            if (v[i] == V_MOVE) { path_move(&path, q[0], q[1]); q += 2; }
            else if (v[i] == V_LINE) { path_line(&path, q[0], q[1]); q += 2; }
            else { path_cubic(&path, q[0], q[1], q[2], q[3], q[4], q[5]); q += 6; }
        }
    }
    path_close(&path);
    raster_resolve(&r, p->cov, w, op->evenodd);
    composite(p, rgb, W, clip, p->cov, x - vw.dx, y - vw.dy, w, h, col);
}

static void draw_path(Painter *p, uint8_t *rgb, int W, PixRect clip, const DrawList *dl,
                      const DrawOp *op, View vw, const uint8_t *col) {
    const uint8_t *v = dl->verbs + op->u.path.verb0;
    float rx0, ry0, rx1, ry1;
    int rect = p->opt.hint && as_rect(dl, op, &rx0, &ry0, &rx1, &ry1);
    float lo_x = INFINITY, lo_y = INFINITY, hi_x = -INFINITY, hi_y = -INFINITY;
    if (rect) {
        lo_x = rx0 * vw.s + vw.ox; hi_x = rx1 * vw.s + vw.ox;
        lo_y = ry0 * vw.s + vw.oy; hi_y = ry1 * vw.s + vw.oy;
        snap_thin(&lo_x, &hi_x);
        snap_thin(&lo_y, &hi_y);
    } else {
        const float *q = dl->xy + op->u.path.xy0;
        int n = 0;
        for (int i = 0; i < op->u.path.nverb; i++) n += v[i] == V_CUBIC ? 3 : 1;
        for (int i = 0; i < n; i++) {
            float x = q[2 * i] * vw.s + vw.ox, y = q[2 * i + 1] * vw.s + vw.oy;
            lo_x = fminf(lo_x, x); hi_x = fmaxf(hi_x, x);
            lo_y = fminf(lo_y, y); hi_y = fmaxf(hi_y, y);
        }
    }
    /* The box handed to the rasterizer must not depend on which rows are being
     * painted, or a coverage can round differently by one step: it is cut at
     * page rows that are multiples of STRIP, and in x at the buffer's edges. */
    float bx0 = fmaxf(floorf(lo_x), (float)vw.dx), bx1 = fminf(ceilf(hi_x), (float)(vw.dx + W));
    if (!(bx1 > bx0) || !(hi_y > lo_y)) return;
    if (bx1 <= (float)(clip.x0 + vw.dx) || bx0 >= (float)(clip.x1 + vw.dx)) return;
    float top = fmaxf(floorf(lo_y), -2e6f), bottom = fminf(ceilf(hi_y), 2e6f);
    int first = clip.y0 + vw.dy, last = clip.y1 + vw.dy;       /* page rows wanted */
    if (top > (float)first) first = top < (float)last ? (int)top : last;
    if (bottom < (float)last) last = bottom > (float)first ? (int)bottom : first;
    for (int k = first - ((first % STRIP) + STRIP) % STRIP; k < last; k += STRIP) {
        int y = (float)k > top ? k : (int)top;
        int end = (float)(k + STRIP) < bottom ? k + STRIP : (int)bottom;
        if (end <= y) continue;
        fill_strip(p, rgb, W, clip, dl, op, vw, col, rect, lo_x, lo_y, hi_x, hi_y,
                   (int)bx0, y, (int)(bx1 - bx0), end - y);
    }
}

/* ---- pictures ---- */

/* Each output pixel is the mean of the source pixels under it (at least one). */
static void draw_image(uint8_t *rgb, int W, PixRect clip, const DrawOp *op, View vw) {
    float x0 = op->u.image.x0 * vw.s + vw.ox, x1 = op->u.image.x1 * vw.s + vw.ox;
    float y0 = op->u.image.y0 * vw.s + vw.oy, y1 = op->u.image.y1 * vw.s + vw.oy;
    int iw = op->u.image.w, ih = op->u.image.h;
    const uint8_t *src = op->u.image.rgb;
    if (!(x1 - x0 > 1e-3f) || !(y1 - y0 > 1e-3f) || iw <= 0 || ih <= 0 || !src) return;
    float fx0 = fmaxf(floorf(x0 + 0.5f), (float)(clip.x0 + vw.dx)), fx1 = fminf(floorf(x1 + 0.5f), (float)(clip.x1 + vw.dx));
    float fy0 = fmaxf(floorf(y0 + 0.5f), (float)(clip.y0 + vw.dy)), fy1 = fminf(floorf(y1 + 0.5f), (float)(clip.y1 + vw.dy));
    if (!(fx1 > fx0) || !(fy1 > fy0)) return;
    float sx = (float)iw / (x1 - x0), sy = (float)ih / (y1 - y0);
    for (int y = (int)fy0; y < (int)fy1; y++) {
        float v = ((float)y - y0) * sy;
        int a = (int)fminf(fmaxf(v, 0), (float)(ih - 1));
        int b = (int)fminf(fmaxf(ceilf(v + sy - 1e-3f), 0), (float)ih);
        if (sy < 1) { a = (int)fminf(fmaxf(v + sy / 2, 0), (float)(ih - 1)); b = a + 1; }  /* enlarged: sharp */
        else if (b <= a) b = a + 1;
        for (int x = (int)fx0; x < (int)fx1; x++) {
            float u = ((float)x - x0) * sx;
            int c = (int)fminf(fmaxf(u, 0), (float)(iw - 1));
            int d = (int)fminf(fmaxf(ceilf(u + sx - 1e-3f), 0), (float)iw);
            if (sx < 1) { c = (int)fminf(fmaxf(u + sx / 2, 0), (float)(iw - 1)); d = c + 1; }
            else if (d <= c) d = c + 1;
            uint32_t sum[3] = {0, 0, 0}, n = (uint32_t)(b - a) * (uint32_t)(d - c);
            for (int j = a; j < b; j++)
                for (int i = c; i < d; i++) {
                    const uint8_t *s = src + ((size_t)j * (size_t)iw + (size_t)i) * 3;
                    sum[0] += s[0]; sum[1] += s[1]; sum[2] += s[2];
                }
            uint8_t *o = rgb + ((size_t)(y - vw.dy) * (size_t)W + (size_t)(x - vw.dx)) * 3;
            for (int i = 0; i < 3; i++) o[i] = (uint8_t)((sum[i] + n / 2) / n);
        }
    }
}

/* White, then every order of the list, inside `damage`. */
static void render(Painter *p, const DrawList *dl, uint8_t *rgb, int w, int h,
                   View vw, const PixRect *damage) {
    assert(w > 0 && h > 0);
    PixRect all = {0, 0, w, h};
    if (damage) {
        all = *damage;
        assert(all.x0 >= 0 && all.y0 >= 0 && all.x1 <= w && all.y1 <= h);
        assert(all.x0 <= all.x1 && all.y0 <= all.y1);
    }
    for (int y = all.y0; y < all.y1; y++)
        memset(rgb + ((size_t)y * (size_t)w + (size_t)all.x0) * 3, 0xff, (size_t)(all.x1 - all.x0) * 3);
    if (!(dl->page_w > 0) || !(dl->page_h > 0)) return;
    for (int i = 0; i < dl->n; i++) {
        const DrawOp *op = &dl->ops[i];
        PixRect clip = all;
        if (op->has_clip) {
            float a = floorf(op->clip_x0 * vw.s + vw.ox), b = floorf(op->clip_y0 * vw.s + vw.oy);
            float c = ceilf(op->clip_x1 * vw.s + vw.ox), d = ceilf(op->clip_y1 * vw.s + vw.oy);
            a -= (float)vw.dx; c -= (float)vw.dx;
            b -= (float)vw.dy; d -= (float)vw.dy;
            if (a > (float)clip.x0) clip.x0 = a < (float)w ? (int)a : w;
            if (b > (float)clip.y0) clip.y0 = b < (float)h ? (int)b : h;
            if (c < (float)clip.x1) clip.x1 = c > 0 ? (int)c : 0;
            if (d < (float)clip.y1) clip.y1 = d > 0 ? (int)d : 0;
        }
        if (clip.x1 <= clip.x0 || clip.y1 <= clip.y0) continue;
        uint8_t col[3] = {op->r, op->g, op->b};
        if (op->type == DRAW_GLYPH) {
            const float *g = op->u.glyph.m;
            /* em (y up) -> page (y down) -> pixels */
            float m[6] = {g[0] * vw.s, g[1] * vw.s, g[2] * vw.s, g[3] * vw.s,
                          g[4] * vw.s + vw.ox, g[5] * vw.s + vw.oy};
            draw_glyph(p, rgb, w, clip, op->u.glyph.face, op->u.glyph.gid, m, vw.dx, vw.dy, col);
        } else if (op->type == DRAW_FILL) {
            draw_path(p, rgb, w, clip, dl, op, vw, col);
        } else {
            draw_image(rgb, w, clip, op, vw);
        }
    }
}

void painter_render(Painter *p, const DrawList *dl, uint8_t *rgb, int w, int h,
                    const PixRect *damage) {
    View vw = {0, 0, 0, 0, 0};
    if (dl->page_w > 0 && dl->page_h > 0) {
        vw.s = fminf((float)w / dl->page_w, (float)h / dl->page_h);
        vw.ox = ((float)w - dl->page_w * vw.s) / 2;
        vw.oy = ((float)h - dl->page_h * vw.s) / 2;
    }
    render(p, dl, rgb, w, h, vw, damage);
}

void painter_render_at(Painter *p, const DrawList *dl, uint8_t *rgb, int w, int h,
                       float scale, int x, int y, const PixRect *damage) {
    assert(scale > 0 && scale <= 100 && x > -100000 && x < 100000 && y > -100000 && y < 100000);
    View vw = {scale, 0, 0, x, y};
    render(p, dl, rgb, w, h, vw, damage);
}

/* ---- export ---- */

typedef struct {
    uint8_t *d;
    size_t n, cap;
    size_t count_at;      /* where the open contour's piece count is */
    uint32_t pieces, contours;
} Out;

static void put_at(Out *o, size_t at, uint32_t v) {
    for (int k = 0; k < 4; k++) o->d[at + (size_t)k] = (uint8_t)(v >> (8 * k));
}

static void put(Out *o, uint32_t v) {
    if (o->n + 4 > o->cap) {
        o->cap = o->cap ? o->cap * 2 : 4096;
        o->d = realloc(o->d, o->cap);
        assert(o->d);
    }
    put_at(o, o->n, v);
    o->n += 4;
}

static void put_xy(Out *o, const float *q, int n) {
    for (int k = 0; k < 2 * n; k++)
        put(o, (uint32_t)(int32_t)lrintf(fminf(fmaxf(q[k], -1e6f), 1e6f) * 256));
}

static void sink(void *ctx, int kind, const float *q) {
    Out *o = ctx;
    if (kind == 0) {
        if (o->contours) put_at(o, o->count_at, o->pieces);
        put_xy(o, q, 1);
        o->count_at = o->n;
        put(o, 0);
        o->pieces = 0;
        o->contours++;
        return;
    }
    put(o, (uint32_t)kind);
    put_xy(o, q, kind);
    o->pieces++;
}

uint8_t *painter_export(Painter *p, const DrawList *dl, int w, int h, size_t *len, int *left_out) {
    assert(w > 0 && h > 0 && dl->page_w > 0 && dl->page_h > 0);
    View vw = {0, 0, 0, 0, 0};
    vw.s = fminf((float)w / dl->page_w, (float)h / dl->page_h);
    vw.ox = ((float)w - dl->page_w * vw.s) / 2;
    vw.oy = ((float)h - dl->page_h * vw.s) / 2;
    Out o = {0};
    put(&o, (uint32_t)w); put(&o, (uint32_t)h); put(&o, 0);
    uint32_t count = 0;
    *left_out = 0;
    for (int i = 0; i < dl->n; i++) {
        const DrawOp *op = &dl->ops[i];
        if (op->type == DRAW_IMAGE) { (*left_out)++; continue; }
        if (op->has_clip) (*left_out)++;       /* painted without its clip */
        put(&o, (2126u * op->r + 7152u * op->g + 722u * op->b) / 10000u);
        put(&o, op->evenodd);
        size_t contours_at = o.n;
        put(&o, 0);
        o.pieces = 0;
        o.contours = 0;
        if (op->type == DRAW_GLYPH) {
            const float *g = op->u.glyph.m;
            float a = g[0] * vw.s, b = g[1] * vw.s, c = g[2] * vw.s, d = g[3] * vw.s;
            float e = g[4] * vw.s + vw.ox, f = g[5] * vw.s + vw.oy;
            int upright = fabsf(b) < 1e-4f && fabsf(c) < 1e-4f;
            float x = floorf(e * SUB + 0.5f) / SUB;
            float y = upright ? floorf(f + 0.5f) : floorf(f * SUB + 0.5f) / SUB;
            if (fabsf(x) < 1e6f && fabsf(y) < 1e6f)
                face_trace(op->u.glyph.face, op->u.glyph.gid, a, b, c, d, x, y,
                           upright && p->opt.hint, sink, &o);
        } else {
            Path path;
            path_begin(&path, NULL, vw.s, 0, 0, vw.s, vw.ox, vw.oy);
            path.sink = sink;
            path.ctx = &o;
            float x0, y0, x1, y1;
            if (p->opt.hint && as_rect(dl, op, &x0, &y0, &x1, &y1)) {
                x0 = x0 * vw.s + vw.ox; x1 = x1 * vw.s + vw.ox;
                y0 = y0 * vw.s + vw.oy; y1 = y1 * vw.s + vw.oy;
                snap_thin(&x0, &x1);
                snap_thin(&y0, &y1);
                path_begin(&path, NULL, 1, 0, 0, 1, 0, 0);
                path.sink = sink;
                path.ctx = &o;
                path_move(&path, x0, y0);
                path_line(&path, x1, y0);
                path_line(&path, x1, y1);
                path_line(&path, x0, y1);
            } else {
                const uint8_t *v = dl->verbs + op->u.path.verb0;
                const float *q = dl->xy + op->u.path.xy0;
                for (int k = 0; k < op->u.path.nverb; k++) {
                    if (v[k] == V_MOVE) { path_move(&path, q[0], q[1]); q += 2; }
                    else if (v[k] == V_LINE) { path_line(&path, q[0], q[1]); q += 2; }
                    else { path_cubic(&path, q[0], q[1], q[2], q[3], q[4], q[5]); q += 6; }
                }
            }
            path_close(&path);
        }
        if (o.contours) put_at(&o, o.count_at, o.pieces);
        put_at(&o, contours_at, o.contours);
        count++;
    }
    put_at(&o, 8, count);
    *len = o.n;
    return o.d;
}
