#include "raster.h"
#include <assert.h>
#include <math.h>
#include <string.h>

void raster_init(Raster *r, float *acc, int w, int h) {
    assert(w >= 0 && h >= 0);
    r->acc = acc; r->w = w; r->h = h;
    memset(acc, 0, raster_cells(w, h) * sizeof(float));
}

/* One edge with x already inside [0, w].  Adds, to each cell, the change of
 * covered area from the cell to its left. */
static void edge(Raster *r, float x0, float y0, float x1, float y1) {
    if (y0 == y1) return;
    float dir = 1.0f;
    if (y0 > y1) {
        float t = x0; x0 = x1; x1 = t;
        t = y0; y0 = y1; y1 = t;
        dir = -1.0f;
    }
    float dxdy = (x1 - x0) / (y1 - y0);
    if (y1 <= 0 || y0 >= (float)r->h) return;
    float x = x0;
    if (y0 < 0) { x -= y0 * dxdy; y0 = 0; }
    if (y1 > (float)r->h) y1 = (float)r->h;
    float w = (float)r->w;
    for (int y = (int)y0; y < r->h && (float)y < y1; y++) {
        float *row = r->acc + (size_t)y * (size_t)(r->w + 2);
        float dy = fminf((float)(y + 1), y1) - fmaxf((float)y, y0);
        float xn = x + dxdy * dy;
        float d = dy * dir;
        float a = fminf(x, xn), b = fmaxf(x, xn);
        /* rounding may step a hair outside */
        a = fminf(fmaxf(a, 0), w);
        b = fminf(fmaxf(b, 0), w);
        int ai = (int)a;
        int bi = (int)ceilf(b);
        if (bi <= ai + 1) {
            float m = 0.5f * (a + b) - (float)ai;
            row[ai] += d * (1 - m);
            row[ai + 1] += d * m;
        } else {
            float s = 1.0f / (b - a);
            float af = a - (float)ai;
            float am = 0.5f * s * (1 - af) * (1 - af);
            float bf = b - (float)bi + 1;
            float bm = 0.5f * s * bf * bf;
            row[ai] += d * am;
            if (bi == ai + 2) {
                row[ai + 1] += d * (1 - am - bm);
            } else {
                float a1 = s * (1.5f - af);
                row[ai + 1] += d * (a1 - am);
                for (int i = ai + 2; i < bi - 1; i++) row[i] += d * s;
                float a2 = a1 + (float)(bi - ai - 3) * s;
                row[bi - 1] += d * (1 - a2 - bm);
            }
            row[bi] += d * bm;
        }
        x = xn;
    }
}

void raster_line(Raster *r, float x0, float y0, float x1, float y1) {
    if (!isfinite(x0) || !isfinite(y0) || !isfinite(x1) || !isfinite(y1)) return;
    float w = (float)r->w;
    /* Cut at x = 0 and x = w; the parts outside become vertical edges on the
     * border, which keeps the winding of the pixels inside. */
    float t[4] = {0, 1, 1, 1};
    int n = 1;
    if (x0 != x1) {
        float t0 = (0 - x0) / (x1 - x0), tw = (w - x0) / (x1 - x0);
        if (t0 > tw) { float s = t0; t0 = tw; tw = s; }
        if (t0 > 0 && t0 < 1) t[n++] = t0;
        if (tw > 0 && tw < 1) t[n++] = tw;
    }
    t[n] = 1;
    for (int i = 0; i < n; i++) {
        float ax = x0 + (x1 - x0) * t[i], ay = y0 + (y1 - y0) * t[i];
        float bx = i + 1 == n ? x1 : x0 + (x1 - x0) * t[i + 1];
        float by = i + 1 == n ? y1 : y0 + (y1 - y0) * t[i + 1];
        edge(r, fminf(fmaxf(ax, 0), w), ay, fminf(fmaxf(bx, 0), w), by);
    }
}

void raster_resolve(const Raster *r, uint8_t *cov, int stride, int evenodd) {
    for (int y = 0; y < r->h; y++) {
        const float *row = r->acc + (size_t)y * (size_t)(r->w + 2);
        uint8_t *out = cov + (size_t)y * (size_t)stride;
        float sum = 0;
        for (int x = 0; x < r->w; x++) {
            sum += row[x];
            float v = fabsf(sum);
            if (evenodd) {
                v = fmodf(v, 2.0f);
                if (v > 1) v = 2 - v;
            } else if (v > 1) {
                v = 1;
            }
            out[x] = (uint8_t)(v * 255.0f + 0.5f);
        }
    }
}

void path_begin(Path *p, Raster *r, float a, float b, float c, float d, float e, float f) {
    p->r = r;
    p->a = a; p->b = b; p->c = c; p->d = d; p->e = e; p->f = f;
    p->x = p->y = p->sx = p->sy = 0;
    p->x0 = p->y0 = INFINITY;
    p->x1 = p->y1 = -INFINITY;
    p->open = 0;
    p->nk = 0;
    p->sink = NULL;
    p->ctx = NULL;
}

void path_fit(Path *p, float xh, float cap) {
    p->nk = 0;
    if (!(xh >= 3 && xh <= FIT_MAX)) return;
    float xt = floorf(xh + 0.6f);          /* round up from .4 */
    if (xt / xh > 1.14f || xt / xh < 0.9f) return;
    p->kin[0] = xh; p->kout[0] = xt; p->nk = 1;
    if (cap > xh + 1) {
        float ct = floorf(cap + 0.5f);
        if (ct > xt) { p->kin[1] = cap; p->kout[1] = ct; p->nk = 2; }
    }
}

static float fit(const Path *p, float v) {
    if (v <= 0) return v;
    if (v <= p->kin[0]) return v * p->kout[0] / p->kin[0];
    if (p->nk == 1) return v * p->kout[0] / p->kin[0];
    if (v >= p->kin[1]) return v + p->kout[1] - p->kin[1];
    float t = (v - p->kin[0]) / (p->kin[1] - p->kin[0]);
    return p->kout[0] + t * (p->kout[1] - p->kout[0]);
}

static void map(const Path *p, float x, float y, float *ox, float *oy) {
    *ox = p->a * x + p->c * y + p->e;
    *oy = p->b * x + p->d * y + p->f;
    if (p->nk) *oy = p->f - fit(p, p->f - *oy);
}

static void grow(Path *p, float x, float y) {
    p->x0 = fminf(p->x0, x); p->y0 = fminf(p->y0, y);
    p->x1 = fmaxf(p->x1, x); p->y1 = fmaxf(p->y1, y);
}

static void to(Path *p, float x, float y) {
    grow(p, x, y);
    if (p->r) raster_line(p->r, p->x, p->y, x, y);
    else if (p->sink) { float q[2] = {x, y}; p->sink(p->ctx, 1, q); }
    p->x = x; p->y = y;
}

void path_close(Path *p) {
    if (p->open) to(p, p->sx, p->sy);
    p->open = 0;
}

void path_move(Path *p, float x, float y) {
    path_close(p);
    map(p, x, y, &p->x, &p->y);
    p->sx = p->x; p->sy = p->y;
    grow(p, p->x, p->y);
    p->open = 1;
    if (p->sink) { float q[2] = {p->x, p->y}; p->sink(p->ctx, 0, q); }
}

void path_line(Path *p, float x, float y) {
    float px, py;
    map(p, x, y, &px, &py);
    if (!p->open) { p->sx = p->x; p->sy = p->y; p->open = 1; }
    to(p, px, py);
}

static int pieces(float dev, float k) {
    float n = ceilf(sqrtf(k * dev / FLAT_TOL));
    if (!(n >= 1)) return 1;
    return n > 128 ? 128 : (int)n;
}

void path_quad(Path *p, float cx, float cy, float x, float y) {
    float ax = p->x, ay = p->y, bx, by, ex, ey;
    map(p, cx, cy, &bx, &by);
    map(p, x, y, &ex, &ey);
    if (!p->open) { p->sx = ax; p->sy = ay; p->open = 1; }
    grow(p, bx, by);
    if (!p->r) {
        if (p->sink) { float q[4] = {bx, by, ex, ey}; p->sink(p->ctx, 2, q); }
        grow(p, ex, ey); p->x = ex; p->y = ey; return;
    }
    int n = pieces(hypotf(ax - 2 * bx + ex, ay - 2 * by + ey), 0.25f);
    for (int i = 1; i <= n; i++) {
        float t = (float)i / (float)n, u = 1 - t;
        to(p, u * u * ax + 2 * u * t * bx + t * t * ex,
              u * u * ay + 2 * u * t * by + t * t * ey);
    }
}

void path_cubic(Path *p, float c1x, float c1y, float c2x, float c2y, float x, float y) {
    float ax = p->x, ay = p->y, bx, by, cx, cy, ex, ey;
    map(p, c1x, c1y, &bx, &by);
    map(p, c2x, c2y, &cx, &cy);
    map(p, x, y, &ex, &ey);
    if (!p->open) { p->sx = ax; p->sy = ay; p->open = 1; }
    grow(p, bx, by);
    grow(p, cx, cy);
    if (!p->r) {
        if (p->sink) { float q[6] = {bx, by, cx, cy, ex, ey}; p->sink(p->ctx, 3, q); }
        grow(p, ex, ey); p->x = ex; p->y = ey; return;
    }
    float dev = fmaxf(hypotf(ax - 2 * bx + cx, ay - 2 * by + cy),
                      hypotf(bx - 2 * cx + ex, by - 2 * cy + ey));
    int n = pieces(dev, 0.75f);
    for (int i = 1; i <= n; i++) {
        float t = (float)i / (float)n, u = 1 - t;
        to(p, u * u * u * ax + 3 * u * u * t * bx + 3 * u * t * t * cx + t * t * t * ex,
              u * u * u * ay + 3 * u * u * t * by + 3 * u * t * t * cy + t * t * t * ey);
    }
}
