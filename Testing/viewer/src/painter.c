#include "painter.h"
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct {
    double scale, ox, oy; /* page-space (x,y) -> canvas: x*scale+ox, y*scale+oy */
} Xform;

static void xform_pt(const Xform *t, double x, double y, double *ox, double *oy) {
    *ox = x * t->scale + t->ox;
    *oy = y * t->scale + t->oy;
}

/* Canvas-space (pixel) clip bounds, already clamped to the raster; x1/y1
 * exclusive. {0,0,w,h} (i.e. INT_MIN/INT_MAX-free, just the raster itself)
 * means "no clip". */
typedef struct { int x0, y0, x1, y1; } PixRect;

static PixRect clip_to_pixrect(const DrawOp *op, const Xform *t, int w, int h) {
    PixRect r = { 0, 0, w, h };
    if (!op->has_clip) return r;
    double ax, ay, bx, by;
    xform_pt(t, op->clip_x0, op->clip_y0, &ax, &ay);
    xform_pt(t, op->clip_x1, op->clip_y1, &bx, &by);
    double xlo = ax < bx ? ax : bx, xhi = ax < bx ? bx : ax;
    double ylo = ay < by ? ay : by, yhi = ay < by ? by : ay;
    int ix0 = (int)floor(xlo), ix1 = (int)ceil(xhi);
    int iy0 = (int)floor(ylo), iy1 = (int)ceil(yhi);
    if (ix0 > r.x0) r.x0 = ix0;
    if (iy0 > r.y0) r.y0 = iy0;
    if (ix1 < r.x1) r.x1 = ix1;
    if (iy1 < r.y1) r.y1 = iy1;
    if (r.x1 < r.x0) r.x1 = r.x0;
    if (r.y1 < r.y0) r.y1 = r.y0;
    return r;
}

typedef struct {
    double x;
    int dir;
} Crossing;

/* A generous cap on crossings collected for one scanline; malformed/huge
 * polygons just get fewer crossings rather than unbounded memory. */
#define MAX_CROSSINGS 8192

static int cmp_crossing(const void *a, const void *b) {
    double xa = ((const Crossing *)a)->x, xb = ((const Crossing *)b)->x;
    if (xa < xb) return -1;
    if (xa > xb) return 1;
    return 0;
}

static void put_px(uint8_t *rgb, int w, int h, int x, int y, uint8_t r, uint8_t g, uint8_t b) {
    if (x < 0 || x >= w || y < 0 || y >= h) return;
    uint8_t *p = rgb + ((size_t)y * w + x) * 3;
    p[0] = r; p[1] = g; p[2] = b;
}

/* alpha-blends (r,g,b) over the existing pixel, alpha in [0,1] */
static void blend_px(uint8_t *rgb, int w, int h, int x, int y, uint8_t r, uint8_t g, uint8_t b, double alpha) {
    if (x < 0 || x >= w || y < 0 || y >= h) return;
    if (alpha <= 0) return;
    if (alpha > 1) alpha = 1;
    uint8_t *p = rgb + ((size_t)y * w + x) * 3;
    p[0] = (uint8_t)(r * alpha + p[0] * (1.0 - alpha) + 0.5);
    p[1] = (uint8_t)(g * alpha + p[1] * (1.0 - alpha) + 0.5);
    p[2] = (uint8_t)(b * alpha + p[2] * (1.0 - alpha) + 0.5);
}

/* Vertical supersampling factor: each pixel row is sampled at this many
 * sub-scanlines, each contributing 1/SS_Y of the row's coverage. Combined
 * with exact (non-rounded) horizontal span coverage per sub-scanline, this
 * means a shape of ANY width/orientation that genuinely overlaps a pixel
 * leaves some fractional mark there -- no span can round away to nothing,
 * unlike a naive hit-test rasterizer (see git history: a hard-edged scanline
 * fill lost sub-pixel-wide strokes completely, in whichever axis the stroke
 * was thin on, e.g. the crossbar of "+" or one line of "="). */
#define SS_Y 4

/* Adds `weight` coverage to cov[] for the continuous span [s0,s1) (canvas
 * x-coordinates), splitting it across whatever integer pixel columns it
 * overlaps, each getting its exact fractional overlap times weight. */
static void accumulate_span(float *cov, int w, double s0, double s1, double weight) {
    if (s1 <= s0) return;
    if (s0 < 0) s0 = 0;
    if (s1 > w) s1 = w;
    if (s1 <= s0) return;
    int ix0 = (int)floor(s0), ix1 = (int)floor(s1);
    if (ix1 >= w) ix1 = w - 1;
    if (ix0 == ix1) {
        cov[ix0] += (float)((s1 - s0) * weight);
        return;
    }
    cov[ix0] += (float)((ix0 + 1 - s0) * weight);
    for (int x = ix0 + 1; x < ix1; x++) cov[x] += (float)weight;
    if (ix1 >= 0 && ix1 < w) cov[ix1] += (float)((s1 - ix1) * weight);
}

static void fill_polygon(const FillOp *f, const Xform *t, uint8_t *rgb, int w, int h, float *cov,
                          PixRect clip) {
    /* bounding box in canvas space, clipped to the raster and the clip rect */
    double miny = 1e30, maxy = -1e30;
    for (int s = 0; s < f->nsubs; s++) {
        for (int i = 0; i < f->subs[s].npts; i++) {
            double cx, cy;
            xform_pt(t, f->subs[s].pts[i].x, f->subs[s].pts[i].y, &cx, &cy);
            if (cy < miny) miny = cy;
            if (cy > maxy) maxy = cy;
        }
    }
    int y0 = (int)floor(miny); if (y0 < clip.y0) y0 = clip.y0;
    int y1 = (int)ceil(maxy); if (y1 > clip.y1) y1 = clip.y1;
    if (y1 <= y0 || clip.x1 <= clip.x0) return;
    static Crossing xs[MAX_CROSSINGS];
    for (int y = y0; y < y1; y++) {
        memset(cov, 0, sizeof(float) * (size_t)w);
        for (int sub = 0; sub < SS_Y; sub++) {
            double sy = y + (sub + 0.5) / SS_Y;
            int nx = 0;
            for (int s = 0; s < f->nsubs && nx < MAX_CROSSINGS; s++) {
                SubPath *sp = &f->subs[s];
                if (sp->npts < 2) continue;
                for (int i = 0; i < sp->npts && nx < MAX_CROSSINGS; i++) {
                    DPoint p0 = sp->pts[i];
                    DPoint p1 = sp->pts[(i + 1) % sp->npts];
                    double ax, ay, bx, by;
                    xform_pt(t, p0.x, p0.y, &ax, &ay);
                    xform_pt(t, p1.x, p1.y, &bx, &by);
                    if (ay == by) continue;
                    double ylo = ay < by ? ay : by, yhi = ay < by ? by : ay;
                    if (sy < ylo || sy >= yhi) continue;
                    double frac = (sy - ay) / (by - ay);
                    double x = ax + frac * (bx - ax);
                    xs[nx].x = x;
                    xs[nx].dir = (by > ay) ? 1 : -1;
                    nx++;
                }
            }
            if (nx == 0) continue;
            qsort(xs, (size_t)nx, sizeof(Crossing), cmp_crossing);
            int wind = 0;
            for (int i = 0; i < nx - 1; i++) {
                if (f->evenodd) wind ^= 1; else wind += xs[i].dir;
                int inside = wind != 0;
                if (!inside) continue;
                double s0 = xs[i].x, s1 = xs[i + 1].x;
                if (s0 < clip.x0) s0 = clip.x0;
                if (s1 > clip.x1) s1 = clip.x1;
                accumulate_span(cov, w, s0, s1, 1.0 / SS_Y);
            }
        }
        for (int x = clip.x0; x < clip.x1; x++) {
            if (cov[x] <= 0) continue;
            blend_px(rgb, w, h, x, y, f->r, f->g, f->b, cov[x]);
        }
    }
}

static void blit_image(const ImageOp *im, const Xform *t, uint8_t *rgb, int w, int h, PixRect clip) {
    double cx0, cy0, cx1, cy1;
    xform_pt(t, im->x0, im->y0, &cx0, &cy0);
    xform_pt(t, im->x1, im->y1, &cx1, &cy1);
    double xlo = cx0 < cx1 ? cx0 : cx1, xhi = cx0 < cx1 ? cx1 : cx0;
    double ylo = cy0 < cy1 ? cy0 : cy1, yhi = cy0 < cy1 ? cy1 : cy0;
    int ixlo = (int)floor(xlo), ixhi = (int)ceil(xhi);
    int iylo = (int)floor(ylo), iyhi = (int)ceil(yhi);
    if (ixlo < clip.x0) ixlo = clip.x0;
    if (iylo < clip.y0) iylo = clip.y0;
    if (ixhi > clip.x1) ixhi = clip.x1;
    if (iyhi > clip.y1) iyhi = clip.y1;
    double spanx = xhi - xlo, spany = yhi - ylo;
    if (spanx < 1e-9 || spany < 1e-9 || im->w <= 0 || im->h <= 0) return;
    for (int y = iylo; y < iyhi; y++) {
        double v = (y + 0.5 - ylo) / spany;
        if (v < 0) v = 0; if (v > 1) v = 1;
        int sy = (int)(v * im->h);
        if (sy >= im->h) sy = im->h - 1;
        for (int x = ixlo; x < ixhi; x++) {
            double u = (x + 0.5 - xlo) / spanx;
            if (u < 0) u = 0; if (u > 1) u = 1;
            int sx = (int)(u * im->w);
            if (sx >= im->w) sx = im->w - 1;
            const uint8_t *sp = im->rgb + ((size_t)sy * im->w + sx) * 3;
            put_px(rgb, w, h, x, y, sp[0], sp[1], sp[2]);
        }
    }
}

void painter_render(const DrawList *dl, uint8_t *rgb, int w, int h) {
    memset(rgb, 0xff, (size_t)w * h * 3); /* white background */
    if (dl->page_w <= 0 || dl->page_h <= 0) return;
    double sx = (double)w / dl->page_w;
    double sy = (double)h / dl->page_h;
    double scale = sx < sy ? sx : sy;
    Xform t;
    t.scale = scale;
    t.ox = (w - dl->page_w * scale) / 2.0;
    t.oy = (h - dl->page_h * scale) / 2.0;
    float *cov = (float *)malloc(sizeof(float) * (size_t)(w > 0 ? w : 1));
    for (int i = 0; i < dl->n; i++) {
        const DrawOp *op = &dl->ops[i];
        PixRect clip = clip_to_pixrect(op, &t, w, h);
        if (op->type == DRAW_FILL) { if (cov) fill_polygon(&op->u.fill, &t, rgb, w, h, cov, clip); }
        else blit_image(&op->u.image, &t, rgb, w, h, clip);
    }
    free(cov);
}
