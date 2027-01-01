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

static void fill_polygon(const FillOp *f, const Xform *t, uint8_t *rgb, int w, int h) {
    /* bounding box in canvas space, clipped to raster */
    double miny = 1e30, maxy = -1e30;
    for (int s = 0; s < f->nsubs; s++) {
        for (int i = 0; i < f->subs[s].npts; i++) {
            double cx, cy;
            xform_pt(t, f->subs[s].pts[i].x, f->subs[s].pts[i].y, &cx, &cy);
            if (cy < miny) miny = cy;
            if (cy > maxy) maxy = cy;
        }
    }
    int y0 = (int)floor(miny); if (y0 < 0) y0 = 0;
    int y1 = (int)ceil(maxy); if (y1 > h) y1 = h;
    static Crossing xs[MAX_CROSSINGS];
    for (int y = y0; y < y1; y++) {
        double sy = y + 0.5;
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
            int inside = f->evenodd ? (wind != 0) : (wind != 0);
            if (!inside) continue;
            int xa = (int)floor(xs[i].x + 0.5);
            int xb = (int)floor(xs[i + 1].x + 0.5);
            /* A genuinely non-empty span (xs[i+1].x > xs[i].x) must paint at
             * least one pixel -- without this, a stroke thinner than a pixel
             * (common: a 0.8px-wide glyph stem at typical screen DPI) rounds
             * both edges to the same pixel boundary and vanishes everywhere
             * along its length, not just on an unlucky row, since a straight
             * vertical edge has the same x on every scanline it touches. */
            if (xb <= xa) xb = xa + 1;
            if (xa < 0) xa = 0;
            if (xb > w) xb = w;
            for (int x = xa; x < xb; x++) put_px(rgb, w, h, x, y, f->r, f->g, f->b);
        }
    }
}

static void blit_image(const ImageOp *im, const Xform *t, uint8_t *rgb, int w, int h) {
    double cx0, cy0, cx1, cy1;
    xform_pt(t, im->x0, im->y0, &cx0, &cy0);
    xform_pt(t, im->x1, im->y1, &cx1, &cy1);
    double xlo = cx0 < cx1 ? cx0 : cx1, xhi = cx0 < cx1 ? cx1 : cx0;
    double ylo = cy0 < cy1 ? cy0 : cy1, yhi = cy0 < cy1 ? cy1 : cy0;
    int ixlo = (int)floor(xlo), ixhi = (int)ceil(xhi);
    int iylo = (int)floor(ylo), iyhi = (int)ceil(yhi);
    if (ixlo < 0) ixlo = 0;
    if (iylo < 0) iylo = 0;
    if (ixhi > w) ixhi = w;
    if (iyhi > h) iyhi = h;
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
    for (int i = 0; i < dl->n; i++) {
        const DrawOp *op = &dl->ops[i];
        if (op->type == DRAW_FILL) fill_polygon(&op->u.fill, &t, rgb, w, h);
        else blit_image(&op->u.image, &t, rgb, w, h);
    }
}
