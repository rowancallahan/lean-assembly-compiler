/* raster.h -- outlines to coverage.  Each pixel gets the signed area of the
 * outline inside it (exact for straight edges; curves are first cut into
 * lines no farther than FLAT_TOL pixels from the curve).  No system calls,
 * no allocation: the caller gives the memory.
 */
#ifndef VIEWER_RASTER_H
#define VIEWER_RASTER_H

#include <stddef.h>
#include <stdint.h>

#define FLAT_TOL 0.04f
#define FIT_MAX 14.0f      /* fit x-heights up to this many pixels */

typedef struct {
    float *acc;  /* (w + 2) * h cells */
    int w, h;
} Raster;

static inline size_t raster_cells(int w, int h) { return (size_t)(w + 2) * (size_t)h; }
void raster_init(Raster *r, float *acc, int w, int h);   /* zeroes acc */
void raster_line(Raster *r, float x0, float y0, float x1, float y1);
/* Writes w*h bytes of coverage, 0..255. */
void raster_resolve(const Raster *r, uint8_t *cov, int stride, int evenodd);

/* A path under a matrix: x' = a x + c y + e,  y' = b x + d y + f.
 * With r == NULL nothing is drawn and only the bounding box is kept. */
typedef struct {
    Raster *r;
    float a, b, c, d, e, f;
    float x, y, sx, sy;          /* current and start point, pixels */
    float x0, y0, x1, y1;        /* bounding box of all points, pixels */
    int open;
    /* With r == NULL: gets the outline in pixels instead.  kind 0: a contour
     * starts (xy: the point); 1: line; 2: quadratic; 3: cubic (xy: the control
     * points and the end, without the start). */
    void (*sink)(void *ctx, int kind, const float *xy);
    void *ctx;
    /* Vertical fitting: heights above the baseline f (pixels) kin[i] move to
     * kout[i], linearly between; above the last knot everything moves with it;
     * below the baseline nothing moves.  nk = 0: off. */
    int nk;
    float kin[2], kout[2];
} Path;

void path_begin(Path *p, Raster *r, float a, float b, float c, float d, float e, float f);
/* Sets the knots for a face with this x-height and cap height, both in pixels
 * (0 = unknown).  Upright text only; call right after path_begin. */
void path_fit(Path *p, float xheight, float capheight);
void path_move(Path *p, float x, float y);
void path_line(Path *p, float x, float y);
void path_quad(Path *p, float cx, float cy, float x, float y);
void path_cubic(Path *p, float c1x, float c1y, float c2x, float c2y, float x, float y);
void path_close(Path *p);

#endif
