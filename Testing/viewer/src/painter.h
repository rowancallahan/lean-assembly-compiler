/* painter.h -- turns a DrawList into pixels.  Letters are kept in a cache
 * (face, glyph, size, quarter-pixel position), so painting a page again is
 * cheap.  No file I/O.
 */
#ifndef VIEWER_PAINTER_H
#define VIEWER_PAINTER_H

#include <stddef.h>
#include <stdint.h>
#include "drawlist.h"

typedef struct Painter Painter;

typedef struct { int x0, y0, x1, y1; } PixRect;   /* x1, y1 exclusive */

typedef struct {
    float gamma;   /* blending space: 1 = the stored sRGB values, 2.2 = near linear light */
    int hint;      /* nonzero: put x-heights and thin rules on whole pixel rows */
} PaintOptions;

Painter *painter_new(PaintOptions o);
void painter_free(Painter *p);
/* Forget all cached letters.  Needed before drawing a DrawList whose faces
 * are new: the cache is keyed by face address. */
void painter_flush(Painter *p);
/* The page is scaled to fit inside w x h and centred.  Only pixels inside
 * `damage` are painted (NULL: all). */
void painter_render(Painter *p, const DrawList *dl, uint8_t *rgb, int w, int h,
                    const PixRect *damage);
/* A window onto the page at `scale` pixels per page unit: buffer pixel (0, 0)
 * is pixel (x, y) of that large picture (x, y may be outside the page: white).
 * Nothing but the window is painted or held, whatever the zoom. */
void painter_render_at(Painter *p, const DrawList *dl, uint8_t *rgb, int w, int h,
                       float scale, int x, int y, const PixRect *damage);

/* The letters and filled paths of the list as outlines, for the Lean painter
 * (lean/Page.lean): malloc'd bytes.  int32 little-endian: w, h, count; per
 * shape: grey, even-odd, contours; per contour: the start x y, the number of
 * pieces, and per piece its kind (1 line, 2 quadratic, 3 cubic) and that many
 * points x y.  Coordinates are in 1/256 px.
 * Letters and rules sit where painter_render puts them; pictures and clips are
 * left out (counted in *left_out). */
uint8_t *painter_export(Painter *p, const DrawList *dl, int w, int h, size_t *len, int *left_out);

#endif
