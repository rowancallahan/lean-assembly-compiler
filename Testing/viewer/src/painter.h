/* painter.h -- turns a DrawList into pixels.  Letters are kept in a cache
 * (face, glyph, size, quarter-pixel position), so painting a page again is
 * cheap.  No file I/O.
 */
#ifndef VIEWER_PAINTER_H
#define VIEWER_PAINTER_H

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

#endif
