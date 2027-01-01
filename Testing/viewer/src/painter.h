/* painter.h -- turns a DrawList into pixels. Pure function: in-memory
 * draw list in, in-memory RGB raster out. No file I/O.
 */
#ifndef VIEWER_PAINTER_H
#define VIEWER_PAINTER_H

#include <stdint.h>
#include "drawlist.h"

/* Renders `dl` (whose ops are in page units, origin top-left, y down,
 * sized dl->page_w x dl->page_h) into a WIDTHxHEIGHTx3 RGB buffer
 * (row-major, already allocated by the caller, size w*h*3 bytes).
 * The page is scaled uniformly to fit inside w x h (preserving aspect
 * ratio) and centered on a white background. */
void painter_render(const DrawList *dl, uint8_t *rgb, int w, int h);

#endif
