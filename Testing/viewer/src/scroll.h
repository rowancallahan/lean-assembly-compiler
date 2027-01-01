/* scroll.h -- scrolling without repainting.  One picture of fixed size, as wide
 * as the screen and two screens high, used as a ring of rows: page pixel row y
 * lives in ring row y mod (2 * screen height).  The screen gets copies of rows;
 * rows are painted before they come into view when there is time.
 * Two screens: half a screen stays ready above and below the visible part.
 * The memory does not depend on page size or zoom.
 */
#ifndef VIEWER_SCROLL_H
#define VIEWER_SCROLL_H

#include "painter.h"

#define SCROLL_BAND 64          /* rows painted at a time */

typedef struct {
    Painter *painter;
    const DrawList *dl;
    float scale;                /* pixels per page unit */
    int x;                      /* page pixel column at the screen's left edge */
    int w, view_h, ring_h;
    int bpp;                    /* 1 grey, 4 colour (r g b 255) */
    int lo, hi;                 /* page rows [lo, hi) are in the ring */
    int y;                      /* the row last shown at the top */
    uint8_t *ring, *band;
} Scroll;

/* Bytes the caller provides for a screen of w x h: the ring at 4 bytes a pixel
 * and one band to paint in. */
size_t scroll_bytes(int w, int h);
void scroll_init(Scroll *s, Painter *p, uint8_t *mem, size_t n, int w, int h);
/* 1 if nothing on the page has a colour: one byte a pixel is enough. */
int scroll_is_grey(const DrawList *dl);
/* A new page, a new zoom, another column or a jump: forget the ring. */
void scroll_set(Scroll *s, const DrawList *dl, float scale, int x);
/* Make page rows [y, y + screen height) present; paints only what is missing.
 * Returns the number of rows painted. */
int scroll_to(Scroll *s, int y);
/* Paint one band outside the visible part, the side last scrolled to first.
 * Returns 0 when half a screen is ready on both sides. */
int scroll_ahead(Scroll *s, int direction);
/* Copy rows: page rows [y, ...) into screen rectangle r of a screen with
 * `stride` bytes a row and the ring's bytes a pixel.  Paints nothing: the rows
 * must be present (scroll_to). */
void show_part(const Scroll *s, int y, uint8_t *screen, size_t stride, PixRect r);

#endif
