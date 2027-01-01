/* drawlist.h -- the small list of drawing orders in the middle.
 * Every reader turns its input into one of these; one painter turns it into
 * pixels.  Page coordinates: origin top left, y down.
 */
#ifndef VIEWER_DRAWLIST_H
#define VIEWER_DRAWLIST_H

#include <stdint.h>
#include "font.h"

enum { V_MOVE, V_LINE, V_CUBIC };   /* 1, 1 and 3 points; contours close */

typedef enum { DRAW_FILL, DRAW_GLYPH, DRAW_IMAGE } DrawOpType;

typedef struct {
    uint8_t type, r, g, b;
    uint8_t evenodd, has_clip;
    float clip_x0, clip_y0, clip_x1, clip_y1;
    union {
        struct { int verb0, nverb, xy0; } path;
        struct { const Face *face; int gid; float m[6]; } glyph; /* em (y up) -> page */
        struct { float x0, y0, x1, y1; uint8_t *rgb; int w, h; } image;
    } u;
} DrawOp;

typedef struct {
    DrawOp *ops;
    int n, cap;
    uint8_t *verbs;
    int nverbs, cverbs;
    float *xy;
    int nxy, cxy;
    Face *faces;     /* owned */
    float page_w, page_h;
} DrawList;

void drawlist_init(DrawList *dl, float page_w, float page_h);
void drawlist_free(DrawList *dl);
/* Returns 0 on success, nonzero if the size limit was hit (op dropped). */
int drawlist_push(DrawList *dl, DrawOp op);
/* n = 1 point for move and line, 3 for cubic; xy holds 2n numbers. */
void drawlist_verb(DrawList *dl, int verb, const float *xy);

#endif
