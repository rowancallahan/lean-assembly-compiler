/* drawlist.h -- the small list of drawing orders in the middle.
 * Every format reader (PDF, PNG/JPEG-as-a-whole-page) turns its input
 * into one of these; one painter (painter.c) turns this into pixels.
 * Nothing here touches the operating system.
 */
#ifndef VIEWER_DRAWLIST_H
#define VIEWER_DRAWLIST_H

#include <stdint.h>

typedef struct {
    double x, y;
} DPoint;

/* One filled sub-path: a closed polygon (straight edges only -- curves
 * are flattened into short line segments by the reader before they
 * reach here, so the painter stays a single simple scanline fill). */
typedef struct {
    DPoint *pts;
    int npts;
} SubPath;

typedef struct {
    SubPath *subs;
    int nsubs;
    uint8_t r, g, b;
    int evenodd; /* 0 = nonzero winding rule, 1 = even-odd */
} FillOp;

/* An already-decoded RGB image, placed into an axis-aligned device-space
 * rectangle (x0,y0)-(x1,y1), y growing downward, same as the output
 * raster. PDF images can in general be placed under rotation/skew via
 * the CTM; this first version only supports the axis-aligned case that
 * plain translate+scale placement (the common case for \includegraphics)
 * produces, and notes anything else as skipped. */
typedef struct {
    double x0, y0, x1, y1;
    uint8_t *rgb; /* w*h*3, top-to-bottom rows */
    int w, h;
} ImageOp;

typedef enum { DRAW_FILL, DRAW_IMAGE } DrawOpType;

typedef struct {
    DrawOpType type;
    /* Rectangular clip region (page-space, same coordinates as the op's own
     * points), applied by the painter on top of the op itself. A PDF clip
     * path can be any shape; this reader approximates it by its axis-aligned
     * bounding box (exact for the common rectangular-clip case, e.g. an
     * \includegraphics clip box; noted as a skip for anything else). */
    int has_clip;
    double clip_x0, clip_y0, clip_x1, clip_y1;
    union {
        FillOp fill;
        ImageOp image;
    } u;
} DrawOp;

typedef struct {
    DrawOp *ops;
    int n, cap;
    /* Page size in the reader's native units (PDF user-space points, or
     * pixels for a plain image), used by main.c to scale to WIDTHxHEIGHT. */
    double page_w, page_h;
} DrawList;

void drawlist_init(DrawList *dl, double page_w, double page_h);
void drawlist_free(DrawList *dl);
/* Appends an op, taking ownership of any heap pointers inside it.
 * Returns 0 on success, nonzero if a safety limit was hit (op dropped). */
int drawlist_push(DrawList *dl, DrawOp op);

#endif
