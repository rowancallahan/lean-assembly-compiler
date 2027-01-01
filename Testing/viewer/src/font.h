/* font.h -- one face of either kind: glyph outlines in em units. */
#ifndef VIEWER_FONT_H
#define VIEWER_FONT_H

#include "cff.h"
#include "raster.h"
#include "ttf.h"
#include "type1.h"

typedef enum { FACE_TTF, FACE_TYPE1, FACE_CFF } FaceKind;

typedef struct Face {
    FaceKind kind;
    uint8_t *data;       /* owned copy of the font program */
    Ttf ttf;
    Type1Font *t1;
    Cff cff;
    float m[4];          /* glyph units -> em (y up): x' = m0 x + m2 y, y' = m1 x + m3 y */
    float xheight, capheight;  /* em, 0 = unknown */
    struct Face *next;
} Face;

/* NULL if the font program cannot be read.  Copies the bytes. */
Face *face_new_ttf(const uint8_t *data, size_t len);
Face *face_new_type1(const uint8_t *data, size_t len, int length1, int length2);
Face *face_new_cff(const uint8_t *data, size_t len);
Face *face_new_pfb(const uint8_t *data, size_t len);   /* a Type 1 font file */
void face_free_all(Face *first);
/* Path's matrix must map em units (y up) to pixels. */
/* fit != 0: put x-height and cap height on whole pixel rows (upright text). */
void face_outline(const Face *f, int gid, float a, float b, float c, float d, float e, float f_,
                  int fit, Raster *r, Path *p);
/* The same outline to a sink (see raster.h). */
void face_trace(const Face *f, int gid, float a, float b, float c, float d, float e, float f_,
                int fit, void (*sink)(void *, int, const float *), void *ctx);

#endif
