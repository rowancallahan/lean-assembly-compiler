/* cff.h -- CFF fonts, bare or inside an OpenType file.  See cff.c for origin. */
#ifndef VIEWER_CFF_H
#define VIEWER_CFF_H

#include <stddef.h>
#include <stdint.h>
#include "raster.h"

typedef struct { const uint8_t *data; int cursor, size; } CffBuf;

typedef struct {
    CffBuf cff, charstrings, gsubrs, subrs, fontdicts, fdselect, strings;
    uint32_t charset, encoding;
    int nglyphs, is_cid;
    float matrix[6];
} Cff;

/* 0 on success.  The bytes must outlive the Cff. */
int cff_open(Cff *f, const uint8_t *data, size_t len);
void cff_outline(const Cff *f, int gid, Path *p);     /* glyph units, y up */
/* Each returns a glyph index, or -1. */
int cff_gid_for_name(const Cff *f, const char *name);
int cff_gid_for_cid(const Cff *f, int cid);
int cff_gid_for_code(const Cff *f, int code);         /* the font's own Encoding */

#endif
