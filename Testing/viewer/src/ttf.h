/* ttf.h -- a small TrueType reader: glyph outlines (glyf), advances, cmap.
 * Every read is checked against the buffer; a broken font gives empty glyphs.
 * No allocation, no system calls.  CFF outlines (OpenType 'CFF ') are not read.
 */
#ifndef VIEWER_TTF_H
#define VIEWER_TTF_H

#include <stddef.h>
#include <stdint.h>
#include "raster.h"

typedef struct {
    const uint8_t *d;
    size_t n;
    uint32_t glyf, loca, hmtx;
    uint32_t cmap_uni, cmap_sym, cmap_mac; /* subtable offsets, 0 = none */
    int units, long_loca, nglyphs, nhmetrics;
    int ascent, descent, linegap;          /* font units; descent < 0 */
} Ttf;

/* 0 on success.  The buffer must outlive the Ttf. */
int ttf_open(Ttf *t, const uint8_t *data, size_t len);
/* 0 = no glyph. */
int ttf_glyph_unicode(const Ttf *t, uint32_t cp);
int ttf_glyph_symbol(const Ttf *t, int code);   /* (3,0) cmap */
int ttf_glyph_mac(const Ttf *t, int code);      /* (1,0) cmap */
int ttf_advance(const Ttf *t, int gid);
/* Adds the glyph's contours, in font units (y up), to the path. */
void ttf_outline(const Ttf *t, int gid, Path *p);

#endif
