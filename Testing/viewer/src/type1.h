/* type1.h -- a small Type 1 font reader: decrypts the eexec-protected
 * private dict, pulls out Subrs and CharStrings, and interprets Type 1
 * charstrings into flattened polygon outlines. Pure: operates on a
 * buffer already decoded from the PDF stream (no file I/O).
 *
 * This is NOT a general PostScript interpreter -- it recognizes just
 * the handful of fixed textual patterns that every Type 1 font
 * generator emits around the binary, length-prefixed charstring data
 * (the "RD ... ND" / "-| ... |-" idiom), and a plain Type 1 charstring
 * virtual machine (hints are parsed and ignored; flex is approximated
 * as a short straight line; seac accented composites are skipped and
 * noted).
 */
#ifndef VIEWER_TYPE1_H
#define VIEWER_TYPE1_H

#include <stdint.h>
#include <stddef.h>
#include "raster.h"

typedef struct {
    char *name;
    uint8_t *data;
    int len;
} T1Glyph;

typedef struct {
    T1Glyph *glyphs;
    int nglyphs;
    uint8_t **subrs;
    int *subr_len;
    int nsubrs;
    char *encoding[256]; /* glyph name per char code, owned, or NULL */
    double font_matrix[6];
} Type1Font;

/* Parses a Type 1 font program (the fully-decoded bytes of a /FontFile
 * stream: Length1 bytes of cleartext, then Length2 bytes of eexec-
 * encrypted private dict, then Length3 trailing zeros). Returns a
 * malloc'd Type1Font on success (free with type1_free), or NULL. */
Type1Font *type1_parse(const uint8_t *data, size_t len, int length1, int length2);
void type1_free(Type1Font *f);

/* Index of the glyph with this name, or -1. */
int type1_glyph_index(const Type1Font *f, const char *name);
/* Adds the glyph's outline, in glyph units (y up), to the path. */
void type1_outline(Type1Font *f, int gid, Path *p);

#endif
