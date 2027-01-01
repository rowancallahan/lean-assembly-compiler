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

typedef struct { double x, y; } T1Pt;
typedef struct { T1Pt *pts; int n; } T1Contour;
typedef struct { T1Contour *contours; int ncontours; } T1Outline;

/* Parses a Type 1 font program (the fully-decoded bytes of a /FontFile
 * stream: Length1 bytes of cleartext, then Length2 bytes of eexec-
 * encrypted private dict, then Length3 trailing zeros). Returns a
 * malloc'd Type1Font on success (free with type1_free), or NULL. */
Type1Font *type1_parse(const uint8_t *data, size_t len, int length1, int length2);
void type1_free(Type1Font *f);

/* Builds the flattened outline (already Bezier-flattened into short
 * line segments) for one glyph name. Returns 0 and fills *out on
 * success (free with type1_free_outline); nonzero if the glyph name
 * isn't in this font or its charstring could not be interpreted. */
int type1_get_glyph_outline(Type1Font *f, const char *name, T1Outline *out);
void type1_free_outline(T1Outline *o);

#endif
