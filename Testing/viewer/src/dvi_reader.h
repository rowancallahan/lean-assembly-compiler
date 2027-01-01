/* dvi_reader.h -- TeX's DVI bytes in, DrawList out.  No file I/O: the font
 * files are asked for through a function the caller gives. */
#ifndef VIEWER_DVI_READER_H
#define VIEWER_DVI_READER_H

#include <stddef.h>
#include <stdint.h>
#include "drawlist.h"

/* The bytes of file `name` (such as "cmr10.tfm"), malloc'd, or NULL. */
typedef uint8_t *(*FontSource)(void *ctx, const char *name, size_t *len);

/* page is 1-indexed, counted in the order of the file.  Always initialises
 * *out (a blank US Letter page at least).  0 if the page was found and read. */
int dvi_read_page(const uint8_t *buf, size_t len, int page, FontSource get, void *ctx,
                  DrawList *out);

#endif
