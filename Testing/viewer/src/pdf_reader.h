/* pdf_reader.h -- PDF bytes in, DrawList out. Pure: no file I/O, no
 * network, nothing but reading the in-memory buffer given to it.
 */
#ifndef VIEWER_PDF_READER_H
#define VIEWER_PDF_READER_H

#include <stddef.h>
#include <stdint.h>
#include "drawlist.h"

/* page_num is 1-indexed. Always initializes *out to something safe (a
 * blank page at minimum). Returns 0 if page_num was found and at least
 * parsed, nonzero if the file could not be made sense of at all (still
 * produces a blank-page *out so the caller can keep going). */
int pdf_read_page(const uint8_t *buf, size_t len, int page_num, DrawList *out);

#endif
