/* io.h -- the ONLY place that is allowed to touch the operating system
 * (open/read/write files). Everything else in this program (parsing,
 * the drawing-order list, the painter) works on in-memory buffers only.
 * This split matters because later this reader runs inside LeanBox's
 * sandbox, which will hand it a buffer instead of a path.
 */
#ifndef VIEWER_IO_H
#define VIEWER_IO_H

#include <stddef.h>
#include <stdint.h>

/* Reads the whole file at `path` into a freshly malloc'd buffer.
 * On success returns 0, sets *buf (caller must free) and *len.
 * On failure returns nonzero and leaves buf and len untouched. */
int read_all(char const *path, uint8_t **buf, size_t *len);

/* Writes `len` bytes of `data` to the file at `path`, creating/truncating
 * it. Returns 0 on success, nonzero on failure. */
int write_output(char const *path, const uint8_t *data, size_t len);

#endif
