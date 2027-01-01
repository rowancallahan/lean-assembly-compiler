#include "io.h"
#include <stdio.h>
#include <stdlib.h>

/* A generous but finite cap: refuse to read a file larger than this into
 * memory. Keeps a malformed/huge input from exhausting memory. */
#define MAX_INPUT_BYTES ((size_t)512 * 1024 * 1024)

int read_all(char const *path, uint8_t **buf, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return 1;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 1; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return 1; }
    if ((size_t)sz > MAX_INPUT_BYTES) { fclose(f); return 1; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 1; }
    uint8_t *data = (uint8_t *)malloc((size_t)sz + 1);
    if (!data) { fclose(f); return 1; }
    size_t got = fread(data, 1, (size_t)sz, f);
    fclose(f);
    if (got != (size_t)sz) { free(data); return 1; }
    data[sz] = 0; /* NUL sentinel, convenient for text scanning */
    *buf = data;
    *len = (size_t)sz;
    return 0;
}

int write_output(char const *path, const uint8_t *data, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) return 1;
    size_t wrote = fwrite(data, 1, len, f);
    int cerr = fclose(f);
    if (wrote != len || cerr != 0) return 1;
    return 0;
}
