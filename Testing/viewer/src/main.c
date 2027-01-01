/* main.c -- CLI glue only: `view FILE PAGE WIDTH HEIGHT`.
 * This is the only other place (besides io.c) that is allowed to touch
 * the operating system: it calls read_all/write_output and nothing else
 * does file I/O. Everything in between (format sniffing, the PDF/image
 * readers, the painter) works on in-memory buffers.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "io.h"
#include "drawlist.h"
#include "pdf_reader.h"
#include "painter.h"
#include "skiplog.h"

#define STB_IMAGE_IMPLEMENTATION
#define STBI_NO_STDIO
#include "../third_party/stb_image.h"

#define STB_IMAGE_WRITE_IMPLEMENTATION
#include "../third_party/stb_image_write.h"

#define MAX_DIM 8000

static int is_pdf(const uint8_t *b, size_t n) { return n >= 5 && memcmp(b, "%PDF-", 5) == 0; }
static int is_png(const uint8_t *b, size_t n) { return n >= 8 && b[0]==0x89 && b[1]=='P' && b[2]=='N' && b[3]=='G'; }
static int is_jpeg(const uint8_t *b, size_t n) { return n >= 2 && b[0]==0xFF && b[1]==0xD8; }

/* Builds a one-image DrawList from a whole PNG/JPEG file (stb_image
 * decodes it fully in memory; no file I/O here). */
static int read_whole_image(const uint8_t *buf, size_t len, DrawList *out) {
    int w, h, comp;
    uint8_t *rgb = stbi_load_from_memory(buf, (int)len, &w, &h, &comp, 3);
    if (!rgb || w <= 0 || h <= 0 || w > MAX_DIM || h > MAX_DIM) {
        free(rgb);
        skip_note("image-decode-failed");
        drawlist_init(out, 1, 1);
        return 1;
    }
    drawlist_init(out, w, h);
    ImageOp im; im.x0 = 0; im.y0 = 0; im.x1 = w; im.y1 = h; im.w = w; im.h = h; im.rgb = rgb;
    DrawOp op; op.type = DRAW_IMAGE; op.u.image = im;
    drawlist_push(out, op);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s FILE PAGE WIDTH HEIGHT\n", argv[0]);
        return 2;
    }
    const char *path = argv[1];
    int page = atoi(argv[2]);
    int width = atoi(argv[3]);
    int height = atoi(argv[4]);
    if (page < 1) page = 1;
    if (width <= 0 || height <= 0 || width > MAX_DIM || height > MAX_DIM) {
        fprintf(stderr, "bad width/height\n");
        return 2;
    }

    uint8_t *buf = NULL; size_t len = 0;
    if (read_all(path, &buf, &len) != 0) {
        fprintf(stderr, "could not read %s\n", path);
        return 1;
    }

    DrawList dl;
    int rc;
    if (is_pdf(buf, len)) {
        rc = pdf_read_page(buf, len, page, &dl);
    } else if (is_png(buf, len) || is_jpeg(buf, len)) {
        rc = read_whole_image(buf, len, &dl);
    } else {
        skip_note("unknown-file-format");
        drawlist_init(&dl, 1, 1);
        rc = 1;
    }
    free(buf);

    uint8_t *rgb = (uint8_t *)malloc((size_t)width * height * 3);
    if (!rgb) { fprintf(stderr, "out of memory\n"); drawlist_free(&dl); return 1; }
    painter_render(&dl, rgb, width, height);
    drawlist_free(&dl);

    char rawpath[4200], pngpath[4200];
    snprintf(rawpath, sizeof(rawpath), "%s.p%d.%dx%d.rgb", path, page, width, height);
    snprintf(pngpath, sizeof(pngpath), "%s.p%d.%dx%d.png", path, page, width, height);

    if (write_output(rawpath, rgb, (size_t)width * height * 3) != 0) {
        fprintf(stderr, "could not write %s\n", rawpath);
        free(rgb);
        return 1;
    }
    if (!stbi_write_png(pngpath, width, height, 3, rgb, width * 3)) {
        fprintf(stderr, "could not write %s\n", pngpath);
        free(rgb);
        return 1;
    }
    free(rgb);

    printf("wrote %s\n", rawpath);
    printf("wrote %s\n", pngpath);
    skip_report();
    return rc;
}
