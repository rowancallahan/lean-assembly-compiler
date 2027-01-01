/* term_demo OUTDIR -- draws an 80 x 25 screen with text.c in three colour
 * schemes and three sizes (9 PNGs), checks that a draw stays inside its
 * rectangle, and prints times. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../src/io.h"
#include "../src/text.h"

#define STB_IMAGE_WRITE_IMPLEMENTATION
#include "../third_party/stb_image_write.h"

static const char *screen[25] = {
    "user@leanbox:~/viewer$ make check",
    "cc -O2 -std=gnu11 -Wall -Wextra tests/paint_test.c -o paint_test -lm",
    "| page           | letters | first ms | again ms |",
    "|----------------|---------|----------|----------|",
    "| latex10two.pdf |    3739 |     14.1 |      2.9 |",
    "",
    "user@leanbox:~/viewer$ head -n 14 src/raster.c",
    "#include \"raster.h\"",
    "#include <assert.h>",
    "",
    "void raster_init(Raster *r, float *acc, int w, int h) {",
    "    assert(w >= 0 && h >= 0);",
    "    r->acc = acc; r->w = w; r->h = h;",
    "    memset(acc, 0, raster_cells(w, h) * sizeof(float));",
    "}",
    "",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789",
    "Il1| O0o {}[]()<> =+-*/\\ !?.,:;'\"` @#$%^&~ _",
    "\xc3\xa0\xc3\xa9\xc3\xae\xc3\xb5\xc3\xbc \xc3\x87\xc3\x91 \xce\xb1\xce\xb2\xce\xb3\xce\xbb \xe2\x88\x80\xe2\x88\x83\xe2\x86\x92\xe2\x89\xa4\xe2\x89\xa5\xe2\x89\xa0 \xe2\x9f\xa8x\xe2\x9f\xa9 \xe2\x84\x95",
    "\xe2\x94\x8c\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\xac\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x90",
    "\xe2\x94\x82 ab  \xe2\x94\x82 cd  \xe2\x94\x82  \xe2\x96\x88\xe2\x96\x93\xe2\x96\x92\xe2\x96\x91",
    "\xe2\x94\x94\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\xb4\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x80\xe2\x94\x98",
    "",
    "error: this line is red; warning: this one yellow; ok: green",
    "-- INSERT --                                                     25,1    All",
};

typedef struct { const char *name; uint32_t fg, bg, bold, red, yellow, green; } Scheme;

static const Scheme schemes[3] = {
    {"solarized-dark", 0x839496, 0x002b36, 0x93a1a1, 0xdc322f, 0xb58900, 0x859900},
    {"solarized-light", 0x657b83, 0xfdf6e3, 0x586e75, 0xdc322f, 0xb58900, 0x859900},
    {"high-contrast", 0xffffff, 0x000000, 0xffffff, 0xff6060, 0xffff00, 0x40ff40},
};

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

static void paint(const TextPic *pic, TextFont *regular, TextFont *bold, const Scheme *s) {
    int cw = text_cell_width(regular), lh = text_line_height(regular);
    for (int row = 0; row < 25; row++) {
        const char *line = screen[row];
        TextRect r = {4, 4 + row * lh, 80 * cw, lh};
        TextFont *f = strncmp(line, "user@", 5) == 0 ? bold : regular;
        uint32_t fg = f == bold ? s->bold : s->fg;
        if (row == 24) {          /* status line in reverse colours */
            text_draw(f, pic, r, 0, line, strlen(line), s->bg, s->fg);
        } else if (row == 23) {   /* three colours on one line */
            const char *part[3] = {"error: this line is red; ", "warning: this one yellow; ", "ok: green"};
            uint32_t c[3] = {s->red, s->yellow, s->green};
            int col = 0;
            for (int i = 0; i < 3; i++) {
                int len = (int)strlen(part[i]);
                TextRect run = {4 + col * cw, r.y, (i == 2 ? 80 - col : len) * cw, lh};
                text_draw(f, pic, run, 0, part[i], (size_t)len, c[i], s->bg);
                col += len;
            }
        } else {
            int missing = text_draw(f, pic, r, 0, line, strlen(line), fg, s->bg);
            if (missing) printf("not drawn: %d characters of row %d are not in the font\n", missing, row);
        }
    }
}

int main(int argc, char **argv) {
    assert(argc == 2);
    uint8_t *reg, *bld; size_t nreg, nbld;
    int rc = read_all("third_party/jetbrains-mono/JetBrainsMono-Regular.ttf", &reg, &nreg);
    assert(rc == 0);
    rc = read_all("third_party/jetbrains-mono/JetBrainsMono-Bold.ttf", &bld, &nbld);
    assert(rc == 0);
    const int sizes[3] = {13, 15, 20};
    for (int z = 0; z < 3; z++) {
        void *m1 = malloc(TEXT_MEM), *m2 = malloc(TEXT_MEM);
        assert(m1 && m2);
        TextFont *regular = text_font(m1, TEXT_MEM, reg, nreg, (float)sizes[z]);
        TextFont *bold = text_font(m2, TEXT_MEM, bld, nbld, (float)sizes[z]);
        assert(regular && bold);
        int cw = text_cell_width(regular), lh = text_line_height(regular);
        assert(text_measure(regular, "0123456789", 10) == 10 * cw);
        int w = 80 * cw + 8, h = 25 * lh + 8;
        uint32_t *pix = malloc((size_t)w * (size_t)h * 4);
        uint8_t *rgb = malloc((size_t)w * (size_t)h * 3);
        assert(pix && rgb);
        TextPic pic = {pix, w, h, w};
        for (int c = 0; c < 3; c++) {
            for (int i = 0; i < w * h; i++) pix[i] = schemes[c].bg;
            double t0 = now_ms();
            paint(&pic, regular, bold, &schemes[c]);
            double t1 = now_ms();
            paint(&pic, regular, bold, &schemes[c]);
            double t2 = now_ms();
            printf("%-16s %2d px  %dx%d  first %.2f ms, again %.2f ms\n",
                   schemes[c].name, sizes[z], w, h, t1 - t0, t2 - t1);
            for (int i = 0; i < w * h; i++) {
                rgb[3 * i] = (uint8_t)(pix[i] >> 16);
                rgb[3 * i + 1] = (uint8_t)(pix[i] >> 8);
                rgb[3 * i + 2] = (uint8_t)pix[i];
            }
            char path[600];
            snprintf(path, sizeof(path), "%s/term_%s_%dpx.png", argv[1], schemes[c].name, sizes[z]);
            rc = stbi_write_png(path, w, h, 3, rgb, w * 3);
            assert(rc);
        }
        /* nothing outside the rectangle changes, even for one partly off the picture */
        for (int i = 0; i < w * h; i++) pix[i] = 0x123456;
        TextRect r = {-7, h - lh / 2, 60, 3 * lh};
        text_draw(regular, &pic, r, -3, screen[16], strlen(screen[16]), 0xffffff, 0);
        for (int y = 0; y < h; y++)
            for (int x = 0; x < w; x++)
                if (!(x < 53 && y >= r.y)) assert(pix[y * w + x] == 0x123456);
        free(pix); free(rgb); free(m1); free(m2);
    }
    free(reg); free(bld);
    return 0;
}
