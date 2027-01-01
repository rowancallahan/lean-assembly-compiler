/* paint_test PDF... -- for each first page at 150 dpi:
 *   - painting again, and painting random damage rectangles, gives exactly the
 *     pixels of the first full painting;
 *   - median times over 15 runs: first (new painter: read + paint) and again;
 *   - the best of the 15 must be within FIRST_MS and AGAIN_MS (the best, so
 *     that a busy machine does not fail the test).
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../src/io.h"
#include "../src/painter.h"
#include "../src/pdf_reader.h"

#define STB_IMAGE_IMPLEMENTATION
#define STBI_NO_STDIO
#include "../third_party/stb_image.h"

#define RUNS 15
#define FIRST_MS 50.0
#define AGAIN_MS 5.0

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    assert(argc > 1);
    PaintOptions opt = {1.0f, 1};
    printf("| page | letters | first ms | again ms | ms per 1000 letters, first / again |\n|---|---|---|---|---|\n");
    for (int a = 1; a < argc; a++) {
        uint8_t *buf; size_t len;
        int rc = read_all(argv[a], &buf, &len);
        assert(rc == 0);
        double first[RUNS], again[RUNS];
        int letters = 0, w = 1275, h = 1650;
        size_t n = (size_t)w * (size_t)h * 3;
        uint8_t *full = malloc(n), *pic = malloc(n);
        assert(full && pic);
        for (int k = 0; k < RUNS; k++) {
            double t0 = now_ms();
            DrawList dl;
            rc = pdf_read_page(buf, len, 1, &dl);
            assert(rc == 0);
            Painter *p = painter_new(opt);
            painter_render(p, &dl, full, w, h, NULL);
            double t1 = now_ms();
            painter_render(p, &dl, pic, w, h, NULL);
            double t2 = now_ms();
            assert(memcmp(full, pic, n) == 0);
            first[k] = t1 - t0;
            again[k] = t2 - t1;
            if (k == 0) {
                for (int i = 0; i < dl.n; i++) letters += dl.ops[i].type == DRAW_GLYPH;
                srand(1);
                for (int r = 0; r < 200; r++) {
                    PixRect d;
                    d.x0 = rand() % w; d.y0 = rand() % h;
                    d.x1 = d.x0 + rand() % (w - d.x0 + 1) % 300;
                    d.y1 = d.y0 + rand() % (h - d.y0 + 1) % 200;
                    for (int y = d.y0; y < d.y1; y++)   /* spoil it first */
                        memset(pic + ((size_t)y * (size_t)w + (size_t)d.x0) * 3, 0x55, (size_t)(d.x1 - d.x0) * 3);
                    painter_render(p, &dl, pic, w, h, &d);
                    assert(memcmp(full, pic, n) == 0);
                }
            }
            painter_free(p);
            drawlist_free(&dl);
        }
        qsort(first, RUNS, sizeof(double), cmp);
        qsort(again, RUNS, sizeof(double), cmp);
        const char *name = strrchr(argv[a], '/');
        double per = letters ? 1000.0 / letters : 0;
        printf("| %s | %d | %.1f | %.1f | %.1f / %.1f |\n", name ? name + 1 : argv[a], letters,
               first[RUNS / 2], again[RUNS / 2], first[RUNS / 2] * per, again[RUNS / 2] * per);
        if (first[0] > FIRST_MS || again[0] > AGAIN_MS) {
            printf("TOO SLOW: %s: best first %.1f ms (limit %.0f), best again %.1f ms (limit %.0f)\n",
                   name ? name + 1 : argv[a], first[0], FIRST_MS, again[0], AGAIN_MS);
            exit(1);
        }
        free(full); free(pic); free(buf);
    }
    return 0;
}
