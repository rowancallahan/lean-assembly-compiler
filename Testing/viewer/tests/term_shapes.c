/* term_shapes FONT.ttf TEXT OUT -- the first 25 lines and 80 columns of TEXT
 * (ASCII) as outlines at 15 px, in the format of painter_export, for the Lean
 * painter (lean/Page.lean). */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include "../src/io.h"
#include "../src/ttf.h"

#define CW 9
#define LH 20
#define PX 15.0f

static int32_t out[4u << 20];
static size_t n, count_at;
static int pieces, contours;

static void put(int32_t v) { assert(n < sizeof(out) / 4); out[n++] = v; }

static void sink(void *ctx, int kind, const float *q) {
    (void)ctx;
    if (kind == 0) {
        if (contours) out[count_at] = pieces;
        put((int32_t)lrintf(q[0] * 256)); put((int32_t)lrintf(q[1] * 256));
        count_at = n; put(0); pieces = 0; contours++;
        return;
    }
    put(kind);
    for (int i = 0; i < 2 * kind; i++) put((int32_t)lrintf(q[i] * 256));
    pieces++;
}

int main(int argc, char **argv) {
    assert(argc == 4);
    uint8_t *font, *text;
    size_t nfont, ntext;
    int rc = read_all(argv[1], &font, &nfont);
    assert(rc == 0);
    rc = read_all(argv[2], &text, &ntext);
    assert(rc == 0);
    Ttf t;
    rc = ttf_open(&t, font, nfont);
    assert(rc == 0);
    float s = PX / (float)t.units, sx = (float)CW / (float)ttf_advance(&t, ttf_glyph_unicode(&t, 'M'));
    put(80 * CW); put(25 * LH); put(0);
    int row = 0, col = 0, shapes = 0;
    for (size_t i = 0; i < ntext && row < 25; i++) {
        if (text[i] == '\n') { row++; col = 0; continue; }
        if (col >= 80 || text[i] <= ' ' || text[i] > '~') { col++; continue; }
        put(0); put(0);                    /* black, nonzero */
        size_t contours_at = n;
        put(0);
        contours = pieces = 0;
        Path p;
        path_begin(&p, NULL, sx, 0, 0, -s, (float)(col * CW), (float)(row * LH + 15));
        p.sink = sink;
        ttf_outline(&t, ttf_glyph_unicode(&t, text[i]), &p);
        path_close(&p);
        if (contours) out[count_at] = pieces;
        out[contours_at] = contours;
        shapes++;
        col++;
    }
    out[2] = shapes;
    rc = write_output(argv[3], (const uint8_t *)out, n * 4);   /* little-endian host */
    assert(rc == 0);
    return 0;
}
