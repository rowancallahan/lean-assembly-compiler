/* scroll_test FILE.pdf... -- a 1280 x 800 screen over each first page:
 *   - what show_part copies is byte for byte what painting that part directly
 *     gives, and what a painting of the whole zoomed page holds there: at 200
 *     random offsets and over 400 random steps, jumps and zooms;
 *   - the slowest single step of each kind.
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../src/io.h"
#include "../src/pdf_reader.h"
#include "../src/scroll.h"

#define STB_IMAGE_IMPLEMENTATION
#define STBI_NO_STDIO
#include "../third_party/stb_image.h"

#define W 1280
#define H 800

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

static uint8_t screen[W * H * 4], direct[W * H * 3];

/* The screen holds page rows [y, y+H): the same as painting them now. */
static void check(const Scroll *s, Painter *other, int y) {
    PixRect r = {0, 0, W, H};
    show_part(s, y, screen, (size_t)W * (size_t)s->bpp, r);
    painter_render_at(other, s->dl, direct, W, H, s->scale, s->x, y, NULL);
    for (size_t i = 0; i < (size_t)W * H; i++)
        for (int k = 0; k < 3; k++)
            assert(screen[i * (size_t)s->bpp + (s->bpp == 1 ? 0 : (size_t)k)] == direct[3 * i + k]);
}

/* What the PDF pages have little of: pictures, clips, large curved fills and
 * edges at fractions of a pixel. */
static void made_page(DrawList *dl) {
    drawlist_init(dl, 612, 792);
    srand(7);
    for (int i = 0; i < 300; i++) {
        float x = (float)(rand() % 6000) / 10, y = (float)(rand() % 7800) / 10;
        float d = (float)(rand() % (i % 10 ? 600 : 4000)) / 10 + 0.3f;
        DrawOp op = {0};
        op.r = (uint8_t)rand(); op.g = (uint8_t)rand(); op.b = (uint8_t)rand();
        if (i % 3 == 0) {
            op.has_clip = 1;
            op.clip_x0 = x - d / 3; op.clip_y0 = y; op.clip_x1 = x + d / 1.7f; op.clip_y1 = y + d / 1.3f;
        }
        if (i % 7 == 0) {
            op.type = DRAW_IMAGE;
            op.u.image.x0 = x; op.u.image.y0 = y; op.u.image.x1 = x + d; op.u.image.y1 = y + d * 0.7f;
            op.u.image.w = 13; op.u.image.h = 11;
            op.u.image.rgb = malloc(13 * 11 * 3);
            assert(op.u.image.rgb);
            for (int k = 0; k < 13 * 11 * 3; k++) op.u.image.rgb[k] = (uint8_t)rand();
        } else {
            op.type = DRAW_FILL;
            op.evenodd = i & 1;
            op.u.path.verb0 = dl->nverbs;
            op.u.path.xy0 = dl->nxy;
            float a[2] = {x, y}, b[2] = {x + d, y + d / 7};
            float c[6] = {x + d, y + d, x - d / 2, y + d * 1.4f, x + d / 9, y + d / 3};
            drawlist_verb(dl, V_MOVE, a);
            drawlist_verb(dl, V_LINE, b);
            drawlist_verb(dl, V_CUBIC, c);
            op.u.path.nverb = 3;
        }
        int rc = drawlist_push(dl, op);
        assert(rc == 0);
    }
}

int main(int argc, char **argv) {
    assert(argc > 1);
    PaintOptions opt = {1.0f, 1};
    size_t bytes = scroll_bytes(W, H);
    uint8_t *mem = malloc(bytes);
    assert(mem);
    printf("screen %d x %d, ring and band %zu bytes (colour); a grey page uses %d of the ring\n",
           W, H, bytes, W * 2 * H);
    printf("| page | copy ms | band ahead ms | step of 40 rows not ready ms | jump ms | zoom ms |\n|---|---|---|---|---|---|\n");
    for (int a = 1; a <= argc; a++) {           /* the last: the made page */
        uint8_t *buf = NULL; size_t len;
        DrawList dl;
        if (a < argc) {
            int rc = read_all(argv[a], &buf, &len);
            assert(rc == 0);
            rc = pdf_read_page(buf, len, 1, &dl);
            assert(rc == 0);
        } else {
            made_page(&dl);
        }
        Painter *p = painter_new(opt), *other = painter_new(opt);
        Scroll s;
        scroll_init(&s, p, mem, bytes, W, H);
        PixRect r = {0, 0, W, H};
        double copy = 0, ahead = 0, step = 0, jump = 0, zoom = 0, t;
        float scales[4] = {W / dl.page_w, 1275 / dl.page_w, 2.0f, 4.0f};
        uint8_t *whole = NULL;
        srand((unsigned)a);
        for (int z = 0; z < 4; z++) {
            float sc = scales[z];
            int pw = (int)(dl.page_w * sc), ph = (int)(dl.page_h * sc);
            int x = pw > W ? rand() % (pw - W) : -(W - pw) / 2;
            t = now_ms();
            scroll_set(&s, &dl, sc, x);
            scroll_to(&s, 0);
            show_part(&s, 0, screen, (size_t)W * (size_t)s.bpp, r);
            t = now_ms() - t;
            if (t > zoom) zoom = t;
            check(&s, other, 0);
            /* the whole zoomed page, as wide as the screen, once */
            int top = -H, rows = ph + 2 * H;
            whole = realloc(whole, (size_t)W * (size_t)rows * 3);
            assert(whole);
            painter_render_at(other, &dl, whole, W, rows, sc, x, top, NULL);
            for (int i = 0; i < 50; i++) {            /* 200 random offsets */
                int y = rand() % (rows - H) + top;
                scroll_to(&s, y);
                check(&s, other, y);
                for (size_t k = 0; k < (size_t)W * H; k++)
                    for (int c = 0; c < 3; c++)
                        assert(screen[k * (size_t)s.bpp + (s.bpp == 1 ? 0 : (size_t)c)] ==
                               whole[((size_t)(y - top) * W + k) * 3 + (size_t)c]);
            }
            int y = 0;
            scroll_to(&s, y);
            for (int i = 0; i < 100; i++) {           /* random steps and jumps */
                int kind = rand() % 10, dir = rand() % 4 ? 1 : -1;
                if (kind == 0) y = rand() % (ph + 1) - H / 2;
                else if (kind < 3) y += dir * (rand() % (2 * H));
                else y += dir * (1 + rand() % 120);
                scroll_to(&s, y);
                for (int b = rand() % 8; b && scroll_ahead(&s, dir); b--) {}
                check(&s, other, y);
            }
            /* times: ready rows are only copied; then rows that are not ready */
            scroll_set(&s, &dl, sc, x);
            scroll_to(&s, 0);
            for (y = 40; y + H < ph; y += 40) {
                for (;;) {
                    t = now_ms();
                    int more = scroll_ahead(&s, 1);
                    t = now_ms() - t;
                    if (!more) break;
                    if (t > ahead) ahead = t;
                }
                t = now_ms();
                int painted = scroll_to(&s, y);
                show_part(&s, y, screen, (size_t)W * (size_t)s.bpp, r);
                t = now_ms() - t;
                assert(painted == 0);
                if (t > copy) copy = t;
            }
            scroll_set(&s, &dl, sc, x);
            scroll_to(&s, 0);
            for (y = 40; y + H < ph; y += 40) {
                t = now_ms();
                scroll_to(&s, y);
                show_part(&s, y, screen, (size_t)W * (size_t)s.bpp, r);
                t = now_ms() - t;
                if (t > step) step = t;
            }
            for (int i = 0; i < 10; i++) {
                y = rand() % (ph > H ? ph - H : 1);
                scroll_set(&s, &dl, sc, x);            /* nothing of it is ready */
                t = now_ms();
                int painted = scroll_to(&s, y);
                show_part(&s, y, screen, (size_t)W * (size_t)s.bpp, r);
                t = now_ms() - t;
                assert(painted == H);
                if (t > jump) jump = t;
            }
            painter_flush(p);                          /* a zoom starts without letters */
        }
        const char *name = a < argc ? strrchr(argv[a], '/') : NULL;
        printf("| %s | %.2f | %.2f | %.2f | %.2f | %.2f |\n", name ? name + 1 : a < argc ? argv[a] : "made page",
               copy, ahead, step, jump, zoom);
        painter_free(p); painter_free(other);
        drawlist_free(&dl);
        free(whole); free(buf);
    }
    free(mem);
    return 0;
}
