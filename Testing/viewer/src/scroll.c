#include "scroll.h"
#include <assert.h>
#include <string.h>

size_t scroll_bytes(int w, int h) {
    return (size_t)w * 2 * (size_t)h * 4 + (size_t)w * SCROLL_BAND * 3;
}

void scroll_init(Scroll *s, Painter *p, uint8_t *mem, size_t n, int w, int h) {
    assert(w > 0 && h > 0 && w <= 4096 && h <= 4096);
    assert(mem && n >= scroll_bytes(w, h));
    memset(s, 0, sizeof(*s));
    s->painter = p;
    s->w = w; s->view_h = h; s->ring_h = 2 * h;
    s->ring = mem;
    s->band = mem + (size_t)w * (size_t)s->ring_h * 4;
}

int scroll_is_grey(const DrawList *dl) {
    for (int i = 0; i < dl->n; i++) {
        const DrawOp *op = &dl->ops[i];
        if (op->type != DRAW_IMAGE) {
            if (op->r != op->g || op->g != op->b) return 0;
            continue;
        }
        size_t n = (size_t)op->u.image.w * (size_t)op->u.image.h;
        for (const uint8_t *c = op->u.image.rgb; n--; c += 3)
            if (c[0] != c[1] || c[1] != c[2]) return 0;
    }
    return 1;
}

void scroll_set(Scroll *s, const DrawList *dl, float scale, int x) {
    s->dl = dl;
    s->scale = scale;
    s->x = x;
    s->bpp = scroll_is_grey(dl) ? 1 : 4;
    s->lo = s->hi = 0;
}

static int ring_row(const Scroll *s, int y) {
    int m = y % s->ring_h;
    return m < 0 ? m + s->ring_h : m;
}

/* Paint page rows [a, b) into their ring rows. */
static void paint_rows(Scroll *s, int a, int b) {
    while (a < b) {
        int n = b - a < SCROLL_BAND ? b - a : SCROLL_BAND;
        painter_render_at(s->painter, s->dl, s->band, s->w, n, s->scale, s->x, a, NULL);
        for (int j = 0; j < n; j++) {
            const uint8_t *c = s->band + (size_t)j * (size_t)s->w * 3;
            uint8_t *d = s->ring + (size_t)ring_row(s, a + j) * (size_t)s->w * (size_t)s->bpp;
            if (s->bpp == 1)
                for (int i = 0; i < s->w; i++) d[i] = c[3 * i];
            else
                for (int i = 0; i < s->w; i++, c += 3, d += 4) {
                    d[0] = c[0]; d[1] = c[1]; d[2] = c[2]; d[3] = 255;
                }
        }
        a += n;
    }
}

int scroll_to(Scroll *s, int y) {
    assert(s->dl);
    int end = y + s->view_h, painted = 0;
    s->y = y;
    if (end < s->lo || y > s->hi || s->lo == s->hi) {   /* a jump */
        s->lo = y; s->hi = end;
        paint_rows(s, y, end);
        return s->view_h;
    }
    if (y < s->lo) {
        paint_rows(s, y, s->lo);
        painted += s->lo - y;
        s->lo = y;
        if (s->hi - s->lo > s->ring_h) s->hi = s->lo + s->ring_h;   /* overwritten */
    }
    if (end > s->hi) {
        paint_rows(s, s->hi, end);
        painted += end - s->hi;
        s->hi = end;
        if (s->hi - s->lo > s->ring_h) s->lo = s->hi - s->ring_h;
    }
    return painted;
}

int scroll_ahead(Scroll *s, int direction) {
    assert(s->dl && s->y >= s->lo && s->y + s->view_h <= s->hi);
    int half = s->view_h / 2;
    int below = s->y + s->view_h + half - s->hi, above = s->lo - (s->y - half);
    int down = direction >= 0 ? below > 0 : !(above > 0);
    int missing = down ? below : above;
    if (missing <= 0) return 0;
    int n = missing < SCROLL_BAND ? missing : SCROLL_BAND;
    if (down) {
        paint_rows(s, s->hi, s->hi + n);
        s->hi += n;
        if (s->hi - s->lo > s->ring_h) s->lo = s->hi - s->ring_h;
    } else {
        paint_rows(s, s->lo - n, s->lo);
        s->lo -= n;
        if (s->hi - s->lo > s->ring_h) s->hi = s->lo + s->ring_h;
    }
    return 1;
}

void show_part(const Scroll *s, int y, uint8_t *screen, size_t stride, PixRect r) {
    int w = r.x1 - r.x0, h = r.y1 - r.y0;
    assert(r.x0 >= 0 && r.y0 >= 0 && w > 0 && h >= 0 && w <= s->w);
    assert(y >= s->lo && y + h <= s->hi);
    size_t n = (size_t)w * (size_t)s->bpp;
    for (int j = 0; j < h; j++)
        memcpy(screen + (size_t)(r.y0 + j) * stride + (size_t)r.x0 * (size_t)s->bpp,
               s->ring + (size_t)ring_row(s, y + j) * (size_t)s->w * (size_t)s->bpp, n);
}
