#include "text.h"
#include <assert.h>
#include <math.h>
#include <string.h>
#include "raster.h"
#include "ttf.h"

#define SUB 4          /* sub-pixel positions across (proportional fonts) */
#define SLOTS 1024     /* cache entries, a power of two */

typedef struct { int32_t gid; uint8_t frac; int16_t left, top, w, h; uint32_t off; } Slot;

struct TextFont {
    Ttf ttf;
    float sx, sy;              /* font units -> pixels */
    float xh, cap;             /* pixels */
    int ascent, height, cell, mono;
    int gw, gh;                /* largest letter bitmap */
    float *acc;
    uint8_t *cov, *bytes;
    size_t used, cap_bytes;
    int count;
    uint8_t heavy[256];        /* coverage curve for light text on dark */
    Slot slot[SLOTS];
};

static float glyph_top(const Ttf *t, int cp) {
    int g = ttf_glyph_unicode(t, (uint32_t)cp);
    if (!g) return 0;
    Path p;
    path_begin(&p, NULL, 1, 0, 0, 1, 0, 0);
    ttf_outline(t, g, &p);
    return p.y1 > 0 && p.y1 < 1e5f ? p.y1 : 0;
}

TextFont *text_font(void *mem, size_t mem_len, const void *ttf, size_t ttf_len, float px) {
    assert(mem && ttf);
    assert(((uintptr_t)mem & (_Alignof(TextFont) - 1)) == 0);
    if (!(px >= 4 && px <= 200) || mem_len < sizeof(TextFont)) return NULL;
    TextFont *f = mem;
    memset(f, 0, sizeof(*f));
    if (ttf_open(&f->ttf, ttf, ttf_len) != 0) return NULL;
    const Ttf *t = &f->ttf;
    if (t->ascent <= 0 || t->descent > 0 || t->ascent > 4 * t->units || -t->descent > 4 * t->units)
        return NULL;
    float s = px / (float)t->units;
    f->sx = f->sy = s;
    f->ascent = (int)lrintf((float)t->ascent * s);
    f->height = f->ascent + (int)lrintf((float)-t->descent * s);
    int m = ttf_glyph_unicode(t, 'M'), i = ttf_glyph_unicode(t, 'i');
    int am = ttf_advance(t, m);
    f->mono = m && i && am == ttf_advance(t, i);
    f->cell = (int)lrintf((float)am * s);
    if (f->cell < 1) f->cell = 1;
    if (f->mono) f->sx = (float)f->cell / (float)am;   /* whole cells */
    f->xh = glyph_top(t, 'x') * s;
    f->cap = glyph_top(t, 'H') * s;

    f->gw = 3 * (int)ceilf(px) + 4;
    f->gh = 2 * (int)ceilf(px) + 4;
    size_t nacc = raster_cells(f->gw, f->gh) * sizeof(float);
    size_t ncov = (size_t)f->gw * (size_t)f->gh;
    if (mem_len < sizeof(TextFont) + nacc + ncov + 4 * ncov) return NULL;
    uint8_t *at = (uint8_t *)mem + sizeof(TextFont);
    f->acc = (float *)(void *)at; at += nacc;
    f->cov = at; at += ncov;
    f->bytes = at;
    f->cap_bytes = mem_len - (size_t)(at - (uint8_t *)mem);
    /* Blending stored sRGB values makes light text on dark look thinner than
     * dark on light; this raises the middle of its coverage. */
    for (int c = 0; c < 256; c++)
        f->heavy[c] = (uint8_t)lrintf(255.0f * powf((float)c / 255.0f, 0.8f));
    return f;
}

int text_line_height(const TextFont *f) { return f->height; }
int text_ascent(const TextFont *f) { return f->ascent; }
int text_cell_width(const TextFont *f) { return f->cell; }

/* The next code point; a broken sequence is U+FFFD and one byte. */
static uint32_t utf8_next(const uint8_t *s, size_t n, size_t *i) {
    uint32_t c = s[(*i)++];
    if (c < 0x80) return c;
    int more = c >= 0xf0 ? 3 : c >= 0xe0 ? 2 : c >= 0xc0 ? 1 : 0;
    if (!more || c >= 0xf8 || (size_t)more > n - *i) return 0xfffd;
    uint32_t v = c & (0x3fu >> more);
    for (int k = 0; k < more; k++) {
        uint8_t b = s[*i + (size_t)k];
        if ((b & 0xc0) != 0x80) return 0xfffd;
        v = v << 6 | (b & 0x3f);
    }
    *i += (size_t)more;
    return v;
}

/* Advance in quarter pixels. */
static int advance(const TextFont *f, int gid) {
    if (f->mono) return f->cell * SUB;
    return (int)lrintf((float)ttf_advance(&f->ttf, gid) * f->sx * SUB);
}

int text_measure(const TextFont *f, const char *utf8, size_t n) {
    const uint8_t *s = (const uint8_t *)utf8;
    long pen = 0;
    for (size_t i = 0; i < n;) {
        uint32_t cp = utf8_next(s, n, &i);
        pen += advance(f, ttf_glyph_unicode(&f->ttf, cp));
        if (pen > 1000000 * SUB) break;
    }
    return (int)((pen + SUB - 1) / SUB);
}

/* The letter's coverage: from the cache, or drawn now.  NULL if empty. */
static const Slot *letter(TextFont *f, int gid, int frac) {
    unsigned h = ((unsigned)gid * SUB + (unsigned)frac) * 2654435761u >> 22;
    for (;; h++) {
        Slot *s = &f->slot[h % SLOTS];
        if (!s->gid) break;
        if (s->gid == gid + 1 && s->frac == frac) return s;
    }
    Path p;
    float ox = (float)frac / SUB;
    path_begin(&p, NULL, f->sx, 0, 0, -f->sy, ox, 0);
    path_fit(&p, f->xh, f->cap);
    ttf_outline(&f->ttf, gid, &p);
    int w = 0, gh = 0;
    float left = 0, top = 0;
    if (p.x1 > p.x0 && p.y1 > p.y0 && p.x1 - p.x0 < 1e4f && p.y1 - p.y0 < 1e4f &&
        fabsf(p.x0) < 1e4f && fabsf(p.y0) < 1e4f) {
        left = floorf(p.x0); top = floorf(p.y0);
        w = (int)(ceilf(p.x1) - left);
        gh = (int)(ceilf(p.y1) - top);
        if (w > f->gw) w = f->gw;
        if (gh > f->gh) gh = f->gh;
    }
    size_t need = (size_t)w * (size_t)gh;
    assert(need <= f->cap_bytes);
    if (f->used + need > f->cap_bytes || f->count >= SLOTS / 2) {
        memset(f->slot, 0, sizeof(f->slot));
        f->used = 0;
        f->count = 0;
    }
    if (need) {
        Raster r;
        raster_init(&r, f->acc, w, gh);
        path_begin(&p, &r, f->sx, 0, 0, -f->sy, ox - left, -top);
        path_fit(&p, f->xh, f->cap);
        ttf_outline(&f->ttf, gid, &p);
        path_close(&p);
        raster_resolve(&r, f->bytes + f->used, w, 0);
    }
    for (h = ((unsigned)gid * SUB + (unsigned)frac) * 2654435761u >> 22; f->slot[h % SLOTS].gid; h++) {}
    Slot *s = &f->slot[h % SLOTS];
    s->gid = gid + 1;
    s->frac = (uint8_t)frac;
    s->left = (int16_t)left; s->top = (int16_t)top;
    s->w = (int16_t)w; s->h = (int16_t)gh;
    s->off = (uint32_t)f->used;
    f->used += need;
    f->count++;
    return s;
}

static int luma(uint32_t c) {
    return (int)(((c >> 16 & 255) * 2126 + (c >> 8 & 255) * 7152 + (c & 255) * 722) / 10000);
}

static uint32_t mix(uint32_t bg, uint32_t fg, uint32_t a) {
    uint32_t na = 255 - a;
    uint32_t r = ((bg >> 16 & 255) * na + (fg >> 16 & 255) * a + 127) / 255;
    uint32_t g = ((bg >> 8 & 255) * na + (fg >> 8 & 255) * a + 127) / 255;
    uint32_t b = ((bg & 255) * na + (fg & 255) * a + 127) / 255;
    return r << 16 | g << 8 | b;
}

int text_draw(TextFont *f, const TextPic *pic, TextRect r, int dx,
              const char *utf8, size_t n, uint32_t fg, uint32_t bg) {
    assert(pic->w >= 0 && pic->h >= 0 && pic->stride >= pic->w);
    int x0 = r.x > 0 ? r.x : 0, y0 = r.y > 0 ? r.y : 0;
    int x1 = r.x + r.w < pic->w ? r.x + r.w : pic->w;
    int y1 = r.y + r.h < pic->h ? r.y + r.h : pic->h;
    for (int y = y0; y < y1; y++)
        for (int x = x0; x < x1; x++) pic->pix[(size_t)y * (size_t)pic->stride + (size_t)x] = bg;

    int light = luma(fg) > luma(bg), missing = 0, base = r.y + f->ascent;
    long pen = ((long)r.x + dx) * SUB;
    const uint8_t *s = (const uint8_t *)utf8;
    for (size_t i = 0; i < n;) {
        uint32_t cp = utf8_next(s, n, &i);
        int gid = ttf_glyph_unicode(&f->ttf, cp);
        if (!gid) missing++;
        int frac = (int)(((pen % SUB) + SUB) % SUB);
        long px = (pen - frac) / SUB;
        pen += advance(f, gid);
        if (x1 <= x0 || y1 <= y0 || px >= x1 + f->gw || px < x0 - f->gw) continue;
        const Slot *g = letter(f, gid, frac);
        int gx = (int)px + g->left, gy = base + g->top;
        int ax = gx > x0 ? gx : x0, bx = gx + g->w < x1 ? gx + g->w : x1;
        int ay = gy > y0 ? gy : y0, by = gy + g->h < y1 ? gy + g->h : y1;
        for (int y = ay; y < by; y++) {
            const uint8_t *c = f->bytes + g->off + (size_t)(y - gy) * (size_t)g->w + (ax - gx);
            uint32_t *d = pic->pix + (size_t)y * (size_t)pic->stride + ax;
            for (int x = ax; x < bx; x++, c++, d++) {
                uint32_t a = light ? f->heavy[*c] : *c;
                if (a) *d = mix(*d, fg, a);
            }
        }
    }
    return missing;
}
