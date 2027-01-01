#include "font.h"
#include <assert.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

static void run(const Face *f, int gid, Path *p) {
    if (f->kind == FACE_TTF) ttf_outline(&f->ttf, gid, p);
    else if (f->kind == FACE_CFF) cff_outline(&f->cff, gid, p);
    else type1_outline(f->t1, gid, p);
    path_close(p);
}

static void begin(const Face *f, float a, float b, float c, float d, float e, float f_,
                  int fit, Raster *r, Path *p) {
    const float *m = f->m;
    path_begin(p, r, a * m[0] + c * m[1], b * m[0] + d * m[1],
                     a * m[2] + c * m[3], b * m[2] + d * m[3], e, f_);
    if (fit) path_fit(p, f->xheight * fabsf(d), f->capheight * fabsf(d));
}

void face_outline(const Face *f, int gid, float a, float b, float c, float d, float e, float f_,
                  int fit, Raster *r, Path *p) {
    begin(f, a, b, c, d, e, f_, fit, r, p);
    run(f, gid, p);
}

void face_trace(const Face *f, int gid, float a, float b, float c, float d, float e, float f_,
                int fit, void (*sink)(void *, int, const float *), void *ctx) {
    Path p;
    begin(f, a, b, c, d, e, f_, fit, NULL, &p);
    p.sink = sink;
    p.ctx = ctx;
    run(f, gid, &p);
}

static float top_of(const Face *f, int gid) {
    Path p;
    face_outline(f, gid, 1, 0, 0, 1, 0, 0, 0, NULL, &p);
    return p.y1 > 0 && p.y1 < 2 ? p.y1 : 0;
}

static Face *face_alloc(FaceKind kind, const uint8_t *data, size_t len) {
    Face *f = calloc(1, sizeof(Face));
    assert(f);
    f->kind = kind;
    f->data = malloc(len ? len : 1);
    assert(f->data);
    memcpy(f->data, data, len);
    return f;
}

Face *face_new_ttf(const uint8_t *data, size_t len) {
    Face *f = face_alloc(FACE_TTF, data, len);
    if (ttf_open(&f->ttf, f->data, len) != 0) { face_free_all(f); return NULL; }
    f->m[0] = f->m[3] = 1.0f / (float)f->ttf.units;
    int x = ttf_glyph_unicode(&f->ttf, 'x');
    if (!x) x = ttf_glyph_mac(&f->ttf, 'x');
    if (x) f->xheight = top_of(f, x);
    int cap = ttf_glyph_unicode(&f->ttf, 'H');
    if (!cap) cap = ttf_glyph_mac(&f->ttf, 'H');
    if (cap) f->capheight = top_of(f, cap);
    return f;
}

Face *face_new_type1(const uint8_t *data, size_t len, int length1, int length2) {
    Face *f = face_alloc(FACE_TYPE1, data, len);
    f->t1 = type1_parse(f->data, len, length1, length2);
    if (!f->t1) { face_free_all(f); return NULL; }
    for (int i = 0; i < 4; i++) f->m[i] = (float)f->t1->font_matrix[i];
    int x = type1_glyph_index(f->t1, "x");
    if (x >= 0) f->xheight = top_of(f, x);
    int cap = type1_glyph_index(f->t1, "H");
    if (cap >= 0) f->capheight = top_of(f, cap);
    return f;
}

Face *face_new_cff(const uint8_t *data, size_t len) {
    Face *f = face_alloc(FACE_CFF, data, len);
    if (cff_open(&f->cff, f->data, len) != 0) { face_free_all(f); return NULL; }
    for (int i = 0; i < 4; i++) f->m[i] = f->cff.matrix[i];
    int x = cff_gid_for_name(&f->cff, "x"), cap = cff_gid_for_name(&f->cff, "H");
    if (x > 0) f->xheight = top_of(f, x);
    if (cap > 0) f->capheight = top_of(f, cap);
    return f;
}

void face_free_all(Face *f) {
    while (f) {
        Face *n = f->next;
        type1_free(f->t1);
        free(f->data);
        free(f);
        f = n;
    }
}

/* A PFB file is segments: 0x80, type, 4 bytes of length (low first), bytes. */
Face *face_new_pfb(const uint8_t *b, size_t n) {
    uint8_t *plain = malloc(n ? n : 1);
    assert(plain);
    size_t out = 0, at = 0, length[3] = {0, 0, 0};
    int seg = 0;
    while (at + 6 <= n && b[at] == 0x80 && b[at + 1] != 3) {
        size_t len = b[at + 2] | (size_t)b[at + 3] << 8 | (size_t)b[at + 4] << 16 | (size_t)b[at + 5] << 24;
        if (len > n - at - 6) break;
        memcpy(plain + out, b + at + 6, len);
        if (b[at + 1] == 2) seg = 1;
        else if (seg == 1) seg = 2;
        length[seg] += len;
        out += len;
        at += 6 + len;
    }
    Face *f = length[0] && length[1] ? face_new_type1(plain, out, (int)length[0], (int)length[1]) : NULL;
    free(plain);
    return f;
}
