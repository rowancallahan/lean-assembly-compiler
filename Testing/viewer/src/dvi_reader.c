/* The format is described in TeX: The Program, part 31 (and dvitype.web), TFM
 * in part 30.  Fonts: <name>.tfm for the widths, <name>.pfb for the outlines.
 * DVI has no paper size: US Letter, TeX's origin 1 inch in from the top left. */
#include "dvi_reader.h"
#include "skiplog.h"
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_FONTS 256
#define MAX_STACK 1000

typedef struct {
    int32_t number;
    double size;              /* the "at" size, DVI units */
    Face *face;               /* NULL: no outlines */
    int gid[256];
    int32_t width[256];       /* DVI units; 0 if the character is not in the TFM */
} DviFont;

typedef struct { int64_t h, v, w, x, y, z; } Regs;

typedef struct {
    const uint8_t *d;
    size_t n, p;
    int bad;                  /* ran off the end */
    double pt;                /* PDF points per DVI unit */
    DviFont *fonts;
    int nfonts;
    FontSource get;
    void *ctx;
    DrawList *dl;
} Dvi;

static uint32_t un(Dvi *d, int n) {
    uint32_t v = 0;
    for (int i = 0; i < n; i++) {
        if (d->p >= d->n) { d->bad = 1; return 0; }
        v = v << 8 | d->d[d->p++];
    }
    return v;
}

static int32_t sn(Dvi *d, int n) {
    uint32_t v = un(d, n);
    if (n < 4 && (v & (1u << (8 * n - 1)))) v |= ~0u << (8 * n);
    return (int32_t)v;
}

static uint32_t be32(const uint8_t *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

/* Widths from the TFM, scaled to the at size as TeX does (to within 1 unit). */
static int load_tfm(DviFont *f, const uint8_t *t, size_t n) {
    if (n < 24) return 1;
    uint32_t h[12];
    for (int i = 0; i < 12; i++) h[i] = (uint32_t)t[2 * i] << 8 | t[2 * i + 1];
    uint32_t lh = h[1], bc = h[2], ec = h[3], nw = h[4];
    if (ec > 255 || bc > ec + 1) return 1;
    size_t info = 24 + 4 * (size_t)lh, widths = info + 4 * (size_t)(ec - bc + 1);
    if (widths + 4 * (size_t)nw > n) return 1;
    for (uint32_t c = bc; c <= ec; c++) {
        uint32_t wi = t[info + 4 * (size_t)(c - bc)];
        if (wi == 0 || wi >= nw) continue;
        int32_t fix = (int32_t)be32(t + widths + 4 * (size_t)wi);
        double w = (double)fix * f->size / 1048576.0;
        if (fabs(w) < 2e9) f->width[c] = (int32_t)w;
    }
    return 0;
}

static void define_font(Dvi *d, int32_t number) {
    un(d, 4);                               /* checksum */
    uint32_t s = un(d, 4);
    un(d, 4);                               /* design size */
    int area = (int)un(d, 1), len = (int)un(d, 1);
    if ((size_t)(area + len) > d->n - d->p) { d->bad = 1; return; }
    char name[64];
    int keep = len < 60 ? len : 60;
    memcpy(name, d->d + d->p + area, (size_t)keep);
    name[keep] = 0;
    d->p += (size_t)(area + len);
    if (s == 0 || s >= (1u << 27)) { d->bad = 1; return; }
    for (int i = 0; i < d->nfonts; i++)
        if (d->fonts[i].number == number) return;    /* defined again */
    if (d->nfonts >= MAX_FONTS) { skip_note("too-many-fonts"); return; }
    DviFont *f = &d->fonts[d->nfonts++];
    memset(f, 0, sizeof(*f));
    f->number = number;
    f->size = s;
    for (int c = 0; c < 256; c++) f->gid[c] = -1;
    for (const char *c = name; *c; c++)          /* a font name, not a path */
        if (!((*c >= 'a' && *c <= 'z') || (*c >= 'A' && *c <= 'Z') || (*c >= '0' && *c <= '9') || *c == '-')) {
            skip_note("font-name-strange");
            return;
        }
    char file[80], note[80];
    size_t n = 0;
    snprintf(file, sizeof(file), "%s.tfm", name);
    uint8_t *tfm = d->get(d->ctx, file, &n);
    if (!tfm || load_tfm(f, tfm, n) != 0) {
        snprintf(note, sizeof(note), "tfm-missing:%.40s", name);
        skip_note(note);
    }
    free(tfm);
    snprintf(file, sizeof(file), "%s.pfb", name);
    uint8_t *pfb = d->get(d->ctx, file, &n);
    if (pfb) f->face = face_new_pfb(pfb, n);
    free(pfb);
    if (!f->face) {
        snprintf(note, sizeof(note), "font-missing:%.40s", name);
        skip_note(note);
        return;
    }
    f->face->next = d->dl->faces;
    d->dl->faces = f->face;
    for (int c = 0; c < 256; c++) {
        const char *g = f->face->t1->encoding[c];
        if (g) f->gid[c] = type1_glyph_index(f->face->t1, g);
    }
}

static float xpos(const Dvi *d, int64_t h) { return (float)(72.0 + (double)h * d->pt); }

/* "papersize=8.5in,11in", as LaTeX's geometry writes it. */
static int papersize(Dvi *d, const char *s) {
    double v[2];
    if (strncmp(s, "papersize=", 10) != 0) return 0;
    s += 10;
    for (int i = 0; i < 2; i++) {
        char *end;
        v[i] = strtod(s, &end);
        if (end == s) return 0;
        static const struct { const char *unit; double bp; } units[] = {
            {"in", 72}, {"bp", 1}, {"pt", 72 / 72.27}, {"mm", 72 / 25.4}, {"cm", 72 / 2.54}};
        int k = 0;
        while (k < 5 && strncmp(end, units[k].unit, 2) != 0) k++;
        if (k == 5) return 0;
        v[i] *= units[k].bp;
        s = end + 2;
        if (i == 0) { if (*s != ',') return 0; s++; }
        if (!(v[i] >= 1 && v[i] <= 20000)) return 0;
    }
    d->dl->page_w = (float)v[0];
    d->dl->page_h = (float)v[1];
    return 1;
}

static void draw_rule(Dvi *d, const Regs *r, int32_t height, int32_t width) {
    if (height <= 0 || width <= 0) return;
    float x0 = xpos(d, r->h), x1 = xpos(d, r->h + width);
    float y1 = xpos(d, r->v), y0 = xpos(d, r->v - height);
    if (!(fabsf(x0) < 1e5f && fabsf(x1) < 1e5f && fabsf(y0) < 1e5f && fabsf(y1) < 1e5f)) return;
    DrawOp op;
    memset(&op, 0, sizeof(op));
    op.type = DRAW_FILL;
    op.u.path.verb0 = d->dl->nverbs;
    op.u.path.xy0 = d->dl->nxy;
    float q[4][2] = {{x0, y0}, {x1, y0}, {x1, y1}, {x0, y1}};
    for (int i = 0; i < 4; i++) drawlist_verb(d->dl, i ? V_LINE : V_MOVE, q[i]);
    op.u.path.nverb = d->dl->nverbs - op.u.path.verb0;
    drawlist_push(d->dl, op);
}

static void draw_char(Dvi *d, const DviFont *f, const Regs *r, uint32_t c) {
    if (!f) { skip_note("character-without-font"); return; }
    if (!f->face) return;                       /* named when it was defined */
    if (c > 255 || f->gid[c] < 0) { skip_note("glyph-missing"); return; }
    DrawOp op;
    memset(&op, 0, sizeof(op));
    op.type = DRAW_GLYPH;
    op.u.glyph.face = f->face;
    op.u.glyph.gid = f->gid[c];
    float s = (float)(f->size * d->pt), x = xpos(d, r->h), y = xpos(d, r->v);
    if (!(s < 2000 && fabsf(x) < 1e5f && fabsf(y) < 1e5f)) return;
    op.u.glyph.m[0] = s;
    op.u.glyph.m[3] = -s;
    op.u.glyph.m[4] = x;
    op.u.glyph.m[5] = y;
    drawlist_push(d->dl, op);
}

int dvi_read_page(const uint8_t *buf, size_t len, int page, FontSource get, void *ctx,
                  DrawList *out) {
    drawlist_init(out, 612, 792);
    Dvi d = {0};
    d.d = buf; d.n = len; d.get = get; d.ctx = ctx; d.dl = out;
    if (un(&d, 1) != 247 || un(&d, 1) != 2) { skip_note("dvi-not-version-2"); return 1; }
    uint32_t num = un(&d, 4), den = un(&d, 4), mag = un(&d, 4);
    uint32_t comment = un(&d, 1);
    d.p += comment;
    if (d.bad || !num || !den || !mag || mag > 100000) { skip_note("dvi-bad-preamble"); return 1; }
    d.pt = (double)num / den * (mag / 1000.0) * 1e-7 / 0.0254 * 72.0;
    d.fonts = malloc(MAX_FONTS * sizeof(DviFont));
    assert(d.fonts);

    Regs r = {0}, stack[MAX_STACK];
    int depth = 0, pages = 0, here = 0, done = 0;
    DviFont *cur = NULL;
    while (!d.bad && !done && d.p < d.n) {
        uint32_t op = un(&d, 1);
        if (op < 128 || (op >= 128 && op <= 131) || (op >= 133 && op <= 136)) {
            uint32_t c = op < 128 ? op : un(&d, (int)(op >= 133 ? op - 132 : op - 127));
            if (here) {
                draw_char(&d, cur, &r, c);
                if (op < 133 && cur && c < 256) r.h += cur->width[c];   /* set, not put */
            }
        } else if (op == 132 || op == 137) {
            int32_t a = sn(&d, 4), b = sn(&d, 4);
            if (here) {
                draw_rule(&d, &r, a, b);
                if (op == 132) r.h += b;
            }
        } else if (op == 138) {                                   /* nop */
        } else if (op == 139) {                                   /* bop */
            d.p += 44;
            here = ++pages == page;
            memset(&r, 0, sizeof(r));
            depth = 0;
            cur = NULL;
        } else if (op == 140) {                                   /* eop */
            if (here) done = 1;
        } else if (op == 141) {
            if (depth >= MAX_STACK) { d.bad = 1; break; }
            stack[depth++] = r;
        } else if (op == 142) {
            if (depth <= 0) { d.bad = 1; break; }
            r = stack[--depth];
        } else if (op >= 143 && op <= 146) {
            r.h += sn(&d, (int)op - 142);
        } else if (op >= 147 && op <= 151) {                      /* w */
            if (op > 147) r.w = sn(&d, (int)op - 147);
            r.h += r.w;
        } else if (op >= 152 && op <= 156) {                      /* x */
            if (op > 152) r.x = sn(&d, (int)op - 152);
            r.h += r.x;
        } else if (op >= 157 && op <= 160) {
            r.v += sn(&d, (int)op - 156);
        } else if (op >= 161 && op <= 165) {                      /* y */
            if (op > 161) r.y = sn(&d, (int)op - 161);
            r.v += r.y;
        } else if (op >= 166 && op <= 170) {                      /* z */
            if (op > 166) r.z = sn(&d, (int)op - 166);
            r.v += r.z;
        } else if ((op >= 171 && op <= 234) || (op >= 235 && op <= 238)) {
            int32_t k = op <= 234 ? (int32_t)op - 171 : sn(&d, (int)op - 234);
            cur = NULL;
            for (int i = 0; i < d.nfonts; i++)
                if (d.fonts[i].number == k) cur = &d.fonts[i];
        } else if (op >= 239 && op <= 242) {                      /* special */
            uint32_t n = un(&d, (int)op - 238);
            if (n > d.n - d.p) { d.bad = 1; break; }
            char text[64];
            size_t m = n < sizeof(text) - 1 ? n : sizeof(text) - 1;
            memcpy(text, d.d + d.p, m);
            text[m] = 0;
            if (here && !papersize(&d, text)) {
                char note[48] = "special:";
                size_t k = 8;
                for (uint32_t i = 0; i < n && k < 30; i++) {
                    char c = (char)d.d[d.p + i];
                    if (c <= ' ' || c == ':' || c == '=') break;
                    note[k++] = c;
                }
                note[k] = 0;
                skip_note(note);
            }
            d.p += n;
        } else if (op >= 243 && op <= 246) {
            define_font(&d, sn(&d, (int)op - 242));
        } else if (op == 248) {
            break;                                                /* postamble */
        } else {
            d.bad = 1;
        }
        /* a broken file cannot run the position away */
        if (llabs(r.h) > (1LL << 40) || llabs(r.v) > (1LL << 40)) d.bad = 1;
    }
    free(d.fonts);
    if (d.bad) { skip_note("dvi-broken"); return 1; }
    if (!done) { skip_note("page-not-found"); return 1; }
    return 0;
}
