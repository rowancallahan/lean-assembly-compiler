/* main.c -- CLI glue only: `view FILE PAGE WIDTH HEIGHT`.
 * This is the only other place (besides io.c) that is allowed to touch
 * the operating system: it calls read_all/write_output and nothing else
 * does file I/O. Everything in between (format sniffing, the PDF/image
 * readers, the painter) works on in-memory buffers.
 */
#include <assert.h>
#ifndef VIEW_BOX
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#endif
#include <stdio.h>
#include <stdlib.h>

extern char **environ;
#include <string.h>
#include <time.h>

#include "io.h"
#include "drawlist.h"
#include "pdf_reader.h"
#include "dvi_reader.h"
#include "painter.h"
#include "skiplog.h"

#define STB_IMAGE_IMPLEMENTATION
#define STBI_NO_STDIO
#include "../third_party/stb_image.h"

#ifndef VIEW_BOX
#define STB_IMAGE_WRITE_IMPLEMENTATION
#include "../third_party/stb_image_write.h"
#endif

#define MAX_DIM 8000

static int is_pdf(const uint8_t *b, size_t n) { return n >= 5 && memcmp(b, "%PDF-", 5) == 0; }
static int is_dvi(const uint8_t *b, size_t n) { return n >= 2 && b[0]==0xF7 && b[1]==0x02; }

/* Font files for DVI: the folders in VIEW_FONTS (colon-separated), else
 * where TeX Live keeps the Computer Modern and AMS fonts. */
#define TEXMF "/usr/share/texlive/texmf-dist/fonts/"
static const char *const default_fonts =
    TEXMF "type1/public/amsfonts/cm:" TEXMF "type1/public/amsfonts/cmextra:"
    TEXMF "type1/public/amsfonts/symbols:" TEXMF "type1/public/amsfonts/euler:"
    TEXMF "tfm/public/cm:" TEXMF "tfm/public/amsfonts/cmextra:"
    TEXMF "tfm/public/amsfonts/symbols:" TEXMF "tfm/public/amsfonts/euler:"
    TEXMF "tfm/public/latex-fonts";

#ifdef VIEW_BOX
#include "box_fonts.h"
#endif

static uint8_t *font_file(void *ctx, const char *name, size_t *len) {
#ifdef VIEW_BOX
    for (size_t i = 0; i < sizeof(built_in) / sizeof(built_in[0]); i++)
        if (strcmp(built_in[i].name, name) == 0) {
            uint8_t *copy = malloc(built_in[i].len);
            assert(copy);
            memcpy(copy, built_in[i].data, built_in[i].len);
            *len = built_in[i].len;
            return copy;
        }
#endif
    const char *dirs = getenv("VIEW_FONTS");
    if (!dirs) dirs = default_fonts;
    while (*dirs) {
        size_t n = strcspn(dirs, ":");
        char path[4200];
        snprintf(path, sizeof(path), "%.*s/%s", (int)n, dirs, name);
        uint8_t *buf;
        if (read_all(path, &buf, len) == 0) return buf;
        dirs += n + (dirs[n] == ':');
    }
    return NULL;
}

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
    drawlist_init(out, (float)w, (float)h);
    DrawOp op;
    memset(&op, 0, sizeof(op));
    op.type = DRAW_IMAGE;
    op.u.image.x1 = (float)w; op.u.image.y1 = (float)h;
    op.u.image.w = w; op.u.image.h = h; op.u.image.rgb = rgb;
    drawlist_push(out, op);
    return 0;
}

#define DEFAULT_GAMMA 1.0f

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

static float env_num(const char *name, float fallback) {
    const char *v = getenv(name);
    return v ? (float)atof(v) : fallback;
}

#ifndef VIEW_BOX   /* the switches to other programs and painters */
static void export_page(Painter *p, const DrawList *dl, int w, int h, const char *path) {
    size_t n;
    int left_out;
    uint8_t *bytes = painter_export(p, dl, w, h, &n, &left_out);
    int rc = write_output(path, bytes, n);
    assert(rc == 0);
    free(bytes);
    if (left_out) printf("not exported: %d pictures or clips\n", left_out);
}

/* Runs a program (no shell) and gives its exit status. */
static int run(char **args) {
    fflush(stdout);
    pid_t child;
    int rc = posix_spawn(&child, args[0], NULL, NULL, args, environ);
    assert(rc == 0);
    int status;
    pid_t got = waitpid(child, &status, 0);
    assert(got == child && WIFEXITED(status));
    return WEXITSTATUS(status);
}

/* SVG is drawn by lean-svg (github.com/rowancallahan/lean-svg, its own program,
 * VIEW_SVG): it writes a PNG, which is placed on the white picture.  Its
 * warnings are what is not drawn.  0 on success. */
static int paint_svg(const char *path, uint8_t *rgb, int w, int h) {
    const char *program = getenv("VIEW_SVG");
    if (!program) { skip_note("svg-needs-VIEW_SVG"); return 1; }
    char png[4200], warn[4300], width[16];
    snprintf(png, sizeof(png), "%s.view-tmp.png", path);
    snprintf(warn, sizeof(warn), "%s.warnings.txt", png);
    int want = w, pw = 0, ph = 0, comp;
    uint8_t *pix = NULL;
    FILE *old = fopen(png, "rb");
    assert(!old);                          /* never remove a file we did not make */
    old = fopen(warn, "rb");
    assert(!old);
    for (int pass = 0; pass < 2; pass++) {
        remove(png);                       /* lean-svg never overwrites */
        remove(warn);
        snprintf(width, sizeof(width), "%d", want);
        char *args[] = {(char *)program, (char *)path, png, "--width", width,
                        "--background", "white", "--warnings", NULL};
        int status = run(args);
        if (status != 0 && status != 2) { skip_note("svg-not-rendered"); return 1; }
        uint8_t *bytes;
        size_t len;
        int rc = read_all(png, &bytes, &len);
        assert(rc == 0);
        stbi_image_free(pix);
        pix = stbi_load_from_memory(bytes, (int)len, &pw, &ph, &comp, 3);
        free(bytes);
        assert(pix);
        if (ph <= h) break;
        want = (int)((long)want * h / ph);  /* too tall: narrower */
        if (want < 1) want = 1;
    }
    memset(rgb, 0xff, (size_t)w * (size_t)h * 3);
    int cw = pw < w ? pw : w, ch = ph < h ? ph : h, ox = (w - cw) / 2, oy = (h - ch) / 2;
    for (int y = 0; y < ch; y++)
        memcpy(rgb + 3 * ((size_t)(oy + y) * (size_t)w + (size_t)ox), pix + 3 * (size_t)y * (size_t)pw,
               3 * (size_t)cw);
    stbi_image_free(pix);
    uint8_t *text;
    size_t len;
    if (read_all(warn, &text, &len) == 0) {
        for (char *line = strtok((char *)text, "\n"); line; line = strtok(NULL, "\n"))
            skip_note(line);
        free(text);
    }
    remove(png);
    remove(warn);
    return 0;
}

static int is_svg(const uint8_t *b, size_t n) {
    size_t i = n >= 3 && b[0] == 0xef && b[1] == 0xbb && b[2] == 0xbf ? 3 : 0;
    while (i < n && (b[i] == ' ' || b[i] == '\n' || b[i] == '\r' || b[i] == '\t')) i++;
    if (i >= n || b[i] != '<') return 0;
    for (; i + 4 <= n && i < 4096; i++)
        if (memcmp(b + i, "<svg", 4) == 0) return 1;
    return 0;
}

/* The switch to another painter: `program SHAPES GREYS` (lean/Page.lean). */
static void paint_with(const char *program, Painter *p, const DrawList *dl, uint8_t *rgb,
                       int w, int h, const char *path) {
    char shapes[4200], greys[4200];
    snprintf(shapes, sizeof(shapes), "%s.shapes", path);
    snprintf(greys, sizeof(greys), "%s.gray", path);
    export_page(p, dl, w, h, shapes);
    char *args[] = {(char *)program, shapes, greys, NULL};
    int status = run(args);
    assert(status == 0);
    uint8_t *g;
    size_t n;
    int rc = read_all(greys, &g, &n);
    assert(rc == 0 && n == (size_t)w * (size_t)h);
    for (size_t i = 0; i < n; i++) rgb[3 * i] = rgb[3 * i + 1] = rgb[3 * i + 2] = g[i];
    free(g);
    remove(shapes);
    remove(greys);
}

#endif

#ifdef VIEW_BOX
/* LeanBox: `view FILE PAGE WIDTH HEIGHT [OUT]`.  There is no request for pixels
 * yet: prints a sum of the picture, and writes it as a PPM to OUT if given. */
int main(int argc, char **argv) {
    assert(argc == 5 || argc == 6);
    int page = atoi(argv[2]), width = atoi(argv[3]), height = atoi(argv[4]);
    assert(page >= 1 && width > 0 && height > 0 && width <= 3000 && height <= 3000);
    uint8_t *buf;
    size_t len;
    int rc = read_all(argv[1], &buf, &len);
    assert(rc == 0);
    DrawList dl;
    if (is_pdf(buf, len)) rc = pdf_read_page(buf, len, page, &dl);
    else if (is_dvi(buf, len)) rc = dvi_read_page(buf, len, page, font_file, NULL, &dl);
    else if (is_png(buf, len) || is_jpeg(buf, len)) rc = read_whole_image(buf, len, &dl);
    else { skip_note("unknown-file-format"); drawlist_init(&dl, 1, 1); rc = 1; }
    free(buf);
    size_t n = (size_t)width * (size_t)height * 3;
    uint8_t *rgb = malloc(n);
    assert(rgb);
    PaintOptions opt = {1.0f, 1};
    Painter *painter = painter_new(opt);
    painter_render(painter, &dl, rgb, width, height, NULL);
    painter_free(painter);
    drawlist_free(&dl);
    uint32_t sum = 2166136261u;
    for (size_t i = 0; i < n; i++) sum = (sum ^ rgb[i]) * 16777619u;
    printf("%d x %d, sum %08x\n", width, height, sum);
    if (argc == 6) {
        FILE *f = fopen(argv[5], "wb");
        assert(f);
        int ok = fprintf(f, "P6\n%d %d\n255\n", width, height) > 0 && fwrite(rgb, 1, n, f) == n;
        assert(ok && fclose(f) == 0);
    }
    free(rgb);
    skip_report();
    return rc;
}
#else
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
    double t0 = now_ms();
    int svg = is_svg(buf, len);
    if (svg) {
        drawlist_init(&dl, 1, 1);
        rc = 0;
    } else if (is_pdf(buf, len)) {
        rc = pdf_read_page(buf, len, page, &dl);
    } else if (is_dvi(buf, len)) {
        rc = dvi_read_page(buf, len, page, font_file, NULL, &dl);
    } else if (is_png(buf, len) || is_jpeg(buf, len)) {
        rc = read_whole_image(buf, len, &dl);
    } else {
        skip_note("unknown-file-format");
        drawlist_init(&dl, 1, 1);
        rc = 1;
    }
    free(buf);
    double t1 = now_ms();

    uint8_t *rgb = (uint8_t *)malloc((size_t)width * height * 3);
    if (!rgb) { fprintf(stderr, "out of memory\n"); drawlist_free(&dl); return 1; }
    PaintOptions opt = { env_num("VIEW_GAMMA", DEFAULT_GAMMA), env_num("VIEW_HINT", 1) != 0 };
    Painter *painter = painter_new(opt);
    painter_render(painter, &dl, rgb, width, height, NULL);
    if (svg) rc = paint_svg(path, rgb, width, height);
    double t2 = now_ms();
    if (!svg) painter_render(painter, &dl, rgb, width, height, NULL);
    double t3 = now_ms();
    if (getenv("VIEW_TIME")) {
        int letters = 0;
        for (int i = 0; i < dl.n; i++) letters += dl.ops[i].type == DRAW_GLYPH;
        fprintf(stderr, "read %.2f ms, paint %.2f ms, paint again %.2f ms, first %.2f ms, letters %d\n",
                t1 - t0, t2 - t1, t3 - t2, t2 - t0, letters);
    }
    const char *dump = getenv("VIEW_DUMP");
    if (dump) export_page(painter, &dl, width, height, dump);
    const char *other = getenv("VIEW_PAINTER");
    if (other) paint_with(other, painter, &dl, rgb, width, height, path);
    painter_free(painter);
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
#endif
