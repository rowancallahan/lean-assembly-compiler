/* font_fuzz ROUNDS FONT... -- damaged copies of font programs (TrueType,
 * bare CFF, OpenType CFF, Type 1 .pfb) are opened and every glyph drawn.  Build with
 * sanitizers (`make font-fuzz`); it must simply finish. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../src/cff.h"
#include "../src/font.h"
#include "../src/io.h"
#include "../src/raster.h"
#include "../src/ttf.h"

static float acc[(64 + 2) * 64];
static uint8_t cov[64 * 64];

static unsigned long state = 1;
static size_t rnd(size_t n) {
    state = state * 6364136223846793005UL + 1442695040888963407UL;
    return (size_t)(state >> 33) % n;
}

static void draw(const Ttf *t, const Cff *c, int gid, float scale) {
    Raster r;
    raster_init(&r, acc, 64, 64);
    Path p;
    path_begin(&p, &r, scale, 0, 0, -scale, 8, 48);
    if (t) ttf_outline(t, gid, &p); else cff_outline(c, gid, &p);
    path_close(&p);
    raster_resolve(&r, cov, 64, 0);
}

int main(int argc, char **argv) {
    assert(argc > 2);
    int rounds = atoi(argv[1]);
    long opened = 0, glyphs = 0;
    for (int a = 2; a < argc; a++) {
        uint8_t *orig; size_t len;
        int rc = read_all(argv[a], &orig, &len);
        assert(rc == 0 && len > 16);
        for (int k = 0; k < rounds; k++) {
            size_t n = k % 7 == 6 ? 1 + rnd(len) : len;       /* truncated */
            uint8_t *d = malloc(n);                           /* exact size */
            assert(d);
            memcpy(d, orig, n);
            size_t hits = k ? 1 + rnd(k % 3 ? 16 : 2000) : 0;
            for (size_t h = 0; h < hits; h++) {
                size_t at = k % 2 ? rnd(n < 2048 ? n : 2048) : rnd(n);  /* headers often */
                d[at] = (uint8_t)rnd(256);
            }
            Ttf t; Cff c;
            if (orig[0] == 0x80) {                           /* a .pfb */
                Face *face = face_new_pfb(d, n);
                if (face) {
                    opened++;
                    for (int g = 0; g < face->t1->nglyphs; g++, glyphs++) {
                        Raster r;
                        raster_init(&r, acc, 64, 64);
                        Path p;
                        face_outline(face, g, 40, 0, 0, -40, 8, 48, 1, &r, &p);
                        raster_resolve(&r, cov, 64, 0);
                    }
                    face_free_all(face);
                }
            } else if (ttf_open(&t, d, n) == 0) {
                opened++;
                for (int g = 0; g < t.nglyphs && g < 300; g++, glyphs++)
                    draw(&t, NULL, k ? (int)rnd((size_t)t.nglyphs) : g, 40.0f / (float)t.units);
                for (uint32_t cp = 0; cp < 0x3000; cp += 97) ttf_glyph_unicode(&t, cp);
            } else if (cff_open(&c, d, n) == 0) {
                opened++;
                for (int g = 0; g < c.nglyphs && g < 300; g++, glyphs++)
                    draw(NULL, &c, k ? (int)rnd((size_t)c.nglyphs) : g, 0.04f);
                cff_gid_for_name(&c, "x");
                cff_gid_for_cid(&c, (int)rnd(70000));
                cff_gid_for_code(&c, (int)rnd(256));
            }
            free(d);
        }
        free(orig);
    }
    printf("font_fuzz: %ld damaged fonts opened, %ld glyphs drawn, no report\n", opened, glyphs);
    assert(opened > 0);
    return 0;
}
