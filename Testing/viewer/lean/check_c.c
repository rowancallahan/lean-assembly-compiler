/* check_c < lean-output -- the C rasterizer against the Lean pictures.
 * Triangles (never self-overlapping) and pentagons (may cross themselves)
 * are reported apart. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "../src/raster.h"

int main(void) {
    int k, shapes[2] = {0, 0}, worst[2][3] = {{0}};
    long over1[2] = {0, 0}, pixels[2] = {0, 0};
    while (scanf("%d", &k) == 1) {
        assert(k == 3 || k == 5);
        int c = k == 5;
        int x[5], y[5], ref[3][64], v;
        for (int i = 0; i < k; i++) { int n = scanf("%d %d", &x[i], &y[i]); assert(n == 2); }
        for (int g = 0; g < 3; g++)
            for (int i = 0; i < 64; i++) { int n = scanf("%d", &ref[g][i]); assert(n == 1); }
        for (int i = 0; i < 64; i++) { int n = scanf("%d", &v); assert(n == 1); }
        float acc[(8 + 2) * 8];
        uint8_t cov[64];
        Raster r;
        raster_init(&r, acc, 8, 8);
        for (int i = 0; i < k; i++) {
            int j = (i + 1) % k;
            raster_line(&r, x[i] / 64.0f, y[i] / 64.0f, x[j] / 64.0f, y[j] / 64.0f);
        }
        raster_resolve(&r, cov, 8, 0);
        shapes[c]++;
        for (int i = 0; i < 64; i++, pixels[c]++) {
            for (int g = 0; g < 3; g++) {
                int d = abs((int)cov[i] - ref[g][i]);
                if (d > worst[c][g]) worst[c][g] = d;
            }
            if (abs((int)cov[i] - ref[0][i]) > 1) over1[c]++;
        }
    }
    assert(shapes[0] > 0 && shapes[1] > 0);
    for (int c = 0; c < 2; c++)
        printf("%s: %d shapes; C against exact area: worst %d grey steps, %ld of %ld pixels over 1; "
               "against 16x16 samples worst %d, 64x64 worst %d\n",
               c ? "pentagons" : "triangles", shapes[c], worst[c][0], over1[c], pixels[c],
               worst[c][1], worst[c][2]);
    assert(worst[0][0] <= 1);   /* triangles: within one step of the exact area */
    return 0;
}
