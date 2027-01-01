#include "drawlist.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

#define MAX_DRAW_OPS 1000000
#define MAX_VERBS 4000000

void drawlist_init(DrawList *dl, float page_w, float page_h) {
    memset(dl, 0, sizeof(*dl));
    dl->page_w = page_w;
    dl->page_h = page_h;
}

void drawlist_free(DrawList *dl) {
    for (int i = 0; i < dl->n; i++)
        if (dl->ops[i].type == DRAW_IMAGE) free(dl->ops[i].u.image.rgb);
    free(dl->ops);
    free(dl->verbs);
    free(dl->xy);
    face_free_all(dl->faces);
    memset(dl, 0, sizeof(*dl));
}

static void *grow(void *p, int *cap, int need, size_t size) {
    if (need <= *cap) return p;
    int c = *cap ? *cap : 256;
    while (c < need) c *= 2;
    p = realloc(p, (size_t)c * size);
    assert(p);
    *cap = c;
    return p;
}

int drawlist_push(DrawList *dl, DrawOp op) {
    if (dl->n >= MAX_DRAW_OPS) {
        if (op.type == DRAW_IMAGE) free(op.u.image.rgb);
        return 1;
    }
    dl->ops = grow(dl->ops, &dl->cap, dl->n + 1, sizeof(DrawOp));
    dl->ops[dl->n++] = op;
    return 0;
}

void drawlist_verb(DrawList *dl, int verb, const float *xy) {
    if (dl->nverbs >= MAX_VERBS) return;
    int n = verb == V_CUBIC ? 3 : 1;
    dl->verbs = grow(dl->verbs, &dl->cverbs, dl->nverbs + 1, 1);
    dl->xy = grow(dl->xy, &dl->cxy, dl->nxy + 2 * n, sizeof(float));
    dl->verbs[dl->nverbs++] = (uint8_t)verb;
    memcpy(dl->xy + dl->nxy, xy, (size_t)(2 * n) * sizeof(float));
    dl->nxy += 2 * n;
}
