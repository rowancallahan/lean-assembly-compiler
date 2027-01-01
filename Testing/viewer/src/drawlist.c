#include "drawlist.h"
#include <stdlib.h>

/* Hard cap on the number of drawing orders for one page: a safety limit,
 * not a realistic expectation -- a normal TeX page is a few thousand. */
#define MAX_DRAW_OPS 2000000

void drawlist_init(DrawList *dl, double page_w, double page_h) {
    dl->ops = NULL;
    dl->n = 0;
    dl->cap = 0;
    dl->page_w = page_w;
    dl->page_h = page_h;
}

static void free_fill(FillOp *f) {
    for (int i = 0; i < f->nsubs; i++) free(f->subs[i].pts);
    free(f->subs);
}

void drawlist_free(DrawList *dl) {
    for (int i = 0; i < dl->n; i++) {
        if (dl->ops[i].type == DRAW_FILL) free_fill(&dl->ops[i].u.fill);
        else free(dl->ops[i].u.image.rgb);
    }
    free(dl->ops);
    dl->ops = NULL;
    dl->n = dl->cap = 0;
}

int drawlist_push(DrawList *dl, DrawOp op) {
    if (dl->n >= MAX_DRAW_OPS) {
        /* drop it; caller should free anything it allocated for `op` */
        if (op.type == DRAW_FILL) free_fill(&op.u.fill);
        else free(op.u.image.rgb);
        return 1;
    }
    if (dl->n >= dl->cap) {
        int ncap = dl->cap ? dl->cap * 2 : 256;
        DrawOp *n = (DrawOp *)realloc(dl->ops, (size_t)ncap * sizeof(DrawOp));
        if (!n) {
            if (op.type == DRAW_FILL) free_fill(&op.u.fill);
            else free(op.u.image.rgb);
            return 1;
        }
        dl->ops = n;
        dl->cap = ncap;
    }
    dl->ops[dl->n++] = op;
    return 0;
}
