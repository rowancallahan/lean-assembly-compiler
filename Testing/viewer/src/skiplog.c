#include "skiplog.h"
#include <stdio.h>
#include <string.h>

#define MAX_SKIP_ITEMS 256
#define MAX_SKIP_LEN 64

static char items[MAX_SKIP_ITEMS][MAX_SKIP_LEN];
static int n_items = 0;

void skip_note(const char *what) {
    if (!what || !what[0]) return;
    for (int i = 0; i < n_items; i++) {
        if (strncmp(items[i], what, MAX_SKIP_LEN - 1) == 0) return; /* dedup */
    }
    if (n_items >= MAX_SKIP_ITEMS) return; /* bounded */
    strncpy(items[n_items], what, MAX_SKIP_LEN - 1);
    items[n_items][MAX_SKIP_LEN - 1] = 0;
    n_items++;
}

void skip_report(void) {
    if (n_items == 0) return;
    printf("not drawn:");
    for (int i = 0; i < n_items; i++) {
        printf(" %s%s", items[i], (i + 1 < n_items) ? "," : "");
    }
    printf("\n");
}
