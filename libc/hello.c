#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  char *all = malloc(1); *all = 0;
  for (int i = 1; i < argc; i++) { all = realloc(all, strlen(all) + strlen(argv[i]) + 2); strcat(all, argv[i]); strcat(all, " "); }
  printf("hello from printf: %d words, %.3f, %s\n", argc - 1, 22.0 / 7, all); free(all); return argc - 1;
}
