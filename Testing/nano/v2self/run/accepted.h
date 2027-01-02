/* accepted.h: with NANO_ACCEPTED=FOLDER every run of a compiler (a code of more than COMPILER_BYTES) that leaves a result writes its input, the accepted program, to that
   folder, once per text.  The gate step `nofallback` asks the variant without fallback about each of them (Testing/nano/memory/free/nofallback.py). */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#define COMPILER_BYTES 500000   /* a code file longer than this is a compiler, or one of the two translators' inputs; a compiled program is far smaller */
/* a compiler's only way to say no is success with an empty output (-12, -34 and -105 are errors of the run).  Then a runner prints this line, NO status line, and exits with 4: a script
   that looks for a status cannot take a refusal for an answer */
static int refused(long code_len, long status, long out_len) {
    if (code_len <= COMPILER_BYTES || status != 0 || out_len != 0) return 0;
    fprintf(stderr, "nano: program refused\n");
    return 1;
}
static void accepted(long code_len, const unsigned char *in, long in_len, long out_len) {
    const char *dir = getenv("NANO_ACCEPTED");
    if (!dir || code_len <= COMPILER_BYTES || out_len <= 0) return;
    unsigned long long h = 14695981039346656037ull;
    for (long i = 0; i < in_len; i++) h = (h ^ in[i]) * 1099511628211ull;
    char name[4096], tmp[4096];
    assert(snprintf(name, sizeof name, "%s/%016llx.nano", dir, h) < (int)sizeof name);
    if (!access(name, F_OK)) return;
    assert(snprintf(tmp, sizeof tmp, "%s/%016llx.%ld.tmp", dir, h, (long)getpid()) < (int)sizeof tmp);
    FILE *f = fopen(tmp, "wb"); assert(f && "NANO_ACCEPTED is no folder that can be written");
    size_t n = fwrite(in, 1, in_len, f); assert(n == (size_t)in_len);
    int r = fclose(f); assert(!r); r = rename(tmp, name); assert(!r);
}
