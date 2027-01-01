/* cli_x86: one or more of the tools as a normal program (Linux x86-64). UNPROVEN GLUE: Testing/nano/v2self/run/shim/shim_x86.c with arguments and the code inside.
   TABLE_FILE has a line for each tool: T(name, "file with the code", stdin, empty, files, status, count, names, rest). With more than one tool (nanobox) the name this program is called
   with picks the tool, else the first argument does.
   The input block: with count=1 the number of arguments in one byte; every argument and a 0 byte; then, for each of the last `files` arguments (-1: all of them, and `-` if there is
   none), which are file names (`-` is stdin) and are in the first part only with names=1, its length in 4 bytes, high one first, and its bytes; then stdin (stdin=1).
   files=-2: the files are the operands, without the first one if none of the option letters in the first word of `rest` was given; the second word is getopt's list of the options.
   Exit status: status=1: the first output byte, which is not printed; 2: the last one; 3: the last one, and if the byte before it is 1, the output is the reason why the program stopped
   and goes to stderr (0: to stdout); else 0, or `empty` if the output is empty.
   What POSIX wants and no tool does itself is done here: a read that fails is an error; a file that cannot be read is named, the others go on, the status says it
   (1; 2 for grep, cmp, diff, sort, awk, patch, test; 3 for expr); a first `--` of a tool without options is dropped; `takes` below gives stdin-only tools file operands; a status other than
   0 with nothing written gets a line on stderr; `patch` without -o changes files: the file operand, else those the patch names. 2 (or the above): this file cannot start the code, 3: the code stopped (memory, capacity).
   cc -O2 -DTABLE_FILE='"x.inc"' cli_x86.c -o tool */
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define T(name, file, a, b, c, d, e, f, g) __asm__(".section .rodata\n.globl code_" #name ", end_" #name "\ncode_" #name ": .incbin \"" file "\"\nend_" #name ": .byte 0\n.text\n"); extern const unsigned char code_##name[], end_##name[];
#include TABLE_FILE
#undef T
#define T(name, file, a, b, c, d, e, f, g) {#name, code_##name, end_##name, a, b, c, d, e, f, g},
static const struct { const char *name; const unsigned char *blob, *end; int in, empty, files, status, count, names; const char *rest; } tools[] = {
#include TABLE_FILE
};
enum { TOOLS = sizeof tools / sizeof *tools };
static const char *base(const char *path) { const char *s = strrchr(path, '/'); return s ? s + 1 : path; }
static int find(const char *path) {
    const char *name = strcmp(base(path), "[") ? base(path) : "test";
    for (int k = 0; k < TOOLS; k++) if (!strcmp(name, tools[k].name)) return k;
    return -1;
}
enum { CODE = 15 << 20, IN = 1 << 20, OUT = 108 << 20 };   /* OUT: an eighth of WORK, the most a program can put out */
static const unsigned long WORK = 0xC0000000UL - 0x8A000000UL;
static unsigned char *at(unsigned long a, unsigned long n, int prot) {
    void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
    return p == (void *)a ? p : 0;
}
static int one_of(const char *name, const char *list) {   // is `name` a word of `list`, which has a blank around each
    char w[32]; snprintf(w, sizeof w, " %s ", name); return !!strstr(list, w);
}
static const char *tool;
static int failed(void) { return !strcmp(tool, "expr") ? 3 : one_of(tool, " grep cmp diff sort awk patch test ") ? 2 : 1; }   // the status of an error; not one that is an answer
static void say(const char *what, const char *why) { fprintf(stderr, "%s: %s: %s\n", tool, what, why); }
static int die(const char *what, const char *why) { say(what, why); return failed(); }
// tools that read stdin only, and get file operands here: the files are their stdin, one after the other. opts: getopt's letters; how: 0 the files are one stream, 1 each ends with a newline, 2 one run of the tool for each file; most: how many files
static const struct take { const char *name, *opts; int how, most; } takes[] = {
    {"asa", "", 1, 255}, {"cut", "b:c:d:f:s", 1, 255}, {"expand", "t:", 0, 255}, {"fold", "bsw:", 2, 255}, {"iconv", "f:t:csl", 0, 255},
    {"nl", "pb:h:f:d:l:n:w:s:v:i:", 1, 255}, {"od", "A:t:j:N:bcdosxv", 0, 255}, {"sort", "rubdfinmcCk:t:", 1, 255}, {"strings", "an:t:", 1, 255}, {"tail", "n:c:rf", 0, 1}, {"tsort", "w", 0, 1},
    {"unexpand", "at:", 0, 255}, {"uniq", "cdu", 0, 1}, {"uudecode", "o:", 0, 1}, {"uuencode", "m", 0, 1}};
// `-f FILE` of grep and sed: the option becomes `-e` and the text of the file, without its last newline. An empty pattern
// file of grep stays `-f ""`: no pattern. getopt is past the cluster, so its letter can be changed. 1: it is `-e` now
static int from_file(char **argv) {
    char *v = optarg, *cluster = optarg == argv[optind - 1] ? argv[optind - 2] : argv[optind - 1];
    int attached = cluster == argv[optind - 1];
    FILE *f = strcmp(v, "-") ? fopen(v, "rb") : stdin;
    static unsigned char text[IN + 2]; static long used = 0; unsigned char *t = text + used;
    long z = f ? (long)fread(t, 1, IN - used, f) : 0;
    if (!f || ferror(f)) say(v, strerror(errno)), exit(failed());
    if (used + z >= IN) exit(die(v, "input over 1 MiB"));
    if (memchr(t, 0, z)) exit(die(v, "a NUL byte in a script or pattern"));
    int empty = z == 0 && !strcmp(tool, "grep");
    if (z && t[z - 1] == '\n') z--;
    t[z] = 0, used += z + 1;
    long front = attached ? v - cluster : (long)strlen(cluster);
    char *o = malloc(front + z + 1); assert(o);
    memcpy(o, cluster, front), o[front] = 0;
    char *letter = strchr(o + 1, 'f'); assert(letter);
    if (!empty) *letter = 'e';
    if (attached) strcat(o, empty ? "" : (char *)t), argv[optind - 1] = o;
    else argv[optind - 2] = o, argv[optind - 1] = (char *)t;
    return !empty;
}
// XSI `od [FILE] [+]OFFSET[.][b]`, when none of -A -j -N -t -v is there: the operand becomes -j. Octal, `.` decimal, `b` 512
static void od_offset(int *ac, char **av) {
    char order[] = "+A:j:N:t:vbcdosx"; int c, other = 0; opterr = 0, optind = 1;
    while ((c = getopt(*ac, av, order)) != -1) other |= !!strchr("AjNtv?", c);
    int ops = *ac - optind;
    if (other || ops < 1 || ops > 2) return;
    char *w = av[*ac - 1], *p = w + (*w == '+');
    if (*w != '+' && !(ops == 2 && *w >= '0' && *w <= '9')) return;
    size_t n = strspn(p, "0123456789");
    int decimal = p[n] == '.', blocks = p[n + decimal] == 'b';
    if (!n || p[n + decimal + blocks] || (!decimal && strspn(p, "01234567") != n)) return;
    while (decimal && n > 1 && *p == '0') p++, n--;
    char *j = malloc(n + 5); assert(j);
    sprintf(j, "-j%s%.*s%s", decimal ? "" : "0", (int)n, p, blocks ? "b" : "");
    memmove(av + 2, av + 1, (*ac - 2) * sizeof *av), av[1] = j;   // the operand was the last one
}
// patch -i FILE: the file becomes stdin; the last one counts. Returns its name, 0 without -i
static char *patch_file(int *ac, char **av) {
    char *name = 0; int c; opterr = 0, optind = 1;
    while ((c = getopt(*ac, av, "+o:nsulNRi:")) != -1) {
        if (c != 'i') continue;
        int attached = optarg != av[optind - 1], first = optind - (attached ? 1 : 2), drop = !attached;
        name = optarg;
        char *letter = strchr(av[first] + 1, 'i'); assert(letter);
        *letter = 0;
        if (!av[first][1]) drop++;   // nothing is left of the cluster
        int from = av[first][1] ? first + 1 : first;
        memmove(av + from, av + from + drop, (*ac - from - drop) * sizeof *av), *ac -= drop;
        optind = 0;   // from the front again
    }
    return name;
}
/* A patch text for several files, as `git diff` and `diff -r -u` write it: `patch [-pN] [-lRsu] [-i FILE]`, without a file operand and -o.
   Only the unified form names its files. The text is cut at the file heads `--- ` `+++ `; each file's part goes to the proved code
   (this program again, `-o -`). Nothing is written before every part has fitted. */
static void wrong(const char *what, const char *why) { say(what, why); exit(2); }
static long line_len(const char *p, const char *end) { const char *q = memchr(p, '\n', end - p); if (!q) wrong("patch", "the last line has no newline"); return q + 1 - p; }
static int is(const char *p, long n, const char *word) { long k = strlen(word); return n >= k && !memcmp(p, word, k); }
// a file that is not there is dated at the start of 1970 by `diff -N`
static int epoch(const char *p, long n) { return memmem(p, n, "\t1970-01-01 ", 12) || memmem(p, n, "\t1969-12-31 ", 12); }
// A name from a patch text comes from a stranger: no part of it may be `..` or a symbolic link. `.` parts and double `/` are taken out
static void safe(char *r) {
    char *to = r;
    for (char *q = r; *q; ) {
        long k = strcspn(q, "/");
        if (k == 2 && q[0] == '.' && q[1] == '.') wrong(r, "a name with ..");
        if (k && !(k == 1 && *q == '.')) { if (to != r) *to++ = '/'; memmove(to, q, k), to += k; }
        q += k; while (*q == '/') q++;
    }
    *to = 0;
    if (!*r) wrong("patch", "a name without a file in it");
    for (char *q = strchr(r, '/'); ; q = strchr(q + 1, '/')) {
        struct stat st; if (q) *q = 0;
        int got = lstat(r, &st);
        if (got && errno != ENOENT) wrong(r, strerror(errno));
        if (!got && S_ISLNK(st.st_mode)) wrong(r, "a symbolic link on the way to a file the patch names");
        if (!got && !(q ? S_ISDIR(st.st_mode) : S_ISREG(st.st_mode))) wrong(r, q ? "not a directory" : "not a regular file");
        if (!q) break;
        *q = '/';
    }
}
static char *head_name(const char *p, long n, int strip) {   // the name in a `--- ` or `+++ ` line; 0 for /dev/null
    const char *tab = memchr(p + 4, '\t', n - 5); long k = tab ? tab - p - 4 : n - 5;
    char *w = strndup(p + 4, k), *r = w; assert(w);
    if (!strcmp(w, "/dev/null")) return 0;
    if (*w == '"') wrong(w, "a quoted file name");
    if (strip < 0) r = (char *)base(w);
    else for (int i = 0; i < strip; i++) { r = strchr(r, '/'); if (!r) wrong(w, "-p strips more than the name has"); while (*r == '/') r++; }
    if (!*r || *r == '/') wrong(w, "no file name, or one from the root");
    safe(r);
    return r;
}
static int range(const char **p, long *start, long *count) {   // `7` or `7,9` of a hunk head: the count is the second number, 1 without it
    char *q; if (**p < '0' || **p > '9') return 0;
    *start = strtol(*p, &q, 10), *count = 1;
    if (*q == ',') *count = strtol(q + 1, &q, 10);
    *p = q; return 1;
}
struct part { char *name; int out, gone; };
// can `name` be written or removed: asked before the first file is touched
static void writable(const char *name) {
    if (!access(name, F_OK) && access(name, W_OK)) wrong(name, strerror(errno));
    char *d = strdup(name), *q; assert(d);
    while ((q = strrchr(d, '/'))) { *q = 0; if (!access(d, F_OK)) break; }
    if (access(q ? d : ".", W_OK | X_OK)) wrong(name, "its directory cannot be written");
    free(d);
}
// a new file beside `name`, then renamed over it: a link of any kind to the old one is not written through
static void put_file(const char *name, int from) {
    struct stat st; mode_t mask = umask(0); umask(mask);
    const mode_t mode = lstat(name, &st) ? 0666 & ~mask : st.st_mode & 07777;
    char *t = malloc(strlen(name) + 8); assert(t); sprintf(t, "%s.XXXXXX", name);
    int to = mkstemp(t), got; char buf[1 << 16];
    if (to < 0 || lseek(from, 0, SEEK_SET)) wrong(name, strerror(errno));
    while ((got = read(from, buf, sizeof buf)) > 0) if (write(to, buf, got) != got) wrong(name, strerror(errno));
    if (got < 0 || fchmod(to, mode) || close(to) || rename(t, name)) wrong(name, strerror(errno));
    free(t);
}
// `patch OPTIONS FILE`: FILE is changed. The proved code gets the same words with `-o -`, and the patch on stdin or by -i
static int in_place(int argc, char **argv, int operand) {
    char *name = argv[operand]; struct stat st;
    if (lstat(name, &st) || !S_ISREG(st.st_mode)) wrong(name, "not a regular file");
    static char *av[1 << 16]; int n = 0;
    if (argc > (1 << 16) - 8) wrong("arguments", "too many");
    av[n++] = "patch", av[n++] = "-o", av[n++] = "-";
    for (int i = 1; i < operand; i++) av[n++] = argv[i];
    av[n++] = name;
    if (*name == '-') { char *t = malloc(strlen(name) + 3); assert(t); sprintf(t, "./%s", name), av[n - 1] = t; }
    int out = memfd_create("new", 0), w; assert(out >= 0);
    pid_t pid = fork(); assert(pid >= 0);
    if (!pid) { assert(dup2(out, 1) == 1); execv("/proc/self/exe", av); abort(); }
    assert(waitpid(pid, &w, 0) == pid);
    if (!WIFEXITED(w) || WEXITSTATUS(w)) return WIFEXITED(w) && WEXITSTATUS(w) == 1 ? 1 : 2;
    writable(name), put_file(name, out);
    return 0;
}
static int many(int argc, char **argv) {
    static char text[IN + 2]; static struct part parts[256]; int n = 0, strip = -1, c, back = 0;
    char *flags[8] = {"patch", "-o", "-"}; int nf = 3; const char *from = 0;
    opterr = 0, optind = 1;
    while ((c = getopt(argc, argv, "+p:i:lRsu")) != -1) {
        if (c == '?') wrong("patch", "a patch for the files it names takes only -p -i -l -R -s -u");
        if (c == 'p') { char *e; strip = strtol(optarg, &e, 10); if (e == optarg || *e || strip < 0) wrong(optarg, "-p takes a number"); }
        else if (c == 'i') from = optarg;
        else if (c != 's') { back |= c == 'R'; char *w = c == 'l' ? "-l" : c == 'R' ? "-R" : "-u"; int had = 0; for (int i = 3; i < nf; i++) had |= flags[i] == w; if (!had) flags[nf++] = w; }
    }
    if (optind != argc) wrong(argv[optind], "a file operand needs -o -");
    FILE *f = from && strcmp(from, "-") ? fopen(from, "rb") : stdin;
    long z = f ? (long)fread(text, 1, IN + 1, f) : 0;
    if (!f || ferror(f)) wrong(from ? from : "standard input", strerror(errno));
    if (z > IN) wrong("patch", "input over 1 MiB");
    const char *p = text, *end = text + z; int git = 0;   // git: a `diff --git` that has no part yet
    while (p < end) {
        long k = line_len(p, end);
        if (is(p, k, "--- ") && p + k < end && is(p + k, line_len(p + k, end), "+++ ")) {
            const char *start = p; long k2 = line_len(p + k, end);
            char *old = head_name(p, k, strip), *new = head_name(p + k, k2, strip);
            int no_old = epoch(p, k), no_new = epoch(p + k, k2);
            p += k + k2;
            int hunks = 0, empty[2] = {1, 1};
            while (p < end && is(p, k = line_len(p, end), "@@ -")) {
                const char *q = p + 4; long s, t, a, b;
                if (!range(&q, &s, &a) || strncmp(q, " +", 2) || (q += 2, !range(&q, &t, &b)) || strncmp(q, " @@", 3)) wrong("patch", "a damaged hunk head");
                empty[0] &= !s && !a, empty[1] &= !t && !b;
                for (p += k, hunks++; a > 0 || b > 0 || (p < end && *p == '\\'); p += k) {
                    if (p >= end) wrong("patch", "a hunk is cut off");
                    k = line_len(p, end);
                    if (*p == ' ') a--, b--; else if (*p == '-') a--; else if (*p == '+') b--; else if (*p != '\\') wrong("patch", "a damaged line in a hunk");
                }
            }
            if (!hunks) wrong("patch", "a file head without a hunk");
            if (!old && !new) wrong("patch", "both names are /dev/null");
            if (back) { char *w = old; old = new, new = w; int e = empty[0]; empty[0] = empty[1], empty[1] = e; e = no_old, no_old = no_new, no_new = e; }
            if (n == 256) wrong("patch", "more than 256 files");
            char *name = !old ? new : !new || !access(old, F_OK) ? old : new;
            const int make = !old || (empty[0] && access(name, F_OK)), drop = !new || (empty[1] && no_new);
            if (!make && access(name, F_OK)) wrong(name, "no such file");
            if (!old && !access(name, F_OK)) wrong(name, "the patch makes this file, but it is there");
            for (int i = 0; i < n; i++) if (!strcmp(parts[i].name, name)) wrong(name, "two patches for one file");
            int in = memfd_create("part", 0), out = memfd_create("new", 0); assert(in >= 0 && out >= 0);
            assert(write(in, start, p - start) == p - start && !lseek(in, 0, SEEK_SET));
            flags[nf] = make ? "/dev/null" : name, flags[nf + 1] = 0;
            int st; pid_t pid = fork(); assert(pid >= 0);
            if (!pid) { assert(dup2(in, 0) == 0 && dup2(out, 1) == 1); execv("/proc/self/exe", flags); abort(); }
            assert(waitpid(pid, &st, 0) == pid);
            if (!WIFEXITED(st) || WEXITSTATUS(st)) return WIFEXITED(st) && WEXITSTATUS(st) == 1 ? 1 : 2;
            close(in);
            parts[n] = (struct part){name, out, drop}, git = 0;
            if (parts[n].gone && lseek(out, 0, SEEK_END)) { say(name, "the patch removes this file, but lines would be left"); return 1; }
            n++;
            continue;
        }
        if (is(p, k, "@@") || *p == '<' || *p == '>') wrong("patch", "a hunk without `--- ` and `+++ ` names: which file?");
        if (is(p, k, "GIT binary patch") || is(p, k, "Binary files ")) wrong("patch", "a binary file");
        if (is(p, k, "diff --git ")) { if (git) wrong("patch", "a file without a hunk (renamed, mode or empty)"); git = 1; }
        p += k;
    }
    if (git) wrong("patch", "a file without a hunk (renamed, mode or empty)");
    if (!n) wrong("patch", "no file head `--- ` `+++ ` in the patch");
    for (int i = 0; i < n; i++) {   // every part has fitted
        writable(parts[i].name);
        for (int j = 0; j < n; j++) { long k = strlen(parts[i].name); if (!strncmp(parts[j].name, parts[i].name, k) && parts[j].name[k] == '/') wrong(parts[i].name, "a file and a directory of that name"); }
    }
    for (int i = 0; i < n; i++) {   // now write
        char *name = parts[i].name;
        if (parts[i].gone) { if (unlink(name)) wrong(name, strerror(errno)); continue; }
        for (char *q = strchr(name, '/'); q; q = strchr(q + 1, '/')) { *q = 0; if (mkdir(name, 0777) && errno != EEXIST) wrong(name, strerror(errno)); *q = '/'; }
        put_file(name, parts[i].out);
    }
    return 0;
}
// `patch` without -o changes files: -1 if it has one, 0 if the patch names the files, else the place of the file operand
static int changes(int argc, char **argv) {
    int c; opterr = 0, optind = 1;
    while ((c = getopt(argc, argv, "+o:p:i:nlNRsu")) != -1) if (c == 'o' || c == '?') return c == 'o' ? -1 : 0;
    if (optind == argc) return 0;
    return optind == argc - 1 && strcmp(argv[optind], "-") ? optind : -1;
}
// how many of the last arguments are files; -1 for a wrong option: the program sees it too
static int after(int argc, char **argv, const char *rest, char *seen) {
    const char *list = strchr(rest, ' ') + 1; char order[80] = "+"; int c, skip = rest[0] != '=';   // `=`: every operand is a file
    if (strlen(list) > 70) return -1;
    strcat(order, list), opterr = 0, optind = 1;
    while ((c = getopt(argc, argv, order)) != -1) { if (c == '?') return -1; if (c == 'f' && one_of(tool, " grep sed ") && from_file(argv)) c = 'e'; seen[c & 127] = 1; if (memchr(rest, c, list - 1 - rest)) skip = 0; }
    return argc - optind - skip;
}
int main(int argc, char **argv) {
    int k = TOOLS == 1 ? 0 : find(argv[0]);
    if (k < 0 && argc > 1) argv++, argc--, k = find(argv[0]);
    if (k < 0) { fprintf(stderr, "usage: nanobox TOOL [ARGUMENT ..]; the tools:"); for (k = 0; k < TOOLS; k++) fprintf(stderr, " %s", tools[k].name); fprintf(stderr, "\n"); return 2; }
    const int STDIN = tools[k].in, EMPTY = tools[k].empty, FILES = tools[k].files, STATUS = tools[k].status, COUNT = tools[k].count, NAMES = tools[k].names;
    tool = tools[k].name;
    if (!strcmp(tool, "test") && !strcmp(base(argv[0]), "[")) {   // `[ .. ]` is test without the `]`
        if (argc < 2 || strcmp(argv[argc - 1], "]")) return die("[", "the last argument must be ]");
        argc--;
    }
    if (!strcmp(tool, "patch")) { const int w = changes(argc, argv); if (w == 0) return many(argc, argv); if (w > 0) return in_place(argc, argv, w); }
    const int noin = fcntl(0, F_GETFD) < 0;   // asked before a file is opened: it would get the number of stdin
    unsigned char *code = at(0x80000000UL, CODE + 4096, PROT_READ | PROT_WRITE | PROT_EXEC), *in = at(0x81000000UL, IN + 4096, PROT_READ | PROT_WRITE);
    unsigned char *out = at(0x82000000UL, OUT, PROT_READ | PROT_WRITE), *work = at(0x8A000000UL, WORK, PROT_READ | PROT_WRITE);
    if (!code || !in || !out || !work) return die("memory", "cannot map the blocks");
    static char *av[1 << 16]; static char *names[256]; int ac = 0;   // av: the arguments the tool sees; names: files that become its stdin
    if (argc > (1 << 16) - 4) return die("arguments", "too many");
    for (int i = 0; i < argc; i++) av[ac++] = argv[i];
    if (one_of(tool, " true false ")) ac = 1;   // POSIX: whatever the arguments
    while (!strcmp(tool, "cat") && ac > 1 && av[1][0] == '-' && av[1][1] == 'u' && strspn(av[1] + 1, "u") == strlen(av[1] + 1)) memmove(av + 1, av + 2, (--ac - 1) * sizeof *av);   // -u: everything is written at once anyway
    if (one_of(tool, " basename dirname cat ") && ac > 1 && !strcmp(av[1], "--")) memmove(av + 1, av + 2, (--ac - 1) * sizeof *av);
    if (!strcmp(tool, "od")) od_offset(&ac, av);
    // MORE: its words are options in front of the ones written
    for (char *v = !strcmp(tool, "more") && getenv("MORE") ? strdup(getenv("MORE")) : 0, *w = v ? strtok(v, " \t\n") : 0; w; w = strtok(0, " \t\n")) {
        static int at = 1;
        if (ac > (1 << 16) - 4) return die("arguments", "too many");
        memmove(av + at + 1, av + at, (ac - at) * sizeof *av), av[at++] = w, ac++, argc++;
    }
    int joined = 0; const struct take *t = 0;
    for (int i = 0; i < (int)(sizeof takes / sizeof *takes); i++) if (!strcmp(tool, takes[i].name)) t = takes + i;
    if (t) {
        char order[40] = "+"; int c, bad = 0, follow = 0, checks = 0; strcat(order, t->opts), opterr = 0, optind = 1;
        while ((c = getopt(ac, av, order)) != -1) bad |= c == '?', follow |= c == 'f', checks |= c == 'c' || c == 'C';
        int ops = ac - optind, keep = !strcmp(tool, "uuencode");   // uuencode [FILE] NAME: the last one is no file
        joined = bad ? 0 : ops - keep;
        struct stat s;   // `tail -f`: on a pipe there is nothing to wait for; anything else would grow, and we cannot wait
        if (follow && !strcmp(tool, "tail") && !bad && (joined || fstat(0, &s) || !S_ISFIFO(s.st_mode))) return die("-f", "cannot wait for more input");
        if (checks && !strcmp(tool, "sort") && !bad && joined > 1) return die(av[optind + 1], "-c takes one file");
        if (joined > t->most) return die(av[optind + t->most], "one file operand too many");
        if (joined < 0) joined = 0;
        for (int i = 0; i < joined; i++) names[i] = av[optind + i];
        if (joined) memmove(av + optind, av + optind + joined, (ac - optind - joined) * sizeof *av), ac -= joined;
        if (!t->opts[0] && ac > 1 && !strcmp(av[ac - 1], "--")) ac--;
    }
    for (int i = 1; !strcmp(tool, "tee") && i < ac && av[i][0] == '-' && av[i][1] && strcmp(av[i], "--"); i++)
        if (strchr(av[i], 'i')) signal(SIGINT, SIG_IGN);   // tee -i: nothing else is to be done with a signal
    for (int i = 1; !strcmp(tool, "dd") && i < ac; ) {   // dd if=FILE: the file becomes stdin; the last one counts
        if (strncmp(av[i], "if=", 3)) { i++; continue; }
        names[0] = av[i] + 3, joined = 1;
        memmove(av + i, av + i + 1, (ac - i - 1) * sizeof *av), ac--;
    }
    char *patch_in = !strcmp(tool, "patch") ? patch_file(&ac, av) : 0;
    if (patch_in) names[0] = patch_in, joined = 1;
    long n = 0;
    char *only[] = {av[0], "-"};
    if (FILES == -1 && ac == 1) av[1] = only[1], ac = 2;
    char seen[128] = {0};
    int files = FILES == -2 ? after(ac, av, tools[k].rest, seen) : FILES < 0 ? ac - 1 : FILES;
    const int none = FILES == -2 && files < 0;   // not even the first operand, or a wrong option
    if (FILES == -2 && files == 0) files = 1, av[ac++] = "-";  // no file: stdin
    const int added = FILES == -2 && files == 1 && !strcmp(av[ac - 1], "-") && ac > argc;   // that `-` is not among the words
    if (none) files = 0;  // the program sees that
    if (ac - 1 < files) return die("operands", "a file name is missing");
    static unsigned char *data[256]; static long size[256]; static unsigned char room[IN + 2]; long used = 0; int err = 0, had = files;
    if (files > 255) return die("operands", "more than 255");
    // the files are read first: one that cannot be read leaves the words
    for (int i = ac - files, j = 0; i < ac; ) {
        FILE *f = strcmp(av[i], "-") ? fopen(av[i], "rb") : noin ? (errno = EBADF, (FILE *)0) : stdin;
        long z = f ? (long)fread(room + used, 1, IN + 1 - used, f) : 0;
        if (!f || ferror(f)) {
            if (!(!strcmp(tool, "grep") && seen['s'])) say(av[i], strerror(errno));
            if (FILES >= 0) return failed();   // a tool that needs these files
            if (!strcmp(tool, "paste") && !seen['s']) return failed();   // without -s nothing is written; with -s the other files are
            err = 1;
            // wc and head count their operands: one that cannot be read stays with no bytes, under an empty name if it cannot
            // even be opened (the GNU ones give a directory its heading or line)
            if (!added && (!strcmp(tool, "wc") || !strcmp(tool, "head"))) { if (!f) av[i] = "";
                data[j] = room + used, size[j] = 0, i++, j++; continue; }
            memmove(av + i, av + i + 1, (ac - i - 1) * sizeof *av), ac--, files--;
            continue;
        }
        if (used + z > IN) return die(av[i], "input over 1 MiB");
        data[j] = room + used, size[j] = z, used += z, i++, j++;
    }
    if (err && !files) return failed();
    if (!strcmp(tool, "grep") && had > 1 && files == 1 && !seen['h']) memmove(av + 2, av + 1, (ac - 1) * sizeof *av), av[1] = "-H", ac++;   // there were several: still say which
    const int words = ac - 1 - (NAMES || none ? 0 : files) - (added && NAMES);
    if (words > 255) return die("arguments", "more than 255");
    if (COUNT) in[n++] = words;
    for (int i = 1; i <= words; i++) { long z = strlen(av[i]) + 1; if (n + z > IN) return die("input", "over 1 MiB"); memcpy(in + n, av[i], z); n += z; }
    for (int j = 0; j < files; j++) {
        long z = size[j];
        if (n + 4 + z > IN) return die("input", "over 1 MiB");
        memcpy(in + n + 4, data[j], z);
        in[n] = z >> 24, in[n + 1] = z >> 16, in[n + 2] = z >> 8, in[n + 3] = z; n += 4 + z;
    }
    if (joined > 1 && t->how == 2) {   // every file its own run: a column counter begins anew
        int worst = 0, j = 0;
        for (; j < joined; j++) {
            int st; const pid_t p = fork();
            if (!p) break;
            if (p < 0 || waitpid(p, &st, 0) != p || !WIFEXITED(st)) return die(names[j], "the run for this file failed");
            if (WEXITSTATUS(st) > worst) worst = WEXITSTATUS(st);
        }
        if (j == joined) return worst;
        names[0] = names[j], joined = 1;
    }
    int read_ = 0;
    if (STDIN) for (int j = 0, many = joined ? joined : 1; j < many; j++) {
        const char *name = joined ? names[j] : "-";
        FILE *f = strcmp(name, "-") ? fopen(name, "rb") : noin ? (errno = EBADF, (FILE *)0) : stdin;
        long z = f ? (long)fread(in + n, 1, IN + 1 - n, f) : 0;
        if (!f || ferror(f)) { say(strcmp(name, "-") ? name : "standard input", strerror(errno)); if (!joined) return failed(); err = 1; if (!strcmp(tool, "sort")) return failed(); continue; }   // POSIX lets sort stop here, GNU does
        n += z, read_++;
        if (n > IN) break;
        if (joined && t && t->how == 1 && z && in[n - 1] != '\n') in[n++] = '\n';
    }
    if (joined && !read_) return failed();
    if (n > IN) return die("input", "over 1 MiB");
#ifdef BLOCK   // for qemu.py: only the input block, as the code would get it
    return err ? failed() : fwrite(in, 1, n, stdout) != (size_t)n;
#endif
    memcpy(code, tools[k].blob, tools[k].end - tools[k].blob);
    register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = n, rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out, r9 __asm__("r9") = OUT;
    long top = (long)work + WORK, entry = (long)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n"
        "lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n"
        : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+r"(r9), "+a"(top), "+c"(entry) : : "r10", "r11", "cc", "memory");
    if (rdi != 0 || rsi < 0 || rsi > OUT) { fprintf(stderr, "%s: stopped: out of memory or at a limit (status %ld)\n", tool, (long)rdi); return 3; }
    const int FIRST = STATUS == 1, code1 = !STATUS ? rsi ? 0 : EMPTY : rsi < 1 ? 0 : out[FIRST ? 0 : rsi - 1];
    const long extra = STATUS == 3 ? 2 : !!STATUS;
    if (rsi < extra) return die("output", "no status byte");
    if (STATUS == 3 && out[rsi - 2] > 1) return die("output", "neither a result nor a reason");
    FILE *to = STATUS == 3 && out[rsi - 2] ? stderr : stdout;
    size_t len = rsi - extra, said = 0;   // with nothing to write a closed stdout is no error
    if (STATUS == 4) {   // `both`: stdout, a 0 byte, stderr, the status
        size_t z = len;
        while (z > 0 && out[z - 1]) z--;
        if (!z) return die("output", "no 0 byte before what goes to stderr");
        said = len - z, len = z - 1;
        if (said && fwrite(out + z, 1, said, stderr) != said) return failed();
    }
    if (len && (fwrite(out + FIRST, 1, len, to) != len || fclose(to))) return die("standard output", "write failed");
    // `reason` tools (awk) say themselves why they stop; a status without a reason is the program's own (`exit 1`)
    if (code1 && STATUS != 3 && ((!len && !said) || !strcmp(tool, "tee")) && !(code1 == 1 && one_of(tool, " grep cmp diff test expr false "))) {
        fprintf(stderr, "%s:", tool);
        for (int i = 1; i < argc && i < 8; i++) fprintf(stderr, " %.40s", argv[i]);
        fprintf(stderr, code1 == 1 && !strcmp(tool, "patch") ? ": a hunk does not fit, nothing is written\n" : ": wrong or unsupported option, operand or input\n");
    }
    if (!strcmp(tool, "grep") && seen['q'] && !code1) return 0;
    return err ? failed() : code1;
}
