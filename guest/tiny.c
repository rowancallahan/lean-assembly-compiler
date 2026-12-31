/* SPDX-License-Identifier: GPL-2.0-only
   An interpreter for a tiny language, written for this repository.
   TINY fn f(n) { if n < 2 { return n } return f(n-1) + f(n-2) } print f(20)
   r:2 TINY: the text stands in the first space that it may read, up to a byte 0.
   Whole numbers of 64 bits. Statements: `x = e`, `print e`, `if e { .. } else { .. }`, `while e { .. }`, `fn f(a, b) { .. }`, `return e`, `[e] = e`; `[e]`: number e of a memory of a million. Operators: or and == != < > <= >= + - * / % */
#include "guest.h"
enum { NUM = 1, NAME, EQ, NE, LE, GE, IF, ELSE, WHILE, FN, RETURN, PRINT, AND, OR, END };      /* the others are their own letter */
typedef struct { int kind; int64_t num; int line; } Token;
static char text[1 << 20]; static Token t[1 << 18]; static char names[1024][24]; static int count, at, line_of; static int64_t memory[1000000];
static struct { int body, params, param[8]; } fun[1024];                              /* body 0: no such function */
static struct { int name; int64_t value; } var[1 << 16]; static int vars, frame, deep; static int64_t result;
static _Noreturn void stop(const char *why) { say("line "); say_number(line_of); say(": "); say(why); say("\n"); finish(1); }
static int name_of(const char *s, int n) {
  if (n > 23) stop("a name is too long");
  for (int i = 0; i < 1024; i++) { if (!names[i][0]) memcpy(names[i], s, (size_t)n); if (!memcmp(names[i], s, (size_t)n) && !names[i][n]) return i; }
  stop("too many names");
}
static int letter(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
static int digit(char c) { return c >= '0' && c <= '9'; }
static void put(int kind, int64_t num) { if (count == 1 << 18) stop("the program is too long"); t[count++] = (Token){kind, num, line_of}; }
static void lex(const char *s) {
  static const struct { const char *w; int kind; } words[] = {{"if", IF}, {"else", ELSE}, {"while", WHILE}, {"fn", FN}, {"return", RETURN}, {"print", PRINT}, {"and", AND}, {"or", OR}};
  for (line_of = 1; *s;) {
    if (*s == '\n') line_of++;
    if (*s == ' ' || *s == '\n' || *s == '\t') { s++; continue; }
    if (digit(*s)) { int64_t n = 0; while (digit(*s)) if (__builtin_mul_overflow(n, 10, &n) || __builtin_add_overflow(n, *s++ - '0', &n)) stop("a number is too large"); put(NUM, n); continue; }
    if (letter(*s)) {
      const char *b = s; while (letter(*s) || digit(*s)) s++;
      int n = name_of(b, (int)(s - b)), k = NAME; for (size_t i = 0; i < sizeof words / sizeof *words; i++) if (!strcmp(names[n], words[i].w)) k = words[i].kind;
      put(k, n); continue;
    }
    if (s[1] == '=' && (*s == '=' || *s == '!' || *s == '<' || *s == '>')) { put(*s == '=' ? EQ : *s == '!' ? NE : *s == '<' ? LE : GE, 0); s += 2; continue; }
    const char *one = "+-*/%<>=(){}[],"; while (*one && *one != *s) one++;
    if (!*one) stop("this letter means nothing");
    put(*s++, 0);
  }
  put(END, 0);
}
static Token next(void) { line_of = t[at].line; return t[at++]; }
static int is(int kind) { if (t[at].kind != kind) return 0; next(); return 1; }
static void need(int kind, const char *why) { line_of = t[at].line; if (!is(kind)) stop(why); }
static int64_t expression(int level);
static int block(int run);                    /* 1: a `return` was there */
static int64_t *place(int64_t i) { if (i < 0 || i >= 1000000) stop("[ ] takes 0 to 999999"); return &memory[i]; }
static int64_t call(int f) {
  int64_t a[8]; int n = 0;
  if (!is(')')) { do { if (n == 8) stop("at most 8 values"); a[n++] = expression(0); } while (is(',')); need(')', "a ) is missing"); }
  if (!fun[f].body) stop("no such function");
  if (n != fun[f].params) stop("not as many values as the function has");
  if (++deep > 2000) stop("too deep");
  int back = at, f0 = frame, v0 = vars; if (vars + n > 1 << 16) stop("too many variables");
  frame = vars; for (int i = 0; i < n; i++) { var[vars].name = fun[f].param[i]; var[vars++].value = a[i]; }
  at = fun[f].body; result = 0; block(1); at = back; frame = f0; vars = v0; deep--; int64_t r = result; result = 0; return r;
}
static int64_t atom(void) {
  Token x = next(); int64_t r;
  if (x.kind == NUM) return x.num;
  if (x.kind == '-') { if (__builtin_sub_overflow(0, atom(), &r)) stop("the number gets too large"); return r; }
  if (x.kind == '(') { r = expression(0); need(')', "a ) is missing"); return r; }
  if (x.kind == '[') { r = *place(expression(0)); need(']', "a ] is missing"); return r; }
  if (x.kind != NAME) stop("a value is missing");
  if (is('(')) return call((int)x.num);
  for (int i = vars; i-- > frame;) if (var[i].name == x.num) return var[i].value;
  stop("this variable has no value yet");
}
static int level_of(int k) { return k == OR ? 1 : k == AND ? 2 : k == EQ || k == NE || k == '<' || k == '>' || k == LE || k == GE ? 3 : k == '+' || k == '-' ? 4 : k == '*' || k == '/' || k == '%' ? 5 : 0; }
static int64_t expression(int level) {
  int64_t a = atom();
  for (int l; (l = level_of(t[at].kind)) > level;) {
    int k = next().kind, bad = 0; int64_t b = expression(l);
    switch (k) {
      case OR: a = a || b; break; case AND: a = a && b; break; case EQ: a = a == b; break; case NE: a = a != b; break;
      case '<': a = a < b; break; case '>': a = a > b; break; case LE: a = a <= b; break; case GE: a = a >= b; break;
      case '+': bad = __builtin_add_overflow(a, b, &a); break; case '-': bad = __builtin_sub_overflow(a, b, &a); break; case '*': bad = __builtin_mul_overflow(a, b, &a); break;
      default: if (!b) stop("a division by 0"); if (b == -1) bad = __builtin_sub_overflow(0, a, &a), a = k == '%' ? 0 : a; else a = k == '/' ? a / b : a % b;
    }
    if (bad) stop("the number gets too large");
  }
  return a;
}
static void skip(void) { need('{', "a { is missing"); for (int d = 1; d;) { int k = next().kind; if (k == END) stop("a } is missing"); d += (k == '{') - (k == '}'); } }
static int statement(void) {
  Token x = next();
  if (x.kind == PRINT) { say_number(expression(0)); say("\n"); return 0; }
  if (x.kind == RETURN) { if (!deep) stop("`return` belongs into a function"); result = expression(0); return 1; }
  if (x.kind == IF) { int c = expression(0) != 0; if (block(c)) return 1; return is(ELSE) ? block(!c) : 0; }
  if (x.kind == WHILE) { for (int top = at;; at = top) { int c = expression(0) != 0; if (block(c)) return 1; if (!c) return 0; } }
  if (x.kind == FN) {
    Token f = next(); if (f.kind != NAME) stop("a name is missing");
    need('(', "a ( is missing"); int n = 0;
    if (!is(')')) { do { Token p = next(); if (p.kind != NAME || n == 8) stop("up to 8 names belong here"); fun[f.num].param[n++] = (int)p.num; } while (is(',')); need(')', "a ) is missing"); }
    fun[f.num].params = n; fun[f.num].body = at; skip(); return 0;
  }
  if (x.kind == '[') { int64_t i = expression(0); need(']', "a ] is missing"); need('=', "a = is missing"); int64_t e = expression(0); *place(i) = e; return 0; }
  if (x.kind != NAME) stop("a statement begins with a name, [, print, if, while, fn or return");
  if (is('(')) { call((int)x.num); return 0; }
  need('=', "a = is missing"); int64_t e = expression(0);
  for (int i = vars; i-- > frame;) if (var[i].name == x.num) { var[i].value = e; return 0; }
  if (vars == 1 << 16) stop("too many variables");
  var[vars].name = (int)x.num; var[vars++].value = e; return 0;
}
static int block(int run) {
  if (!run) { skip(); return 0; }
  need('{', "a { is missing"); while (!is('}')) if (statement()) return 1;      /* who has called goes back to its own place */
  return 0;
}
int main(int argc, char **argv) {
  size_t n = 0;
  if (argc > 1) for (int i = 1; i < argc; i++) { size_t k = strlen(argv[i]); must(n + k + 2 < sizeof text); memcpy(text + n, argv[i], k); n += k; text[n++] = ' '; }
  else {
    must(RIGHTS->reads >= 1); Space s = RIGHTS->read[0];
    for (uint64_t b = 0;; b++) { must(b < s.count && n + 512 < sizeof text); must(read_block(s.first + b, text + n) == YES); size_t e = n + 512; while (n < e && text[n]) n++; if (n < e) break; }
    text[n] = 0;
  }
  lex(text); while (t[at].kind != END) statement();
  return 0;
}
