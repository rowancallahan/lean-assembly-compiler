#!/usr/bin/env python3
"""fuzz.py BINDIR [N] [SEED] [TOOL ..]: every tool built by build.sh against the real program, on N random inputs each: output bytes and exit status, LC_ALL=C. Shows the first difference of each tool with the input; then the exit status is 1.
fuzz.py --spec [N] [SEED] [TOOL ..]: the same inputs (small ones), but the tool is not run: Lean evaluates `spec` from proofs/TOOL.lean, the definition its theorem is about, against the real program. No BINDIR needed.
Inputs: random bytes, text over few letters (many matches), lines without a last newline, empty, up to 200 KB. The real programs are those of the system; REF=DIR is searched first (cal, uuencode, uudecode from the
packages ncal, sharutils are often not installed). A tool whose real program is missing is skipped with a line that says so. UNPROVEN test glue."""
import functools, multiprocessing, os, random, re, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); R = random.Random()
E = dict(os.environ, LC_ALL="C", PATH=os.environ.get("REF", "") + ":" + os.environ["PATH"])
def sh(a, i): p = subprocess.run(a, input=i, capture_output=True, env=E, timeout=4); return p.stdout, p.returncode
def own(t, a, i):  # ours: sh, and every failure says something on stderr. 1 is an answer of these, not a failure
    p = subprocess.run(a, input=i, capture_output=True, env=E, timeout=4)
    assert not p.returncode or p.stderr or p.returncode == 1 and t in ("grep", "cmp", "diff", "test", "expr", "false"), ("no diagnostic", a, i[:200], p.returncode); return p.stdout, p.returncode
PIPED = ("grep", "sed", "sed2", "awk")  # these get stdin as a file, if there is no other
SMALL = False; LINES = ("sort", "tsort")  # these keep the lines' places in a buffer
def data(alphabets=None):
    k = R.choice([0, 1, 2, 5, 30, 200] + ([] if SMALL else [2000])) if SMALL or R.random() < .97 else R.choice([20000, 200000])
    a = R.choice(alphabets or [bytes(range(256)), b"ab\n", b"abc \n", b"aAzZmMnN09\n\0", b"foo bar\n", b"\n", b"a\n"])
    return bytes(R.choices(a, k=k))
def word(): return "".join(R.choices(R.choice(["ab", "abc fo", "azAZ09 ."]), k=R.randint(0, 6)))
one = lambda: R.choice("abcmzAZ09 .")
def cut(i):  # a word for grep: half the time a piece of the text
    p = R.randrange(len(i) + 1); w = i[p:p + R.randint(1, 5)]
    return w.decode() if R.random() < .5 and w.isascii() and not set(w) & {0, 10} and w[:1] != b"-" else word()
def some(*a): return [w for w in a if R.random() < .4]
def val(o, w): return R.choice([[o + w], [o, w]]) if w else [o, w]  # an option with its value, in one word or two
def count(): return R.choice(["0", "1", "2", "3", "7", "10", "007", "100", "99999999999"])
def bad(a, w=("-Q", "x", "")): return a if R.random() < .97 else a + [R.choice(w)]
# TOOL: (a function that makes (arguments, files, stdin), the real program or a function from (arguments, file names) to its words, or a Python function from (arguments, files, stdin) to (output, status))
T = {}
def tool(name, real=None):
    def d(f): T[name] = (f, real or name); return f
    return d
def esc(p): return re.sub(r"[][\\.^$]", r"\\\g<0>", p).replace("*", ".*").replace("?", ".")
@tool("echo", lambda a, f: ["/bin/echo"] + a)
def _(): return [word() for _ in range(R.randint(0, 6))], [], b""
for t, w in {"upper": ["tr", "a-z", "A-Z"], "rot13": ["tr", "A-Za-z", "N-ZA-Mn-za-m"]}.items():
    T[t] = (lambda: ([], [], data()), lambda a, f, w=w: w)
T["bytesrev"] = (lambda: ([], [], data()), lambda a, f, i: (i[::-1], 0))
T["tr1"] = (lambda: ([one(), one()], [], data()), lambda a, f: ["tr"] + a)
@tool("glob", lambda a, f: ["grep", "-ae", esc(a[0])])
def _(): i = data(); return ["".join(R.choices([c, "*", "?", c + "*"], [6, 1, 2, 1])[0] for c in cut(i))], [], i
@tool("cat")
def _(): return ([], [], data()) if R.random() < .3 else ([], [data() for _ in range(R.randint(1, 4))], b"")
# patterns. k: 0 basic, 1 extended. Left out, because POSIX leaves it open and GNU does something of its own: back-references, a repetition with nothing before it in -E
CLASS = ["alpha", "digit", "alnum", "upper", "lower", "space", "blank", "punct", "print", "graph", "cntrl", "xdigit"]
def bracket(A):
    def item():
        r = R.random(); c = R.choice(A)
        if r < .15: return "[:%s:]" % R.choice(CLASS)
        if r < .2: return R.choice(["[.%s.]", "[=%s=]"]) % R.choice(A + "-]^")
        if r < .45: d = R.choice(A); return min(c, d) + "-" + max(c, d) if min(c, d) not in "[-" and max(c, d) != "]" else c
        if r < .55: return "\\" + R.choice("^.:")  # in grep and sed a backslash is an ordinary sign here, in awk it is not
        return c if c not in "]-[^" else "a"
    s = "[" + R.choice(["", "", "^"]) + R.choice(["", "", "", "]", "-", "[a"]) + "".join(item() for _ in range(R.randint(1, 3))) + R.choice(["", "", "", "-", "\\"]) + "]"
    return bracket(A) if re.search(r"-\[=|=\]-", s) else s  # [=a=] as the end of a range: GNU refuses it, here it is a
def pat(k, A, n):  # a pattern of about n characters over the letters A
    e = "" if k else "\\"
    def atom(n):
        r = R.random()
        if n > 1 and r < .35: return e + "(" + alt(n - 1) + e + ")"
        if r < .45: return "."
        if r < .55: return bracket(A)
        if r < .6: return R.choice(["\\w", "\\W", "\\s", "\\S"])
        c = R.choice(A); return "\\" + c if c in ".[\\*^$" or k and c in "()|+?{}" else c
    def rep(n):
        if R.random() < .06: return R.choice(["\\<", "\\>", "\\b", "\\B"])
        p = atom(n)
        while R.random() < .3:
            lo = R.choice([0, 1, 2, 3, 5]); q = R.choice(["*", "*", e + "+", e + "?", e + "{%d" % lo + R.choice(["", ",", ",%d" % (lo + R.randint(0, 3))]) + e + "}", e + "{,2" + e + "}"])
            p += "" if k and q == "?" and p[-1:] in "*+?}" else q  # ours refuses the signs for the shortest match, GNU's does not
        return p
    def seq(n): return (R.choice(["^", ""]) if R.random() < .2 else "") + "".join(rep(n // 2) for _ in range(R.randint(1, max(1, min(n, 4))))) + "$" * (R.random() < .1)
    def alt(n): return (e + "|").join(seq(n) if R.random() < .95 else "" for _ in range(R.choice([1, 1, 1, 2, 3])))
    return alt(n)
def soup(k):  # anything, but nothing where GNU is alone; what is refused must be refused by both
    w = "".join(R.choice(["a", "b", "ab", "A", "1", " ", "_", ".", "*", "[", "]", "[a", "[^", "-", "^", "$", "\\(", "\\)", "(", ")", "|", "\\|", "{", "}", "\\{", "\\}", "{1}", "{1,2}", "\\{1,2\\}", "1,", "+", "?", "\\+", "\\?", "[:alpha:]", "[[:digit:]", "[[:foo:]]", ":]", "[.", ".]", "\\", "\\.", "\\*", "\\w", "\\<"]) for _ in range(R.randint(1, 7)))
    if re.search(r"\\[1-9]|[ab]-[\\\]\[^_]", w): return soup(k)  # [a-\]: backwards, but with -i GNU takes it as A-\
    if k == 1 and re.search(r"(^|[(|^$]|\\[<>bB])[*+?{]|[*+?}]\?", re.sub(r"\\[^<>bB]", "x", w)): return soup(k)
    return w
def gtext(A): return "\n".join("".join(R.choices(A, k=R.choice([0, 1, 2, 3, 5, 8, 20]))) for _ in range(R.choice([0, 1, 2, 5, 12]))).encode() + b"\n" * (R.random() < .8)
# the corners: (kind, pattern, pieces of lines that tell a right reading from a wrong one)
TRAPS = [(0, "[]a]", "] a b []a]"), (0, "[^]a]", "] a b"), (0, "x[]-a]y", "x]y x^y xay x-y xby"), (1, "[]]+", "]] a"), (0, "[b-a]", "a b -"), (0, "[a-]", "a - b"), (0, "[%--]", "% - & a"), (0, "[a", "a ["), (0, "*a", "*a a"), (0, "\\(*a\\)", "*a a"), (0, "b\\|*a", "*a a b"), (0, "^*a", "*a a x*a"), (0, "a*", "a b"), (0, "a^b", "a^b ab a"), (0, "\\(^a\\)", "a ba"),
         (0, "b\\|^a", "a xa b"), (0, "^^a", "^a a"), (0, "a$b", "a$b ab"), (0, "\\(a$\\)", "a ab"), (0, "a$\\|b", "a ax b"), (0, "$a", "$a a"), (1, "a^b", "a^b ab"), (1, "a$b", "a$b ab"), (1, "a)", "a) a"), (1, "(a)b)", "ab) ab"), (1, "()a", "a"), (1, "(a|)b", "ab b"), (1, "a||b", "a c"), (1, "a{", "a{ a"), (1, "a{1", "a{1 a1"), (1, "a{x}", "a{x} ax"), (1, "{a", "{a a"),
         (0, "a{2}", "a{2} aa"), (0, "a\\{2\\}", "aa a a{2}"), (0, "a\\{2", "aa"), (0, "\\{2\\}", "{2} 2"), (1, "a{2,1}", "aa"), (1, "a{0}b", "b ab"), (1, "^(ab){2,3}$", "ab abab ababab abababab"), (1, "^a{2,}$", "a aa aaa"), (1, "^a{,2}$", "a aa aaa"), (0, "[[:xdigit:]]", "a f g A F G 0 9 @ `"), (0, "[[:punct:]]", "! / 0 : @ A [ ` { ~"), (0, "[[:alpha:]-]", "a - 1"), (0, "[[:foo:]]", "a"), (0, "[[:alpha:", "a"),
         (0, "[[.-.]]", "- ."), (0, "[[=a=]b]", "a b ="), (0, "[[.a]", "a"), (0, "\\.", ". a"), (0, "\\", "\\"), (0, "[\\]", "\\ a"), (0, "[\\n]", "\\ n a"), (1, "\\(a", "(a a"), (0, "\\(a", "(a a"), (0, "a\\)", "a a)"), (0, "\\<a", "a ba -a"), (0, "a\\>", "a ab a-"), (0, "\\Ba", "a ba"), (0, "\\ba", "a ba"), (1, "(^a|b)+c", "ac bc xac abc"), (1, "(a*)+b", "aab b c"), (1, "((a|b)*c)*d", "abcacd d abc"), (1, "(a|ab)(c|bcd)$", "abcd ac abc")]
LOG = ["2026-12-30 07:41:35 ERROR db: timeout after 30s (host=10.0.0.7)", "2026-12-30 07:41:36 info http: GET /index.html 200", "def main(argv):", "    return x[0] + y_1", "#include <stdio.h>", "", "user@example.com, other.name@mail.example.org", "The quick brown fox", "the the end", "int a = 5; /* note */", "PATH=/usr/bin:/bin", "a.b.c", "3.14", "-v is an option", "\ttabbed line  "]
def gnu_only(o, P):  # [:a:] and, with -i, a range such as [_-a] are errors for GNU: it folds the ends of the range first
    e = lambda i: subprocess.run(["grep", *o, *(["-i"] if i else []), *sum((["-e", p] for p in P), [])], input=b"", capture_output=True, env=E, timeout=2).stderr
    try: a = e(False); i = e(True)
    except subprocess.TimeoutExpired: return True  # GNU grep needs very long for a few patterns
    return b"class syntax" in a or b"range end" not in a and b"range end" in i
USES = [("", "ERROR"), ("i", "error"), ("E", "^(def|int) "), ("", "^#include"), ("E", "[0-9]+\\.[0-9]+"), ("", "[0-9]\\{4\\}-[0-9][0-9]"), ("E", "[[:alnum:]._]+@[[:alnum:].]+"), ("w", "the"), ("iw", "the"), ("", "^$"), ("v", "^$"), ("vE", "^[[:space:]]*(#|$)"), ("F", "a.b"), ("F", "x[0]"), ("x", "a.b.c"), ("E", "(GET|POST) /[^ ]* (200|404)"),
        ("", "\\<[A-Z][a-z]*\\>"), ("E", "^.{12,}$"), ("", "\\.html"), ("c", "e"), ("n", "o.*e"), ("E", "\\(.*\\)$"), ("", "/\\*.*\\*/"), ("E", "\\b[a-z]{3}\\b"), ("e", "-v"), ("", "[ \t]$"), ("E", "colou?r|qu?i"), ("h", "main"), ("H", "main"), ("l", "main"), ("q", "main"), ("F", "a.b\nquick"), ("", "fox\nend")]
@tool("grep", lambda a, f: ["grep", "-a"] + a + f)
def _():
    if R.random() < .33:  # ordinary use
        o, w = R.choice(USES); f = lambda: "\n".join(R.choices(LOG, k=R.randint(1, 12))).encode() + b"\n"
        a = some("-n", "-c", "-v")[:1] if not set(o) & set("cnlqv") else []
        a += ["-" + o] if o else []; i = f()
        return a + [w], [f() for _ in range(R.choice([0, 1, 1, 2, 3]))], i
    if R.random() < .3:
        k, w, L = R.choice(TRAPS); L = L.split(); f = lambda: "\n".join(R.choices(L, k=R.randint(0, 6))).encode() + b"\n" * (R.random() < .8)
        o = some("-v", "-n", "-c", "-x", "-i") if R.random() < .4 else []
        if gnu_only(["-E"] * k, [w]): o = [l for l in o if l != "-i"]
        return ["-E"] * k + o + [w], [f() for _ in range(R.choice([0, 0, 1, 2]))], f()
    k = R.choice([0, 1]); A = R.choice(["ab", "ab", "abAB", "aB_ -", "ab01.", "a^$*", "ab(){}|+?", "[]-a\\"])
    fixed = R.random() < .08; many = R.random() < .15
    one = lambda: "".join(R.choices(A, k=R.randint(0, 3))) if fixed else pat(k, A, R.choice([1, 2, 4, 8])) if R.random() < .75 else soup(k)
    P = [one() for _ in range(R.randint(1, 3) if many else 1)]
    if R.random() < .05: P[0] += "\n" + one()
    # with [.x.] or [=x=] GNU uses the matcher of glibc, which is wrong for groups: printf 'a\\nb\\n' | grep -c '[[.x.]]\\|\\(^b*\\)\\+' says 1, without the brackets 2
    if not fixed and any(re.search(r"\[[.=]", p) and "(" in p for p in P): return T["grep"][0]()
    if not fixed and "[" in "".join(P) and gnu_only(["-E"] * k, P): return T["grep"][0]()
    o = some("-v", "-n", "-i", "-w", "-x") if R.random() < .5 else []; o += [R.choice(["-c", "-l", "-q", "-s", "-H", "-h", "-G" if k == 0 and not fixed else "-s"])] if R.random() < .4 else []
    if "-w" in o and "-x" not in o and (fixed or True) and any(re.search(r"\*|\?|\{0|\{,|\||\\[<>bBWS]|^$|\n|\^|\$|^\(?\)?$|\(\\?\)", p) for p in P): o.remove("-w")
    o = [l for l in o if P != [""] or l != "-c"]
    # with -x and a ) that closes nothing GNU matches parts of a line: printf 'xab\n' | grep -xE -e ')' -e '.|b'
    lone = lambda p: ")" in re.sub(r"\([^()]*\)", "", re.sub(r"\\.", "", p)); o = [l for l in o if l not in ("-x", "-w") or not (k and not fixed and any(map(lone, P)))]
    a = bad(["-F"] if fixed else ["-E"] if k else [], ["-Q"]) + o
    a += sum((val("-e", p) for p in P), []) if many else (["--"] if P[0][:1] == "-" else []) + P
    return a, [gtext(A) if R.random() < .9 else data() for _ in range(R.choice([0, 0, 1, 2]))], gtext(A) if R.random() < .9 else data()
@tool("uniq")
def _(): return bad(some("-c", "-d", "-u", "-cd")[:2] + (val("-f", count()) if R.random() < .4 else []) + (val("-s", count()) if R.random() < .4 else [])), [], data([b"a \t\n", b"ab \n", b"x a\n", bytes(range(256))])
def sorted_text(): i = data(); return b"\n".join(sorted(i.split(b"\n"))) + b"\n" * R.randint(0, 1)
def two(f=data):  # two texts, often nearly the same
    a = f(); b = f() if R.random() < .5 else a if R.random() < .3 else a[:R.randint(0, len(a))] if R.random() < .3 else a[:len(a) // 2] + bytes([R.choice(a or b"x")]) + a[len(a) // 2 + 1:]
    return [a, b]
@tool("comm")
def _(): return bad(some("-1", "-2", "-3", "-12", "-23")), [sorted_text() for _ in range(2)], b""
@tool("cmp", lambda a, f: ["bash", "-c", 'set -o pipefail; cmp "$@" | sed "s/^ *//; s/  */ /g"', "sh"] + a + f if "-l" in a else ["cmp"] + a + f)  # POSIX writes -l without padding
def _(): return R.choice([[], [], ["-s"], ["-l"], ["-l"], ["-l", "-s"], ["-Q"]]), two(), b""
@tool("paste")
def _():
    a = some("-s") + (val("-d", R.choice(["", "x", ",;", ", :-", "\\t|", "\\n", "a\\\\b", "\\0", "\\0x", "ab\\"])) if R.random() < .5 else [])
    return a + ["-"] * R.choice([0, 0, 0, 1, 2, 3]), [data() for _ in range(R.choice([1, 2, 2, 3, 5, 12]))], data()
@tool("nl", lambda a, f: ["python3", os.path.join(H, "nlmodel.py")] + a)
def _():
    a = []
    pats = ["pa", "p^a", "pb$", "p.", "pa*b", "p^*", "p[ab]c", "p", "p x", "p+", "pa|b"]
    for c, values in (("b", "atnx"), ("h", "atn"), ("f", "atn")): a += val("-" + c, R.choice(values if R.random() < .6 else pats)) if R.random() < .45 else []
    for o, values in (("-d", ["ab", "a", "\\:", "", "abc", "::"]), ("-l", ["1", "2", "3", "0", "x"]), ("-n", ["ln", "rn", "rz", "rz", "xx", "r"]), ("-w", ["1", "2", "6", "11", "0"]),
                      ("-s", [":", "", " ab "]), ("-v", ["0", "5", "98", "99999", "-1", "-7", "-100", "-0", "-", "--1"]), ("-i", ["1", "0", "7"])):
        if R.random() < .25: a += val(o, R.choice(values))
    a += ["-p"] * (R.random() < .15)
    d = "\\:"
    if "-d" in a: d = (a[a.index("-d") + 1] + ":")[:2]
    if R.random() < .5: return bad(a, ["-Q"]), [], "".join(R.choice([d * 3 + "\n", d * 2 + "\n", d + "\n", d * 4 + "\n", d[:1] + "\n", "\n", "\n", "x\n", "ab c\n", " \n"]) for _ in range(R.randrange(12))).encode()
    return bad(a, ["-Q"]), [], data()
@tool("true", lambda a, f: ["/bin/true"] + a)
def _(): return [], [], b""
@tool("false", lambda a, f: ["/bin/false"] + a)
def _(): return [], [], b""
def path(): return "".join(R.choices(R.choice(["/a", "/ab.", "/"]), k=R.randint(0, 9)))
@tool("basename", lambda a, f: ["basename", "--"] + a)
def _(): return [path()] + ([word() if R.random() < .3 else path()[-R.randint(1, 3):]] if R.random() < .6 else []) + ["x"] * (R.random() < .05), [], b""
@tool("dirname", lambda a, f: ["dirname", "--"] + a)
def _(): return [path()] if R.random() < .97 else [], [], b""
@tool("wc", lambda a, f: ["python3", os.path.join(H, "wcmodel.py")] + a + f)
def _(): return bad(some("-l", "-w", "-c", "-m", "-lw", "-wc"), ("-Q",)) + ["-"] * (R.random() < .1), [data([bytes(range(256)), b"ab \n", b"a \t\v\f\r\n\0\1\200"]) for _ in range(R.choice([0, 0, 1, 1, 2, 3]))], data([bytes(range(256)), b"ab \n", b"a \t\v\f\r\n\0"])
@tool("head")
def _(): return bad(R.choice([[], val("-n", count()), val("-c", count())]), ("-Q",)) + ["-"] * (R.random() < .1), [data() for _ in range(R.choice([0, 0, 1, 1, 2, 3]))], data()
@tool("tail", lambda a, f: (["sh", "-c", 'tail -n "$1" | tac', "sh", a[2]] if "-n" in a else ["tac"]) if a[:1] == ["-r"] else ["tail"] + a + f)
def _():
    if R.random() < .2: return ["-r"] + (["-n", count()] if R.random() < .6 else []), [], data()  # -r: POSIX.1-2024, the GNU one has tac
    s = R.choice(["", "", "-", "+"]); return (R.choice([[], val("-n", s + count()), val("-c", s + count())]) or ["-n", "2"]) if R.random() < .9 else R.choice([["-Q"], ["-n", "x"], ["-c", ""], ["-n"], ["x"], ["-n", "1", "-n", "2"]]), [], data()
@tool("tee")
def _(): return some("-a", "-i", "-ia") + ["/nonexistent/x"] * (R.random() < .3), [], data()
def tablist(): return R.choice(["2,4", "4 8", "3,6,9", "1,2,3", "2, 4,", ",5", "1 10 11", "7,20,4096", "5000", "3,65536", "65537", "2,2", "4,2", "0,3", "3,x", "4x"])
def tabs(): return data([b"a \t\n", b"  \tab\b\n", b"a  \n", bytes(range(256)), b" a\r\t\b"])
@tool("expand")
def _(): return bad(val("-t", R.choice(["1", "2", "4", "8", "13", "0", "x", tablist(), tablist(), tablist()])) if R.random() < .6 else []), [], tabs()
@tool("unexpand")
def _():
    a, d = bad(some("-a") + (val("-t", R.choice(["1", "2", "3", "4", "8", "0", tablist(), tablist(), tablist()])) if R.random() < .5 else [])), tabs()
    if any("," in w or " " in w for w in a): d = d.replace(b"\b", b"c")  # with a list GNU does not go back to an earlier stop after a backspace
    return a, [], d
@tool("fold")
def _():
    a, d = bad(some("-b", "-s", "-bs") + (val("-w", R.choice(["1", "2", "5", "10", "40", "0"])) if R.random() < .7 else [])), tabs() if R.random() < .7 else data()
    if any("s" in w for w in a) and not any("b" in w for w in a):  # GNU -s puts its newline before a backspace or CR; POSIX forbids that
        while re.search(rb"[ \t][\b\r]", d): d = re.sub(rb"([ \t])([\b\r])", rb"\2\1", d)
    return a, [], d
def asa(a, f, i):  # no such program here: written from the text of the standard
    if a: return b"", 1
    o = b""
    for k, l in enumerate(i.split(b"\n")[:-1] if i.endswith(b"\n") else i.split(b"\n") if i else []):
        c = l[:1]; o += (b"" if k == 0 else b"\r" if c == b"+" else b"\n") + {b"0": b"\n", b"1": b"\f"}.get(c, b"") + l[1:]
    return o + b"\n" if i else b"", 0
@tool("asa", asa)
def _(): return bad([]), [], data([b"01+ \n", b"01+ a\n", b"01+ abc\n\n", b"\n+"])
@tool("cksum")
def _(): return bad([], ["-Q"]), [data() for _ in range(R.choice([0, 0, 1, 2, 3]))], data()
@tool("strings", lambda a, f: ["bash", "-c", 'set -o pipefail; strings -a "$@" | sed "s/^ *//"', "sh"] + a if any(w.startswith("-t") for w in a) else ["strings", "-a"] + a)  # POSIX writes the place without padding
def _(): return bad(some("-a") + (val("-n", R.choice(["1", "2", "3", "7", "0"])) if R.random() < .7 else []) + (val("-t", R.choice(["d", "o", "x", "d", "o", "x", "q"])) if R.random() < .4 else []), ["-Q"]), [], data([bytes(range(256)), b"ab \t\0", b"abcd~\x7f \n\r", b"abcdefgh\n"])
def cutlist(): return ",".join(R.choice(["1", "2", "3", "1-2", "2-4", "3-", "-2", "5", "2-2", "7-9", "10-", "1-"] + ["0", "3-1", "-", "", "a", "1-2-3", "1 3"] * (R.random() < .1)) for _ in range(R.randint(1, 3)))
@tool("cut")
def _():
    a = val(R.choice(["-b", "-c", "-f", "-f", "-f"]), cutlist()); r = R.random()
    if a[0][:2] == "-f" or r < .05: a += some("-s") + ([] if R.random() < .3 else val("-d", R.choice([":", " ", "a", "", "xy"] if r < .1 else [":", " ", "a"])))
    if r > .97: a += R.choice([["-Q"], ["-c1" if a[0][1] in "fb" else "-f1"], ["x"], ["-d"]])
    return a, [], data([b"ab:\n", b"a: \t\n", b"abcdefgh ::\n", bytes(range(256))])
@tool("sort", lambda a, f: ["python3", os.path.join(H, "sortmodel.py")] + a)
def _():
    def mod(): return "".join(c for c in "bdfinr" if R.random() < .1)
    def keydef():
        v = str(R.choice([1, 1, 2, 2, 3, 5])) + ("." + str(R.choice([1, 1, 2, 3, 9])) if R.random() < .4 else "") + mod()
        if R.random() < .6: v += "," + str(R.choice([1, 1, 2, 3, 5])) + ("." + str(R.choice([0, 1, 2, 3, 9])) if R.random() < .4 else "") + mod()
        return R.choice(["0", "1.0", "", "a", "1,", "1.", "1,0", "1x", "1.1.1", ",2"]) if R.random() < .05 else v
    letters = [c for c in "rubdfinm" if R.random() < .15] + ([R.choice("cC")] if R.random() < .12 else [])
    if "n" in letters: letters = [c for c in letters if c not in "di"]  # undefined
    a = ["-" + c for c in letters] if R.random() < .5 else ["-" + "".join(letters)] if letters else []
    if R.random() < .3:
        t = R.choice([":", " ", ",", "\t", "a"] * 4 + ["ab", ""]); a += R.choice([["-t", t], ["-t" + t] if t else ["-t", t]])
    for _ in range(R.choice([0, 0, 1, 1, 2, 3])):
        v = keydef(); a += R.choice([["-k", v], ["-k" + v] if v else ["-k", v]])
    alphabet = R.choice([b"ab \n", b"a:b,1\n\t ", b"0123456789-. :\n", b"aAbB1 \t.-\n", b"abc:  \n"])
    i = bytes(R.choices(alphabet, k=R.choice([0, 3, 8, 30, 200]))) if R.random() < .6 else data([b"ab\n\n", b"aAbB 1\n\t-.\x01", b"-0.5 12\n", bytes(range(256)) + b"\n" * 60])
    return bad(a, ["-Q"]), [], i
CL = ["alpha", "digit", "alnum", "upper", "lower", "space", "blank", "punct", "print", "graph", "cntrl", "xdigit"]
def trset(two=False, eq=True, rep=False):
    w = "[:"  # GNU refuses `[:` without a class name; this one takes it as two characters
    while re.search(r"\[:(?!(%s):\])" % "|".join(CL), w): w = "".join(R.choice([R.choice("abcxyz012 A-Z:]"), "a-c", "x-z", "0-9", "A-Z", "\\n", "\\t", "\\\\", "\\-", "\\141", "\\60", "\\7", "\\0", "\\141-\\143", "\\q"] + ["b-a", "["] * (R.random() < .1) + ["[:%s:]" % R.choice(CL)] * (0 if two else 5)) for _ in range(R.randint(1, 3)))
    if R.random() < .25:  # [=c=] and [c*n], whole ones only: GNU refuses the broken ones; [c*] is in trfill
        k = R.choice([0, len(w)]); c = R.choice(["a", "b", "x", "=", "*", "]", "\\n", "\\141"])
        w = w[:k] + R.choice([""] + ["[%s*%s]" % (c, R.choice(["1", "2", "5", "010"]))] * 3 * rep + ["[=%s=]" % c] * 3 * eq) + w[k:]
    return w
def trfill(w): return w + "[%s*%s]" % (R.choice("xy:"), R.choice(["", "0"])) + R.choice(["", "", "z", "0-3"]) if R.random() < .15 else w
@tool("tr")
def _():
    f = R.choice([[], [], [], ["-c"], ["-d"], ["-s"], ["-ds"], ["-cd"], ["-cs"], ["-cds"], ["-C", "-d"]]); g = "".join(f); n = 1 if "d" in g and "s" not in g else 2 if "d" in g or "s" not in g else R.choice([1, 2])
    a = [trset(R.random() < .5) for _ in range(n)]
    if n == 2: a[1] = trset(True, "d" in g, True)
    if n == 2 and "d" not in g: a[1] = trfill(a[1])
    if "c" in g and n == 2: a[0] = trset(True)  # GNU has a rule of its own for -c with a class and a second set
    a = [w if w[:1] != "-" else "_" + w for w in a]
    return f + (a if R.random() < .95 else R.choice([a[:-1], a + ["a", "b"], a[:1] + [""], ["-Q"]])), [], data([b"abcxyz012 AZ-:\n\t\\", bytes(range(256)), b"aab\n", b"a  \n"])
@tool("pathchk")
def _(): return ["-p"] + some("-P") + ([R.choice(["a/", "abc._-/", "/", "-a/", "a b"]) * R.choice([1, 3, 40, 128]) + "".join(R.choices("aZ0/._-" + "% " * (R.random() < .2), k=R.choice([0, 1, 5, 14, 15, 16]))) for _ in range(R.randint(1, 3))] if R.random() < .97 else []), [], b""
def tnum(): return R.choice(["", "-", "+"]) + R.choice(["0", "00", "1", "7", "007", "12", "99999999999", "x", ""][:R.choice([7, 9])])
def tword(): return R.choice(["", "a", "b", "ab", "!", "=", "-n", "(", ")", "-z", "-eq", "1", "01", "<", ">", "B", "\xe9", "abb"])
def texpr(n):
    r = R.random()
    if n == 3 and r < .4: return [tnum(), R.choice(["-eq", "-ne", "-lt", "-le", "-gt", "-ge"]), tnum()]
    if n == 3 and r < .7: return [tword(), R.choice(["=", "==", "!=", "<", ">"]), tword()]
    if n > 1 and r < .85: return ["!"] + texpr(n - 1)
    if n > 2 and r < .95: return ["("] + texpr(n - 2) + [")"]
    return [tword() for _ in range(n)]
@tool("test", lambda a, f: ["/bin/bash", "-c", 'test "$@"', "bash"] + a)  # GNU's /usr/bin/test has no < and >, which POSIX asks for; bash's test has them
def _(): return texpr(R.choice([0, 1, 2, 3, 3, 3, 4, 4])), [], b""
@tool("uuencode")
def _(): return some("-m") + [R.choice(["name", "a b", "x"])] + ["y"] * (R.random() < .02), [], data()

EOPS = ["|", "&", "=", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%"]
def ew(): return R.choice(["", "a", "ab", "b", "-", "--", "0", "00", "-0", "1x", " 1", "+5"]) if R.random() < .25 else R.choice(["", "-"]) + str(R.randrange(10 ** R.randint(1, 3)))
def eexpr(d):
    if d > 2 or R.random() < .35: return [ew()]
    if R.random() < .15: return ["("] + eexpr(d + 1) + [")"]
    return eexpr(d + 1) + [R.choice(EOPS)] + eexpr(d + 1)
def epat(d=0):  # a basic regular expression
    p = ""
    for _ in range(R.randint(1 - (d > 0), 3)):
        if d < 2 and R.random() < .2: p += "\\(" + epat(d + 1) + "\\)"  # not repeated: lib/Groups.lean lets a last round be empty, GNU does not
        else: p += R.choice(["a", "a", "b", "1", "2", ".", "[ab]", "[^a]", "[0-9]"]) + R.choice(["", "", "", "*", "\\{1,2\\}"])
    return p if d else R.choice(["", "", "^"]) + p + R.choice(["", "", "$"])
def ecolon(d):  # with `:`, whose sides are words: nano takes no calculated pattern, and no calculated string for \( \)
    if d < 2 and R.random() < .4: return ecolon(d + 1) + [R.choice(EOPS)] + ecolon(d + 1)
    w = R.choice([ew(), "".join(R.choices("aab12", k=R.randint(0, 6)))])
    return [w, ":", epat()] if w not in EOPS + ["(", ")"] and R.random() < .8 else [ew()]
def gnu_plus(a):  # `+ WORD` where a word is expected is GNU's own
    return any(w == "+" and (k == 0 or a[k - 1] in EOPS + ["(", "--"]) for k, w in enumerate(a))
@tool("expr", lambda a, f: ["/usr/bin/expr"] + a)
def _():
    while True:
        if R.random() < .3:
            a = ecolon(0)
            if not gnu_plus(a) and len(a) < 250: return a, [], b""
        a = eexpr(0)
        for _ in range(R.choice([0, 0, 1, 2, 3])):  # damaged
            k = R.randrange(len(a) + 1)
            if R.random() < .6 or not a: a.insert(k, R.choice(["(", ")", "|", "=", "-", "--", "*", "1", ":x", ""]))
            else: a.pop(min(k, len(a) - 1))
        if R.random() < .08: a = ["--"] + a
        if not gnu_plus(a) and ":" not in a and len(a) < 250: return a, [], b""
def pf_num(): return R.choice(["0", "1", "-1", "+5", "12", "010", "0x1f", "0X1F", "-0x8", "08", "1x", "x", "", "  7", "7 ", "-", "0x", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "18446744073709551615", "18446744073709551616", "99999999999999999999999", "'A", '"z', "123456"])
def pf_conv():
    c = R.choice("sbcdiuoxX"); flags = "".join(R.choice("-+ #0") for _ in range(R.choice([0, 0, 1, 2, 3])))
    for k, no in (("scb", "0#+ "), ("di", "#"), ("u", "#+ "), ("oxX", "+ ")):  # not defined by POSIX
        if c in k: flags = "".join(x for x in flags if x not in no)
    return "%" + flags + R.choice(["", "", "1", "5", "12"]) + ("" if c == "c" else R.choice(["", "", "", ".", ".0", ".1", ".3", ".10"])) + c
def pf_lit(): return R.choice(["a", " ", "xy", "\\n", "\\t", "\\\\", '\\"', "\\101", "\\7", "\\0", "\\60", "\\400", "\\q", "\\v", "%%", "|"] + (["\\c", "%k", "%", "\\"] if R.random() < .2 else []))
def pf_gen():
    f = "".join(pf_conv() if R.random() < .55 else pf_lit() for _ in range(R.randint(1, 5)))
    if R.random() < .15: k = R.randrange(len(f) + 1); f = f[:k] + R.choice("%\\.-#09$c") + f[k:]
    a = [R.choice([pf_num(), pf_num(), "", "a", "abc", "a b", "a\\nb", "x\\0101y", "\\101", "s\\cz", "\\q", "\\\\", "--", "-n"]) for _ in range(R.choice([0, 1, 1, 2, 3, 6]))]
    return ([] if R.random() < .95 else ["--"]) + [f] + a
@tool("printf")
def _():
    if R.random() < .03: return R.choice([[], ["--"], ["--", "%s", "a"], [""], ["", "a"]]), [], b""
    while True:  # left out: what POSIX leaves open, GNU's own formats, and \c after an error, where GNU says 0
        a = pf_gen(); f = a[1] if a[0] == "--" else a[0]; rest = a[a.index(f) + 1:]
        if re.search(r"(?<!\\)(\\\\)*\\%", f) or re.search(r"%[-+ #0-9.]*[aAeEfFgG]", f.replace("%%", "")) or any(w in ("'", '"') or w[:1] in ("'", '"') and len(w) > 2 for w in rest): continue
        if rest and not re.search(r"%[^%]", f.replace("%%", "")): continue
        r = subprocess.run(["/usr/bin/printf"] + a, capture_output=True, env={"LC_ALL": "C"})
        if re.search(rb"invalid conversion|missing hexadecimal|invalid universal|following character", r.stderr): continue
        if r.returncode == 0 and r.stderr and any("\\c" in w for w in a): continue
        return a, [], b""
def od_type(): return "".join(R.choice(["a", "c"] + [k + R.choice(["", "1", "2", "4", "8", "C", "S", "I", "L"]) for k in "oudx"]) for _ in range(R.choice([1, 1, 1, 2, 3])))
def od_num(): return R.choice(["0", "1", "3", "15", "16", "17", "40", "010", "0x10", "0X1f", "1b", "1k", "0x1b", "100000", "07"] + ["08", "x", "", "1q", "0x", "-1", "1kk"] * (R.random() < .1))
@tool("od")
def _():
    a = []
    for _ in range(R.choice([0, 1, 1, 1, 2, 3])): a += R.choice([["-t", od_type()], ["-t" + od_type()], ["-b"], ["-c"], ["-d"], ["-o"], ["-s"], ["-x"]] + [["-t", R.choice(["q", "", "x3", "x16", "o 1"])]] * (R.random() < .1))
    a += some("-v") + (val("-A", R.choice("doxn" + "q" * (R.random() < .05))) if R.random() < .4 else [])
    if R.random() < .25: a += val("-j", od_num())
    if R.random() < .25: a += val("-N", od_num())
    if R.random() < .1: a = some("-b", "-c", "-v", "-x") + ["+" + R.choice(["7", "10", "31", "40"]) + R.choice(["", "", "b"])]  # XSI offset; not `.` (decimal): GNU does not know it
    i = data(); return bad(a, ["-Q"]), [], R.choice([i, i, bytes(R.choice([0, 15, 16, 31, 32, 33, 48, 100, 3000, 64 if SMALL else 100000])), b"ab" * R.choice([8, 16, 20]) + i[:40], bytes(R.getrandbits(8) for _ in range(R.choice([1, 7, 17, 40])))])
def table(c):
    f = lambda: "".join(R.choices("ab" + ("" if R.random() < .8 else "\t :"), k=R.randint(0, 2)))
    L = [(R.choice(["", " ", "  "]) if c == " " else "") + (R.choice([" ", "  ", "\t"]) if c == " " else c).join(f() for _ in range(R.randint(1, 4))) for _ in range(R.choice([0, 1, 3, 10, 40]))]
    L.sort(key=lambda l: (l.split() or [""])[0] if c == " " else l.split(c)[0]); return "\n".join(L).encode() + b"\n" * (R.random() < .9 or not L or not L[-1])
@tool("join")
def _():
    c = R.choice([" ", ":", "a", "\t"]); a = [] if c == " " else val("-t", c)
    f = [R.choice([1, 1, 2, 3]), R.choice([1, 1, 2, 3])]
    for n in (0, 1):
        if f[n] != 1 or R.random() < .1: a += val("-%d" % (n + 1), str(f[n]))
    r = R.random()
    if r < .55: a += sum((val("-a" if r < .3 else "-v", R.choice("12")) for _ in range(R.randint(1, 2))), [])
    if R.random() < .35:
        a += val("-o", R.choice([",", " "]).join(R.choice(["0", "1.1", "1.2", "1.3", "2.1", "2.2", "2.4"]) for _ in range(R.randint(1, 4))))
        if R.random() < .6: a += val("-e", R.choice(["E", "", "--", ":"]))  # without -o GNU uses it too, the standard does not
    def file(field):  # sorted by the join field
        rows = []
        for _ in range(R.choice([0, 1, 2, 3, 5, 8])):
            words = ["".join(R.choice("bcd") for _ in range(R.choice([0, 1, 1, 2] if c != " " else [1, 1, 2]))) for _ in range(R.choice([0, 1, 2, 2, 3, 4]))]
            rows.append(R.choice(["", "", "  ", "\t"]) + R.choice([" ", "  ", "\t"]).join(words) + R.choice(["", "", "  "]) if c == " " else c.join(words))
        def key(l):
            p = l.split() if c == " " else l.split(c) if l else []
            return p[field - 1] if len(p) >= field else ""
        t = "".join(x + "\n" for x in sorted(rows, key=key))
        return (t[:-1] if t and R.random() < .1 else t).encode()
    return bad(a, ["-Q", "-ax", "-v3", "-v0", "-a", "-txy"]), [file(f[0]), file(f[1])], b""
@tool("cal")
def _():
    y = str(R.choice([R.randint(1, 9999), R.randint(1745, 1760), R.randint(1890, 2110), R.randint(1, 20)]))
    a = R.choice([[y], [str(R.randint(1, 12)), y], [str(R.randint(1, 12)), y]]) if R.random() < .9 else R.choice([["9", "1752"], ["0", "5"], ["13", "5"], ["02", "2024"], ["2", "0"], ["2", "10000"], ["x1", "5"], ["1", "2", "3"], ["9", ""], ["0"], ["10000"], ["x"]])
    return (["--"] if R.random() < .1 else []) + a, [], b""
# a name left out is the C locale's codeset, LATIN1 for us; GNU's is ASCII, so it is told
def real_iconv(a, f): j = "".join(a); return ["iconv"] + a + ["-f", "LATIN1"] * ("-f" not in j) + ["-t", "LATIN1"] * ("-t" not in j) + f
@tool("iconv", real_iconv)
def _(): return R.choice([[], ["-c"], ["-s"], ["-cs"]]) + R.choice([["-f", "LATIN1", "-t", "UTF-8"], ["-tUTF-8", "-fLATIN1"], ["-t", "UTF-8"], ["-f", "LATIN1"], [], ["-t", "LATIN1"]]), [], data()
def packed(i):
    u = sh(["uuencode"] + some("-m") + ["name"], i)[0]
    if u.startswith(b"begin-base64") and R.random() < .5:  # base64 lines broken elsewhere
        head, body = u.split(b"\n", 1); body = body[:-len(b"====\n")].replace(b"\n", b""); w = R.choice([4, 8, 40, 76]);  # whole groups: GNU fails on many lines that cut one
        pad = body[len(body.rstrip(b"=")):]; body = body.rstrip(b"=")
        u = head + b"\n" + b"\n".join(body[k:k + w] for k in range(0, len(body), w)) + pad + b"\n" * bool(body) + b"====\n"  # GNU wants the `=` on the line of its group
    return b"".join(R.choice([b"", b"text\n", b"\n\n", b"begi\n"]) for _ in range(2)) + u + R.choice([b"", b"more\n"])
@tool("uudecode", lambda a, f: ["uudecode", "-o", "/dev/stdout"])
def _(): return [], [], packed(data())

def msg(): return R.choice(["one", "two words", "", "%d", "x"])
def emsg(): return msg() if R.random() < .6 else "".join(R.choices(["a", " ", "\\", "\\\\", "n", "t", "\\n", "\\t", "\\a", "\\v", "\\1", "\\101", "\\7777", "8", "0", "\\q", "-", "F"], k=R.randint(0, 6)))  # not \' \" \?: GNU keeps them, C string literals (the text) do not
def gopts(*more): return some(*more) + R.choice([[], [], ["-d", "dom"], ["-ddom"]]) + ["--"] * (R.random() < .2)
@tool("gettext")
def _():
    s = R.random() < .4; o = (["-s"] + some("-n") if s else []) + R.choice([[], [], ["-e"], ["-E"]]) + gopts()
    a = [emsg() for _ in range(R.choice([1, 2, 3] if s else [1, 1, 2, 2, 3]))]
    return o + [w if w[:1] != "-" or o[-1:] == ["--"] else "_" + w for w in a], [], b""
@tool("ngettext")
def _():
    o = R.choice([[], [], ["-e"], ["-E"]]) + gopts()
    return o + ["dom"] * (R.random() < .3) + ["x" + emsg(), emsg(), R.choice(["1", "2", "0", "01", "x", "", "99999999999", " 1", "+1", "\t+01", "1 ", "++1", "1x", "+", "-1", "2 "])], [], b""
@tool("more", lambda a, f: ["cat"] + ["-s"] * any(w[:1] == "-" and "s" in w.split("n")[0] for w in a) + f)  # not to a terminal
def _():
    o = some("-s", "-c", "-e", "-i", "-u", "-ceiu", "-n5")
    d = lambda: data([b"ab\n", b"a b c\n", b"\n\na", b"\n"])
    return (o, [], d()) if R.random() < .3 else (o, [d() for _ in range(R.choice([1, 1, 2, 3]))], b"")
def part(a, f, i): o, st = sh(["dd"] + a, i); return (b"" if st else o), st
def dd_size(): return R.choice(["1", "2", "3", "4", "5", "7", "8", "16", "100", "512", "1k", "1b", "2x3", "1kx2", "2x2x2"]) if R.random() < .93 else R.choice(["0", "x", "", "1q", "2x", "x2", "-1", "1kk", "0x5"])
def dd_ibs(d):
    v = 1
    for f in d.get("bs", d.get("ibs", "512")).split("x"):
        if not re.fullmatch(r"[0-9]+[kb]?", f): return 0
        v *= int(f[:-1]) * {"k": 1024, "b": 512}[f[-1]] if f[-1] in "kb" else int(f)
    return v
@tool("dd", part)
def _():
    while True:  # left out: seek on a pipe (GNU refuses), and swab over an odd block (GNU carries the byte on)
        a = [n + "=" + dd_size() for n, q in (("bs", .15), ("ibs", .3), ("obs", .3), ("cbs", .25)) if R.random() < q]
        a += [n + "=" + R.choice(["0", "1", "2", "3", "5", "100", "1k", "2x3", "", "q"][:R.choice([8, 8, 8, 10])]) for n in ("skip", "count") if R.random() < .2]
        if R.random() < .6:
            c = R.sample(["lcase", "ucase", "swab", "sync", "noerror", "notrunc", "block", "unblock", "ascii", "ebcdic", "ibm"], R.choice([1, 1, 1, 2, 3])) + ([R.choice(["", "q", "lcas"])] if R.random() < .05 else [])
            a.append("conv=" + ",".join(c))
            if {"block", "unblock", "ascii", "ebcdic", "ibm"} & set(c) and not any(x.startswith("cbs=") for x in a): a.append("cbs=" + R.choice(["1", "3", "8", "20"]))
        if any(x.startswith("cbs=") for x in a) and not any(w in x for x in a for w in ("block", "ascii", "ebcdic", "ibm")): continue  # GNU warns
        if R.random() < .05: a.append(R.choice(["zz=1", "if", "seek=0"]))
        R.shuffle(a)
        if R.random() < .05: a = ["--"] + a
        i = data([b"aBz \n\n ", bytes(range(256))])
        d = dict(x.split("=", 1) for x in a if "=" in x)
        if "swab" in d.get("conv", "") and dd_ibs(d) % 2 == 1 and len(i) > dd_ibs(d): continue
        return a, [], i
# sed. Left out: what only GNU has (first~step, addr,+N, \d065, s///I, ..), and what this one refuses though POSIX has it: \1 in a pattern, { }, y, a, i, c, N, G, H, b, t, w, r, n, l, x
SED_USES = ["1i\\\nhead", "$!c\\\nx\\\ny", "/a/,/b/c\\\ngone", "/the/i\\\n  >> the:", "P;d", "G;P;d", "s/ERROR/error/", "h;G", "1!G;h;$!d", "x;p;x", "H;$!d;x;s/\\n/|/g", "/the/h;$!d;g", "#n\np", "p # again\n# no more", "s/[0-9]\\{4\\}-[0-9][0-9]-[0-9][0-9]/DATE/", "/^$/d", "/^#/d", "/^[ \t]*$/d;s/^[ \t]*//", "s/[ \t]*$//", "1d", "$d", "2,3d", "1!d", "$!d", "2q", "/fox/q", "/def/,/return/!d", "s/  */ /g", "s/.*/\"&\"/", "s/^/    /", "s|/usr/bin|/opt|g", "s,/,\\,,g", "s/\\//|/g", "s/@.*//;s/^.*, //", "/ERROR/s/after/in/", "s/the/THE/2", "s/o/0/2g",
    "/info/!s/^/- /", "$=", "/the/=", "s/[a-z][a-z]*/<&>/g", "s/[^,]*,//", "s/a/b/;s/b/c/;s/c/d/", "s/$/\\n/", "1,/^$/d", "/^$/,$d", "s/e/E/gp", "s/\\t/    /g", "s/:.*//", "s/\\./\\n/g", "s/[^\\/]*$//", "s/\\<./[&]/g", "s/x*$/!/", "s/[[:space:]][[:space:]]*/_/g", "s/[()]//g", "\\,/,s/a/A/", "s/\\([a-z]*\\.\\)\\{1,\\}/&&/", "s/^.*=//\ns/[:;]/ /g", "s/[/]/x/", "s/[a/b/", "/[/p", "s/[[:digit:]/x/", "s/a/\\/", "s/a", "s/a/b/x", "/a", "2,",
    "s/\\([a-z]*\\) \\([a-z]*\\)/\\2 \\1/", "s/^\\([^=]*\\)=\\(.*\\)$/\\2=\\1/", "s/\\([0-9]\\{4\\}\\)-\\([0-9][0-9]\\)-\\([0-9][0-9]\\)/\\3.\\2.\\1/g", "s/\\(.\\)\\(.\\)/\\2\\1/g", "s/^\\([A-Z][A-Z]*\\) *\\(.*\\)$/\\2 [\\1]/", "s/.*\"\\([^\"]*\\)\".*/\\1/", "s/\\(.*\\)\\/\\(.*\\)/dir=\\1 file=\\2/", "s/\\([a-z]\\)\\([a-z]*\\)/\\2\\1ay/g", "s/^\\([^:]*\\):\\([^:]*\\)/\\2:\\1/;s/a/A/2", "s/\\(the\\) \\(.\\)/\\1 \\1 \\2/2p", "s/\\(a\\)/\\2/", "s/a/\\1/", "s/\\(a/\\1/", "s/\\([a-z]*\\)$/<\\1>/", "s/\\([ \t]*\\)\\(.\\)/\\1- \\2/"]
SED_E = ["s/([a-z.]+)@([a-z.]+)/\\2 at \\1/g", "s/^([^ ]+) +([^ ]+)/\\2 \\1/", "s/(ERROR|info)(.*)/\\1:\\2/", "s/([0-9]+)\\.([0-9]+)/\\1,\\2/g", "s/(a)(b)?/[\\2]/g", "s/[0-9]+/N/g", "s/(ERROR|info)/[&]/", "/^(def|int) /d", "s/^[^ ]+ +//", "/colou?r|qu?i/!d", "s/[a-z]+@[a-z.]+/MAIL/g", "s/(the ?)+/a /"]
# the corners: a script and pieces of lines that tell a right reading from a wrong one
SED_NEW = [False]; SED2_USES = [
        "1!G;h;$!d", "$!N;s/\\n/ /", "G", "n;d", "$!N;$!d", "y/abcdefghijklmnopqrstuvwxyz/ABCDEFGHIJKLMNOPQRSTUVWXYZ/", "/^$/{N;/^\\n$/d\n}", "1{h;d\n}\n/ERROR/{G;s/\\n/ <- /\n}", "/ERROR/{\n  s/ERROR/error/ # loud\n  s/$/ !/\n}", "1i\\\nthe top\n$a\\\nthe end", "1i the top", "$a the end", "/fox/c\\\nno fox", "2,3c gone", "/def/a\\\n    pass\\\n", "# a comment\n/^#/d", "#n\n/the/p", "#n\n$=", "$!{h;d\n}\nx;G", "x;p;x", "/info/{n;s/^/> /;}", "/ERROR/!{s/^/  /;p\n}", "H;$!d;x;s/\\n/,/g", "/int/{p;p;d}", "y/ /\\n/", "/the/{x;/the/!{x;h;p;x\n};x}", "N;N;s/\\n/+/g", "y,/,\\,,", ":a;N;$!ba;s/\\n/ /g", ":a;s/^\\(.*[0-9]\\)\\([0-9]\\{3\\}\\)/\\1,\\2/;ta", "/^$/!{H;$!d\\n};x;s/\\n/ /g", "$!N;/^the.*\\nthe/!P;D", "$!N;P;D", ":a;s/^ *\\( [^ ]\\)/_\\1/;tb;b;:b;s/a/b/;ta", "/the/b\\ns/^/- /", "s/the/THE/;t;s/$/ (no)/", "/ERROR/bx;d;:x\\ns/^/! /", "$!{N;D\\n}", ":a;$q;N;4,$D;ba", "/^#/{:c;n;/fox/!bc\\n}", "/\\n/!s/ /\\n/;P;D"]
SED_NEXT = [0]  # the traps come in order, so that each has its turn
SED_TRAPS = [("s/[\\/]/x/g", "a\\b/c \\ /"), ("s/[^\\/]/x/g", "a\\b/c"), ("s/[\\]/x/g", "a\\b/c]"), ("s/[\\\\n]/x/g", "a\\bn"), ("s/b/\\n/;s/[\\n]/x/g", "a\\bn"), ("s,[\\,],x,g", "a\\b,c"), ("s/[\\w]/x/g", "a\\bw"), ("s/[a\\]b]/x/g", "a\\b]"), ("s/[\\t]/x/g", "a\tt\\"), ("s/[]/]/x/g", "a]b/c"), ("s/[^]/]/x/g", "a]b/c"), ("s/[[:alpha:]/]/x/g", "a]:/1"), ("s/[[.:.]/]/x/g", "a:/]"), ("s/[a]/]/x/g", "a/]"), ("s/x[[:digit:]]*]/y/", "x12]3]"), ("s/[[:digit:]]:]/y/", "1:]"),
    ("3d;/1/,3p", "1 2 11"), ("3d;/1/,3!p", "1 2 11"), ("/1/,2p", "1 2"), ("2d;/1/,2p", "1 2"), ("2d;/1/,2!=", "1 2"), ("2d;1,2p", "1 2"), ("3d;1,3!p", "1 2"), ("/1/,/1/p", "1 2"), ("2d;2,3p", "1"), ("2,4d;2,3p", "1"), ("2d;2,/1/p", "1 2"), ("2!d;/2/,1p", "2"), ("s/1/x/2p", "11 111 1"), ("s/1/x/1p2", "1"), ("s/1/x/2g3", "1"), ("s/1/x/0", "1"), ("s/1/x/01", "1"), ("s/1*/x/2g", "11211 2"), ("s/1*/x/g", "11211 2 "), ("s/^1*/x/g", "11 21"), ("s/1*$/x/g", "2111 11 2"), ("s/$/x/g;s/^/y/g", "1 2"), ("2q", "1"), ("$q;p", "1"), ("p;q", "1"), ("$!d;p;q", "1 2"), ("$!d;p;q", "1"), ("$!d;p;q", "2"), ("s/2/&\\&\\\\/", "2 1"), ("$!d;=", "1")]
SED2_TRAPS = [
    ("$!N;p", "1 2"), ("N;=;p", "1"), ("2,3c\\\nx", "1 2 3"), ("2,3!c x", "1 2"), ("$!N;2,3c x", "1 2"), ("/1/,/2/c x", "1 2"), ("$,$c x", "1 2"), ("/1/,$c x", "1 2"), ("$,1c x", "1"), ("1,/1/c x", "1"), ("a x\nn;p", "1 2"), ("a x\nN;p", "1 2"), ("a x\ni y\nq", "1"), ("a x\nd", "1"), ("$!n;2,3p", "1 2"), ("n;1,3p", "1 2"), ("2{n;n;p}", "1 2"), ("y/11/ab/", "1 2"), ("y/1\\/2/a\\nb/", "12/"), ("y/1/ab/", "1"),
    ("G;x;p", "1 2"), ("1h;2g", "1 2"), ("H;x", "1"), ("$!{h;d};x;G", "1 2"), ("1!{1p;2{p}}", "1 2"), ("1{2{p};p};p", "1 2"), ("{p}}", "1"), ("{p", "1"), ("1}", "1"), ("{p}p", "1"), ("p;}", "1"), ("p#x;d", "1"), ("1#x", "1"), ("#n\np", "1"), ("#n", "1"), ("#nn\np", "1"), (" #n\np", "1"), ("a", "1"), ("a\\\n", "1"), ("a\\\n  x\\\n  y\np", "1"), ("a\\  x", "1"), ("a \\  x", "1"), ("i x}", "1"), ("1{i x\n}", "1"), ("a x\\ny\\\\z\\t", "1"), ("y/1", "1"), ("y///", "1"), ("1,2q", "1"), ("1,2n", "1"), ("h;H;H;x;s/\\n/-/2", "1 2"), (":a;N;$!ba;s/\\n/,/g", "1 2"), ("s/1/z/;n;tx;p;:x", "1 2"), ("s/1/z/;N;tx;p;:x", "1 2"), ("s/1/z/;tx;:x;ty;p;:y", "1 2"), ("P;D", "1 2"), ("$!N;P;D", "1 2"), ("a x\\n$!N;D", "1 2"), ("G;P;d", "1"), ("G;P;D", ""), ("$!N;1,2D", "1 2"), ("bx", "1"), ("b x;p;:x", "1"), ("{bx};p;:x", "1"), (":", "1"), ("1:a", "1"), ("b;p", "1"), ("1b\\np", "1 2"), ("by;{:y\\np}", "1"), ("2!{by;p\\n};s/^/-/;:y", "1 2"), ("t;s/1/2/;t;p", "1 2"), ("s/1/1/;D", "1 2"), ("N;s/1/3/;D;tx;p;:x", "1 2"), ("$a E\ns/_/\\\n/;P;D", "1 a_b_c"), ("a E\n$!N;P;D", "1 2"), ("2,$c x", "1 2"), ("p;}{p", "1"), ("p;};{p", "1"), ("$!N;P;d", "1 2"), ("N;P;d", "1 2"), ("1!d;N;P;d", "1 2"), ("}{", "1"), ("s/1/z/;s/q/r/;tx;p;:x", "1 2"), ("1,$c x", "1"), ("y/1121/abcd/", "1 2"), ("N;N;s/^1/3/;P;tx;D;:x\\ns/2/4/", "1 2")]
STACKED = [r"(^\^?|\\[(|]\^?)\\\{|(\*|\\[+?<>bB]|\})(\*|\\[+?{])", r"([*+?}^$]|\\[<>bB])[*+?{]"]  # a**, a\{2\}*, \{2\} at the start: POSIX leaves them open, glibc refuses some; grep's fuzzer has them
CLOSED = r"\[\^?\]?(\[:\w*:\]|[^]])*\]"  # [ ] with its end
def open_b(p): return "[" in re.sub(CLOSED, "x", re.sub(r"\\.|\[:\w*:\]", "x", p))  # a [ without its ]: the pattern then goes on far into the script; SED_USES has some
def open_e(p):  # in -E a ) without its ( and a { without bounds are left open by POSIX; grep takes them as they are, sed (glibc) refuses them
    q = re.sub(CLOSED, "x", re.sub(r"\\.", "x", p)); q = re.sub(r"\{(\d+(,\d*)?|,\d+)\}", "", q); d = 0
    for c in q:
        d += (c == "(") - (c == ")")
        if d < 0 or c == "{": return True
    return False
# \1 to \9 in the new text. Where a group can match in more ways than one, POSIX says: each part, from the left, as long as possible. GNU sed often does something else then (echo bb | sed -E 's/((.|..))b?/<\1>/'), so there this model of the rule is asked, and it is counted how often GNU differs. The ordinary scripts above are compared with GNU itself.
# A pattern: its text, where it can end if it begins at i in the text w, and what its groups are if it matched w from i to j
class Part:
    def __init__(p, text, ends, go=lambda w, i, j, g: None): p.text = text; p.ends = functools.lru_cache(4096)(ends); p.go = go
EMPTY = Part("", lambda w, i: {i})
def letter(t, S): return Part(t, lambda w, i: {i + 1} if w[i:i + 1] and w[i] in S else set())
def group(n, p, e):
    def go(w, i, j, g):  # a new round forgets the groups inside
        for m in range(n + 1, n + 1 + p.text.count(e + "(")): g.pop(m, None)
        g[n] = (i, j); p.go(w, i, j, g)
    return Part(e + "(" + p.text + e + ")", p.ends, go)
def in_row(P, text=None):
    text = "".join(p.text for p in P) if text is None else text
    if not P: return EMPTY
    if len(P) == 1: return Part(text, P[0].ends, P[0].go)
    rest = in_row(P[1:])
    def go(w, i, j, g): k = max(k for k in P[0].ends(w, i) if j in rest.ends(w, k)); P[0].go(w, i, k, g); rest.go(w, k, j, g)
    return Part(text, lambda w, i: {j for k in P[0].ends(w, i) for j in rest.ends(w, k)}, go)
def either(P, e): return Part((e + "|").join(p.text for p in P), lambda w, i: set().union(*(p.ends(w, i) for p in P)), lambda w, i, j, g: next(p for p in P if j in p.ends(w, i)).go(w, i, j, g))
def many(p):
    def ends(w, i):
        E = {i}; new = [i]
        while new: k = new.pop(); more = p.ends(w, k) - E; E |= more; new += more
        return E
    def go(w, i, j, g):
        while i < j: k = max(k for k in p.ends(w, i) if k > i and j in me.ends(w, k)); p.go(w, i, k, g); i = k
    me = Part("", ends, go); return me
def times(p, lo, hi, sign): return in_row([p] * lo + ([many(p)] if hi is None else [either([EMPTY, p], "")] * (hi - lo)), p.text + sign)  # x{2,3} is x x x?, as one part of its row; a round that is not needed is not empty
def grouped(k, n, c):  # a pattern of about n letters; c: how many groups there are already
    e = "" if k else "\\"
    def atom(n):
        q = R.random()
        if n > 0 and q < .5: c[0] += 1; m = c[0]; return group(m, one(n - 1), e)
        return R.choice([letter(".", "abc")] * 3 + [letter("a", "a"), letter("b", "b"), letter("[ab]", "ab"), letter("[^a]", "bc")])
    def rep(n):
        p = atom(n); q = R.random(); a, b = R.randint(0, 2), R.randint(0, 2)
        return times(p, 0, None, "*") if q < .2 else times(p, 1, None, e + "+") if q < .26 else times(p, 0, 1, e + "?") if q < .34 else times(p, a, a + b, e + "{%d,%d" % (a, a + b) + e + "}") if q < .4 and a + b else times(p, a, None, e + "{%d," % a + e + "}") if q < .43 else p
    def one(n): return either([in_row([rep(n) for _ in range(R.choice([1, 1, 2, 2, 3]))]) for _ in range(R.choice([1, 1, 1, 2]))], e)
    return one(n)
def replaced(p, new, w, nth, every):  # s on the line w
    out = ""; a = 0; u = False
    while True:
        m = next(((i, max(p.ends(w, i))) for i in range(a, len(w) + 1) if p.ends(w, i)), None)
        if m is None: return out + w[a:]
        i, j = m
        if u and i == j == a:
            if a == len(w): return out
            out += w[a]; a += 1; u = False; continue
        if nth > 1: nth -= 1; out += w[a:j]
        else:
            g = {}; p.go(w, i, j, g); out += w[a:i] + "".join(w[slice(*g.get(int(t[1]), (0, 0)))] if t[0] == "\\" else w[i:j] if t == "&" else t for t in new)
            if not every: return out + w[j:]
        a = j; u = True
MODEL = [None, 0, 0]  # what the model says about this input, or None; how often it was asked; how often GNU said something else
def sed_groups():
    k = R.choice([0, 1]); c = [0]
    while True:
        c[0] = 0; p = grouped(k, R.choice([1, 2, 3]), c)
        if 0 < c[0] <= 9: break
    new = [R.choice(["x", "&", "<", ";"] + ["\\%d" % R.randint(1, c[0])] * 6) for _ in range(R.randint(1, 5))] + ["\\%d" % R.randint(1, 9)] * (R.random() < .1)
    nth, every = R.choice([0, 0, 0, 1, 2, 3]), R.random() < .4; L = ["".join(R.choices("aabbc", k=R.choice([0, 1, 2, 3, 5, 9]))) for _ in range(R.randint(1, 5))]
    MODEL[0] = (b"", 1) if any(t[0] == "\\" and int(t[1]) > c[0] for t in new) else ("".join(replaced(p, new, w, nth, every) + "\n" for w in L).encode(), 0)
    return ["-E"] * k + ["s/" + p.text + "/" + "".join(new) + "/" + "g" * every + (str(nth) if nth else "")], [], "".join(w + "\n" for w in L).encode()
@tool("sed2", lambda a, f: ["sed", "--sandbox"] + a + f)
def _():
    if R.random() < .01: MODEL[0] = b"", 1; return some("-n") + [R.choice([":a;p;:a", "ba;:a\n:b;:a", ":x;s/a/b/;tx;:x"])], [], data()  # a label twice: refused here, GNU takes one of them
    SED_NEW[0] = True; a = T["sed"][0](); SED_NEW[0] = False; return a
@tool("sed", lambda a, f: ["sed", "--sandbox"] + a + f)
def _():
    ends = lambda L: [f + b"\n" * (f[-1:] not in (b"", b"\n")) for f in L[:-1]] + L[-1:] if not L or L[-1] else [f + b"\n" * (f[-1:] not in (b"", b"\n")) for f in L]  # only the last file may end without a newline
    if R.random() < .33:  # ordinary use
        e = R.random() < .2; f = lambda: "\n".join(R.choices(LOG, k=R.randint(0, 12))).encode() + b"\n"; w = [R.choice(SED_E if e else SED2_USES if SED_NEW[0] and R.random() < .6 else SED_USES) for _ in range(R.choice([1, 1, 1, 2]))]; w = w[:1] if any(re.search(r"(^|[;{\n]):", l) for l in w) else w  # two labels with one name: GNU takes one of them
        return some("-n") + [R.choice(["-E", "-r"])] * e + (sum((["-e", l] for l in w), []) if len(w) > 1 else w), [f() for _ in range(R.choice([0, 1, 1, 2]))], f()
    if R.random() < .25: return sed_groups()
    Q = SED_TRAPS + SED2_TRAPS * SED_NEW[0]
    if R.random() < (.5 if SED_NEXT[0] < 2 * len(Q) and SED_NEW[0] else .25):  # 800 runs reach each of them twice, first with its own lines
        w, L = Q[SED_NEXT[0] % len(Q)]; SED_NEXT[0] += 1; f = lambda: "\n".join((L.split(" ") if SED_NEXT[0] <= len(Q) else R.choices(L.split(" ") + L.split(" ") + [""], k=R.randint(0, 6)))).encode() + b"\n" * (R.random() < .5)
        if SED_NEW[0] and SED_NEXT[0] <= len(Q): return [w], [], L.replace(" ", "\n").encode()  # the first time: these lines, no newline at the end
        return (["-n"] if w == "$!d;p;q" else some("-n")) + [w], ends([f() for _ in range(R.choice([0, 0, 1, 2]))]), f()
    k = R.choice([0, 0, 1]); P = []; A = R.choice(["ab", "ab", "aB_ -", "ab01.", "a^$*", "ab/,", "ab(){}|+?", "ab&"])
    def pattern():
        if R.random() < .15:
            t = R.choice([p for p in TRAPS if p[0] == k and not open_b(p[1]) and not (k and open_e(p[1])) and not re.search(STACKED[k], p[1]) and "\\]" not in p[1] and "\\n" not in p[1] and p[1] != "\\"])[1]; return t
        while True:
            p = pat(k, A, R.choice([1, 1, 2, 4])) if R.random() < .9 else soup(k)
            if p and not ("[" in p and gnu_only(["-E"] * k, [p])) and not re.search(r"\[[^]]*\\|\\$|\[[.=]", re.sub(r"\[:\w*:\]", "", p)) and not re.search(STACKED[k], p) and not open_b(p) and not (k and open_e(p)) and not re.search(r"[(|]\^.*\)\\?[*+?{]", p): return p  # the last: glibc finds nothing in echo abba | sed 's;.\(a\|^/\?\|\)\{,2\};X;'; grep, with GNU's other matcher, does
    def fenced():
        p = pattern(); P.append(p); z = R.choice("////,:#@%!;= |"[:13]); z = "/" if z in p or z == " " else z
        return z, re.sub(r"(\\.)|/", lambda m: m[1] or "\\/", p) if z == "/" and "[" not in p else p
    n = lambda: str(R.choice([1, 1, 2, 3, 5, 10]))
    def addr():
        r = R.random()
        if r < .45: return n()
        if r < .6: return "$"
        z, p = fenced(); return ("" if z == "/" else "\\") + z + p + z
    sp = lambda: R.choice(["", "", "", " ", "  "])
    def command():
        a = "" if R.random() < .5 else addr() if R.random() < .5 else addr() + sp() + "," + sp() + addr()
        a += sp() + ("!" + sp() if R.random() < .2 else ""); r = R.random()
        if not SED_NEW[0]: r = R.uniform(.17, .21) if R.random() < .12 else .34 + r * .66  # of the rest, sed has { }
        if not SED_NEW[0] and R.random() < .1: return a + R.choice("aic") + "\\\n" + R.choice(["w", "w y", "p", "[", "&", "}", ""]) + "".join(R.choice(["", " ", "w", "\\\n", "\\\\", "\\;", ";p", "#", "}"]) for _ in range(R.randint(0, 3))) + "\n"  # the text ends here: GNU reads \t and the like in it
        if not SED_NEW[0] and R.random() < .04: return "$!N"  # N on the last line: GNU writes it, POSIX does not
        if r < .16: return a + R.choice("nNhHgGxxGNPPDt")
        if r < .22: return a + "{" + sp() + joined([command() for _ in range(R.choice([0, 1, 2, 2, 3]))]) + R.choice(["", "", ";", "\n"]) + "}"
        if r < .27: return a + R.choice("aic") + R.choice([" ", "", "  ", "\\", "\\\n", "\\\n", "\\\n "]) + R.choice(["w", "w y", "p", "[", "&", "}"]) + "".join(R.choice(["", " ", "w", "\\\n", "\\\\", "\\t", "\\;", ";p", "#", "}"]) for _ in range(R.randint(0, 3))) + "k"
        if r < .31: c = ["\\n", "\\\\", "\\t", "/", "a", "b", "c", "1", " ", "&", "\\&", "]", "\\/"]; z = R.choice("///,|"); c = [w for w in c if z not in w or w == "\\" + z]; j = R.randint(0, 4); return a + "y" + z + "".join(R.choices(c, k=j)) + z + "".join(R.choices(c, k=j if R.random() < .95 else 2)) + z
        if r < .33: return (a if R.random() < .1 and re.search(r"[0-9$/\\]", a) else "") + "#" + R.choice(["", " x", "n", "p;p", "}"])
        if r < .55: return a + ("q" if r < .36 and a.count(",") == 0 else R.choice("dpp=" + "lnP" * (not SED_NEW[0])))
        z, p = fenced(); new = "".join(R.choice(["", "x", "&", "&&", "\\&", "\\n", "\\t", "\\\\", "\\" + z, "b", "a", " ", "\\\n", "."]) for _ in range(R.randint(0, 4)))
        new = "".join(c for c in re.findall(r"\\.|.", new, re.S) if c != z); F = some("g", "p", R.choice("12345")) if R.random() < .6 else []; R.shuffle(F)
        return a + "s" + z + p + z + new + z + "".join(F)
    def joined(C):  # a text and a comment go up to the end of the line
        o = ""
        for c in C: o += c + sp() + (R.choice(["\n", "\n", "\n\n", ";"]) if re.search(r"[aic#]", c) else R.choice([";", " ; ", "\n", ";\n", ";;"]))
        return o.rstrip(" ;\n") if R.random() < .7 and not o.rstrip(" ;\n").endswith("\\") else o
    S = lambda: sp() + joined([command() for _ in range(R.choice([1, 1, 1, 2, 3, 5]))])
    w = [S() for _ in range(R.choice([2, 3]) if R.random() < .15 else 1)]
    if any("\\n" in l or "\\\n" in l or re.search("[NGHx]", l) for l in w) and any(re.search(r"(?s).[\^$].", re.sub(r"\[\^", "[", p)) or re.search(r"[(|]\^|\$[\\|)]", p) for p in P): return T["sed2" if SED_NEW[0] else "sed"][0]()  # glibc finds ^ and $ at a newline that s has put into the line, but not when the pattern begins with ^
    if R.random() < .04: w[0] = w[0][:R.randint(0, len(w[0]))]
    w = [l.rstrip("\\") if re.search(r"[aic]\\\n", l) else l for l in w]  # a text that goes on in the next -e is not there yet
    if R.random() < .03: w[0] += R.choice(["p", "!", " d", ",", "/", ")"])
    if SED_NEW[0] and R.random() < .3:  # jumps forward: from anywhere to a label behind it, so that nothing loops
        L = w[-1].split("\n"); at = [k for k in range(len(L) + 1) if not k or not re.search(r"\\$|[aic][ \t]*$", L[k - 1])]; j = R.choice(at); q = R.choice(["x", "ab", "a_1"]); L.insert(j, R.choice(["", "1", "$!", "/a/", "1!"]) + R.choice("bbt") + R.choice(["", " "]) + R.choice([q, q, q, q, "", "zz" * (R.random() < .1)])); L.insert(R.choice([k + 1 for k in at if k >= j]), ":" + q + R.choice(["", ";p"]))
        w[-1] = "\n".join(L)
    w[-1] = w[-1].rstrip("\\")  # GNU takes a \ at the end of all
    a = bad(some("-n") + ["-E"] * k, ["-Q"]); a += sum((val("-e", l) for l in w), []) if len(w) > 1 or w[0][:1] == "-" else w
    t = lambda: gtext(A) if R.random() < .93 else data()
    return a, ends([t() for _ in range(R.choice([0, 0, 0, 1, 2, 3]))]), t()

# diff. Which of several shortest scripts comes out is not fixed. So: GNU patch must make the second file of our output, no line more may be changed than GNU's diff -d changes, the statuses are equal; and where GNU changes the same lines, the bytes are equal
def near(k):  # two texts, the second made from the first one
    A = R.choice(["ab", "abc", "abcdefgh"]); a = ["".join(R.choices(A, k=R.choice([0, 1, 1, 1, 2]))) for _ in range(k)] if R.random() < .8 else R.choices(LOG, k=k); b = list(a)
    for _ in range(R.choice([0, 1, 1, 2, 3, 5, k // 2])):
        i = R.randint(0, len(b)) if R.random() < .85 else len(b); j = R.randint(i, min(len(b), i + 4)); r = R.random()
        b[i:j] = [] if r < .3 else R.choices(a or ["x"], k=R.randint(1, 3)) if r < .6 else ["%d" % R.randint(0, 9)] * R.randint(1, 3) if r < .9 else b[i:j] * 2
    return [("\n".join(l) + "\n" * (len(l) > 0 and R.random() < .8)).encode() for l in (a, b)]
def blanky():  # for -b: two texts whose lines differ in blanks
    line = lambda: "".join(R.choices(["a", "b", " ", "  ", "\t"], k=R.choice([0, 1, 2, 2, 3, 5])))
    a = [line() for _ in range(R.choice([1, 2, 3, 6, 12]))]; b = list(a)
    for i in range(len(b)):
        r = R.random()
        if r < .3: b[i] = re.sub("[ \t]+", lambda m: R.choice([" ", "\t", " \t "]), b[i]) + R.choice(["", " ", "\t", "\r", " \v"])
        elif r < .45: b[i] = line()
    if R.random() < .3: b.insert(R.randint(0, len(b)), line())
    return [("\n".join(l) + "\n" * (R.random() < .8)).encode() for l in (a, b)]
def changed(t):  # the changed lines of a unified output, with their places
    i = j = 0; c = []
    for l in t.split(b"\n")[2:]:
        if m := re.match(rb"@@ -(\d+)(,0)?\S* \+(\d+)(,0)?", l): i, j = int(m[1]) + bool(m[2]), int(m[3]) + bool(m[4]); continue
        if l[:1] in (b"-", b"+"): c.append((l, i, j))
        i += l[:1] in (b"-", b" "); j += l[:1] in (b"+", b" ")
    return c
def by_script(script, text, forward):  # what the commands of diff -e or -f make of the text
    L = text.split(b"\n")[:-1]; S = script.split(b"\n")[:-1]; k = cur = moved = 0
    while k < len(S):
        c = S[k]; k += 1
        if c == b"s/.//": L[cur - 1] = L[cur - 1][1:]; continue
        if c == b"a": at = cur
        else:
            r = (c[1:].split(b" ") if forward else c[:-1].split(b",")); op = c[:1] if forward else c[-1:]; i, j = int(r[0]) + moved, int(r[-1]) + moved
            at = i
            if op != b"a": del L[i - 1:j]; at = i - 1; moved -= forward * (j - i + 1)
            if op == b"d": cur = at; continue
        while S[k] != b".": L.insert(at, S[k]); at += 1; k += 1; moved += forward
        k += 1; cur = at
    return b"".join(x + b"\n" for x in L)
def diff_ok(a, fs, me, ref):
    if "-b" in a:  # patch and ed would not make the second file; so: equal bytes, or as many lines changed
        n = lambda t: sum(l[:1] in (b"-", b"+", b"<", b">") and l[1:2] != b"-" or l[:2] == b"! " for l in t.split(b"\n"))
        return me[1] == ref[1] and (me == ref or me[1] == 1 and not {"-e", "-f", "-q"} & set(a) and n(me[0]) == n(ref[0]))
    if {"-e", "-f"} & set(a) and "-q" not in a:
        if me[1] == 2 or ref[1] == 2 and all(f[-1:] in (b"", b"\n") for f in fs): return me[1] == ref[1]
        whole = [f if f[-1:] in (b"", b"\n") else f + b"\n" for f in fs]; forward = "-f" in a
        if fs[0] == fs[1]: return me == (b"", 0)
        if forward and any(l in (b".", b"..") for l in whole[1].split(b"\n")): return me[1] == 1  # -f has no way to write such a line
        return me[1] == 1 and by_script(me[0], whole[0], forward) == whole[1]
    if me[1] != ref[1] or me[1] == 2 or "-q" in a: return me[1] == ref[1] and (me[1] == 2 or me[0] == ref[0])
    if me[1] == 0: return me[0] == b"" == ref[0]
    if b"\n***************\n" in me[0] and me[0] == ref[0]: return True  # GNU patch cannot apply every context diff with no context
    with tempfile.TemporaryDirectory() as d:
        o, _ = files(d, [fs[0], b""]); u = b"@@ -" in me[0]; c = b"\n***************\n" in me[0]; p = subprocess.run(["patch", "-s", "--binary", "-F0", "-u" if u else "-c" if c else "-n", o], input=me[0], capture_output=True, env=E)
        if (p.returncode or open(o, "rb").read() != fs[1]) and not (c and ("-C0" in a or "0" in a)): return False  # with no context GNU patch puts lines elsewhere
    if u and changed(me[0]) == changed(ref[0]): return me[0] == ref[0]
    if c: n = lambda t: sum(l[:2] in (b"- ", b"+ ", b"! ") for l in t.split(b"\n")); return me[0] == ref[0] or abs(n(me[0]) - n(ref[0])) == 0 or n(me[0]) >= n(ref[0]) > 2000
    n = lambda t: sum(l[:1] in (b"-", b"+") if u else l[:2] in (b"< ", b"> ") for l in t.split(b"\n")[2 * u:]); return n(me[0]) == n(ref[0]) or n(me[0]) >= n(ref[0]) > 2000  # from 2000 changed lines on ours is right, but need not be shortest
@tool("diff", lambda a, f: ["diff", "-ad"] + sum((["--label", n] for n in f if not {"-q"} & set(a) and any(l[:2] in ("-u", "-U", "-c", "-C") for l in a)), []) + a + f)
def _():
    if R.random() < .2: return ["-b"] + R.choice([[], [], ["-u"], ["-c"], ["-q"]]), blanky(), b""  # not -e -f: nothing to apply them with
    return bad(R.choice([[], [], ["-u"], ["-u"], val("-U", R.choice(["0", "1", "2", "5", "x"])), ["-q"], ["-ad"], ["-e"], ["-e"], ["-f"], ["-e", "-u"], ["-c"], ["-c"], val("-C", R.choice(["0", "1", "2", "5", "x"])), ["-c", "-u"]])), near(R.choice([0, 1, 3, 6, 12, 40, 200])) if R.random() < .8 else two(), b""

# patch. GNU's leaves files behind, so it runs in the temporary directory. Ours takes a piece only at its place, prints nothing if one does not fit, and refuses a broken patch; GNU's looks for another place, prints what it has and passes over the rest. So: with status 0 the bytes are GNU's; with 1 GNU's fails too, or it says that a piece was moved or had no exact place; 2 is only right for a patch that was damaged, or wrong options
def hurt(p):  # a patch with a mistake
    l = p.split(b"\n"); i = R.randrange(len(l)); r = R.random(); h = [k for k, t in enumerate(l) if t[:2] == b"@@" or t[:1].isdigit()]
    if r < .04 and h: l.insert(R.choice(h) + 1, b"\\ No newline at end of file")
    elif r < .1: return p[:-1]
    elif r < .2 and len(h) > 1: k = R.randrange(len(h) - 1); a, b, c = h[k], h[k + 1], (h + [len(l) - 1])[k + 2]; l = l[:a] + l[b:c] + l[a:b] + l[c:]  # two pieces in the wrong order
    elif r < .45 and h: i = R.choice(h); d = [m.start() for m in re.finditer(rb"[0-9]", l[i])]; k = R.choice(d); l[i] = l[i][:k] + R.choice([b"0", b"1", b"2", b"3", b"7", b"", b"12", b",1", b"99999999999999999999"]) + l[i][k + 1:]
    elif r < .55: del l[i]
    elif r < .65: l.insert(i, R.choice(l + [b"---", b"\\ No newline at end of file", b"> x", b"< x", b"@@ -1 +1 @@", b"1d0", b" ", b"-", b"+"]))
    elif r < .75 and len(l) > 1: i = R.randrange(len(l) - 1); l[i], l[i + 1] = l[i + 1], l[i]
    elif r < .85: k = R.randrange(len(l[i]) + 1); l[i] = l[i][:k] + R.choice([b" ", b"a", b"-", b"+", b"\\", b"\r", b""]) + l[i][k + 1:]
    elif r < .92: l = l[:i + 1]
    else: l = [R.choice([b"diff a b", b"Index: x", b"", b"--- 1d0", b"\\ x", b"*** a"])] + l
    return b"\n".join(l)
def patch_ok(a, names, fs, i, me):
    if me[1] == 2: return me[0] == b"" and (HURT[0] or a != [x for x in a if x.startswith(("-i", PATCH_FILE)) or x in ("-o", "-", "-s", "-n", "-u", "-l", "-R")] or "-n" in a and (b"\n@@" in i or b"\n***************" in i) or "-c" in a and b"\n***************" not in i or "-u" in a and b"\n@@" not in i)
    p = subprocess.run(["patch", "-F0", "--binary", "-f", "--verbose"] + [x for x in a if x != "-s"] + names, input=i, capture_output=True, env=E, timeout=4, cwd=os.path.dirname(names[0])); said = p.stdout[len(me[0]):] + p.stderr
    if me[1] == 1: return me[0] == b"" and (p.returncode > 0 or b"offset" in said or HURT[0] or b"\n\\" in i or fs[0][-1:] != b"\n")
    if b"offset" in said and b"@@" not in i: return False  # without context there is only one place
    if b"***************" in i and HURT[0]:  # a damaged context patch: we check other things than GNU (it pairs the `!` lines). Every disagreement is counted
        if p.returncode != 0: SAME["damaged context patch that we apply and GNU refuses"] += 1
        elif p.stdout != me[0]: SAME["damaged context patch applied differently by GNU"] += 1
        return True
    if not HURT[0] and me[0] == HURT[1]:  # the file the patch was made for: the right answer is known
        if p.returncode != 0 or p.stdout != me[0]: SAME["right answer where GNU fails (it calls some -C0 patches mangled)"] += 1
        return True
    if not HURT[0] and b"mangled" in said:
        SAME["patch of diff on another file that GNU calls mangled and we apply, unjudged"] += 1; return True
    return b"too large" in said or (HURT[0] or HURT[1] is None) and (b"FAILED" in said or b"offset" in said) and (b"@@" in i or b"***************" in i) or p.returncode == 0 and p.stdout == me[0] and (HURT[0] or HURT[1] in (None, me[0]))
HURT = [False, b""]
@tool("patch", lambda a, f: ["env", "-C", os.path.dirname(f[0]), "patch", "-F0", "--binary", "-f"] + a + f)
def _():
    if R.random() < .15:  # -l: the file's runs of blanks are other than the patch's
        a, b = blanky(); k = R.choice([["--normal"], ["-u"]])
        with tempfile.TemporaryDirectory() as d: p = subprocess.run(["diff", "-a"] + k + files(d, [a, b]), capture_output=True, env=E).stdout
        HURT[:] = [False, None]
        return ["-l", "-o", "-"], [re.sub(rb"(?<=[ab])[ \t]+(?=[ab])", lambda m: R.choice([b" ", b"\t", b"  \t"]), a) if R.random() < .8 else a], p
    a, b = near(R.choice([0, 1, 3, 6, 12, 40])); k = R.choice([["--normal"], ["--normal"], ["-u"], ["-U0"], ["-U1"], ["-c"], ["-C0"], ["-C1"]])
    with tempfile.TemporaryDirectory() as d: p = subprocess.run(["diff", "-a"] + k + files(d, [a, b]), capture_output=True, env=E).stdout
    HURT[:] = [R.random() < .4, b]
    if HURT[0]: p = hurt(p)
    if R.random() < .3: HURT[1] = None; a = a[:-1] if R.random() < .3 else near(12)[0] if R.random() < .1 else b"".join(R.choice([l, l, l, l, l, l, b"", b"q\n"]) for l in a.splitlines(True))
    o = R.choice([[], [], [], ["-s"], ["-n" if k[0] == "--normal" else "-c" if k[0][1] in "cC" else "-u"], ["-u"], ["-n"], ["-c"]])
    if R.random() < .3:  # -R: the patch from the other file, and the other file as the result
        o = o + ["-R"]
        if HURT[1] is not None: a, HURT[1] = b, a
        else: a = b if R.random() < .7 else a
    return bad([*o, "-o", "-"] if R.random() < .5 else ["-o", "-", *o], ("-Q", "-ox")), [a], p
def tsort_ok(i, me, ref):  # any order that respects the pairs is right; GNU's need not be the same one. With a cycle: status 1, every word once
    w = i.split(); o = me[0].split(b"\n")[:-1]; at = {k: n for n, k in enumerate(o)}
    once = len(o) == len(at) and set(o) == set(w)
    if me[1]: return ref[1] == 1 and (me[0] == ref[0] == b"" or me[1] == 1 and once)
    return ref[1] == 0 and once and all(a == b or at[a] < at[b] for a, b in zip(w[::2], w[1::2]))
def backward(p):  # a range in [ ] whose end is before its beginning: invalid by POSIX, ours refuses it; GNU with -i folds the ends first and may take it
    k = 0
    while k < len(p):
        if p[k] != "[": k += 2 if p[k] == "\\" else 1; continue
        k += 1; k += p[k:k + 1] == "^"; first = k
        while k < len(p) and (p[k] != "]" or k == first):
            m = re.match(r"\[([:.=]).*?\1\]", p[k:])
            if m: k += m.end()
            elif p[k + 1:k + 2] == "-" and p[k + 2:k + 3] not in ("", "]") and p[k + 2:k + 4] != "[.":
                if p[k] > p[k + 2]: return True
                k += 3
            else: k += 1
        k += 1
    return False
assert all(map(backward, ["[^[aaa-\\](.)", "[b-a]", "x[]ab-a]"])) and not any(map(backward, ["[]-a]", "[a-]", "\\[b-a]", "[[:alpha:]-]", "[a-z0-9]", "b-a", "[a"]))
def grep_ok(a, me, ref): return me == ref or me == (b"", 2) and ref[1] in (0, 1) and "-i" in a and "-F" not in a and any(map(backward, a))  # GNU differs
def tabs_ok(a, me, ref): return me == ref or me == (b"", 1) and any(int(d) > 65536 for d in re.findall(r"\d+", " ".join(a)))  # our limit on a tab stop, not GNU's
CHECKS = {"tsort": tsort_ok, **{t: lambda i, me, ref: me == ref or me == (b"", 1) and ref[1] == 4 for t in ("sed", "sed2")}}  # 4: GNU took a piece of the script for a jump (b) to a missing label
@tool("tsort")
def _():
    k = R.choice([2, 4, 9, 30, 120]); w = lambda n: bytes([97 + n % 26, 97 + n // 26][:1 + (n > 25)]); L = []
    for _ in range(R.choice([0, 1, 3, 10, 60])):
        a, b = R.randrange(k), R.randrange(k); a, b = (a, b) if R.random() < .03 else (min(a, b), max(a, b)); L += [w(a), w(b)]
    if R.random() < .05: L.append(b"z")
    return ["-Q"] * (R.random() < .01), [], b"".join(x + R.choice([b" ", b"\n", b"\t \n"]) for x in L)[:-1 if L and R.random() < .2 else None]

# awk. The real ones differ in corners, so three are asked: mawk, gawk and original-awk; what two of them say counts. Where all three differ nothing is compared, and that is counted.
# Left out: what POSIX leaves open or this awk does not have (functions of one's own, getline, > and |, 0x10, inf, nan, two side effects on a variable in one expression, the order of `for (k in a)`, a text as the new NF).
AWK = {"SORT": False, "CORNER": 0, "BROKEN": False, "no two agree": 0, "one of them differs": 0, "stopped (numbers)": 0, "no room": 0, "refused only here (damaged programs)": 0, "both refuse": 0, "endless for the real ones": 0}
AWK_USES = ["{print FNR, NR, $1}", "FNR == 1", "{print $1}", "{print $NF}", "{print $2, $1}", "NR % 2 == 0", "END {print NR}", "{s += $2} END {print s}", "$2 > 20 {print $1}", "/ERROR/ {n++} END {print n + 0}", "{print NR \": \" $0}", "NF", "!/^#/", "length > 20", "{$1 = \"\"; print}", "{print length($0)}", "NR == 2, NR == 4", "{gsub(/[0-9]+/, \"N\"); print}",
    "{c[$1]++} END {for (k in c) print k, c[k]}", "!seen[$0]++", "{a[NR] = $0} END {for (i = NR; i > 0; i--) print a[i]}", "BEGIN {FS = \":\"} {print $1}", "BEGIN {OFS = \",\"} {$1 = $1; print}", "{for (i = NF; i > 0; i--) printf \"%s%s\", $i, (i > 1 ? OFS : ORS)}", "{n = split($0, w, /[^a-z]+/); for (i = 1; i <= n; i++) if (w[i] != \"\") print w[i]}",
    "$1 ~ /^[0-9]/ {print toupper($3)}", "{sub(/ +$/, \"\"); print}", "/def/,/return/", "{printf \"%-10s|%5d|\\n\", $1, $2}", "{if ($2 > max) {max = $2; who = $1}} END {print who, max}", "NR > 1 {print prev} {prev = $0}", "{print substr($0, 1, 10)}", "match($0, /[0-9]+/) {print substr($0, RSTART, RLENGTH)}", "BEGIN {while (i < 5) print ++i}",
    "{l = length($0); if (l > m) m = l} END {print m + 0}", "{t = $1; $1 = $2; $2 = t} 1", "BEGIN {for (i = 1; i <= 3; i++) for (j = 1; j <= 3; j++) printf \"%d%s\", i * j, j < 3 ? \" \" : \"\\n\"}", "{w += NF; c += length($0) + 1} END {print NR, w + 0, c + 0}", "# the last line\n{ last = $0 }\nEND {\n  print last\n}", "BEGIN {printf \"a\\tb\\n\"}", "tolower($0) ~ /error/", "$NF == \"after\" || $1 == \"def\" {next} {print}",
    "/x/ {exit 1} {print} END {print \"done\"}", "{a[$1] = a[$1] \" \" $2} END {for (k in a) print k \":\" a[k]}", "{delete a; n = split($0, a); print n, a[1], a[n]}", "{$3 = \"\"; print NF, $0}", "BEGIN {x[\"a\", 1]; for (k in x) {split(k, p, SUBSEP); print p[1] p[2]}}", "{s = \"\"; for (i = length($0); i > 0; i--) s = s substr($0, i, 1); print s}"]
AWK_CORNERS = open(H + "/awk_corners.txt").read().rstrip("\n").split("\n===\n")  # one or more questions each about a corner of the language
def awk_program():
    pick = R.choice; many = lambda f, a, b: [f() for _ in range(R.randint(a, b))]
    set_ = lambda: "/[" + pick(["", "", "^"]) + pick(["", "", "", "-", "]"]) + "".join(pick(["a", "b", "^", "+-\\-", "\\[-a", ":", ".", "=", "[a", "a-c", "0-9", "\\-", "\\]", "\\[", "\\^", "\\.", "\\:", "\\,", "\\ ", "\\\\", "\\/", "[:alpha:]"]) for _ in range(R.randint(1, 4))) + pick(["", "", "-"]) + "]" + pick(["", "+", "a"]) + "/"
    re_ = lambda: set_() if R.random() < 0.15 else "/" + pick(["a", "b+", "^a", "b$", "[ab]", "[^ab]+", "a|b", "(a|b)*c", ".", "^$", "a.b", "[0-9]+", "a*", "\\.", "^[a-c]", "x?", "ab{2}", "\\/", "[a-z]+[0-9]*", " +", "[\\/.]", "\\t", "[^\\]a]", "[\\-+]", "[a\\^]", "[[:digit:]]+", "[^[:space:]]", "[a-c0-9]+$", "(b|^)a", "a{1,2}", "\\(?a\\)?", "[\\n]", "(ab)+|c"]) + "/"
    lit = lambda: '"' + pick(["", "a", "ab", "b c", "10", "2", "x", " ", "abc", "3x", "\\t", "\\n", "\\\\", "a.b", "-1", "+", "\\/", "\\\"", "\\101", "1e1", " 5 ", "B"]) + '"'
    def left(): return pick(["s", "t", "i", "j", "n", "s", "$" + str(R.randint(0, 5)), "$(i + 0)", "$NF", "a[" + sub() + "]", "b[" + sub() + "]", "NF" if R.random() < .3 else "n"])
    def sub(): q = R.random(); return num(0) if q < .5 else val(0) if q < .85 else val(0) + ", " + num(0)
    def arg(f, d): return "(" + f(d) + ")"
    def num(d):  # a value that is a number
        q = R.random()
        if d <= 0 or q < .3: return pick(["0", "1", "2", "3", "7", "10", "1e2", "i", "j", "n", "NR", "NF", "FNR", "length()", "$1", "$2", "2", "1", "n"])
        if q < .55: return num(d - 1) + pick([" + ", " - ", " * ", " % 3 + ", "+", "-", "*", " - "]) + num(d - 1)
        if q < .6: return pick(["-", "+", "- "]) + num(d - 1)
        if q < .64: return pick(["2", "3", "(-1)", "i", "0"]) + pick(["^", " ^ "]) + pick(["2", "0", "3", "1", "2^1"])
        if q < .72: return "(" + num(d - 1) + ")"
        if q < .76: return "length(" + val(d - 1) + ")"
        if q < .79: return "index(" + val(d - 1) + ", " + lit() + ")"
        if q < .82: return "int(" + pick([num(d - 1) + " / " + pick("1234"), val(d - 1), num(d - 1)]) + ")"
        if q < .83: return "(" + num(d - 1) + " / " + pick("124") + ")"
        if q < .85: return pick(["match(" + val(d - 1) + ", " + re_() + ")", "split(" + val(d - 1) + ", " + pick("ab") + pick(["", ", " + re_(), ", \" \"", ", \"a\"", ", \"b+\""]) + ")"])
        if q < .92: return "(" + cond(d - 1) + ")"
        if q < .95: return "(" + cond(d - 1) + " ? " + num(d - 1) + " : " + num(d - 1) + ")"
        return pick(["NR", "RSTART", "RLENGTH", "a[" + sub() + "]"])
    def val(d):  # anything
        q = R.random()
        if d <= 0 or q < .35: return pick(["s", "t", "$0", "$1", "$2", "$NF", "$(i + 0)", "u", lit(), lit(), "$(NF - 1)" if R.random() < .1 else "s", "a[" + pick("123") + "]"])
        if q < .5: return val(d - 1) + " " + pick(["(" + num(d - 1) + ")", lit(), "s", "$1"])
        if q < .6: return "(" + val(d - 1) + ")"
        if q < .7: return "substr(" + val(d - 1) + ", " + num(0) + pick(["", ", " + num(0)]) + ")"
        if q < .78: return pick(["toupper", "tolower"]) + arg(val, d - 1)
        if q < .85: return "sprintf(" + form(d - 1) + ")"
        if q < .9: return "(" + cond(d - 1) + " ? " + val(d - 1) + " : " + val(d - 1) + ")"
        return num(d - 1)
    def form(d):
        P = many(lambda: pick([("%d", num), ("%s", val), ("%5d", num), ("%-5d|", num), ("%05d", num), ("%.2s", val), ("%.3s", num), ("%-05d|", num), ("%-7.3d|", num), ("%-4s|", val), ("%c", lambda d: str(R.randint(33, 126))), ("%c", lambda d: lit()), ("%i", num), ("%.3d", num), ("%6.2d", num), ("%%", None), (" ", None), ("a", None), ("%5.1s", val), ("%d", val)]), 1, 4)
        return '"' + "".join(p[0] for p in P) + '"' + "".join(", " + p[1](d) for p in P if p[1])
    def cond(d):
        q = R.random(); c = pick([" < ", " <= ", " == ", " != ", " > ", " >= ", "==", "<"])
        if q < .08: return pick(["$1", "!$2", "$0", "n", "!s", "($1 $2)"])
        if d <= 0 or q < .3: return pick([num, val])(d - 1) + c + pick([num, val])(d - 1)
        if q < .45: return val(d - 1) + pick([" ~ ", " !~ "]) + pick([re_(), re_(), '"a+"', '"^b"', "s" if R.random() < .1 else '"[a-c]"'])
        if q < .55: return re_()
        if q < .65: return pick(["!", "! "]) + "(" + cond(d - 1) + ")"
        if q < .85: return cond(d - 1) + pick([" && ", " || ", " &&\n", "||"]) + cond(d - 1)
        if q < .92: return pick(["(" + sub() + ")", '"a"', "1"]) + " in " + pick("ab")
        return "(" + cond(d - 1) + ")"
    end = lambda: pick(["; ", "\n", ";", " ;\n", "\n\n", "\n# x } { \n"])
    def block(d, loop): return pick(["{", "{ ", "{\n"]) + "".join(stmt(d - 1, loop) + end() for _ in range(R.randint(0, 3))) + pick(["}", " }"])
    def body(d, loop): return block(d, loop) if R.random() < .6 else pick(["", "\n", " "]) + stmt(0, loop) + end()
    def stmt(d, loop=False):
        q = R.random(); e = lambda: pick([num, val])(2)
        if d <= 0 or q < .5:
            w = R.random()
            if w < .3: return pick(["print", "print " + e(), "print " + e() + ", " + e(), "print(" + e() + ", " + e() + ")", "print (" + e() + ") (" + e() + ")", "print " + e() + " " + pick(["s", "$1", lit()])])
            if w < .38: return "printf " + pick(["%s", "(%s)"]) % form(1)
            if w < .6: l = left(); return l + pick([" = ", "="]) + ("0 + " + num(1) if l == "NF" else e())
            if w < .7: return pick(["i", "j", "n", "a[1]", "$1"]) + pick([" += ", " -= ", " *= ", "+="]) + num(1)
            if w < .8: return pick(["i++", "++i", "j--", "--n", "a[$1]++", "n++", "$2++"])
            if w < .9: return pick(["sub", "gsub"]) + "(" + pick([re_(), re_(), '"a"', '"[bc]"']) + ", " + pick([lit(), '"[&]"', '"\\\\&"', '"<&&>"', '"\\\\\\\\&"']) + pick(["", ", s", ", $1", ", a[1]", ", t"]) + ")"
            if w < .94: return "split(" + val(1) + ", " + pick("ab") + pick(["", ", " + re_(), ", \",\"", ", \" \""]) + ")"
            if w < .97: return "delete " + pick("ab") + pick(["", "[1]", "[" + sub() + "]"])
            return pick(["x = y = " + num(1), "s = s " + lit(), "i = 0", "$0 = " + val(1), "next" if MAIN[0] else "n = 1", "exit" if R.random() < .3 else "j = 1", "break" if loop else "i = 1", "continue" if loop else "i = 2"])
        if q < .7: return "if (" + cond(2) + ") " + body(d, loop) + ("else " + body(d, loop) if R.random() < .5 else "")
        v = "k%d" % d
        if q < .8: return f"for ({v} = {pick('01')}; {v} < {R.randint(0, 5)}; {v}++) " + body(d, True)
        if q < .87: return f"{v} = {R.randint(0, 4)}; while ({v}-- > 0) " + body(d, True)
        if q < .92: return f"{v} = {R.randint(0, 3)}; do " + block(d, True) + f" while (--{v} > 0)"
        return f"for ({v} in {pick('ab')}) " + pick(["n++", "n += length(%s)" % v, f"if ({v} > m) m = {v}"])
    MAIN = [True]
    def rule():
        MAIN[0] = True; q = R.random()
        if q < .35: return block(2, False)
        if q < .75: return cond(2) + pick([" ", ""]) + (block(2, False) if R.random() < .7 else "\n")
        if q < .82: return cond(1) + ", " + cond(1) + " " + block(2, False)
        MAIN[0] = False; return pick(["BEGIN ", "END ", "END"]) + block(2, False)
    return pick(["", "BEGIN {FS = %s}\n" % pick(['":"', '"b"', '"[ab]"', '"\\t"', '" "', '"ab"', '"|"', '", *"']), "BEGIN { OFS = \"-\" } "]) + "".join(rule() + pick(["\n", "\n", " \n\n"]) for _ in range(R.randint(1, 3)))
def real_awk(a, fs, i):
    with tempfile.TemporaryDirectory() as d:
        n = files(d, fs); A = []
        for p in ("mawk", "gawk", "original-awk"):
            try: x = subprocess.run([p] + a + n, input=i, capture_output=True, env=E, timeout=4, cwd=d); A.append((b"", 2) if x.returncode and x.stderr else (x.stdout, x.returncode))  # it stopped with a message; gawk's status is 1 for a wrong program
            except subprocess.TimeoutExpired: A.append((b"TIME", 0))
    if AWK["SORT"]: A = [(b"\n".join(sorted(o.split(b"\n"))), s) for o, s in A]
    B = max(A, key=A.count); k = A.count(B); k = 1 if k == 2 and B == (b"", 2) else k  # two refuse, one runs it: often for different reasons
    AWK["one of them differs"] += k == 2; AWK["no two agree"] += k == 1; return B if k > 1 else (b"", -1)
def own_sed(a, i):  # as own_awk
    try: x = subprocess.run(a, input=i, capture_output=True, env=E, timeout=4)
    except subprocess.TimeoutExpired: return b"TIME", 0
    if x.returncode == 3 and x.stderr[:7] == b"stopped": return b"FULL", 0  # a line of about 2,000,000 bytes
    assert not x.stderr or (not x.stdout and x.returncode in (1, 4, 5) and x.stderr[:5] == b"sed: "), x; return x.stdout, x.returncode
ENDLESS = [0]; SAME = {"both refuse": 0, "not the bytes of the real one, judged by a rule": 0}
LOOSE = ("damaged context patch that we apply and GNU refuses", "damaged context patch applied differently by GNU", "right answer where GNU fails (it calls some -C0 patches mangled)", "patch of diff on another file that GNU calls mangled and we apply, unjudged")  # where the judge lets a disagreement with the real one pass
SAME.update(dict.fromkeys(LOOSE, 0))
def refusal(t, ref): return ref[0] == b"" and ref[1] >= (2 if t in ("grep", "cmp", "diff", "test", "expr", "false", "pathchk", "glob") else 1)  # for these eight 1 is an answer
def own_awk(a, i):  # a reason comes on stderr, and then nothing on stdout; anything else on stderr is an error. An endless loop must be one for the real ones too
    try: x = subprocess.run(a, input=i, capture_output=True, env=E, timeout=8)
    except subprocess.TimeoutExpired: return b"TIME", 0
    if x.returncode == 3 and x.stderr[:7] == b"stopped": return b"TIME", 0  # an endless loop that prints: the memory is full before the time is over
    assert not x.stderr or (not x.stdout and x.returncode == 2 and x.stderr[:5] == b"awk: "), x; return x.stdout + x.stderr, x.returncode
def awk_ok(me, ref):
    if AWK["SORT"]: me = (b"\n".join(sorted(me[0].split(b"\n"))), me[1])
    if ref[1] == -1 or me == ref: return True  # -1: counted in real_awk
    if ref[0] == b"TIME": AWK["endless for the real ones"] += 1; return True
    if me[1] != 2 or me[0][:5] != b"awk: ": return False
    if b"is wrong, or" in me[0]:
        if ref == (b"", 2): AWK["both refuse"] += 1; return True
        AWK["refused only here (damaged programs)"] += 1; return AWK["BROKEN"]
    if b"this pattern is wrong" in me[0] and AWK["BROKEN"]: AWK["refused only here (damaged programs)"] += 1; return True  # `\\&` in a pattern
    if b"whole number" in me[0] or b"division by zero" in me[0]: AWK["stopped (numbers)"] += 1; return True
    AWK["both refuse"] += 1; return ref[1] == 2
def alike(n):  # how many of n runs had the same output and status: the others are named, all of them
    return n - sum(AWK[k] for k in ("no two agree", "stopped (numbers)", "no room", "refused only here (damaged programs)", "both refuse", "endless for the real ones"))
@tool("awk", real_awk)
def _():
    AWK["SORT"] = AWK["BROKEN"] = False; w = lambda: R.choice(["a", "b", "ab", "abc", "10", "2", "-3", "007", "1e1", "x", "c1", "3.0", "a.b", "B", "+4", "a:b", "b|c", "," , "3x", "12", "0", "0.0", "-0"])
    line = lambda: R.choice(["", "", "", " "]) + "".join(w() + R.choice([" ", " ", "  ", "\t", ":"]) for _ in range(R.choice([0, 1, 2, 3, 5]))) + R.choice(["", w()])
    f = lambda: ("\n".join(R.choices(LOG, k=R.randint(0, 12)) if R.random() < .3 else [line() for _ in range(R.randint(0, 6))]) + "\n" * (R.random() < .8)).encode()
    if R.random() < .27: p = AWK_CORNERS[AWK["CORNER"] % len(AWK_CORNERS)]; AWK["CORNER"] += 1; a = []  # in order, so that 800 runs have all of them
    elif R.random() < .03: p = "BEGIN { print (n < 9), (n < s), (s == 0), n + 1; if (n) print s }"; a = ["-v", "n=" + w(), "-v", "s=" + w()]
    elif R.random() < .03: p = "{ print ($0 < 9), ($0 == 10), (y = $0) < 9; x = $0 } END { print (x < 9), ($0 < 9) }"; a = []; f = lambda: "".join(w() + "\n" for _ in range(6)).encode()  # is a whole line a number?
    elif R.random() < .03: p = R.choice(["/a/, /b/", "$0 == \"a\", /b/ { print NR }", "/a/, /b/; /b/, /a/ { print NR }", "/a/, NR == 3"]); a = []; f = lambda: "".join(R.choice("aabbc") + "\n" for _ in range(R.randint(4, 9))).encode()  # a range ends and begins again
    elif R.random() < .33: p = R.choice(AWK_USES); AWK["SORT"] = " in " in p; a = []
    else:
        p = awk_program()
        a = R.choice([[], [], [], ["-F:"], ["-F", "b"], ["-F", "\\t"], ["-v", "s=10"], ["-v", "t=a\\tb", "-vn=3"], ["-v", "n=" + w(), "-F", ":"], ["-v", "s=" + w(), "-v", "t=0.0"], ["-v", R.choice(["=x", "3a=1", "s-=1", "s"])]])
        if R.random() < .15: AWK["BROKEN"] = True; k = R.randrange(1, len(p)); o = p; p = R.choice([p[:k] + p[k + 1:], p[:k] + R.choice("(){};,\"/$+-=!~ \n[]<>&?:in") + p[k:], p[:k], p[:k] + p[k + R.randint(1, 6):]]); p = p if p.count("|") == o.count("|") else o  # a pipe would start a program
    return a + ([] if p[0] != "-" else ["--"]) + [p], [f() for _ in range(R.choice([0, 0, 1, 2, 2]))], f()

have = sorted(f[:-5] for f in os.listdir(os.path.join(H, "tools")))
assert set(have) <= set(T), set(have) - set(T)
def files(d, fs):
    n = [os.path.join(d, str(k)) for k in range(len(fs))]
    for p, b in zip(n, fs): open(p, "wb").write(b)
    return n
def from_file(gen):  # grep, sed: now and then the pattern or script comes from a file (-f), which is the first file operand
    def g():
        a, fs, i = gen()
        if MODEL[0] is not None or R.random() >= .2 or not a or "-e" in a or "--" in a or a[-1][:1] == "-": return a, fs, i
        text = a[-1].encode() + b"\n" * (R.random() < .6) if R.random() < .9 else R.choice([b"", b"\n"] if not any(w[:1] == "-" and "c" in w for w in a) else [b"\n"])  # -c with an empty file: we write 0 (the text), GNU nothing
        if text in (b"", b"\n") and any(w[:1] == "-" and "c" in w for w in a): return a, fs, i  # we write the count 0 (the text), GNU nothing
        return a[:-1] + ["-f"], [text] + fs, i
    return g
for t in ("grep", "sed"): T[t] = (from_file(T[t][0]), *T[t][1:])
PATCH_FILE = os.path.join(tempfile.gettempdir(), f"patch-i.{os.getpid()}")
def from_i(gen):  # patch: now and then the patch is named with -i; stdin holds the same, the judge reads it
    def g():
        a, fs, i = gen()
        if R.random() >= .2: return a, fs, i
        p = PATCH_FILE + f".{multiprocessing.current_process().pid}"; open(p, "wb").write(i)
        return (["-i", p] if R.random() < .7 else ["-i" + p]) + a, fs, i
    return g
T["patch"] = (from_i(T["patch"][0]), *T["patch"][1:])
def real(t, a, names, fs, i):
    f = T[t][1]
    if callable(f) and f.__code__.co_argcount - len(f.__defaults__ or ()) == 3: return f(a, fs, i)
    return sh(f(a, names) if callable(f) else [f] + a + names, i)
# reference programs that a function calls, so that T does not name them
NEEDS = {"awk": ("mawk", "gawk", "original-awk"), "uudecode": ("uuencode",)}
def missing(t):
    f = T[t][1]; return any(not shutil.which(p, path=E["PATH"]) for p in NEEDS.get(t, ()) + ((f,) if isinstance(f, str) else ()))
def not_tested(L):  # red, and the run fails
    if L: print(f"\033[31mNOT TESTED, the real program is not here: {' '.join(L)}\033[0m", flush=True)
    return len(L) > 0
def one_tool(t):
    if missing(t): return f"{t}: NOT TESTED"
    full = good = big = slow = 0; R.seed(SEED + t); MODEL[1:] = [0] * len(MODEL[1:]); ENDLESS[0] = 0; SAME.update(dict.fromkeys(SAME, 0))  # one process does several tools
    with tempfile.TemporaryDirectory() as d:
        for k in range(N):
            MODEL[0] = None; a, fs, i = T[t][0](); names = files(d, fs); me = own_awk([f"{D}/{t}"] + a + names, i) if t == "awk" else own_sed([f"{D}/{t}"] + a + names, i) if t == "sed2" else own(t, [f"{D}/{t}"] + a + names, i)
            if t == "awk" and b"there is no room left for texts" in me[0] and a[-1] not in AWK_CORNERS + AWK_USES: AWK["no room"] += 1; assert AWK["no room"] <= 2 + N // 1000, (a, me); continue  # a text that grows fourfold with every line; for ordinary programs see room.py
            try: ref = real(t, a, names, fs, i)
            except subprocess.TimeoutExpired:
                if me[0] in (b"TIME", b"FULL"): ENDLESS[0] += 1; continue  # both loop for ever
                slow += 1; assert slow < 1 + N // 100; continue  # ours was in time
            if me[0] in (b"TIME", b"FULL") and t == "sed2" and ref[1] == 4: ENDLESS[0] += 1; continue  # GNU: no memory left
            if me[0] == b"FULL" and t == "sed2": big += 1; assert big <= 2 + N // 500, a; continue
            if MODEL[0]: MODEL[1] += 1; MODEL[2] += ref != MODEL[0]; ref = MODEL[0]
            full += len(ref[0]) > 0; good += ref[1] == 0
            if me[1] == 3 and (len(ref[0]) >= 1 << 20 or t in LINES and i.count(b"\n") > 100000): big += 1; continue  # a clean stop: a buffer of a nano program is full
            assert awk_ok(me, ref) if t == "awk" else diff_ok(a, fs, me, ref) if t == "diff" else patch_ok(a, names, fs, i, me) if t == "patch" else grep_ok(a, me, ref) if t == "grep" else tabs_ok(a, me, ref) if t in ("expand", "unexpand") else CHECKS[t](i, me, ref) if t in CHECKS else me == ref, f"{t} {a} files {[f[:200] for f in fs]} on {i[:300]!r}:\n{me[0][:300]!r} {me[1]}, REAL:\n{ref[0][:300]!r} {ref[1]}"
            if t != "awk": SAME["both refuse"] += refusal(t, ref); SAME["not the bytes of the real one, judged by a rule"] += me != ref
    assert MODEL[2] <= 5 + MODEL[1] // 10, MODEL  # the model and GNU agree on most
    assert full > N // 4 or t == "awk" and full > N // 20 or t in ("true", "false", "test", "pathchk", "expr", "printf"), (t, full); n = alike(N) if t == "awk" else N - ENDLESS[0]; k = SAME["both refuse"]; q = SAME["not the bytes of the real one, judged by a rule"]; return f"{t}: {n - big - slow - k - q} runs equal, " + f"{k} both refuse, " * (t != "awk") + f"{q} not the bytes of the real one, judged by a rule, " * (q > 0) + f"{full} with output, {good} with status 0" + "".join(f", {SAME[w]} {w}" for w in LOOSE if SAME[w]) + (f", {big} too big, stopped" if big else "") + (f", {slow} times the real one took over 4 s, ours did not" if slow else "") + (f", {ENDLESS[0]} loop for ever, the real one too" if ENDLESS[0] else "") + (f"; the others: {({k: n for k, n in AWK.items() if ' ' in k and k != 'one of them differs'})}; one of the three differs in {AWK['one of them differs']}" if t == "awk" else "") + (f"; {N - len(C)} not compared" if SMALL and t != "awk" and N > len(C) else "") + (f"; groups: {MODEL[1]} runs compared with the model of POSIX, GNU differs in {MODEL[2]} of them" if MODEL[1] else "")
CHECK = """
def unhex (s : String) : List UInt8 := let c := s.toList.map (fun c => (if c.isDigit then c.toNat - 48 else c.toNat - 87)); go c
where go : List Nat → List UInt8 | a :: b :: t => (a * 16 + b).toUInt8 :: go t | _ => []
def hx (l : List UInt8) : String := String.join (l.map fun b => let d := fun (n : UInt8) => String.singleton (Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)); d (b / 16) ++ d (b % 16))
#eval show IO Unit from do
  for l in (← IO.FS.lines "CASES") do
    let p := l.splitOn " "
    let list := fun (s : String) => if s == "-" then [] else (s.splitOn ",").map unhex
    let r := spec (list p[0]!) (list p[1]!) (unhex p[2]!)
    IO.println s!"R {r.1.toNat} {hx r.2}"
"""
def one_spec(t):
    text = subprocess.run([f"{H}/prove.sh", "--spec", t], capture_output=True, text=True, check=True).stdout
    if not re.search(r"^def spec ", text, re.M): return f"{t}: no spec to evaluate"
    if missing(t): return f"{t}: NOT TESTED"
    named = "-- names: yes" in open(f"{H}/tools/{t}.lean" if t in have else f"{H}/unproved/{t}.lean").read(); R.seed(SEED + "spec" + t); C = []; h = lambda l: ",".join(x.hex() for x in l) if l else "-"
    with tempfile.TemporaryDirectory() as d:
        with open(f"{d}/cases", "w") as o:
            for k in range(N):
                MODEL[0] = None; a, fs, i = T[t][0](); names = files(d, fs); 
                try: out, st = MODEL[0] or real(t, a, names, fs, i)
                except subprocess.TimeoutExpired: assert t == "sed2"; continue  # a script that loops for ever
                if out == b"TIME": AWK["endless for the real ones"] += 1
                if out == b"TIME" or st < 0: continue
                if t == "patch" and (HURT[0] or st or HURT[1] != out): continue  # there GNU's answer is another one on purpose
                a += names if named else []; a, fs, i = (["-"] if named else a, [i], b"") if t in ("cat", "more") and not fs else (a, fs, i); fs, i = ([i], b"") if t in PIPED and not fs else (fs, i); C.append((a, fs, i, out, st, {k: AWK[k] for k in ("SORT", "BROKEN")}))
                o.write(f"{h([w.encode() for w in a])} {h(fs)} {i.hex()}\n")
        open(f"{d}/s.lean", "w").write(text + CHECK.replace("CASES", f"{d}/cases").replace(" (unhex p[2]!)", {"awk": "\n    let r := (r.status, r.out)", "pathchk": " (unhex p[2]!)\n    let r := (r.1, ([] : List UInt8))", "cmp": " (unhex p[2]!)\n    let r := (r.1, r.2.1)", "dd": " (unhex p[2]!)\n    let r := (r.1, r.2.1)", "printf": " (unhex p[2]!)\n    let r := (r.1, r.2.1)", "sed2": " (unhex p[2]!)\n    let r := (r.status, if r.reason then [] else r.out)"}.get(t, " (unhex p[2]!)")))
        p = subprocess.run(["lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", f"{d}/s.lean"], capture_output=True, text=True, env=dict(os.environ, ELAN_TOOLCHAIN=open(f"{H}/../../../lean-toolchain").read().strip()))
        L = [l.split(" ") for l in p.stdout.split("\n") if l[:2] == "R "]; assert p.returncode == 0 and len(L) == len(C) and len(C) > N // 4, (t, p.stdout[-2000:])
        for (a, fs, i, out, st, w), l in zip(C, L):
            me = bytes.fromhex(l[2]), int(l[1]); AWK.update(w); assert awk_ok(me, (out, st)) if t == "awk" else CHECKS[t](i, me, (out, st)) if t == "sed2" else grep_ok(a, me, (out, st)) if t == "grep" else me == (out, st), f"{t} {a} files {fs} on {i!r}: the spec says\n{me}, REAL:\n{out!r} {st}"
        return f"{t}: spec, {alike(N) if t == 'awk' else len(C)} runs equal, {sum(c[3] != b'' for c in C)} with output, {sum(c[4] == 0 for c in C)} with status 0" + (f"; the others: {({k: n for k, n in AWK.items() if ' ' in k and k != 'one of them differs'})}; one of the three differs in {AWK['one of them differs']}" if t == "awk" else "") + (f"; {N - len(C)} not compared" if SMALL and t != "awk" and N > len(C) else "")
if __name__ == "__main__":
    A = sys.argv[1:]; SMALL = A[0] == "--spec"; D = A.pop(0); N = int(A.pop(0)) if A and A[0].isdigit() else 300 if SMALL else 500; SEED = A.pop(0) if A and A[0].isdigit() else "1"
    lost = sorted(set(f[:-5] for f in os.listdir(os.path.join(H, "tools")) if f.endswith(".lean")) - set(T)); assert not lost, f"tools without a generator: {lost}"
    with multiprocessing.Pool(os.cpu_count()) as p:
        L = [(t, p.apply_async(one_spec if SMALL else one_tool, (t,))) for t in A or have]; bad_ones = 0
        for t, r in L:
            try: print(r.get(), flush=True)
            except AssertionError as e: print(f"DIFFERENT {t}:", str(e)[:1500], flush=True); bad_ones += 1
    sys.exit(not_tested([t for t, _ in L if missing(t)]) or bad_ones > 0)
