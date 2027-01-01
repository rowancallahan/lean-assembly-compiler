#!/usr/bin/env python3
"""check.py OUT: the tools in OUT (made by Testing/programs/cli/build.sh, branch keep_round1_tools) against the real ones
of this machine, POSIXLY_CORRECT=1 LC_ALL=C. Compared: exit status, stdout, and whether anything is on stderr.
Prints every case that differs, as a command. /dev/full and a closed stdout are among the cases."""
import base64, os, re, shutil, subprocess, sys, tempfile

out = os.path.abspath(sys.argv[1])
ENV = {"POSIXLY_CORRECT": "1", "LC_ALL": "C", "PATH": "/usr/bin:/bin", "TZ": "UTC0"}
FILES = {"a": b"b\na\nc\n", "b": b"b\nx\nc\n", "e": b"", "n": b"x\ny", "z": b"a\0b\n", "t": b"a\tb\n        c\n",
         "-x": b"dash\n", "j1": b"1 a\n2 b\n", "j2": b"1 c\n3 d\n", "big": b"x" * (1 << 20)}

# (tool, arguments, stdin). A "|>" argument: what stands after it is a shell redirection.
C = []
def c(tool, *args, i=b""): C.append((tool, list(args), i))

# every tool: a wrong option, a missing file, a directory as a file, a full disk
for t in "cat cksum cut expand fold grep head nl od sed sort strings tail tr uniq wc unexpand tsort paste comm cmp join diff dd tee basename dirname test expr printf echo cal asa uuencode uudecode iconv more patch pathchk true false awk gettext ngettext".split():
    c(t, "-Z")
    c(t)
    c(t, "--help")
    c(t, "--nosuchoption")
for t in "cat cksum expand fold nl od sort strings tail head uniq wc unexpand tsort uudecode more".split():
    c(t, "nofile")
    c(t, "d")
    c(t, "--", "a")
    c(t, "-", i=b"q\n")
for t in "cat cksum expand sort wc head tail od nl fold strings".split():
    c(t, "a", "nofile", "b")
    c(t, "a", "b")
    c(t, "a", "|>", ">/dev/full")
    c(t, "a", "|>", ">&-")
    c(t, i=b"no newline")
    c(t, "z")
    c(t, "big")
    c(t, "--", "-x")
c("echo", "a", "|>", ">/dev/full"); c("true", "|>", ">&-"); c("printf", "x", "|>", ">/dev/full"); c("basename", "a", "|>", ">/dev/full")

c("grep", "a", "a"); c("grep", "q", "a"); c("grep", "a", "nofile"); c("grep", "-q", "a", "nofile", "a"); c("grep", "-q", "a", "a", "nofile")
c("grep", "a", "a", "nofile"); c("grep", "-s", "a", "nofile"); c("grep", "-s", "a", "nofile", "a"); c("grep", "-c", "a", "a", "nofile"); c("grep", "-l", "a", "a", "nofile")
c("grep", "(", "a"); c("grep", "-E", "(", "a"); c("grep", "[", "a"); c("grep", "\\", "a"); c("grep", "-f", "a", "a"); c("grep", "-E", "-F", "a", "a"); c("grep", "-e"); c("grep", "", "e")
c("grep", "a\nb", "a"); c("grep", "a", "d"); c("grep", "a", "a", "-c"); c("grep", "-c", "-l", "a", "a"); c("grep", "-x", "", i=b"\n"); c("grep", "-e", "a", "-e", "b", "a")
c("sed", "p", "nofile", "a"); c("sed", "-n", "p", "a", "nofile"); c("sed", "k", "a"); c("sed", "s/a/b", "a"); c("sed", "s/\\(a/b/", "a"); c("sed", "p", "n"); c("sed", "-f", "a"); c("sed", "-n"); c("sed", "", "a")
c("sed", "q", "a", "b"); c("sed", "$p", "a", "e"); c("sed", "w out", "a"); c("sed", "1,2y/ab/cd/", "a")
for o in (["-n"], ["-n", "x"], ["-n", "-1"], ["-n", "0"], ["-n", ""], ["-n", "+2"], ["-n", "99999999999999999999"], ["-c", "2"], ["-2"], ["-n2"], ["-n", "1", "-c", "1"], ["-q"], ["-n", " 1"], ["-n", "1k"]):
    c("head", *o, "a"); c("tail", *o, "a")
c("head", "a", "b", "-n", "1"); c("tail", "a", "b"); c("tail", "-f", "a", "|>", "</dev/null")
c("wc", "-l", "a", "b"); c("wc", "-c", "-m", "a"); c("wc", "a"); c("wc", "-lw", "a"); c("wc", "-L", "a")
c("sort", "-c", "a"); c("sort", "-C", "a"); c("sort", "-m", "a", "b"); c("sort", "-n", i=b"2\n10\n"); c("sort", "-k", "1", "a"); c("sort", "-o", "o", "a"); c("sort", "-t", ":", "a"); c("sort", "-b", "-d", "-f", "-i", "a"); c("sort", "n"); c("sort", "a", "d")
c("uniq", "a", "o"); c("uniq", "-f", "1", i=b"1 a\n2 a\n"); c("uniq", "-s", "1", i=b"xa\nya\n"); c("uniq", "-cd", i=b"a\na\n"); c("uniq", "-d", "-u", i=b"a\n"); c("uniq", i=b"a\na")
c("cmp", "a", "b"); c("cmp", "a", "a"); c("cmp", "a", "nofile"); c("cmp", "-s", "a", "nofile"); c("cmp", "a", "d"); c("cmp", "-l", "a", "b"); c("cmp", "-l", "-s", "a", "b"); c("cmp", "e", "a"); c("cmp", "a"); c("cmp", "a", "b", "b"); c("cmp", "-", "a", i=b"b\n"); c("cmp", "-s", "e", "a"); c("cmp", "-s", "a", "b", "|>", ">&-")
c("comm", "a", "nofile"); c("comm", "a"); c("comm", "a", "b", "b"); c("comm", "a", "b"); c("comm", "-", "-", i=b"a\n"); c("comm", "-4", "a", "b"); c("comm", "-123", "a", "b"); c("comm", "a", "d")
c("diff", "a", "a"); c("diff", "a", "b"); c("diff", "a", "nofile"); c("diff", "-q", "a", "b"); c("diff", "a", "d"); c("diff", "-c", "a", "b"); c("diff", "-e", "a", "b"); c("diff", "-b", "a", "b"); c("diff", "-r", "d", "d"); c("diff", "z", "a"); c("diff", "n", "a"); c("diff", "-C", "1", "a", "b"); c("diff", "a"); c("diff", "-", "a", i=b"b\na\nc\n")
c("join", "j1", "j2"); c("join", "j1", "nofile"); c("join", "-a", "2", "j1", "j2"); c("join", "-o", "1.1", "j1", "j2"); c("join", "-e", "-", "j1", "j2"); c("join", "-1", "1", "j1", "j2"); c("join", "-a", "3", "j1", "j2"); c("join", "-v", "1", "-v", "2", "j1", "j2"); c("join", "-t", "", "j1", "j2"); c("join", "-t", "ab", "j1", "j2"); c("join", "j1")
c("paste", "a", "b", "a"); c("paste", "a"); c("paste", "a", "nofile"); c("paste", "-s", "a"); c("paste", "-d", "", "a", "b"); c("paste", "-d", "\\", "a", "b"); c("paste", "-", "-", i=b"1\n2\n"); c("paste", "a", "b", "n"); c("paste", "-d", ":;", "a", "-", "b", "-", i=b"1\n2\n3\n"); c("paste", "-s", "nofile", "a")
c("cut", "-b", "0", "a"); c("cut", "-b", "2-1", "a"); c("cut", "-b", "", "a"); c("cut", "-b", "1", "-c", "1", "a"); c("cut", "-b", "1", "a", "b"); c("cut", "-b", "1", "nofile"); c("cut", "-b", "1", "-n", "a"); c("cut", "-d", "ab", "-f", "1", "a"); c("cut", "-s", "-b", "1", "a"); c("cut", "-b", "1-", "n"); c("cut", "-f", "1,,2", "a"); c("cut", "-b", "-", "a")
c("tr", "a", i=b"a\n"); c("tr", "a", "", i=b"a\n"); c("tr", "z-a", "b", i=b"a"); c("tr", "[:nope:]", "b", i=b"a"); c("tr", "-d", "a", "b", i=b"ab"); c("tr", "a", "b", "c", i=b"a"); c("tr", "[a*]", "b", i=b"a"); c("tr", "ab", "[c*]", i=b"ab"); c("tr", "[=a=]", "b", i=b"a"); c("tr", "-C", "a", "b", i=b"ac"); c("tr", "-d", "[:upper:]", i=b"aB"); c("tr", "-ds", "a", "b", i=b"aabb"); c("tr", "-s", "a", i=b"aa")
c("basename"); c("basename", "a", "b", "c"); c("basename", ""); c("basename", "//"); c("basename", "--", "-x"); c("basename", "-x"); c("dirname"); c("dirname", "a", "b"); c("dirname", ""); c("dirname", "--", "-x/y"); c("dirname", "//a//")
for a in ([], [""], ["x"], ["-n"], ["1", "=", "1"], ["1", "-eq", "x"], ["x", "-eq", "x"], ["1", "-zz", "2"], ["("], ["!", ""], ["-z"], ["-z", "", "x"], ["-e", "a"], ["-f", "a"], ["-d", "d"], ["-r", "a"], ["-s", "e"], ["a", "-a", "b"], ["1", "=", "1", "-a", "2"], ["99999999999999999999", "-gt", "1"], [" 1 ", "-eq", "1"], ["-1", "-lt", "0"], ["=", "=", "="]):
    c("test", *a)
for a in (["a", "<", "b"], ["b", "<", "a"], ["a", "<", "a"], ["ab", ">", "a"], ["", "<", "a"], ["B", "<", "a"], ["!", "a", ">", "b"], ["-2", "<", "-1"]):
    c("test", *a)
for b in (b"YWJjY\nWJj\n", b"YW Jj\n", b"YWJj\n\nZA==\n"):
    c("uudecode", i=b"begin-base64 644 -\n" + b + b"====\n")
for a in ([], ["1"], ["0"], [""], ["a"], ["1", "+"], ["1", "+", "a"], ["1", "/", "0"], ["1", "%", "0"], ["abc", ":", "a.*"], ["1", "+", "2", "+", "3"], ["9223372036854775807", "+", "1"], ["1099511627776", "+", "1"], ["0", "|", "0"], ["1", "&", "0"], ["--", "1"], ["-1", "+", "1"], ["a", "<", "b"], ["(", "1", ")"], ["01", "=", "1"]):
    c("expr", *a)
for a in (("abc", ":", "a.*"), ("abc", ":", "\\(a.\\)"), ("abc", ":", "x"), ("abc", ":", "\\(x\\)"), ("a1", ":", "[a-z]*\\([0-9]\\)"), ("1", "+", "1", ":", "2"), ("11a", ":", "[0-9]\\(1*\\)\\{1,2\\}a"), ("x", ":", "\\(")):
    c("expr", *a)
for a in ([], ["%d\n", "x"], ["%d\n", "1x"], ["%d\n", ""], ["%d\n"], ["%s %s\n", "a"], ["%z"], ["%"], ["a\\"], ["%d", "010"], ["%d", "0x10"], ["%d", "-1"], ["%d", "'a"], ["%5s", "a"], ["%x", "1"], ["%b", "a\\n"], ["ok %d", "1", "z"], ["\\101\\c"], ["--", "-x"], ["-x"], ["%d", "99999999999999999999"]):
    c("printf", *a)
for a in (["-n", "a"], ["a\\nb"], ["-e", "a"], ["--"]): c("echo", *a)
c("cal", "13", "2026"); c("cal", "0", "2026"); c("cal", "1", "10000"); c("cal", "1", "0"); c("cal", "x", "2026"); c("cal", "2026"); c("cal", "9", "1752"); c("cal", "1", "2026", "3")
c("fold", "-w", "0", i=b"ab\n"); c("fold", "-w", "x", i=b"a"); c("fold", "-w", "1", "-b", "t")
c("expand", "-t", "0", "t"); c("expand", "-t", "4,8", "t"); c("expand", "-t", "x", "t"); c("unexpand", "-t", "0", "t"); c("unexpand", "-a", "-t", "2,4", "t")
c("nl", "-b", "x", "a"); c("nl", "-w", "0", "a"); c("nl", "-n", "rz", "a"); c("nl", "-p", "-f", "a", "a"); c("nl", "-i", "x", "a")
c("od", "a"); c("od", "-j", "1", "a"); c("od", "-N", "1", "a"); c("od", "-t", "x2", "-t", "c", "a"); c("od", "-A", "q", "a"); c("od", "-t", "q", "a"); c("od", "a", "+1")
c("strings", "-n", "0", "a"); c("strings", "-t", "x", "a"); c("strings", "-n", "x", "a")
c("tee", "o", i=b"x\n"); c("tee", i=b"x\n"); c("tee", "|>", ">/dev/full")
c("dd", "if=a"); c("dd", "of=o"); c("dd", "bs=0"); c("dd", "bs=x"); c("dd", "count=1", "bs=1", i=b"ab"); c("dd", "ibs=1", i=b"ab"); c("dd", "conv=nope"); c("dd", "nope=1")
c("tsort", i=b"a b c"); c("tsort", i=b"a b b a"); c("tsort", "a", "b")
c("grep", "-f", "a", "a"); c("sed", "-f", "nofile", "a"); c("uuencode", "a", "name"); c("uuencode", "nofile", "name", i=b""); c("uudecode", i=b"garbage\n"); c("uudecode", i=b"begin 644 x\n")
c("pathchk", "a"); c("pathchk", ""); c("pathchk", "-p", "a*"); c("pathchk", "-P", ""); c("pathchk", "-P", "--", "-x"); c("pathchk", "a" * 300); c("pathchk", "a/b"); c("pathchk", "-p", "a" * 15)
c("iconv", "-f", "LATIN1", "-t", "UTF-8", "nofile"); c("iconv", "-f", "NOPE", "-t", "UTF-8"); c("iconv", "-l"); c("iconv", "-f", "LATIN1", "-t", "UTF-8", "a"); c("iconv", "-c", "-f", "LATIN1", "-t", "UTF-8", i=b"a")
c("awk", "{print}", "nofile"); c("awk", "BEGIN{exit 3}"); c("awk", "{", "a"); c("awk", "BEGIN{print 1/0}"); c("awk", "-f", "a"); c("awk", "BEGIN{print 1.5}"); c("awk", "{print}", "a", "nofile")
c("patch", "nofile", i=b""); c("patch", "a", i=b"garbage\n")

# stdin that cannot be read: a directory, or closed; and odd but readable files
for t in "cat cksum expand fold head nl od sort strings tail tr1 uniq wc unexpand tsort".split():
    if t != "tr1":
        c(t, "|>", "<d"); c(t, "|>", "<&-")
for t in "grep sed".split():
    c(t, "p", "|>", "<d"); c(t, "p", "|>", "<&-")
c("cat", "/dev/null"); c("cat", "/proc/version"); c("cmp", "/dev/null", "e"); c("wc", "-c", "|>", "</dev/null")

# lines of the issue sheets (tools/NAME.md) that the launcher does
c("true", "|>", ">&-"); c("true", *(["x"] * 300)); c("false", *(["x"] * 300)); c("true", "--", "-x"); c("false", "--help")
c("cat", "-u", "a"); c("cat", "-u", "--", "-x"); c("cat", "-uu", "a"); c("cat", "nofile", "a"); c("cat", "--", "a", "b"); c("cat", "-", "a", "-", i=b"q\n")
c("tail", "-f", i=b"q\nr\n"); c("tail", "-n", "1", "a"); c("tail", i=b"", *["|>", "<&-"])
for t in "cut fold expand unexpand nl uniq tsort strings sort tee".split(): c(t, *(["-b", "1"] if t == "cut" else []), "|>", "<&-")
c("cmp", "-l", "a", "b"); c("cmp", "-l", "a", "e"); c("cmp", "e", "a"); c("cmp", "-l", "-s", "a", "b"); c("cmp", "a", "-", "|>", "<&-"); c("tsort", "--", "a"); c("tsort", "a"); c("cut", "-b", "1", "a"); c("basename"); c("dirname")
for t in "fold expand unexpand nl uniq strings sort".split(): c(t, "a")
c("expand", "-t", "5000", "t"); c("expand", "-t", "2,4", "t"); c("unexpand", "-t", "2 4", "t")
for o in ("-c", "-C", "-n", "-f", "-d", "-i", "-b", "-m", "-cu"): c("sort", o, "a"); c("sort", o, "n")
c("sort", "-c", "a", "b")
for k in (["-k", "2"], ["-k2,2n"], ["-t", ":", "-k2"], ["-k", "1.2,1.3"], ["-k0"], ["-t", "ab"]): c("sort", *k, "n")
c("nl", "-h", "a", "-b", "a", i=b"\\\\:\\\\:\\\\:\nh\n\\\\:\\\\:\nb\n"); c("nl", "-n", "rz", "-w", "3", "a"); c("nl", "-l", "2", "-b", "a", i=b"\n\n\n\n"); c("nl", "-d", "ab", i=b"x\nabab\ny\n")
c("join", "-a", "1", "-a", "2", "j1", "j2"); c("join", "-1", "2", "-2", "2", "j1", "j2"); c("join", "-a", "2", "-o", "0,1.2,2.2", "-e", "E", "j1", "j2")
c("dd", "if=a"); c("dd", "if=nofile"); c("dd", "if=a", "bs=1", "skip=2"); c("dd", "if=nofile", "if=a")
c("basename", "--", "a/b"); c("dirname", "--", "a/b"); c("echo", "--", "a")

# found by suites.py (toybox's and busybox's tests), not seen by the cases above
c("awk", "function f(a) { return a \"!\" } { print f($0) }", i=b"q\n")
c("awk", "BEGIN { RS = \":\" } { print NR, $0 }", i=b"p:q")
c("awk", "BEGIN { RS = \"\" } { print NR, NF }", i=b"k l\n\nm\n")
c("awk", "{ getline next_one; print next_one, $0 }", i=b"u\nv\n")
c("awk", "BEGIN { print ARGC, ARGV[1] }", "a")
c("awk", "{ print; nextfile }", "a", "b")
c("awk", "{ print sqrt($1) }", i=b"49\n")
c("awk", "BEGIN { print int(1000 * atan2(1, 1)) }")
c("awk", "BEGIN { srand(7); print srand(9) }")
c("awk", "BEGIN { print \"only\" }", "nofile")
c("awk", "BEGIN { printf \"%.2f\\n\", \"2.5\" }")
c("sed", "N;P;D", i=b"1\n2\n3\n")
c("sed", "$!n;p", i=b"1\n2\n3\n")
c("sed", "-n", "l", i=b"t\tq\\\n")
for t in ("a\\", "i\\", "c\\"): c("sed", "-e", t, "-e", "word", i=b"q\n")
c("sed", "\\,x,s,,y,", i=b"axb\n")
c("sed", "s x y ", i=b"axa\n")
c("sed", "s9a9b9", i=b"banana\n")
c("sed", "s+a\\++b+", i=b"a+aa\n")
c("sed", "/o/s//0/g", i=b"foo\n")
c("grep", "\\(ab\\)-\\1", i=b"ab-ab\nab-ba\n")
c("uudecode", "-o", "-", i=b"begin 644 f\n#86)C\n`\nend\n")
c("nl", "-b", "pz$", i=b"fizz\nbuzz\nfuse\n")
c("nl", "-v", "-3", i=b"m\nn\n")

# Most tools here read stdin only. The cases above that give such a tool one file are run a second way, with the file's
# bytes on stdin, so that the options are tested and not only the missing file operand.
STDIN_ONLY = "cksum cut dd expand fold head nl od sort strings tail uniq wc unexpand tsort tee iconv".split()
for tool, args, i in list(C):
    k = args.index("|>") if "|>" in args else len(args)
    if tool in STDIN_ONLY and not i and k and args[k - 1] in FILES and args[k - 1] not in ("big", "-x") and not (k > 1 and args[k - 2] in FILES):
        C.append((tool, args[:k - 1] + args[k:], FILES[args[k - 1]]))

def run(cmd, i, d):
    redirect = ""
    if "|>" in cmd:
        k = cmd.index("|>"); cmd, redirect = cmd[:k], cmd[k + 1]
    try:
        p = subprocess.run(["bash", "-c", 'exec "$0" "$@" ' + redirect, *cmd], input=i, capture_output=True, cwd=d, env=ENV, timeout=20)
    except subprocess.TimeoutExpired:
        return ("timeout", b"", False)
    return (p.returncode, p.stdout, bool(p.stderr))

def fresh():
    d = tempfile.mkdtemp()
    for n, b in FILES.items():
        open(os.path.join(d, n), "wb").write(b)
    os.mkdir(os.path.join(d, "d"))
    return d

def show(tool, args, i):
    q = lambda s: "'" + s.replace("'", "'\\''") + "'" if not s or any(ch in s for ch in " \\'\"()*$<>|&;!\n[]") else s
    if "|>" in args:
        k = args.index("|>"); s = " ".join([tool] + [q(a) for a in args[:k]] + [args[k + 1]])
    else:
        s = " ".join([tool] + [q(a) for a in args])
    s = s.replace("a" * 300, "<300 a>")
    s = (f"printf {q(i.decode('latin1'))} | " if i else "") + s
    return s.replace("\n", "\\n").replace("\t", "\\t").replace("\0", "\\0")

# Differences that are not open, each a regular expression for the whole command as it is printed. SYSTEM: waits for an
# operating system (files to write or to look at, time, terminal); the sheets mark such lines with SYSTEM. TEXT: we do what the
# standard says and the real one does not; the sheet quotes the sentence
SYSTEM = [r"sort -o .*", r".*\| sort -o .*", r"(.*\| )?tee [^-|>].*", r"dd of=.*", r"test -[efdrs] .*", r"(.*\| )?cal( -Z)?", r"diff -r .*", r"sed 'w out' .*"]
# nl: "<empty> When line numbers are suppressed for a portion of the page; the <separator> is also suppressed" (GNU writes
# blanks), and "Line numbering shall be reset at the start of each logical page" (GNU also resets at body and footer). A case
# counts here if ours writes what nlmodel.py, the model of the text, writes
MODEL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../programs/cli/nlmodel.py")
# test: "s1 > s2: True if s1 collates after s2". GNU's /usr/bin/test has neither < nor >; ours must answer as bash's test
def by_the_text(tool, args, i, ours):
    # more, not to a terminal: "all input files shall be copied to standard output in their entirety, without modification";
    # util-linux writes a heading for each file
    if tool == "more" and args in (["a"], ["a", "b"]):
        return ours == (0, b"".join(FILES[a] for a in args))
    # iconv -l: "shall be written to standard output in an unspecified format"; we have two codesets
    if tool == "iconv" and args == ["-l"]:
        return ours == (0, b"LATIN1\nUTF-8\n")
    # uudecode: characters outside the base64 table are ignored; GNU (sharutils) gives up on blanks and empty lines
    if tool == "uudecode" and not args and i.startswith(b"begin-base64 "):
        body = i.split(b"\n", 1)[1].split(b"====\n")[0]
        return ours == (0, base64.b64decode(re.sub(rb"[^A-Za-z0-9+/=]", b"", body), validate=True))
    if tool == "test" and ("<" in args or ">" in args):
        return ours == (subprocess.run(["/bin/bash", "-c", 'test "$@"', "bash", *args], env=ENV, timeout=20).returncode, b"")
    if tool != "nl" or not i or "|>" in args:      # the model reads stdin: only cases that give it
        return False
    m = subprocess.run([sys.executable, MODEL, *args], input=i, capture_output=True, env=ENV, timeout=20)
    return m.returncode == 0 and (m.returncode, m.stdout) == ours      # a refusal of both is no "by the text"

assert os.path.isfile(os.path.join(out, "nanobox"))
total, differ = 0, []
for tool, args, i in C:
    if not os.path.exists(os.path.join(out, tool)):
        print(f"not built: {tool}", file=sys.stderr); sys.exit(1)
    real = shutil.which(tool, path=ENV["PATH"])
    if real is None:
        continue
    total += 1
    res = []
    for prog in (os.path.join(out, tool), real):
        d = fresh()
        res.append(run([prog] + args, i, d))
        shutil.rmtree(d)
    (a, ao, ae), (b, bo, be) = res
    what = []
    if a != b: what.append(f"status ours {a}, real {b}")
    if ao != bo: what.append(f"stdout ours {ao[:40]!r}{'..' if len(ao) > 40 else ''}, real {bo[:40]!r}{'..' if len(bo) > 40 else ''}")
    if be and not ae and b != 0: what.append("real says why on stderr, ours is silent")
    if a != b or ao != bo:
        differ.append((tool, show(tool, args, i), "; ".join(what), by_the_text(tool, args, i, (a, ao))))
count = {"open": 0, "SYSTEM": 0, "TEXT": 0}
for t, cmd, what, text in differ:
    mark = "TEXT" if text else "SYSTEM" if any(re.fullmatch(p, cmd) for p in SYSTEM) else "open"
    count[mark] += 1
    print(f"{t}\t{cmd}\t{what}" + (f"\t{mark}" if mark != "open" else ""))
print(f"{total} cases compared, {len(differ)} differ in status or stdout: {count['open']} open, {count['SYSTEM']} wait for the OS, {count['TEXT']} by the text of the standard", file=sys.stderr)
