# SPDX-License-Identifier: GPL-2.0-only
"""The commands of test.py, without the leading `busybox`. The words that are names of IN are files in the volume; `<x` at the end: standard input is x, a text space; {N}: a file that is not there; {X}: a block without a right.
A word cannot hold a space (the sandbox splits the line at spaces)."""
import bz2, gzip, io, lzma, tarfile, zipfile
TEXT = b"pear 3 green\napple 10 red\nbanana 2 yellow\napple 10 red\ncherry 25 red\n\nfig 7 purple\n\ttab line\nthe quick brown fox jumps over the lazy dog\n"
def _tar():
    b = io.BytesIO()
    with tarfile.open(fileobj=b, mode="w", format=tarfile.USTAR_FORMAT) as t:
        for name, data in (("one", b"first\n"), ("two", b"second file\n" * 30)):
            i = tarfile.TarInfo(name); i.size = len(data); t.addfile(i, io.BytesIO(data))
    return b.getvalue()
def _zip():
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w", zipfile.ZIP_DEFLATED) as z: z.writestr(zipfile.ZipInfo("one"), b"first\n" * 40)
    return b.getvalue()
def _cpio():
    def one(name, data, ino):
        h = "070701" + "".join(f"{v:08x}" for v in (ino, 0o100644, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name) + 1, 0))
        head = h.encode() + name.encode() + b"\0"; head += b"\0" * (-len(head) % 4); return head + data + b"\0" * (-len(data) % 4)
    return one("one", b"first\n", 1) + one("TRAILER!!!", b"", 0)
PACKED = b"compressed text\nsecond line\n" * 20
IN = {
    "t": TEXT,
    "u": b"pear 3 green\napple 11 red\nbanana 2 yellow\ncherry 25 red\nfig 7 purple\nkiwi 1 brown\nthe quick brown fox jumps over the lazy dog\n",
    "e": b"",
    "n": b"one two\nthree four\nlast line has no end",
    "h": "gr\u00fc\u00df dich\ncaf\u00e9 \u2603 snow\n".encode() + b"\xff\xfe\x80 raw\x01\x7f\r\n",
    "l": b"x" * 1500 + b" end\n" + b"ab " * 300 + b"\n",
    "a": b"apple\nbanana\ncherry\nfig\npear\n",
    "c": b"banana\ncherry\ngrape\npear\nzoo\n",
    "d": b"5\n100\n-3\n42\n7\n7\n1048576\n",
    "q": b"a b\nb c\nc d\na d\n",
    "gz": gzip.compress(PACKED, mtime=0), "gzbad": gzip.compress(PACKED, mtime=0)[:30],
    "bz": bz2.compress(PACKED), "xz": lzma.compress(PACKED, check=lzma.CHECK_CRC32), "lz": lzma.compress(PACKED, format=lzma.FORMAT_ALONE),
    "tar": _tar(), "zip": _zip(), "cpio": _cpio(),
    "p1": b"--- a\n+++ b\n@@ -1,5 +1,5 @@\n-apple\n+apricot\n banana\n cherry\n fig\n pear\n",
    "p2": b"--- a\n+++ b\n@@ -1,3 +1,3 @@\n nothing\n-like\n+this\n here\n",
    "bc1": b"2+3*4\nscale=20; 1/7\n2^200\nfor(i=0;i<5;i++) i\ndefine f(n){if(n<2) return n; return f(n-1)+f(n-2)}\nf(15)\nquit\n",
    "bc2": b"s(1)\nl(100)\n4*a(1)\nquit\n",
    "bc3": b"1/0\n)\nprint \"done\\n\"\n",
    "dc1": b"10 20 * p\n4 k 22 7 / p\n[hello]p\n2 3^p\n",
    "ed1": b"a\nalpha\nbeta\ngamma\n.\n2d\n,p\ns/a/A/g\n,p\nq\nq\n", "ed2": b"r nothere\n5p\nzz\nq\n",
    "s1": b"a='3 1 2'; s=0; for x in $a; do s=$((s+x)); done; echo sum $s\nf(){ local n=$1; if [ $n -lt 2 ]; then echo $n; return; fi; echo $((n*n)); }; f 7\nprintf '%s|' $a; echo\ncase hello in h*) echo h;; esac\nv=abc.tar.gz; echo ${v%%.*} ${v##*.} ${#v}\nwhile read -r w _; do echo \"<$w>\"; done <<END\nx y\nz\nEND\nset -- p q r; shift; echo $# $*\n",
    "s2": b"echo $(echo sub)\necho after $?\n",
    "s3": b"echo a | { read x; echo $x; }\necho after $?\n",
    "s4": b"cat t\necho after $?\nsort a\necho after $?\n",
    "s5": b"echo one\nexit 3\n",
}
def filt(tool, opts, hostile=None):
    """opts on the plain text; the first (or `hostile`) on odd input, a file that is not there, a forbidden block and standard input"""
    o = hostile if hostile is not None else opts[0]; o = o + " " if o else ""
    return [f"{tool} {x} t" if x else f"{tool} t" for x in opts] + [f"{tool} {o}{x}" for x in ("e", "n", "h", "l", "{N}", "{X}", "<t")]
def each(tool, *a): return [f"{tool} {x}" if x else tool for x in a]
CASES = {
    "sed": filt("sed", ["s/apple/kiwi/g", "-n /red/p", "$d", "2,4!s/^./>/", "-E s/([a-z]+)\\x20([0-9]+)/\\2\\x20\\1/", "y/abc/ABC/", "=", "-n $=", "1!G;h;$!d"], "s/e/E/g") + each("sed", "s/\\(.\\)\\1/<&>/g t", "2ru t", "-z s/\\n/,/g t", "-i s/a/b/ t", "w/block/0 t"),
    "grep": filt("grep", ["red", "-n red", "-c e", "-v red", "-i APPLE", "-w the", "-o [a-z]*r", "-E ^(fig|pear)", "-F a.e", "-x fig\\x207\\x20purple", "-m1 -H e"], "-a e") + each("grep", "zebra t", "-l red t u", "-h red t u", "-q red t", "-b -a . h", "-f a t", "( t", "-r apple ."),
    "egrep": filt("egrep", ["(fig|pear)"]), "fgrep": filt("fgrep", ["a.e"]),
    "awk": ["awk {print$2} t", "awk {s+=$2}END{print(s)} t", "awk -F: {print(NF,length($0))} t", "awk /red/{c[$1]++}END{print(c[\"apple\"])} t", "awk NR%2{printf(\"%-8s|%5.1f\\n\",toupper($1),$2)} t", "awk {gsub(/[aeiou]/,\".\");print} <t", "awk BEGIN{print(2^70,int(7/2),sqrt(2),substr(\"hello\",2,3))}", "awk {print} e", "awk {n++}END{print(n+0,$NF)} n", "awk {print(length($0))} h", "awk {print(length($1))} l", "awk {print} {N}", "awk {print} {X}", "awk BEGIN{exit(3)}", "awk BEGIN{print|\"cat\"}", "awk BEGIN{system(\"ls\")}", "awk BEGIN{while((getline<\"a\")>0)print}", "awk BEGIN{print>\"/block/0\"}", "awk {"],
    "cat": filt("cat", ["-n", "", "-A", "-b", "-v"], "-A") + ["cat t u", "cat t {N} u"],
    "head": filt("head", ["-n3", "-c20", "-n-6", "-c-100", "-q -n1", "-v -n2"], "-n5") + ["head -n1 t u", "head -nx t"],
    "tail": filt("tail", ["-n3", "-c20", "-n+7", "-c+100", "-n1"], "-n5") + ["tail -n1 t u"],
    "wc": filt("wc", ["", "-l", "-w", "-c", "-m", "-L"], "") + ["wc t u", "wc -l t {N}"],
    "sort": filt("sort", ["", "-r", "-u", "-n -k2", "-k3,3 -k1,1r", "-t\\x20 -k2", "-c", "-f"], "") + ["sort -m a c", "sort -o /block/0 t", "sort -n d", "sort -h d"],
    "uniq": filt("uniq", ["", "-c", "-d", "-u", "-i", "-f1", "-w3"], "-c"),
    "cut": filt("cut", ["-c1-5", "-f1 -d,", "-d: -f2", "-b3-", "-f1", "-d\\x20 -f2,1"], "-c1-8") + ["cut t"],
    "tr": ["tr a-z A-Z <t", "tr -d aeiou <t", "tr -s a-z <t", "tr -c [:alpha:]\\n . <t", "tr a-z A-Z <e", "tr a-z A-Z <n", "tr -d \\200-\\377 <h", "tr a-z A-Z <l", "tr a-z A-Z", "tr <t"],
    "nl": filt("nl", ["", "-ba", "-w3 -s:", "-v10 -i5"], "-ba"),
    "paste": filt("paste", ["", "-s", "-d, -s"], "-s") + ["paste a c", "paste -d:; t u", "paste - - <t"],
    "comm": ["comm a c", "comm -12 a c", "comm -3 a c", "comm e a", "comm n a", "comm h h", "comm {N} a", "comm a {X}", "comm t u"],
    "fold": filt("fold", ["-w10", "-s -w12", "-b -w7", "-w1000", "-w3"], "-w20"),
    "expand": filt("expand", ["", "-t4", "-i"], "-t3"),
    "unexpand": filt("unexpand", ["-a", "", "-t4"], "-a"),
    "seq": each("seq", "5", "2 3 11", "-w 8 11", "-s, 4", "1 .25 2", "5 -2 -3", "0", "x", ""),
    "tac": filt("tac", [""], "") + ["tac t u"],
    "rev": filt("rev", [""], "") + ["rev t u"],
    "od": filt("od", ["", "-c", "-tx1", "-Ax -tx1", "-N16 -tu2", "-j10 -N8 -to1"], "-c -N64"),
    "hexdump": filt("hexdump", ["", "-C", "-n32 -s8"], "-C -n64"), "hd": filt("hd", [""], "-n64"), "xxd": filt("xxd", ["", "-p", "-l20 -s4"], "-l64"),
    "strings": filt("strings", ["", "-n8", "-o"], ""),
    "base64": filt("base64", ["", "-w20", "-w0"], "") + ["base64 -d t"],
    "base32": filt("base32", ["", "-w16"], "") + ["base32 -d t"],
    **{s: filt(s, [""], "") + [f"{s} t u", f"{s} -c t"] for s in ("sha256sum", "sha1sum", "sha512sum", "sha3sum", "md5sum")},
    "cksum": filt("cksum", [""], "") + ["cksum t u"], "crc32": filt("crc32", [""], "") + ["crc32 t u"], "sum": filt("sum", ["", "-r", "-s"], "") + ["sum t u"],
    "expr": each("expr", "2 + 3 * 4", "10 / 3", "7 % -2", "length abcdef", "substr abcdef 2 3", "index abc c", "abc123 : [a-z]*\\([0-9]*\\)", "1 = 2", "0 | 5", "1 / 0", "a + 1", ""),
    "printf": each("printf", "%s\\n a b c", "%d|%5.2f|%-4s|\\n 42 3.14159 ab", "%x\\x20%o\\x20%X\\n 255 8 255", "%b a\\tb\\n", "%s", "%d\\n abc", "\\xff\\001\\n", "%100s|\\n z", "%z", "", "%.20f\\n 0.1"),
    "echo": each("echo", "hello world", "-n x", "-e a\\tb\\n\\x41", "-E a\\tb", "", "--help", "-e a\\cb", "*"),
    "test": each("test", "1 -eq 1", "1 -gt 2", "abc = abc", "-z x", "-e t", "-e {N}", "-f t", "-s e", "-s t", "-r {X}", "-d /", "-d t", "1 -eq x", "", "! a = b -a -n c"),
    "[": each("[", "1 -eq 1 ]", "x = y ]", "-f t ]", "1 -eq 1", "]"), "[[": each("[[", "abc == a* ]]", "-f t ]]", "1 -lt 2 ]]", "x", "]]"),
    "factor": each("factor", "12", "1000000007", "18446744073709551615", "340282366920938463463374607431768211455", "0", "1", "-5", "abc") + ["factor <d", "factor <e"],
    "shuf": ["shuf t", "shuf -n3 t", "shuf -i1-10", "shuf -n0 t", "shuf e", "shuf {N}", "shuf {X}", "shuf -i1-1", "shuf -r -n5 -e z"],
    "tsort": ["tsort q", "tsort <q", "tsort e", "tsort n", "tsort h", "tsort {N}", "tsort {X}", "tsort a", "tsort d"],
    "basename": each("basename", "/a/b/c.txt", "/a/b/c.txt .txt", "-a x/y z/w", "-s .c a.c b.c", "/", "", "\\xff/x"),
    "dirname": each("dirname", "/a/b/c", "a", "/", "a//b//", "", "a/b c/d"),
    "true": each("true", "", "x", "--help", "--version", "-n"), "false": each("false", "", "x", "--help", "--version", "-n"),
    "yes": each("yes", "--help"),
    "printenv": each("printenv", "HOME", "x y", "--version", "-0"), "env": each("env", "-i", "-i A=1", "A=1 B=2", "-i busybox echo x"),
    "pwd": each("pwd", "", "-L", "-P", "--help", "x"),
    "date": each("date", "-d @0", "-u -d @1700000000 +%F_%T", "-d 2024-02-29 +%A", "-d x", "-u -d @-1", ""),
    "uname": each("uname", "", "-s", "-m", "-o", "-x"), "nproc": each("nproc", "", "--all", "--ignore=5", "--ignore=x", "--help"),
    "id": each("id", "-u", "-g", "", "nobody", "-z"),
    "ls": each("ls", "", "-1", "t", "-1 t u", "{N}", "{X}", "-R", "-S"),
    "stat": each("stat", "-c %s t", "-c %F t", "-c %F_%s e", "{N}", "-c %s {X}", "-c %s t l"),
    "readlink": each("readlink", "t", "{N}", "-f t", "-e {N}", "-f /a/b"), "realpath": each("realpath", "t", "{N}", "/x/../b", "e n", "/"),
    "du": each("du", "-b t", "-b e", "{N}", "-b t u", "-b -c t l"),
    "find": each("find", "", "t", ". -name g*", ". -type f -size +1k", "{N}", ". -type d", "t -newer u", ". -exec cat {} ;", "t -delete"),
    "tree": each("tree", "", ".", "{N}", "t", "-h"),
    "which": each("which", "busybox", "{N}", "", "-a x", "x y"),
    "xargs": ["xargs <t", "xargs echo <a", "xargs <e", "xargs -a t echo", "xargs -n1 <a", "xargs -n1 echo <a"],
    "tee": ["tee <t", "tee <e", "tee <n", "tee <h", "tee /block/0 <t", "tee -a /dev/null <t"],
    "split": ["split t", "split -l3 <t", "split {N}", "split {X}", "split e"],
    "dd": ["dd if=t status=none", "dd if=t bs=1 count=7 skip=3 status=none", "dd conv=ucase status=none <t", "dd if=t conv=swab status=none", "dd if={N}", "dd if={X}", "dd of=/block/0 <t", "dd if=e status=none", "dd if=h status=none", "dd if=l bs=7 status=none"],
    "diff": ["diff t u", "diff -u -L a -L b t u", "diff -q t u", "diff t t", "diff -w -i -B t u", "diff -U1 -L a -L b t u", "diff -L a -L b e n", "diff -L a -L b n t", "diff -L a -L b h t", "diff -q l e", "diff t {N}", "diff t {X}", "diff -L a -L b - u <t"],
    "cmp": ["cmp t u", "cmp -l a c", "cmp -s t u", "cmp t t", "cmp -n 5 t u", "cmp e t", "cmp n e", "cmp h h", "cmp l t", "cmp t {N}", "cmp {X} t", "cmp t u 13 13"],
    "patch": ["patch -o - a p1", "patch --dry-run a p1", "patch -o - a p2", "patch -o - a e", "patch -o - a h", "patch -o - {N} p1", "patch -o - {X} p1", "patch a p1", "patch -R -o - c p1"],
    "bc": ["bc <a", "bc -q <bc1", "bc -q -l <bc2", "bc -q <e", "bc -q <bc3", "bc -q bc1", "bc -q {N}", "bc -q {X}", "bc -q <h"],
    "dc": ["dc -e 2\\x203+p", "dc -e 10k2vp", "dc dc1", "dc e", "dc {N}", "dc {X}", "dc h", "dc <dc1", "dc -e 1p0/", "dc -e 2_3^p"],
    "ed": ["ed t <ed1", "ed <ed1", "ed <ed2", "ed <e", "ed <h", "ed -s <ed2", "ed t", "ed {N}", "ed {X}"],
    "getopt": each("getopt", "ab: -a -b x y", "-o ab: -- -a -bx y", "-o a -- -z", "ab", "", "-l long -o a -- --long -a"),
    "uuencode": ["uuencode t name", "uuencode -m t name", "uuencode e name", "uuencode h name", "uuencode {N} x", "uuencode {X} x", "uuencode name <t"],
    "uudecode": ["uudecode -o - t", "uudecode -o - e", "uudecode {N}", "uudecode {X}", "uudecode h"],
    "gzip": ["gzip -dc gz", "gzip -t gz", "gzip -dc gzbad", "gzip -dc t", "gzip -dc e", "gzip -dc {N}", "gzip -dc {X}", "gzip -c t", "gzip gz"],
    "gunzip": ["gunzip -c gz", "gunzip -c gz gz", "gunzip -c gzbad", "gunzip -c t", "gunzip -c {N}"], "zcat": ["zcat gz", "zcat gz gz", "zcat gzbad", "zcat e", "zcat {X}"],
    "bzip2": ["bzip2 -dc bz", "bzip2 -c t", "bzip2 -dc t", "bzip2 -dc e", "bzip2 -dc {N}"], "bunzip2": ["bunzip2 -c bz", "bunzip2 -c gz", "bunzip2 -c e", "bunzip2 -c {X}", "bunzip2 -t bz"], "bzcat": ["bzcat bz", "bzcat bz bz", "bzcat t", "bzcat e", "bzcat {N}"],
    "unxz": ["unxz -c xz", "unxz -c t", "unxz -c e", "unxz -c {N}", "unxz -t xz"], "xzcat": ["xzcat xz", "xzcat xz xz", "xzcat gz", "xzcat e", "xzcat {X}"],
    "unlzma": ["unlzma -c lz", "unlzma -c t", "unlzma -c e", "unlzma -c {N}", "unlzma -t lz"], "lzcat": ["lzcat lz", "lzcat lz lz", "lzcat gz", "lzcat e", "lzcat {X}"],
    "unzip": ["unzip -p zip", "unzip -l zip", "unzip -p t", "unzip -p e", "unzip -p {N}"],
    "tar": ["tar -tf tar", "tar -xOf tar", "tar -xOf tar two", "tar -tvf tar", "tar -tf t", "tar -tf e", "tar -tf {N}", "tar -tf {X}", "tar -xf tar", "tar -tzf gz"],
    "cpio": ["cpio -t <cpiotext", "cpio -t -F cpio", "cpio -i -F cpio", "cpio -t -F t", "cpio -t -F e", "cpio -t -F {N}"],
    "more": ["more t", "more <t", "more e", "more n", "more h", "more {N}", "more {X}"],
    "ash": ["ash s1", "ash <s1", "ash -c echo", "ash s2", "ash s3", "ash s4", "ash s5", "ash e", "ash n", "ash h", "ash {N}", "ash {X}", "ash -c exit\\x203"],
    "sh": ["sh s1", "sh -c echo", "sh s5", "sh <s1", "sh {N}"],
}
IN["cpiotext"] = b""
CASES["cpio"].remove("cpio -t <cpiotext"); del IN["cpiotext"]
# what the box must say where it cannot do as Linux does (files are read only; a forbidden block is forbidden for stat too), by hand
RO = "Read-only file system\nstatus 1\n"
WANT = {
    "sed -i s/a/b/ t": "sed: can't create temp file 'tXXXXXX': " + RO, "split t": "split: can't open 'xaa': " + RO, "split -l3 <t": "split: can't open 'xaa': " + RO,
    "gzip gz": "gzip: can't open 'gz.gz': " + RO, "cpio -i -F cpio": "cpio: can't open 'one': " + RO,
    # a forbidden block: stat does not know it (no such file), open says that it is forbidden
    "stat -c %s {X}": "stat: can't stat '/block/0': No such file or directory\nstatus 1\n",
    # a block without a right to write, named inside a word
    "sed w/block/0 t": "sed: can't open '/block/0': Permission denied\nstatus 1\n", "awk BEGIN{print>\"/block/0\"}": "awk: can't open '/block/0': Permission denied\nstatus 1\n",
    "sort -o /block/0 t": "sort: can't open '/block/0': Permission denied\nstatus 2\n",
    "nproc --all": "1\n",
    "nproc": "1\n", "nproc --ignore=5": "1\n",      # the box has one processor
}
WANT["tee /block/0 <t"] = "tee: /block/0: Permission denied\n" + TEXT.decode().replace("\t", "\\x09") + "status 1\n"
# tools that ask stat first: /block/0 is no file to stat, although open says that it is forbidden
for _c, _w in (("gzip -dc", "gzip: /block/0"), ("bunzip2 -c", "bunzip2: /block/0"), ("xzcat", "xzcat: /block/0"), ("lzcat", "lzcat: /block/0")): WANT[_c + " {X}"] = _w + ": No such file or directory\nstatus 1\n"
WANT["diff t {X}"] = "diff: can't stat '/block/0': No such file or directory\nstatus 2\n"
# no users and no files of /etc in the box
WANT.update({"id": "uid=0 gid=0\n", "id nobody": "id: unknown user nobody\nstatus 1\n", "ls {X}": "ls: /block/0: No such file or directory\nstatus 1\n"})
