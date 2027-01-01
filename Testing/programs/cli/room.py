#!/usr/bin/env python3
"""room.py OUTDIR: ordinary awk programs on large ordinary inputs must never end with "there is no room left for texts", and must print what gawk prints.
The theorem `awk_correct` allows that answer always; this list is what we have instead of a theorem about it. UNPROVEN test glue."""
import os, random, subprocess, sys, tempfile
D = sys.argv[1]; R = random.Random(1); E = dict(os.environ, LC_ALL="C"); NAMES = [R.choice("abcdefgh") + str(i) for i in range(2000)]
def table(n): return "".join(f"{i} {R.choice(NAMES)} {R.randint(-500, 5000)} {R.choice(['open', 'closed', 'late'])} 2026-{R.randint(1, 12):02}-{R.randint(1, 28):02}\n" for i in range(n))
def log(n): return "".join(f"12:{i // 60 % 60:02}:{i % 60:02} {R.choice(['INFO', 'INFO', 'WARN', 'ERROR'])} {R.choice(NAMES)}: request {i} took {R.randint(1, 900)} ms\n" for i in range(n))
def text(n): return "".join(" ".join(R.choice(["the", "fox", "jumps", "over", "a", "lazy", "dog,", "and", "Then", "it", "sleeps."]) for _ in range(R.randint(0, 14))) + "\n" for i in range(n))
def csv(n): return "".join(f"{i},{R.choice(NAMES)},{R.randint(0, 99)},x y\n" for i in range(n))
IN = {"table": table(25000), "log": log(18000), "text": text(20000), "csv": csv(40000), "one line": "word " * 60000 + "\n", "long lines": ("abc " * 5000 + "\n") * 40, "no input": ""}
USES = [  # options and program, input
    (["{ print $2 }"], "table"), (["{ print $2, $1 }"], "table"), (["{ $3 = \"\"; print }"], "table"), (["{ s += $3 } END { print s, NR }"], "table"),
    (["{ n[$2]++; t[$2] += $3 } END { for (k in n) print k, n[k], t[k] }"], "table"), (["!seen[$2]++"], "table"), (["{ a[NR] = $0 } END { for (i = NR; i > 0; i--) print a[i] }"], "table"),
    (["$3 > m { m = $3; who = $2 } END { print who, m }"], "table"), (["{ printf \"%-10s|%6d|%s\\n\", $2, $3, $4 }"], "table"), (["{ split($5, d, \"-\"); c[d[2]]++ } END { for (i = 1; i <= 12; i++) print i, c[sprintf(\"%02d\", i)] }"], "table"),
    (["/ERROR/"], "log"), (["$2 == \"ERROR\" { e[$3]++ } END { for (k in e) if (e[k] > 5) print k, e[k] }"], "log"), (["match($0, /took [0-9]+/) { s += substr($0, RSTART + 5, RLENGTH - 5) } END { print s }"], "log"), (["{ gsub(/[0-9]/, \"#\"); print }"], "log"),
    (["{ for (i = 1; i <= NF; i++) w[tolower($i)]++ } END { for (k in w) print w[k], k }"], "text"), (["{ c += length($0) + 1; w += NF } END { print NR, w, c }"], "text"), (["{ sub(/[ \\t]+$/, \"\"); print NR \": \" $0 }"], "text"), (["{ s = \"\"; for (i = NF; i > 0; i--) s = s $i \" \"; print s }"], "text"), (["NF { p = p $1 } END { print length(p) }"], "text"), (["/fox/, /dog/"], "text"),
    (["-F,", "{ s[$2] += $3 } END { for (k in s) print k, s[k] }"], "csv"), (["-F,", "-v", "OFS=;", "{ $1 = $1; print }"], "csv"), (["-F,", "$3 > 50 { print $2 }"], "csv"),
    (["{ print NF; print $NF; $1 = \"x\"; print length($0) }"], "one line"), (["{ n = split($0, w); print n, w[1], w[n] }"], "long lines"), (["{ gsub(/b/, \"BB\"); print length($0) }"], "long lines"),
    (["BEGIN { for (i = 0; i < 200000; i++) { s = i \" \" (i * 2); if (i % 50000 == 0) print s } }"], "no input"), (["BEGIN { for (i = 0; i < 20000; i++) a[i] = i * i; for (k in a) n += a[k]; print n }"], "no input"), (["BEGIN { for (i = 0; i < 100000; i++) s = s \"x\"; print length(s) }"], "no input")]
bad = 0
with tempfile.TemporaryDirectory() as d:
    for a, i in USES:
        f = d + "/f"; open(f, "w").write(IN[i]); assert len(IN[i]) < 1 << 20, i
        run = lambda p: (lambda r: (r.stdout, r.stderr, r.returncode))(subprocess.run([p] + a + [f], capture_output=True, env=E, timeout=60)); me, ref = run(D + "/awk"), run("gawk")
        assert ref[2] == 0 and ref[0], (a, ref[1])
        same = (sorted(me[0].split(b"\n")), me[2]) == (sorted(ref[0].split(b"\n")), 0) if " in " in a[-1] else me == ref  # the order of `for (k in a)` is open
        bad += not same; print("ok      " if same else "NOT OK  ", f"{i} ({len(IN[i])} bytes)", a, "" if same else (me[0][:80], me[1][:200], me[2]), flush=True)
print(f"{len(USES)} programs, {bad} not ok"); sys.exit(bad > 0)
