#!/usr/bin/env python3
"""suites.py OUT WORK [--write]: the test suites of toybox and busybox against our tools in OUT (made by
Testing/programs/cli/build.sh), against the tools of this machine and against the suite's own. LC_ALL=C.
WORK (outside the repository) gets the clones at the pinned commits, the builds and results.json.
Every case where ours fails the suite's own check must be in suites_sorted.txt; --write writes SUITES.md.
Needs: git, cc, make, and for the reference `apt-get install ncal sharutils xxd`. No test file is copied into the repository."""
import base64, collections, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "../../.."))
PINS = {"toybox": ("https://github.com/landley/toybox", "887dc6590e76e48f0f0d114730883ca2a3631cde"),
        "busybox": ("https://github.com/mirror/busybox", "371fe9f71d445d18be28c82a2a6d82115c8af19d")}
OURS = sorted(f[:-5] for f in os.listdir(os.path.join(REPO, "Testing/programs/cli/tools")) if f.endswith(".lean"))
IMPLS = ("ours", "gnu", "own")
# call sites of the files that a run does not reach, each with why; anything else that is not reached stops the runner
UNREACHED = {"busybox/awk.tests:240": "the file has `false &&` in front", "busybox/awk.tests:281": "the file has `false &&` in front",
             "busybox/cal.tests:27": "only for a build with Unicode support and wide characters"}

def sh(*cmd, **kw):
    subprocess.run(cmd, check=True, **kw)

def fetch(work, suite):
    url, sha = PINS[suite]
    d = os.path.join(work, suite)
    if not os.path.isdir(d):
        sh("git", "init", "-q", d)
        sh("git", "-C", d, "fetch", "-q", "--depth", "1", url, sha)
        sh("git", "-C", d, "checkout", "-q", "FETCH_HEAD")
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == sha
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain"], text=True), d + " is not clean"
    return d

def test_files(suite, src):
    """tool -> (list of scripts that use the testing functions, list of old-style scripts)"""
    found = {}
    for t in OURS:
        if suite == "toybox":
            new = [f"{src}/tests/{t}.test"]
            old = []
        else:
            new = [f"{src}/testsuite/{t}.tests"]
            d = f"{src}/testsuite/{t}"
            old = sorted(f"{d}/{n}" for n in os.listdir(d)) if os.path.isdir(d) else []
        new = [f for f in new if os.path.isfile(f)]
        if new or old:
            found[t] = (new, old)
    return found

def build_own(work, suite, src, tools):
    """tool -> the suite's own program, or None where it does not build"""
    b = os.path.join(work, suite + "-build")
    own = {}
    if suite == "toybox":
        if not os.path.isdir(b):
            shutil.copytree(src, b, symlinks=True)
            os.mkdir(b + "/own")
            for t in tools:
                with open(f"{b}/own/{t}.log", "w") as log:
                    r = subprocess.run(["scripts/single.sh", t], cwd=b, stdout=log, stderr=log)
                if r.returncode == 0:
                    os.rename(f"{b}/{t}", f"{b}/own/{t}")
        for t in tools:
            own[t] = f"{b}/own/{t}" if os.path.exists(f"{b}/own/{t}") else None
    else:
        if not os.path.exists(b + "/busybox"):
            shutil.copytree(src, b, symlinks=True)
            with open(b + "/build.log", "w") as log:
                sh("make", "defconfig", cwd=b, stdout=log, stderr=log)
                c = open(b + "/.config").read()
                # tc.c does not compile against the kernel headers of Ubuntu 24.04
                assert "\nCONFIG_TC=y\n" in c
                open(b + "/.config", "w").write(c.replace("\nCONFIG_TC=y\n", "\n# CONFIG_TC is not set\n"))
                sh("make", "-j4", cwd=b, stdout=log, stderr=log)
        names = subprocess.check_output([b + "/busybox", "--list"], text=True).split()
        for t in tools:
            own[t] = b + "/busybox" if t in names else None
    return own

# a program in front of the program under test: it notes that it ran and stops after 20 seconds
WRAP = r"""
#include <assert.h>
#include <fcntl.h>
#include <unistd.h>
int main(int c, char **v) {
    int f = open(LOG, O_WRONLY | O_APPEND | O_CREAT, 0666); assert(f >= 0);
    assert(write(f, "x", 1) == 1); close(f);
    alarm(20); v[0] = NAME; execv(TARGET, v); assert(0);
}
"""

def wrappers(d, tool, target):
    """d/new has TOOL and busybox, d/old only busybox (in the old-style cases a plain name is this machine's tool)"""
    os.makedirs(d + "/new"); os.makedirs(d + "/old")
    open(d + "/wrap.c", "w").write(WRAP)
    log = d + "/ran"
    sh("cc", "-O1", f'-DLOG="{log}"', f'-DNAME="{tool}"', f'-DTARGET="{target}"', d + "/wrap.c", "-o", f"{d}/new/{tool}")
    for sub in ("new", "old"):
        open(f"{d}/{sub}/busybox", "w").write(
            f'#!/bin/bash\na=$1; shift\n[ "$a" = {tool} ] && exec {d}/new/{tool} "$@"\nexec /usr/bin/env "$a" "$@"\n')
        os.chmod(f"{d}/{sub}/busybox", 0o755)
    return log

# shared by both harnesses: one directory per case in $REC
RECORD = r"""
__n=0
__site() { local i; for i in "${!BASH_SOURCE[@]}"; do [ "${BASH_SOURCE[$i]}" = "$__FILE" ] && { echo "${BASH_LINENO[$((i-1))]}"; return; }; done; echo "no frame of $__FILE" >&2; kill $$; }
__ran() { [ -e "$__LOG" ] && /usr/bin/stat -c %s "$__LOG" || echo 0; }
__begin() { __n=$((__n+1)); __d=$REC/$__n; /usr/bin/mkdir "$__d"; echo ${__LINE:-$(__site)} > "$__d/line"; printf %s "$1" > "$__d/name"; printf %s "$2" > "$__d/cmd"; __before=$(__ran); }
__end() { echo $(($(__ran)-__before)) > "$__d/ran"; }
__keep() { [ -e "$2" ] && /usr/bin/cp "$2" "$__d/$1"; true; }
"""

TOYBOX = r"""
. "$SRC/scripts/runtest.sh"
__f=$(declare -f testing)
# the judge of the suite is `diff`; for the diff tests that would be the program under test
[[ $__f == *'diff -au'* ]] || exit 99
eval "orig_${__f/diff -au/\/usr\/bin\/diff -au}"
__f=$(declare -f txpect); eval "orig_$__f"
__verdict() {
  [ -e "$__d/verdict" ] && return
  echo $1 > "$__d/verdict"; echo "${RETVAL:-}" > "$__d/status"
  __keep exp "$TESTDIR/expected"; __keep act "$TESTDIR/actual"
}
# some test files switch to a UTF-8 locale; everything here is LC_ALL=C
utf8locale() { :; }
do_pass() { __verdict pass; }
do_fail() { FAILCOUNT=$((FAILCOUNT+1)); __verdict fail; [ -z "$CASE" ] || { printf %s "$CASE" > "$__d/exp"; printf %s "$A" > "$__d/act"; }; }
testing() {
  local skip=$SKIP n=$1; [ -n "$n" ] || n=$2
  RETVAL=; __begin "$n" "$2"
  orig_testing "$@" 2> "$__d/err"
  [ "$skip" -gt 0 ] && echo skip > "$__d/verdict"
  __end
}
txpect() { RETVAL=; __begin "$1" "$2"; orig_txpect "$@" 2> "$__d/err"; __end; }
export VERBOSE="all quiet" FILES="$SRC/tests/files" TESTDIR="$PWD" C="$WRAPDIR/$CMDNAME"
mkdir testdir && cd testdir
. "$__FILE"
echo done > "$REC/complete"
"""

# stands where the suite's testing.sh is; testing.orig.sh is theirs
BUSYBOX = r"""
. ./testing.orig.sh
__f=$(declare -f testing)
[[ $__f == *'rm -f input expected actual'* ]] || exit 99
eval "orig_${__f/rm -f input expected actual/__rec; rm -f input expected actual}"
__rec() {
  [ $FAILCOUNT -gt $__fails ] && echo fail > "$__d/verdict" || echo pass > "$__d/verdict"
  echo $RETVAL > "$__d/status"; __keep exp expected; __keep act actual
}
testing() {
  local n=$1 rc; [ -n "$n" ] || n=$2
  __begin "$n" "$2"; __fails=$FAILCOUNT
  orig_testing "$@" 2> "$__d/err"; rc=$?
  [ -n "$SKIP" ] && echo skip > "$__d/verdict"
  __end; return $rc
}
# run every case, also those for a build with or without a feature
optional() { SKIP=; }
"""

def read(p):
    return open(p, "rb").read() if os.path.exists(p) else None

def cases_of(rec):
    out = []
    n = 1
    while os.path.isdir(f"{rec}/{n}"):
        d = f"{rec}/{n}"
        assert os.path.exists(d + "/verdict") and os.path.exists(d + "/ran"), "no verdict: " + d
        out.append({k: read(f"{d}/{k}") for k in ("line", "name", "cmd", "verdict", "status", "ran", "exp", "act", "err")})
        n += 1
    assert n - 1 == len([x for x in os.listdir(rec) if x.isdigit()])
    return out

def run_new(suite, src, script, tool, wrapdir, log, d):
    rec = d + "/rec"; os.makedirs(rec)
    env = {"LC_ALL": "C", "PATH": wrapdir + "/new:/usr/bin:/bin", "TZ": "UTC0", "USER": "root", "HOME": d, "REC": rec, "SRC": src,
           "__LOG": log, "WRAPDIR": wrapdir + "/new", "CMDNAME": tool}
    if suite == "toybox":
        cwd = d + "/top"; os.mkdir(cwd)
        env["__FILE"] = script
        main = RECORD + TOYBOX
    else:
        cwd = d + "/testsuite"
        shutil.copytree(src + "/testsuite", cwd, symlinks=True)
        shutil.copytree(src + "/scripts", d + "/scripts", symlinks=True)
        os.rename(cwd + "/testing.sh", cwd + "/testing.orig.sh")
        open(cwd + "/testing.sh", "w").write(RECORD + BUSYBOX)
        # tsort.tests calls tsort_test and tsort_test_err, which end in report(): the case begins at the call.
        # The added command stands on the line of the function header, so no line number changes
        text = open(cwd + "/" + os.path.basename(script)).read()
        for fn in ("tsort_test", "tsort_test_err"):
            text = text.replace(f"\n{fn} () {{\n", f'\n{fn} () {{ __LINE=${{BASH_LINENO[0]}} __begin "$1" "{fn} $*"\n')
        # its report() is where the verdict of such a case is
        text = text.replace("\nreport () {\n", '\nreport () { __end; [ $fail ] && echo fail > "$__d/verdict" || echo pass > "$__d/verdict"\n')
        open(cwd + "/" + os.path.basename(script), "w").write(text)
        env.update(__FILE="./" + os.path.basename(script), bindir=os.path.dirname(src) + "/busybox-build",
                   d=cwd, tsdir=cwd, OPTIONFLAGS="")
        main = None
    argv = ["bash", "-c", main] if main else ["bash", env["__FILE"]]
    with open(d + "/log", "wb") as out:
        r = subprocess.run(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=out, timeout=900)
    got = cases_of(rec)
    if suite == "toybox":
        assert os.path.exists(rec + "/complete"), f"{script} did not run to its end, see {d}/log"
    else:
        assert r.returncode < 99, f"{script}: status {r.returncode}, see {d}/log"
    return got

def run_old(script, wrapdir, log, d, program):
    # as their runtest: the case runs two levels below the directory that holds the busybox program
    cwd = d + "/testsuite/tmp"; os.makedirs(cwd)
    os.symlink(program, d + "/busybox")
    env = {"LC_ALL": "C", "PATH": wrapdir + "/old:/usr/bin:/bin", "TZ": "UTC0", "USER": "root", "HOME": cwd, "ECHO": "echo",
           "d": os.path.dirname(os.path.dirname(script))}
    before = os.path.getsize(log) if os.path.exists(log) else 0
    r = subprocess.run(["bash", "-x", "-e", script], cwd=cwd, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=900)
    ran = (os.path.getsize(log) if os.path.exists(log) else 0) - before
    return {"line": b"0", "name": os.path.basename(script).encode(), "cmd": read(script), "verdict": b"fail" if r.returncode else b"pass",
            "status": str(r.returncode).encode(), "ran": str(ran).encode(), "exp": None, "act": r.stdout, "err": r.stderr}

CALL = re.compile(r'(?:^|[;&|{]|\bthen\b|\bdo\b|\btoyonly\b|\boptional [\w!]+;)[ \t]*(testing|testcmd|tst|tsc|txpect|tsort_test|tsort_test_err)[ \t]+["\'$\w-]')

def sites(script):
    """the lines of a test file that call a testing function, counted from the text alone"""
    out = []
    for i, l in enumerate(open(script, errors="surrogateescape").read().split("\n"), 1):
        if not l.lstrip().startswith("#") and CALL.search(l):
            out.append(i)
    return out

def main():
    ours, work = os.path.abspath(sys.argv[1]), os.path.realpath(sys.argv[2])
    assert not (work + "/").startswith(REPO + "/"), "WORK must be outside the repository"
    os.makedirs(work, exist_ok=True)
    for p in ("ncal", "uuencode", "xxd"):
        assert shutil.which(p), "apt-get install ncal sharutils xxd"
    shutil.rmtree(work + "/run", ignore_errors=True)
    all_cases, counts, not_reached = [], [], []
    for suite in PINS:
        src = fetch(work, suite)
        files = test_files(suite, src)
        own = build_own(work, suite, src, sorted(files))
        for tool, (new, old) in sorted(files.items()):
            target = {"ours": f"{ours}/{tool}", "gnu": shutil.which(tool, path="/usr/bin:/bin"), "own": own[tool]}
            assert os.path.exists(target["ours"]) and target["gnu"], tool
            per = {}
            for impl in IMPLS:
                if target[impl] is None:
                    continue
                d = f"{work}/run/{suite}/{tool}/{impl}"
                log = wrappers(d, tool, target[impl])
                got = {}
                for script in new:
                    seen = collections.Counter()
                    for c in run_new(suite, src, script, tool, d, log, d + "/new-run"):
                        line = int(c["line"])
                        seen[line] += 1
                        got[(os.path.basename(script), line, seen[line])] = c
                for script in old:
                    got[(f"{tool}/{os.path.basename(script)}", 0, 1)] = run_old(script, d, log, f"{d}/old-run/{os.path.basename(script)}", own["cat"])
                per[impl] = got
            # the three runs must have the same cases
            for impl in per:
                assert per[impl].keys() == per["ours"].keys(), (suite, tool, impl, set(per[impl]) ^ set(per["ours"]))
            # the independent count: every call in the text was reached, and every case belongs to a call
            for script in new:
                s = sites(script)
                lines = [k[1] for k in per["ours"] if k[0] == os.path.basename(script)]
                hit = set()
                for l in lines:
                    at = [x for x in s if x <= l]
                    assert at, (script, l)
                    hit.add(at[-1])
                    # bash names the last line of a call that has several lines; no other call may lie in between
                    text = open(script, errors="surrogateescape").read().split("\n")
                    assert not any(re.match(r"\s*(testing|testcmd)\s", t) for t in text[at[-1]:l]), (script, l)
                for x in s:
                    if x not in hit:
                        not_reached.append(f"{suite}/{os.path.basename(script)}:{x}")
                counts.append((suite, os.path.basename(script), len(s), len(lines)))
            if old:
                counts.append((suite, tool + "/", len(os.listdir(os.path.dirname(old[0]))), len(old)))
            for key in sorted(per["ours"]):
                name, line, k = key
                c = {"id": f"{suite}/{name}" + (f":{line}" if line else "") + (f".{k}" if k > 1 else ""),
                     "suite": suite, "tool": tool}
                o = per["ours"][key]
                c["name"] = o["name"].decode("latin1")
                c["cmd"] = o["cmd"].decode("latin1")
                c["exp"] = None if o["exp"] is None else o["exp"].decode("latin1")
                for impl in per:
                    r = per[impl][key]
                    c[impl] = {"verdict": r["verdict"].decode().strip(), "status": (r["status"] or b"").decode().strip(),
                               "ran": int(r["ran"]), "act": (r["act"] or b"")[:2000].decode("latin1"),
                               "err": (r["err"] or b"")[:600].decode("latin1")}
                for impl in per:
                    assert "command not found" not in c[impl]["err"], (c["id"], impl, c[impl]["err"])
                all_cases.append(c)
            print(suite, tool, len(per["ours"]), " ".join(f"{i}:{sum(c['verdict'].strip() == b'pass' for c in per[i].values())}" for i in per), flush=True)
    json.dump({"cases": all_cases, "counts": counts, "not_reached": not_reached}, open(work + "/results.json", "w"), indent=1)
    missing = [x for x in not_reached if x not in UNREACHED]
    assert not missing, f"calls in the files that were not run: {missing}"
    report(all_cases, counts, "--write" in sys.argv)

def sorted_file():
    out = {}
    p = os.path.join(HERE, "suites_sorted.txt")
    if os.path.exists(p):
        for l in open(p):
            if l.strip() and not l.startswith("#"):
                ident, cat, why = l.rstrip("\n").split(" ", 2)
                assert ident not in out and cat in ("a", "a-old", "b", "c", "d"), l
                out[ident] = (cat, why)
    return out

def report(cases, counts, write):
    sort = sorted_file()
    ids = {c["id"] for c in cases}
    assert len(ids) == len(cases)
    assert not set(sort) - ids, f"sorted but no such case: {sorted(set(sort) - ids)}"
    failing = {c["id"] for c in cases if c["ours"]["verdict"] == "fail"}
    gone = sorted(set(sort) - failing)
    new = sorted(failing - set(sort))
    print(f"{len(cases)} cases, ours fails {len(failing)}; not sorted: {len(new)}; sorted but passing now: {len(gone)}")
    for i in new:
        print("  not sorted:", i)
    for i in gone:
        print("  passes now:", i)
    if not write:
        return
    assert not new and not gone
    commit = subprocess.check_output(["git", "-C", REPO, "log", "-1", "--format=%h", "--", "Testing/programs/cli"], text=True).strip()
    rows = []
    for tool in sorted({c["tool"] for c in cases}):
        for suite in PINS:
            cs = [c for c in cases if c["tool"] == tool and c["suite"] == suite]
            if not cs:
                continue
            k = collections.Counter(sort[c["id"]][0] for c in cs if c["id"] in sort)
            n = lambda impl: "-" if impl not in cs[0] else str(sum(c[impl]["verdict"] == "pass" for c in cs))
            right = sum(c["ours"]["verdict"] == "pass" for c in cs)
            skip = sum(c["ours"]["verdict"] == "skip" for c in cs)
            norun = sum(c["ours"]["verdict"] != "skip" and c["ours"]["ran"] == 0 for c in cs)
            rows.append((tool, suite, len(cs), right, k["a"] + k["a-old"], k["a"], k["b"], k["c"], k["d"], skip, norun, n("gnu"), n("own")))
            assert right + k["a"] + k["a-old"] + k["b"] + k["c"] + k["d"] + skip == len(cs), (tool, suite)
    head = ["tool", "suite", "cases", "right", "a", "of them new", "b", "c", "d", "skipped", "tool not run", "GNU right", "own right"]
    total = ["total", ""] + [str(sum(r[i] for r in rows)) for i in range(2, 11)] + \
            [str(sum(c.get(i, {}).get("verdict") == "pass" for c in cases)) for i in ("gnu", "own")]
    md = open(os.path.join(HERE, "suites_head.md")).read().replace("COMMIT", commit)
    md += "\n| " + " | ".join(head) + " |\n|" + "---|" * len(head) + "\n"
    md += "".join("| " + " | ".join(map(str, r)) + " |\n" for r in rows + [total])
    md += "\n## The files counted\nCalls of a testing function in the text, against cases that ran (a loop gives more than one):\n\n"
    md += "| suite | file | calls | cases |\n|---|---|---|---|\n" + "".join(f"| {a} | {b} | {c} | {d} |\n" for a, b, c, d in counts)
    for cat, title in (("a", "(a) our mistake, not in check.py before"), ("a-old", "(a) our mistake, check.py or the README had it"),
                       ("b", "(b) their extension, or left open by POSIX"), ("c", "(c) the case contradicts the text"), ("d", "(d) needs the operating system")):
        md += f"\n## {title}\n\n"
        by = collections.defaultdict(list)
        for i, (k, why) in sort.items():
            if k == cat:
                by[why].append(i)
        md += "".join(f"- {why} — {', '.join(v)}\n" for why, v in by.items())
    open(os.path.join(HERE, "SUITES.md"), "w").write(md)

main()
