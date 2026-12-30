#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults_files.py CHECKED [WORD ..]: mistakes (only those with one of the words in their name) planted in files/Change.lean, one at a time; crash.py must notice each; with a third text only with these operations. After files_host.sh. UNPROVEN test glue."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C = os.path.abspath(sys.argv[1]); text = open(H + "/../files/Change.lean").read()
SWITCH = "[(s.sector, patch (D s.sector) (32 * s.at') (points s.e (new.headD 0) data.length))]"; FREE = "table (carry D g1) V (old.map (·, 0))"
faults = {
  "nothing": ("/-! ## Bytes -/", "/-! ## Bytes -/"),
  "no flush but the last": ("(fun (s, b) => .write s b) ++ [.flush]", "(fun (s, b) => .write s b)) ++ [.flush]", "(gs.filter", "((gs.filter"),
  "the switch first": (f"[g1, {SWITCH}, {FREE}]", f"[{SWITCH}, g1, {FREE}]"),
  "the old chain freed first": (f"[g1, {SWITCH}, {FREE}]", f"[g1, {FREE}, {SWITCH}]"),
  "the old chain freed with the switch": (f"{SWITCH}, {FREE}]", f"{SWITCH} ++ {FREE}]"),
  "the old chain not freed": (f", {FREE}]", "]"),
  "only the first table": ("(List.range (le (D 0) 16 1))", "(List.range 1)"),
  "high bits of the table lost": ("/ 2 ^ 28 * 2 ^ 28 + a", "* 0 + a"),
  "the disk is not looked at": ("if ¬ sound n D V then", "if false then"),
  "a cluster may be used twice": ("a.getD c true then", "false then"),
  "larger than its range": ("total D ≤ n && ", ""),
  "more than two tables": ("le b 16 1 ≤ 2 && ", ""),
  "a table that is not mirrored": ("le b 40 4 == 0 && ", ""),
  "the end mark not moved": ("patch b (32 * q.at') [0]", "b"),
  "the end mark not moved to the next sector": ("(if q.e.getD 0 0 = 0 then [] else [(q.sector, patch (D q.sector) 0 [0])])", "([] : Writes)"),
  "the count of free clusters stays": ("le b 488 8 ≠ 2 ^ 64 - 1", "False"),
  "the place of the count not checked": ("le b 0 4 = 0x41615252 ∧ le b 484 4 = 0x61417272 ∧ le b 508 4 = 0xAA550000 ∧ ", ""),
  "a new directory cluster not made empty": ("(List.range' (first V g) V.per).map", "[first V g].map"),
  "a directory grows and has no entry yet": ("if s = first V g then patch (List.replicate 512 0) 0 e else ", ""),
  "a directory grows before its cluster is ready": ("return [g1, table D1 V [(last, g)]]", "return [table D1 V [(last, g)], g1]"),
  "one cluster too few": ("let k := clusters V data.length\n", "let k := data.length / (V.per * 512)\n"),
  "full is not noticed": ("  if new.length < k then throw .full\n  let g1", "  let g1"),
  "used clusters taken": ("filter fun c => Fat.after D V c = 0).take k", "filter fun c => Fat.after D V c < 0x0FFFFFF7).take k"),
  "the date of a changed file lost": ("(points s.e (new.headD 0)", "(points (fresh (s.e.take 11) 0x20 0 0) (new.headD 0)"),
  "a name twice is not noticed": ("      | [e] => if isDir e then go D V t (cluster e) else .error .illegal\n      | _ => .error .twice", "      | e :: _ => if isDir e then go D V t (cluster e) else .error .illegal"),
  "a long name that waits is taken": ("(good ++ c)", "c"),
  "the content in the wrong order": ("(cs.flatMap fun c => List", "(cs.reverse.flatMap fun c => List"),
  "the last sector not filled with zeros": ("List.replicate (512 - data.length) 0) ::", "[]) ::"),
  "a long name stays": ("(ps.filter (·.sector = n))", "([] : List Slot)", "delete rename"),
  "a long name stays in the sector before": ("table D V (old.map (·, 0)) ++ more]", "table D V (old.map (·, 0))]", "delete"),
  "the same for rename": (".ok [x, more]", ".ok [x]", "rename"),
  "more than 20 pieces go": (").take 20", ")", "delete"),
  "delete: the chain is freed first": ("[unknown D V, w, table D V (old.map (·, 0)) ++ more]", "[unknown D V, table D V (old.map (·, 0)) ++ more, w]", "delete rmdir"),
  "delete: the count of free clusters stays": ("[unknown D V, w,", "[[], w,", "delete"),
  "a directory goes with what is in it": ("es.any fun e => Dir.listed e ∧ e.take 11 ∉ dots", "false", "rmdir"),
  "rename onto a file that is there": ("if (named D V w.dir b).length = 1 then", "if false then", "rename"),
  "rename from another directory": ("p.dropLast ≠ q.dropLast ∨ ", "", "rename"),
  "a new directory is in itself": ("(if w.up = V.root then 0 else w.up)", "f", "mkdir"),
  "append makes a file for each content": ("if more = [] then make", "if true then make", "append"),
  "append: the old chain goes on": ("if clusters V data.length ≠ old.length then", "if false then", "append"),
  "append: the old bytes of the sector are lost": ("(sectors (data.drop (512 * k)) n)", "(sectors more n)", "append"),
  "append: the size first": (".ok [g, [(s.sector, patch (D s.sector) (32 * s.at') (points s.e (cluster s.e) data.length))]]", ".ok [[(s.sector, patch (D s.sector) (32 * s.at') (points s.e (cluster s.e) data.length))], g]", "append"),
}
def one(a):
    i, (n, f) = a; t = text
    for x, y in zip(f[:len(f) // 2 * 2:2], f[1::2]): assert t.count(x) == 1, (n, x, t.count(x)); t = t.replace(x, y)
    p = f"{C}/fault{i}.lean"; open(p, "w").write(t); r = subprocess.run([H + "/files_host.sh", C, p], capture_output=True, text=True); assert r.returncode == 0, (n, r.stdout[-1500:], r.stderr[-1500:])
    r = subprocess.run([H + "/crash.py", p + ".run", "600", "1"], capture_output=True, text=True, env=os.environ | {"JOBS": "1"} | {"OPS": f[2] if len(f) % 2 else "write append mkdir"}); w = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]; return n, r.returncode, w[0][:150] if w else r.stderr[-300:]
faults = {n: f for n, f in faults.items() if not sys.argv[2:] or n == "nothing" or any(w in n for w in sys.argv[2:])}
rs = []; bad = [(n, x) for n, f in faults.items() for x in f[:len(f) // 2 * 2:2] if text.count(x) != 1]; assert not bad, bad
with ThreadPoolExecutor(4) as x:
    for n, c, w in x.map(one, enumerate(faults.items())): rs.append(bool(c) != (n == "nothing")); print("noticed " if c else "passes  " if n == "nothing" else "MISSED  ", n, "|", w, flush=True)
assert all(rs); print(len(rs) - 1, "planted mistakes noticed")
