#!/usr/bin/env python3
"""classify.py ROWS.json: bucket the (nano rejects, Lean accepts) probes of probe.py by cause (regex on the source); prints counts and members."""
import json, re, sys
from collections import defaultdict
rows = json.load(open(sys.argv[1]))
CL = [  # (class, regex on source after the Prelude-independent text)
 ("shift amount not a numeral", r"(<<<|>>>) \(?(b|1 \+ 2|\(3\))"),
 ("numeral ascription `(n : UInt64)`", r"\(\d+ : UInt64\)|\(a : UInt64\)|\(0 : "),
 ("hex/bin/`_` numeral, >2^64", r"0x|0b|1_000|18446744073709551616"),
 ("comparison/boolean ops != > <= >= && || ! ∧ = true", r"if [^\n]*( != | > | <= | >= | && | \|\| |!\(| ∧ |\) = true)"),
 ("parenthesized condition", r"if \(a == 1\)|if \(rd x 0 == 1\)"),
 ("if as operand w/o parens", r"\+ if |:= \(a \+ if|a \+ if"),
 ("let as operand / ascribed / newline / have", r"\(let v|\+ \(let|let v : UInt64|have v|let v := a \+ 1\n|let v := a\n|let v := rd x i\n|let r := f \(len' x\) x 0 0\n"),
 ("identifier: dotted / unicode", r"def x\.y|def αβ"),
 ("attribute/modifier/command other than whitelisted", r"@\[simp\]|@\[specialize\]|partial |set_option|namespace N|open List in|section|#eval|example :|termination_by|\ndef f2|\ndef z "),
 ("fun / pattern-lambda / do / pipeline operators", r"fun a b c|\| a, b, c =>|<\||\$ g|\|> w|\|> fun|Id\.run|fun n x i a"),
 ("fuel-loop shape", r"Nat\.succ|\.zero|match n with|\(Nat\) →|\(n : Nat\) →|\(x : List UInt8\) → UInt64|\| \(n \+ 1\)|\| 0, _, _|Nat\.zero|\| n \+ 1, x, i, a => a\n  \| 0|Nat -> |f \(n\) x|\(f\) n x|f x \(i \+ 1\) \(a \+ rd x i\) n"),
 ("fuel expression", r"len' x \+ 1|len' x \* 2|\(len x\)\.toNat|x\.length|f 100 x"),
 ("CRLF / layout", r"\r"),
 ("multi-scrutinee / or-pattern / nested / operand match", r"match a, b|match \(a, b\)|\| 0 \| 1|match h :|\(match a|1 \+ match|let v := match|\| _ => match|=> \(match"),
 ("match: other", r"match "),
 ("`m` shape: input x as value, ([] : T), later defs", r":= x\n|then \[\] else x|\(\[\] : List UInt8\)"),
 ("two-level input names etc.", r"\n$"),
]
cnt = defaultdict(list)
for i, c, n, l, src in rows:
    if n or not l: continue
    body = src.split("def w (v")[0] + (src.split("\n", 0)[0] if False else "") + src[src.find("def m"):]
    for name, rx in CL:
        if re.search(rx, src):
            cnt[name].append(i); break
    else: cnt["UNCLASSIFIED"].append(i)
tot = 0
for k, v in cnt.items(): print(len(v), k, v); tot += len(v)
print("total nano-rejects/lean-ok:", tot, "of", len(rows), "probes; nano-ok:", sum(1 for r in rows if r[2]), "; both reject:", sum(1 for r in rows if not r[2] and not r[3]))
