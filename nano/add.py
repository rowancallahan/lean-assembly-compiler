#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""add.py NAME words|text 'HELP': one more of nano's tools (Testing/programs/cli) in every place that names them. `words`: it looks only at its words; `text`: it reads a file or what comes through `|`. Then ./check.sh, which finds out if a place is missing, and code/run.sh.
UNPROVEN GLUE, but nothing rests on it: what it writes is what Lean checks. Not for our own programs, nor for tools that take files and options together."""
import os, re, subprocess, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)) + "/.."); name, kind, line = sys.argv[1:]; assert kind in ("words", "text") and re.fullmatch("[a-z][a-z0-9]{0,7}", name), "a name has up to 8 letters"
def put(p, *l):
    t = open(p).read()
    for a, b in l: t, n = re.subn(a, b, t, count=2, flags=re.S | re.M); assert n == 1, (p, n, a)
    open(p, "w").write(t)
texts = lambda s: re.findall(r'txt "(\w+)"', s)
walk = open("proofs/Walk.lean").read(); names = texts(re.search(r"^def names .*", walk, re.M)[0]); alone = texts(re.search(r"^def alone .*", open("spec/Session.lean").read(), re.M)[0]); assert name not in names, name
at = names.index("help") + len(alone) if kind == "words" else len(names)      # those without a text stand behind `help`
names.insert(at, name); alone += [name] * (kind == "words"); last = names[at - 1]; more = [(n, i + 1) for i, n in enumerate(names)][names.index("help") + 1:]
key = lambda n: (9 if len(n) == 8 else 8, "0x" + n.encode()[::-1].hex()); show = lambda l: ", ".join(f'txt "{n}"' for n in l)
put("nano/step.lean", (r"(0x706c6568 == 1 then 13 else\n).*?(  if named 8 x p 0x736c )", lambda m: m[1] + "".join(f"  if named {key(n)[0]} x p {key(n)[1]} == 1 then {i} else\n" for n, i in more) + m[2]), (r"11 < t && t < \d+", f"11 < t && t < {13 + len(alone)}"))
put("proofs/Walk.lean", (r"^def names .*?$", f"def names : List Text := [{show(names)}]"), (r'(if t = txt "help" then 13 else ).*?0 : UInt64\)', lambda m: m[1] + "".join(f'if t = txt "{n}" then {i} else ' for n, i in more) + "0 : UInt64)"),
    (r', key 0x736c \(txt "ls"\)', f', key{"9" * (len(name) == 8)} {key(name)[1]} (txt "{name}") (by decide +kernel) (by decide) (by decide), key 0x736c (txt "ls")'))
put("proofs/Many.lean", (r"(MANY\" => )(\d+)", lambda m: m[1] + str(int(m[2]) + 1)), (r"(TOOLS\" => )(\d+)", lambda m: m[1] + str(int(m[2]) + 1)))
put("proofs/Phases.lean", (r"number c.tool < \d+", f"number c.tool < {13 + len(alone)}")); put("proofs/Walk.lean", (r"^theorem number_late.*?^theorem", lambda m: re.sub(r"number t < \d+", f"number t < {13 + len(alone)}", m[0])))
put("start/base.lean", (f'"{last}"(?=[],])', f'"{last}", "{name}"')); put("spec/tools.sh", (r'^(TOOLS=".*?)"', rf'\1 {name}"'))
put("proofs/Loop.lean", (rf"^(  ⟨\.input, Tool\.{last}\.m, .*?⟩)(,?\]?)$", lambda m: f"{m[1]},\n  ⟨.input, Tool.{name}.m, Tool.{name}.spec, fun a i h => Tool.{name}.{name}_correct a [] i rfl h⟩{m[2]}"))
put("proofs/Shelf.lean", (rf'^(  ⟨"{last}", .*?⟩)(,?\]?)$', lambda m: f'{m[1]},\n  ⟨"{name}", Tool.{name}.m, short Tool.{name}.m⟩{m[2]}'))
def row(m): return m[1] + ",\n".join(sorted(m[2].split(",\n") + [f'  (txt "{name}", txt "{line}", some Tool.{name}.spec)'], key=lambda r: texts(r)[0])) + "]\n"
put("spec/Session.lean", (r"(^def table .*?\[\n)(.*?)\]\n", row), (r"^def alone .*?$", f"def alone : List Text := [{show(alone)}]"))
# the text of `help`, taken from the table; Lean compares the two
rows = re.search(r"^def table .*?\[\n(.*?)\]\n", open("spec/Session.lean").read(), re.S | re.M)[1]; rest = re.search(r"^def helpText .*?\n(?=\n|/--|def )", open("spec/Session.lean").read(), re.S | re.M)[0]
text = "".join(a + b + "\n" for a, b in re.findall(r'^  \(txt "(.*?)", txt "(.*?)", ', rows, re.M)) + "".join(s.replace("\\n", "\n") for s in re.findall(r'txt "(.*?)"', rest))
new = subprocess.run(["nano/words.py", "words"], input=text, capture_output=True, check=True, text=True).stdout; n = new.count("\ndef ")
put("nano/help.lean", (r"^def words0 .*?^def words \(x[^\n]*\n", lambda _: new)); put("proofs/HelpView.lean", (r"simp only \[words0,.*?words, lit_eight\]", "simp only [" + ", ".join(f"words{i}" for i in range(n)) + ", words, lit_eight]"))
