#!/usr/bin/env python3
"""challenge.py TEXT.md JOINT > Challenge.lean: the headline theorems as the text shown to the owner words them (its Lean blocks), every proof replaced by sorry.
From JOINT (Main/Joint.lean) only the imports, `namespace` and `open` lines are taken. The judge is `lake comparator`."""
import re, sys
text, joint = open(sys.argv[1]).read(), open(sys.argv[2]).read()
blocks = re.findall(r"```lean\n(.*?)```", text, re.S)
def item(start):
    got = {m[0].strip() for b in blocks for m in re.finditer(r"(?ms)^" + re.escape(start) + r".*?(?=\n\n|\Z)", b)}
    got = {g for g in got if "EmittedModel" not in g and "envPre" not in g}; assert len(got) == 1, (start, len(got)); return got.pop()
head = joint[joint.index("\nimport ") + 1:joint.index("/-! ## The words of the statement")]
W = sys.argv[3:]
print("-- made by challenge.py; do not edit\n" + head + "\n\n".join([item("def Consts"), item("def MainIs"), item("structure PreludeOk")] + [item("theorem " + n + " ") + " := sorry" for n in W]) + "\n\nend Joint")
