#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""key.py DIR PROGRAM.lean MODULE COMMIT [FILE ..]: one number for all that a proof of run.sh is made of: the text, the files, nano's commit, Lean, and each module of ours in DIR that MODULE or the checker imports, or that one of these imports. UNPROVEN test glue."""
import hashlib, os, re, subprocess, sys
D, text, module, commit, *files = sys.argv[1:]; todo = [module, "Reads", "Same", "Space", "Grow", "Keep"]; ours = []
for m in todo:      # grows while it is read
    f = f"{D}/{m}.lean"
    if m not in ours and os.path.exists(f): ours.append(m); todo += re.findall(r"^import (\S+)", open(f).read(), re.M)
assert {"Space", "Grow", module} <= set(ours), ours
h = hashlib.sha256(commit.encode() + subprocess.run(["lean", "--version"], check=True, capture_output=True).stdout)
for f in [text, *files] + [f"{D}/{m}.lean" for m in sorted(ours)]: b = open(f, "rb").read(); h.update(f"{os.path.basename(f)} {len(b)}\n".encode() + b)
print(h.hexdigest())
