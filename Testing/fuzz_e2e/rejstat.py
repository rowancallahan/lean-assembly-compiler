import sys, random, tempfile
import gen
from nano import *
# acceptance rate per generated feature: ablate by testing sub-expressions
import collections
C = collections.Counter()
for sd in range(int(sys.argv[1]), int(sys.argv[2])):
    src = gen.program(sd)
    with tempfile.TemporaryDirectory() as t:
        ok = bool(compile_rv(src, t))
    kind = "loop" if "def f" in src else "expr"
    C[(kind, ok)] += 1
    if not ok and len(src) < 330 and C["shown"] < int(sys.argv[3]): C["shown"] += 1; print(src)
print(C)
