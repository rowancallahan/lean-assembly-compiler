"""enumrec.py: the type records of every program in the case files of enums, `Bool`, `==` and their mix with structures (../enumnative, ../boolnative, ../enumeq): `chk.nano` compares them with
the text, and the rules with the code and with B2.bin; leanrec.py then compares them with Lean's environment.  Run build.sh first.  Test glue, proves nothing."""
import importlib.util, os, shutil, sys, chk
H = os.path.dirname(os.path.abspath(__file__)); sys.path.append(H + "/../enumnative"); D = chk.S + "/enumrec"; shutil.rmtree(D, ignore_errors=True); os.makedirs(D); n = rows = 0
for f in ["enumnative/cases", "boolnative/cases", "enumeq/cases", "enumeq/mix"]:
    sys.path.insert(0, os.path.dirname(f"{H}/../{f}")); sys.modules.pop("cases", None)   # `from cases import` means the file's own folder
    s = importlib.util.spec_from_file_location(f.replace("/", "_"), f"{H}/../{f}.py"); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    for k, (t, a) in enumerate([(t, 1) for t in m.ACC.values()] + [(t, 0) for _, t in m.REJ.values()]): open(f"{D}/{s.name}_{'acc' if a else 'rej'}{k}.src", "w").write(t)
v = chk.nano(D)
late = [k for k, x in v.items() if x == "CODE refuses"]; assert len(late) == 1 and "| ofNat1 |" in open(f"{D}/{late[0]}.src").read(), late   # the code refuses every name that starts like `ofNat` (Typ.lean, `t245`)
for k, x in v.items(): assert k in late or (x == "ACCEPT") == ("_acc" in k), (k, x); n += x == "ACCEPT"
for k, x in v.items(): rows += len(open(f"{D}/{k}.rec").readlines()) if x == "ACCEPT" else 0
print(f"{len(v)} programs, {n} accepted, {rows} records as the text says; BAD 0"); assert n > 170 and rows > 200
