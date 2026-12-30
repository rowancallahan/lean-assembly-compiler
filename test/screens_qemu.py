#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""screens_qemu.py OUTDIR LEANDIR LINES [SEED] NANO: after nano/next/build.sh with EFI=1 and screens.py: the shell on a machine: QEMU, its firmware, one or two FAT32 disks made to deceive, scripts and hostile lines; every picture that is seen, read back pixel by pixel, against spec/Prompt.lean. UNPROVEN test glue"""
import os, random, sys
import qemu as Q, screens as S
O, N, SEED = Q.O, Q.N, Q.SEED
old = Q.dictionary
def dictionary(font):
    d = old(font); w, h = Q.FONTS[font]
    for look, ink, on in (7, (80, 150, 255), lambda y: True), (8, (0, 220, 0), lambda y: y % 4 < 2): px = tuple(bytes(v for x in range(w) for v in (ink if x < 5 and on(y) else (0, 0, 0))) for y in range(h)); assert px not in d; d[px] = (0, look)
    return d
Q.dictionary = dictionary; Q.spec = lambda cs: [S.spec(c) for c in cs]
SCRIPTS = ["for f in sub/*; do wc \"$f\"; done", "for f in *.txt; do\rif grep -q well \"$f\"; then echo \"$f\"; fi; done", "cat ok.txt fake.txt nix many.txt | head -n 5", "grep well *.txt", "grep -c a *", "x=OK; cat \"$x.TXT\"; echo \"$?\"", "cat *.nix", "echo 'a\r\3", "diff ok.txt fake.txt | sed -n 1,3p", "wc *.txt", "ls | sort | head -n 3",
    "find | du", "find sub void | sort", "du sub", "head -n 1 ok.txt many.txt", "sha256sum odd.bin ok.txt", "false || echo \"$?\"", "echo $x", "sort -u many.txt | tail -n 3", "cat many.txt\r\6\6\2echo a", "printf '%s-%d\\n' a 5 b 6", "help"]
def named(img, ats):      # each name as `ls` says it, short ones of long names and ones with marks too: `*` finds these
    b = open(img, "rb").read(); return {p + d + n: x for d in ("", "sub/") for l in Q.listing(b, d).decode().split("\n") if l[:1].isdigit() and " " in l for n in [l.split(" ")[1]] if (x := Q.listing(b, d + n)) is not None for p in ats}
def machine(two):
    R = random.Random(f"{SEED}/{two}"); some = lambda: {n: R.choice([lambda: Q.hostile(R, 158, ["a", "b.txt"])] * 2 + [lambda: Q.text(R)])() for n in ("a", "b.txt", "c", "sub/deep.txt")}; name = "shell2" if two else "shell"; imgs = [f"{O}/{name}.img"]
    one = Q.disk(imgs[0], 70, {**Q.EVIL, **some()}, f"{O}/small.efi")
    if two: imgs.append(f"{O}/{name}b.img"); fs = {"1:/" + n: b for n, b in one.items()} | {"2:/" + n: b for n, b in Q.disk(imgs[1], 40, {"ok.txt": b"the other disk\n", **some()}, None).items()} | {k: b"1:/ 70 MiB\n2:/ 40 MiB\n" for k in ("/", "//")} | Q.below(imgs[0], "1:/") | Q.below(imgs[1], "2:/")
    else: fs = {n or "/": b for n, b in one.items()} | {"1:/" + n: b for n, b in one.items()} | Q.below(imgs[0], "") | Q.below(imgs[0], "1:/")
    for img, at in zip(imgs, ("1:/", "2:/")): fs |= named(img, [at] if two else ["", at])
    fs = {k: b for n, b in fs.items() for d, s, f in [n.rpartition("/")] for k in {n, d + s + f.upper(), d + s + f.lower()}}; at = "1:/" if two else ""; k = b""; vs = []; assert len(fs) < 256      # the disk knows both
    l = [s.replace("*.", at + "*.").replace(" ok.txt", f" {at}ok.txt").replace("sub", at + "sub") if two else s for s in SCRIPTS] + [S.line(R, vs).replace("\n", "\r").replace("A.TXT", at + "ok.txt").replace("B.TXT", at + "a").replace("E.TXT", at + "b.txt") for _ in range(N)]
    for c in l: k += c.encode("latin1", "replace") + b"\r" + (b"\3" if R.random() < .3 else b"")
    return Q.play(name, "small", imgs, [a for f in imgs for a in ("-drive", "format=raw,file=" + f)], fs, k, R)
SHOWN = {"for": ['ls', 'for f in *.TXT; do if grep -q well "$f"; then echo "$f"; wc < "$f"; fi; done', 'cat MANY.TXT | sort -u | head -n 3 && echo ok || echo "status $?"', 'cat OK.TXT nix; echo "$?"'],
    "refused": ['echo hi > OK.TXT', 'rm OK.TXT; echo gone', 'echo $x', 'x="rm OK.TXT"; "$x"', 'echo "`ls`"', 'echo "$?"', "echo 'a > b, $x'"]}
def shown(name):      # with PICTURES=1: two pictures for README.md, read back and compared as all others
    img = f"{O}/{name}.img"; fs = Q.disk(img, 70, {"ok.txt": b"all is well\n", "notes.txt": b"rent: 100\nwell, nearly\n", "many.txt": b"pear\napple\nfig\napple\nplum\n", "plan.txt": b"nothing here\n"}, f"{O}/small.efi")
    return Q.play(name, "small", [img], ["-drive", "format=raw,file=" + img], {k: b for n, b in fs.items() for k in {n or "/", n.upper(), "1:/" + n.upper()}} | Q.below(img, "") | named(img, ["", "1:/"]), "".join(l + "\r" for l in SHOWN[name]).encode(), random.Random(1))
if __name__ == "__main__":
    bad = 0
    with Q.ProcessPoolExecutor(2) as p:
        for r in (p.map(shown, SHOWN) if "PICTURES" in os.environ else p.map(machine, (False, True))): print(r[:1500], flush=True); bad += r[0] == "B"
    sys.exit(bad)
