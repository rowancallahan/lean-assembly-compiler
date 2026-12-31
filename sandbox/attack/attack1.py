#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 1: full register/state dump at ring-3 entry, compared across runs that
differ in (a) the program run before, (b) secrets planted in forbidden blocks.
Any difference, or any non-pattern/kernel bytes, is examined."""
import sys, os, tempfile, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk

GP = ["rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"]
SEG = ["cs","ds","es","fs","gs","ss"]

def decode(rec):
    d = {}
    for i,n in enumerate(GP): d[n] = struct.unpack_from("<Q", rec, i*8)[0]
    d["rflags"] = struct.unpack_from("<Q", rec, 128)[0]
    for i,n in enumerate(SEG): d[n] = struct.unpack_from("<Q", rec, 136+i*8)[0]
    d["xcr0"] = struct.unpack_from("<Q", rec, 184)[0]
    fx = rec[256:256+512]
    d["mxcsr"] = struct.unpack_from("<I", fx, 24)[0]
    d["fcw"] = struct.unpack_from("<H", fx, 0)[0]
    # x87 st0..7 at fx+32, 16 bytes each (10 used)
    d["st"] = [fx[32+i*16:32+i*16+10].hex() for i in range(8)]
    # xmm0..15 at fx+160, 16 bytes each
    d["xmm"] = [fx[160+i*16:160+i*16+16].hex() for i in range(16)]
    xs = rec[1024:1024+832]
    d["xsave_hdr"] = xs[512:512+64].hex()
    # ymm hi at offset 576 in xsave area (AVX state), 16 bytes each
    d["ymmhi"] = [xs[576+i*16:576+i*16+16].hex() for i in range(16)]
    return d

def dump_cmp(label, a, b):
    da, db = decode(a), decode(b)
    diffs = []
    for k in da:
        if da[k] != db[k]:
            diffs.append((k, da[k], db[k]))
    return da, db, diffs

def scan_poison(rec, pat):
    """return list of (offset) where byte==pat for a run of >=8 (ignoring the GP-reg area 0..128 and xsave legacy regions we control)."""
    hits = []
    run = 0; start = 0
    for i,byv in enumerate(rec):
        if byv == pat:
            if run == 0: start = i
            run += 1
        else:
            if run >= 16: hits.append((start, run))
            run = 0
    if run >= 16: hits.append((start, run))
    return hits

def run_scenario(efi_files, cmds, wfirst, nblk=4, pat=None):
    """Boot once, run cmds (list of typed lines), return the 4 exfil blocks after
    the last command that was DUMP (dump writes blocks wfirst..wfirst+3)."""
    t = tempfile.mkdtemp()
    img = t + "/d.img"
    lib.make_disk(img, efi_files, read=[(0, disk.BLOCKS)], write=[(83968, disk.BLOCKS-83968)])
    # plant secret in forbidden partition 3 (block 86016) and nobody-blocks 88064
    if pat is not None:
        with open(img, "r+b") as f:
            f.seek(86016*512); f.write(bytes([pat])*512*8)
            f.seek(88064*512); f.write(bytes([pat^0xFF])*512)
    from machine import Machine
    m = Machine(img)
    m.until("\n$ ", 120)
    for c in cmds:
        m.do(c, 240)
    m.stop()
    rec = lib.readblock(img, wfirst, nblk)
    return rec

if __name__ == "__main__":
    tmp = tempfile.mkdtemp()
    dumpbin = lib.build_asm(tmp+"/DUMP", open(os.path.dirname(os.path.abspath(__file__))+"/dump.S").read())
    poisonbin = lib.build_asm(tmp+"/POISON", open(os.path.dirname(os.path.abspath(__file__))+"/poison.S").read())
    files = {"DUMP": dumpbin, "POISON": poisonbin}
    print("DUMP=%d bytes POISON=%d bytes" % (len(dumpbin), len(poisonbin)))
    W = 83968
    # Scenario A: fresh boot, just DUMP, secret pat 0xAA in forbidden blocks
    recA = run_scenario(files, ["w:2 DUMP"], W, pat=0xAA)
    # Scenario B: POISON then DUMP, secret pat 0x55
    recB = run_scenario(files, ["w:2 POISON", "w:2 DUMP"], W, pat=0x55)
    # Scenario C: fresh boot, just DUMP, secret pat 0x55 (same prog as A, diff secret)
    recC = run_scenario(files, ["w:2 DUMP"], W, pat=0x55)

    da, db, diffs_AB = dump_cmp("A vs B", recA, recB)
    dc = decode(recC)
    print("\n=== Entry state, scenario A (fresh boot, DUMP only) ===")
    for k in GP+["rflags"]+SEG+["xcr0","mxcsr","fcw"]:
        print("  %-7s %#x" % (k, da[k]))
    print("  xmm0 ", da["xmm"][0], " xmm1", da["xmm"][1])
    print("  ymmhi0", da["ymmhi"][0])
    print("  st0  ", da["st"][0])
    print("\n=== Diffs A (fresh) vs B (after POISON) ===")
    for k,va,vb in diffs_AB:
        print("  %-7s A=%s B=%s" % (k, va if not isinstance(va,list) else "list", vb if not isinstance(vb,list) else "list"))
    # list-valued fields
    for lk in ("xmm","ymmhi","st"):
        for i in range(len(da[lk])):
            if da[lk][i] != db[lk][i]:
                print("  %s[%d] A=%s B=%s" % (lk,i,da[lk][i],db[lk][i]))
    print("\n=== Diffs A vs C (fresh boots, different forbidden-block secret) ===")
    _,_,diffs_AC = dump_cmp("A vs C", recA, recC)
    for k,va,vb in diffs_AC: print("  %-7s A=%s C=%s" % (k,va,vb))
    for lk in ("xmm","ymmhi","st"):
        for i in range(len(da[lk])):
            if da[lk][i] != dc[lk][i]:
                print("  %s[%d] A=%s C=%s" % (lk,i,da[lk][i],dc[lk][i]))
    # scan exfil for poison patterns leaking from prior POISON (0xAA) in scenario B
    print("\n=== Poison-byte scan in scenario B exfil (looking for 0xAA runs >=16) ===")
    print("  ", scan_poison(recB, 0xAA))
    print("=== Forbidden-secret scan: 0x55 runs in A? (A had 0xAA secret, should be none from secret) ===")
    print("  B 0x55 runs:", scan_poison(recB,0x55)[:5])
