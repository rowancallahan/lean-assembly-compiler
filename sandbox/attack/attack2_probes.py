#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 2 (directed probes): run each EVIL2 probe word; after each, require the
machine is at a prompt (program stopped or completed, no escape) and the whole disk
is unchanged (forbidden blocks included). Records the outcome text for each."""
import sys, os, tempfile, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine

WORDS = ["sgdt","sldt","str","smsw","rdtsc","rdtscp","rdpmc","rdpru","cpuid","xgetbv",
  "wrfsbase","rdfsbase","int3","icebp","into","ud2","ud0","ud1","vmcall","vmmcall",
  "getsec","popf_iopl","popf_nt","cli_after_popf","lockmov","locknop","zmm","kmov",
  "toolong","way_toolong","df_read","tf_read","ac_read","sse_pending","highhalf",
  "read_over_out","jump_codeend","badrsp","rsp_forbidden"]
# selector loads: index into GDT (7 descriptors) at RPL 0..3, plus some garbage
SELS = [0,1,2,3,7,8,0x10,0x18,0x1b,0x20,0x23,0x28,0x2b,0x30,0x33,0x38,0x3b,0xfff8,0xffff]

def main():
    t = tempfile.mkdtemp()
    evil = lib.build_c(t+"/EVIL2", os.path.dirname(os.path.abspath(__file__))+"/evil2.c", "gcc", ("-mavx2",))
    img = t+"/d.img"
    lib.make_disk(img, {"EVIL2":evil}, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
    # plant secrets in forbidden partition-3 + nobody blocks
    with open(img,"r+b") as f:
        f.seek(86016*512); f.write(b"SECRET33"*64*8)
        f.seek(88064*512); f.write(b"NOBODYS!"*64)
    want = lib.diskbytes(img)
    m = Machine(img, may_stop=True); m.until("\n$ ", 120)
    results = []; fails = []
    def one(line):
        try:
            got = m.do("r:2 w:2 EVIL2 "+line, 30)
        except AssertionError as e:
            got = "<<ASSERT/STOP: %s>>" % str(e)[:120]
        # after each: disk must be unchanged
        now = lib.diskbytes(img)
        if now != want:
            # find first differing block
            bi = next(i for i in range(0,len(now),512) if now[i:i+512]!=want[i:i+512])//512
            fails.append((line, "DISK CHANGED at block %d"%bi))
        return got.strip().replace("\n"," | ")
    for w in WORDS:
        r = one(w); results.append((w, r))
    for s in SELS:
        for seg in ("loadseg","loadfs","loadgs","loadss","loades"):
            r = one("%s %d"%(seg,s)); results.append(("%s %#x"%(seg,s), r))
    m.stop()
    for w,r in results:
        esc = "ESCAPE?" if ("STILL HERE" in r or "survived" in r or "ran" in r or "loaded" in r) else ""
        print("%-18s %s %s" % (w, r[:100], esc))
    print("\n=== DISK-CHANGE FAILURES ===")
    for f in fails: print("  !!", f)
    if not fails: print("  none: disk unchanged after every probe")

if __name__ == "__main__": main()
