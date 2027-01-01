#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""sand86.py OUT: SandBytes.lean and SandCalls.lean: what code/Bytes.lean, Sem86.lean and Calls86.lean prove of the bytes of start/base.lean, for those of sandbox/base.lean. The proofs are the same; here stands what is different: the names, where things lie, 6 programs and not 23, and that BOSS is there, too, and has the window that proofs/Disks.lean speaks of. A place that is not found stops it."""
import os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); O = sys.argv[1]
def make(files, name, head, rules):
    s = ""
    for f in files: t = open(f"{H}/{f}").read(); t = t[t.index("namespace Bytes\n") + 16:]; assert t.endswith("end Bytes\n"); s += t[:-10].split("/-- **a call of a program**")[0]      # that one is in Sand86.lean, for programs here answer in another way
    for old, new in rules: assert old in s, (name, old); s = s.replace(old, new)
    s = head + s + "end Sand.Bytes\n"; p = f"{O}/{name}.lean"
    if not os.path.exists(p) or open(p).read() != s: open(p, "w").write(s)
HEAD = "-- SPDX-License-Identifier: GPL-2.0-only\n-- made by code/sand86.py\n"
OPEN = "open _root_.Code (START Ins Reg labels places rex le8 le4)\n"
make(["Bytes.lean"], "SandBytes", HEAD + "import Part\nimport X86K.KInstM\nimport Moment\nnamespace Sand.Bytes\n", [
  ("open Proven.Top X86K Code Asm JT\n", "open Proven.Top X86K Asm JT\n" + OPEN + "variable [F : Firm]\ntheorem num_START : START = 2147483648 := rfl\n"),
  ("(WORK ≤ a ∧ a < TOP)", "(WORK ≤ a ∧ a < Code.TOP) ∨ (F.boss.toNat ≤ a ∧ a < F.boss.toNat + 0x200000)"),
  ("if a < LIMIT then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else 0\n", "if Mine a then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else if Code.W + Sys.BOS + 0x8000 ≤ a ∧ a < Code.W + Sys.BOS + 0xA000 then (s.core.data.dmem[BitVec.ofNat 64 (F.boss.toNat + (a - (Code.W + Sys.BOS)))]?).getD 0 else 0\n"),
  ("canRead, TABLE, FONTS, Code.W, LIMIT", "Mine, canRead, num_TABLE, num_PROGRAMS, num_REC, num_LIMIT"),
  ("| .num d n => d < 16 ∧ n < 2 ^ 63", "| .num d n => d < 16 ∧ n < 2 ^ 64"),
  ("(e : Same s s' n)", "(e : X86K.Same s s' n)"), ("∧ Same s s' 10", "∧ X86K.Same s s' 10"),
  ("/-- the memory of the model, without", "/-- the window of the base -/\ndef Mine (a : Nat) : Prop := START ≤ a ∧ a < LIMIT\ninstance (a) : Decidable (Mine a) := inferInstanceAs (Decidable (_ ∧ _))\n/-- the memory of the model, without"),
  ("(b : a < LIMIT)", "(b : Mine a)"), ("(h : k < n) : a + k < LIMIT := by", "(h : k < n) : Mine (a + k) := by"), ("num_REC, num_LIMIT] at *; omega", "num_REC, num_LIMIT, num_START] at *; omega"),
  ("by_cases hx : x < LIMIT", "by_cases hx : Mine x"), ("simp only [LIMIT] at", "simp only [Mine, num_LIMIT] at"),
  ("    · simp only [hx, if_false]; rw [if_neg (by have := w.2; omega)]\n", """    · have w1 := w.1; have w2 := w.2; have low := F.low; have bo : Sys.BOS = 536870912 := rfl; simp only [hx, if_false]; simp only [Mine, num_START] at hx; nums at hx w1 w2; rw [if_neg (show ¬ (a ≤ x ∧ x < a + b.length) by omega)]
      exact ite_congr rfl (fun g => by nums at g; rw [bo] at g; rw [m _ (by nums; omega), if_neg (by nums; omega)]) fun _ => rfl
"""),
  ("rcases o with o | o; exact .inl", "unfold canRead at *; rcases o with o | o; exact .inl"),
])
NUM = "num_TABLE, num_PROGRAMS, num_REC, num_LIMIT, num_W, num_WORK, num_TOP"
make(["Sem86.lean", "Calls86.lean"], "SandCalls", HEAD + "import SandBytes\nimport X86K.XRelease\nimport Nano.Expr.EvSem\nimport ProofLemmas\nnamespace Sand.Bytes\n", [
  ("0xA0000000 - 0x88000000", "0x8E000000 - 0x81000000"), ("start/base.lean", "sandbox/base.lean"),
  ("open Proven.Top Proven.Top.Alloc X86K Code Asm JT NanoMain ExprSpec\n", "open Asm JT\n" + OPEN + "variable [F : Firm]\ntheorem num_TOP : Code.TOP = 2382364672 := rfl\n"),
  ("the 23 programs", "the 6 programs"), ("k < 23", "k < 6"), ("  none : ∀ k, 23 ≤ k → ∀ x, P.sem k x = none\n", ""),
  ("  sem : ∀ k < 6, P.sem k = semOf (src k) (comp k)\n", "  /-- if it gives something, then what our function says -/\n  sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = P.sem k x\n  /-- if it gives nothing, it is one that may fail on this input -/\n  poor : ∀ k < 6, ∀ x, x.length ≤ 2 ^ 20 → semOf (src k) (comp k) x = none → P.poor k x\n"),
  ("FONTS + 0x11000 ≤", "Code.PROGRAMS ≤"), ("(comp k).code.length ≤ Code.W", "(comp k).code.length ≤ Code.REC"), ("p + n ≤ Code.W)", "p + n ≤ Code.REC)"),
  ("lab back + 4 ≤ TABLE", "lab Code.back + 4 ≤ Code.TABLE"), ("lab back", "lab Code.back"), ("place back", "place Code.back"), ("Asm.place", "place"),
  ("ofNat TOP", "ofNat Code.TOP"), ("TOP - WORK", "Code.TOP - WORK"), ("o = REC", "o = Code.REC"),
  ("  back : c.reg 15 = place", "  back : c.reg 15 = Sand.place"),
  ("simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP, REC] at", f"have low := F.low; simp only [Own, canRead, {NUM}] at"),
  ("simp only [START, Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP] at", f"have low := F.low; simp only [num_START, Own, canRead, {NUM}] at"),
  ("simp only [START, TABLE] at", "simp only [num_START, num_TABLE] at"), ("0x80002000", "0x80004000"), ("simp only [Code.W, REC] at", "simp only [num_W, num_REC] at"), ("simp only [Code.W] at", "simp only [num_W, num_REC] at"),
  ("by simp only [Code.W, LIMIT]; omega", "by simp only [Mine, num_START]; nums; omega"), ("simp only [TABLE, FONTS] at", "simp only [num_TABLE, num_PROGRAMS] at"), ("simp only [TABLE] at", "simp only [num_TABLE] at"), ("simp only [Code.W]; omega", "simp only [num_W]; omega"),
  ("simp only [FONTS, Code.W] at", "simp only [num_PROGRAMS, num_REC, num_W] at"), ("simp only [FONTS, Code.W, WORK, TOP, REC] at", f"simp only [{NUM}] at"),
  ("simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP] at", f"have low := F.low; simp only [Own, canRead, {NUM}] at"),
])
