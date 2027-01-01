-- SPDX-License-Identifier: GPL-2.0-only
import Tool
/-! # The compiled programs of nano, run once each on real places
real.lean DIR: runs DIR/boxtables and DIR/boxgates, compares each byte with what Lean says that the program gives (Tool.lean speaks of that), sets the marks, and looks whether the tables are then what `Good` asks, by computing it. TEST. -/
open Level
def run (f : String) (x : List UInt8) : IO ByteArray := do
  let c ← IO.Process.spawn { cmd := f, stdin := .piped, stdout := .piped }
  let (i, c) ← c.takeStdin; i.write (ByteArray.mk x.toArray); i.flush; let _ := i
  let o ← c.stdout.readBinToEnd; if (← c.wait) ≠ 0 then throw (.userError s!"{f} failed")
  return o
def need (b : Bool) (t : String) : IO Unit := unless b do throw (.userError s!"FAIL {t}")
def setAll (b : ByteArray) (from' n : Nat) (f : Nat → Nat) : ByteArray := (List.range n).foldl (init := b) fun b i =>
  let e := f (word (fun q => b.get! q) (from' + i * 8)); (List.range 8).foldl (init := b) fun b j => b.set! (from' + i * 8 + j) (UInt8.ofNat (e / 256 ^ j))
def one (dir : String) (phys : Nat) (p : Box.Places) (w : Gat.Ways) : IO Unit := do
  let t ← run (dir ++ "/boxtables") p.write; need (t.toList == Box.m p.write) "boxtables gives other bytes than Lean"; need (t.size = 16384) "refused"
  let g ← run (dir ++ "/boxgates") w.write; need (g.toList == Gat.m w.write) "boxgates gives other bytes than Lean"; need (g.size = 4256) "size"
  let state := fun (t g : ByteArray) => (⟨⟨0, 0x23, 2, 0, 0x1B⟩, (), ⟨0x80010035, p.tables, 0x300024, 0xD00, 0, w.gdt, 55, w.idt, 4095, w.tss, 103, 0, 0x400, phys⟩, fun q =>
    if p.tables ≤ q ∧ q < p.tables + 16384 then t.get! (q - p.tables) else if w.gdt ≤ q ∧ q < w.gdt + 56 then g.get! (q - w.gdt) else if w.tss ≤ q ∧ q < w.tss + 104 then g.get! (56 + q - w.tss) else if w.idt ≤ q ∧ q < w.idt + 4096 then g.get! (160 + q - w.idt) else 0, ⟨⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩⟩⟩ : State Unit)
  let o := ours phys p w; let whole := fun (s : State Unit) => closed phys o.tlo o.thi o.free s.mem 4 (bits 12 40 p.tables * 4096) ⟨0, true, true, true⟩
  need (!whole (state t g)) "without the marks the tables pass"
  let s := state (setAll t 0 2048 marks) (setAll g 8 4 used)
  need (whole s) "the page tables"
  need ((List.range 256).all fun n => gate s n = ⟨w.stubs + 16 * n, 8, 0, 14, if n = 128 then 3 else 0, true⟩) "a gate"
  need (line s 8 = 0x00AF9B000000FFFF ∧ line s 0x1B = 0x00CFF3000000FFFF ∧ line s 0x23 = 0x00AFFB000000FFFF ∧ s.read (w.tss + 4) = w.stack) "a segment, or the stack"
  let flat := fun (a n : Nat) => (List.range n).all fun i => translate s.mem p.tables (a + i) = some ⟨a + i, false, true, true⟩
  need (flat w.gdt 56 && flat w.idt 4096 && flat w.tss 104 && flat (w.stack - 48) 48 && flat w.stubs 4096) "a place"
def main (a : List String) : IO Unit := do
  let [dir] := a | throw (.userError "real.lean DIR")
  let w := fun (b : Nat) => (⟨b + 0x8000, b + 0x80A0, b + 0x8038, b + 0x8000, b + 0x4000⟩ : Gat.Ways)
  one dir 36 ⟨0x1340000, 0x1000000, 0x2000000, 0x2200000, 0x2400000, 0x3400000, 22⟩ (w 0x1000000)      -- like the sandbox's first process
  one dir 52 ⟨2 ^ 50, 0x7FE00000, 2 ^ 50 + 0x200000, 2 ^ 49, 2 ^ 48, 2 ^ 47, 448⟩ (w 0x7FE00000)      -- high places, and as much work memory as there can be
  need ((← run (dir ++ "/boxtables") (⟨0x1340000, 0x1000000, 0x1000000, 0x2200000, 0x2400000, 0x3400000, 22⟩ : Box.Places).write).size = 0) "code in the page of ring 0 is not refused"
  IO.println "ok nano's compiled boxtables and boxgates: the bytes that Lean says; with the marks as `Good` asks, without them not"
