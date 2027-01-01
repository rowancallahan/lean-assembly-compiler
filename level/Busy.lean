-- SPDX-License-Identifier: GPL-2.0-only
import One
import There
import Loaded86
/-! # All that is assumed holds together
`Believed` (One.lean) asks for twelve things at once. Here is one machine that has them all (`believed_met`): the firmware `small` (Loaded86.lean), and the processor `letterA` (There.lean), whose programs write a letter. It is a machine whose processes do something: each that begins at 2 GiB has its letter in its memory when it comes back, and has asked `sys` for something (`process_writes`); and there is a state in which one begins (`process_begins`). -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (letterA Rides)
/-- `small`, but its processes do something -/
@[reducible] noncomputable def busy : Boots := { small with ring := Rides letterA 36 }
attribute [local instance] busy six
/-- the six programs, and what `poor` means for them: that they give up -/
@[reducible] noncomputable def named (src : Nat → List UInt8) (comp : Nat → CompiledA) : Progs := { six with poor := fun k x => semOf (src k) (comp k) x = none }
/-- process `j` is ready in this memory, at its first instruction -/
def Begins (j : Nat) (c : Cpu) : Prop := (j < 4) ∧ (Question (Sys.PRC j) (Sys.TAB j) c) ∧ (Sys.Right (view c.mem) j) ∧ (Sys.real (view c.mem) = 0x18E000000) ∧ (Sys.n8 (view c.mem) (Sys.CEL + 56) = 0x10000000) ∧ (Sys.kept (view c.mem) j 16 = 0x80000000)
/-- it has written its letter, and asks -/
def Wrote (j : Nat) (c : Cpu) : Prop := (view c.mem (Sys.MEM j + 0x400000) = 65) ∧ (Sys.kept (view c.mem) j 18 = 128)
/-- what comes back from the firmware, from a process, from `begin`: always the same for the same state -/
noncomputable def gateTo (s : X86KState) : X86KState := open Classical in if h : ∃ s', ∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩ then h.choose else s
noncomputable def bossTo (s : X86KState) : X86KState := open Classical in if h : ∃ s', (Enter s s') ∧ (∀ (j : Nat), Begins j (cpuOf s) → Wrote j (cpuOf s')) then h.choose else s
noncomputable def begunTo (s : X86KState) : X86KState := open Classical in if h : ∃ s', Begun s s' then h.choose else s
/-- the machine -/
def Acts (_ : Nat) (r r' : Real) : Prop := (r'.disks = r.disks) ∧
  (if pcOf r.cpu = busy.gate then (Gate r r') ∧ (r'.cpu = gateTo r.cpu) else if pcOf r.cpu = busy.boss then (Enter r.cpu r'.cpu) ∧ (r'.cpu = bossTo r.cpu) else if pcOf r.cpu = busy.boss + 16 then (Begun r.cpu r'.cpu) ∧ (r'.cpu = begunTo r.cpu) else x86K.step r.cpu = some r'.cpu)
theorem busy_three : (busy.gate ≠ busy.boss) ∧ (busy.gate ≠ busy.boss + 16) ∧ (busy.boss ≠ busy.boss + 16) := by
  have bo : busy.boss = 0x10000000 := by decide +kernel
  rw [bo]; exact ⟨by decide, by decide, by decide⟩
theorem believed_met {src : Nat → List UInt8} {comp : Nat → CompiledA} (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) :
    Believed (Pr := named src comp) (B := busy) letterA 36 src comp Acts (startOf comp s0) := by
  obtain ⟨⟨rb, ro⟩, a1, a2, ⟨w1, w2, w3, w4, w5⟩, b1, b2, b3, b4, b5, b6, b7, _⟩ := loaded_met comp s0 made sem fit; obtain ⟨n1, n2, n3⟩ := busy_three
  refine Believed.mk (Pr := named src comp) (Level.letterA_own) (Level.letterA_wide) (fun k r r' h a b c => ?_) (fun k r r' h a => ?_) (fun k r r' h a => ?_) (fun _ _ _ _ h => h) (fun k r r' h a => ?_) (fun k r q r' q' e h1 h2 _ => ?_) (⟨a2.made, a2.sem, fun _ _ _ _ e => e, a2.low, a2.high, a2.bytes⟩) (fun _ _ _ _ e => e) (⟨rb, ro⟩) (a1) (⟨w1, w2, w3, w4, w5⟩) (⟨b1, b2, b3, b4, b5⟩) (b6) (b7)
  · obtain ⟨h1, h2⟩ := h; rw [if_neg a, if_neg b, if_neg c] at h2; exact ⟨h2, h1⟩
  · obtain ⟨_, h2⟩ := h; rw [if_pos a] at h2; exact h2.1
  · obtain ⟨h1, h2⟩ := h; rw [if_neg (by rw [a]; exact n1.symm), if_pos a] at h2; exact ⟨h2.1, h1⟩
  · obtain ⟨h1, h2⟩ := h; rw [if_neg (by rw [a]; exact n2.symm), if_neg (by rw [a]; exact n3.symm), if_pos a] at h2; exact ⟨h2.1, h1⟩
  · obtain ⟨d1, c1⟩ := h1; obtain ⟨d2, c2⟩ := h2; refine ⟨?_, fun i b hb => by rw [d1, d2]; exact hb⟩
    rw [← e] at c2; split at c1
    · rename_i g; rw [if_pos g] at c2; exact c1.2.trans c2.2.symm
    · rename_i g; rw [if_neg g] at c2; split at c1
      · rename_i g; rw [if_pos g] at c2; exact c1.2.trans c2.2.symm
      · rename_i g; rw [if_neg g] at c2; split at c1
        · rename_i g; rw [if_pos g] at c2; exact c1.2.trans c2.2.symm
        · rename_i g; rw [if_neg g] at c2; exact Option.some.inj (c1.symm.trans c2)
/-! ## It does something -/
open Level (FW frameOf runs_on)
theorem process_writes {s : X86KState} (R : Room s) (pc : pcOf s = busy.boss) {j : Nat} (b : Begins j (cpuOf s)) (d : Disks) (k : Nat) : ∃ (s' : X86KState), (Acts k ⟨s, d⟩ ⟨s', d⟩) ∧ (Enter s s') ∧ (Wrote j (cpuOf s')) := by
  obtain ⟨n1, n2, n3⟩ := busy_three
  suffices h : ∃ s', (Enter s s') ∧ (∀ (j : Nat), Begins j (cpuOf s) → Wrote j (cpuOf s')) by
    have e : bossTo s = h.choose := by unfold bossTo; exact dif_pos h
    have c := h.choose_spec; rw [← e] at c
    exact ⟨bossTo s, ⟨rfl, by dsimp only; rw [if_neg (by rw [pc]; exact n1.symm), if_pos pc]; exact ⟨c.1, rfl⟩⟩, c.1, c.2 j b⟩
  obtain ⟨hj, q, Rt, e1, e2, e16⟩ := b
  generalize hm : view (cpuOf s).mem = m at Rt e1 e2 e16
  have fr : (frameOf m j).rip = 0x80000000 := by unfold frameOf; rw [e16]; rfl
  obtain ⟨v, v1, v2, _, v4, v5, v6⟩ := Level.rides_there Level.letterA_own Level.letterA_wide hj Rt (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) [()] .asked 128 (fun z => z.at'.rip + 2) (by decide) (by decide) (by decide) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun h => by cases h)
  have rp : (runs_on letterA [()] v).at'.rip = 0x80000002 := by show (v.at'.rip + 2) % 2 ^ 64 = _; rw [v1, fr]
  obtain ⟨m9, g1, g2, _, g4⟩ := v6 (by rw [rp]; decide)
  have w := g4 0x400000 (by decide)
  have out : (runs_on letterA [()] v).mem (Sys.real m + Sys.MEM j + 0x400000) = 65 := by
    obtain ⟨r1, r2, _, _, _⟩ := Rt; obtain ⟨sm, g⟩ := Level.places_good hj r1 (Sys.n8_lt _ _) r2
    have H := Level.handed_there (m := m) (R := Sys.real m) (B := Sys.n8 m (Sys.CEL + 56)) hj (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (by rw [e1, e2]; decide)
    show (match Level.translate v.mem v.rights.cr3 0x82000000 with | some p => if p.user && p.write && p.place == Sys.real m + Sys.MEM j + 0x400000 then 65 else v.mem _ | none => v.mem _) = 65
    rw [v5, show Sys.real m + Sys.TAB j = (Sys.pl (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j).tables from rfl, Level.output_page (H.fits hj sm g) v4]
    show (if (true && true && (Sys.real m + Sys.MEM j + 0x400000 == Sys.real m + Sys.MEM j + 0x400000)) = true then (65 : UInt8) else _) = 65
    rw [if_pos (by simp)]
  rw [out] at w
  have beyond : ∀ (i : Nat), 0x12000000 ≤ i → m9 i = m i := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, T⟩ := g1; exact T.boss
  let l : List UInt8 := (List.range 0x12000000).map m9
  have ll : l.length = 0x12000000 := by show (List.map _ _).length = _; rw [List.length_map, List.length_range]
  have nW : Code.W = 2382364672 := rfl
  obtain ⟨s', c1, _, c3⟩ := window_met R Code.W l 0 (by decide) (by rw [ll]; decide)
  have vm : view (cpuOf s').mem = m9 := funext fun i => by
    show memOf s' (Code.W + i) = _; rw [c3]; unfold Base.write; rw [ll]
    by_cases hi : i < 0x12000000
    · rw [if_pos (by omega), Nat.add_sub_cancel_left]; show ((List.range 0x12000000).map m9).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    · rw [if_neg (by omega), beyond i (by omega), ← hm]; rfl
  refine ⟨s', ⟨c1, fun a b qa => ⟨m9, ?_, fun x hx => ?_, fun i _ => by rw [vm], fun i _ => by rw [vm]⟩⟩, fun j' ⟨_, q', _⟩ => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := qa; obtain ⟨q1, q2, q3, q4⟩ := q
    have ow : Code.OWN = 33554432 := rfl
    have ea : a = Sys.PRC j := by have := congrArg UInt64.toNat (a1.symm.trans q1); rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this; omega
    have eb : b = Sys.TAB j := by
      have := congrArg (fun x => (x - busy.add).toNat) (a2.symm.trans q2); simp only [UInt64.add_sub_cancel] at this; rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this; omega
    subst ea eb; rw [show view (cpuOf s).mem = m from hm]; exact g1
  · show memOf s' x = memOf s x; rw [c3]; unfold Base.write; rw [if_neg (by omega)]
  · have ej : j' = j := by
      have ow : Code.OWN = 33554432 := rfl; have h1 := q'.2.2.1; have h2 := q.2.2.1
      have := congrArg UInt64.toNat (q'.1.symm.trans q.1); rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this; unfold Sys.PRC at this h1 h2; omega
    subst ej; unfold Wrote; rw [vm]; exact ⟨w, g2⟩
/-! ## A state in which one begins -/
open Level (digit word_digit word_n8)
def RR : Nat := 0x18E000000
def BB : Nat := 0x10000000
/-- memory of `sys` with the page tables of process 0, the gates, where all lies, and a program at 2 GiB -/
def ready (i : Nat) : UInt8 :=
  if Sys.CEL + 56 ≤ i ∧ i < Sys.CEL + 64 then digit BB (i - (Sys.CEL + 56)) else if Sys.CEL + 64 ≤ i ∧ i < Sys.CEL + 72 then digit RR (i - (Sys.CEL + 64))
  else if Sys.PRC 0 + 960 ≤ i ∧ i < Sys.PRC 0 + 968 then digit 0x80000000 (i - (Sys.PRC 0 + 960)) else if Sys.TAB 0 ≤ i ∧ i < Sys.TAB 0 + 16384 then (Sys.tb RR BB 0).getD (i - Sys.TAB 0) 0 else 0
/-- the 8 KiB in BOSS: segments, task state, gates -/
def gateByte (k : Nat) : UInt8 := let l := Gat.m (Sys.ways BB).write; if k < 56 then l.getD k 0 else if 0x100 ≤ k ∧ k < 0x168 then l.getD (56 + (k - 0x100)) 0 else if 0x1000 ≤ k then l.getD (160 + (k - 0x1000)) 0 else 0
theorem ready_right {m : Sys.Mem} (h : ∀ (i : Nat), i < 0x12000000 → m i = ready i) (g : ∀ (k : Nat), k < 0x2000 → m (Sys.BOS + 0x8000 + k) = gateByte k) : (Sys.Right m 0) ∧ (Sys.real m = RR) ∧ (Sys.n8 m (Sys.CEL + 56) = BB) ∧ (Sys.kept m 0 16 = 0x80000000) := by
  have c : Sys.CEL = 0x1200000 := rfl; have t : Sys.TAB 0 = 0x1340000 := rfl; have p : Sys.PRC 0 = 0x1330000 := rfl; have bs : Sys.BOS = 0x20000000 := rfl
  have b : Sys.n8 m (Sys.CEL + 56) = BB := by
    rw [← word_n8, word_digit (N := BB) (k := 0) fun i hi => by rw [h _ (by omega)]; unfold ready; rw [if_pos (by omega), show Sys.CEL + 56 + i - (Sys.CEL + 56) = 0 + i by omega]]; rfl
  have r : Sys.real m = RR := by
    unfold Sys.real; rw [← word_n8, word_digit (N := RR) (k := 0) fun i hi => by rw [h _ (by omega)]; unfold ready; rw [if_neg (by omega), if_pos (by omega), show Sys.CEL + 64 + i - (Sys.CEL + 64) = 0 + i by omega]]; rfl
  have k : Sys.kept m 0 16 = 0x80000000 := by
    unfold Sys.kept; rw [← word_n8, word_digit (N := 0x80000000) (k := 0) fun i hi => by rw [h _ (by omega)]; unfold ready; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show Sys.PRC 0 + 832 + 8 * 16 + i - (Sys.PRC 0 + 960) = 0 + i by omega]]
  have good : (Sys.tb RR BB 0).length = 16384 := by
    rw [Sys.tb_eq]; refine (Box.box_checked _ ?_).1.2 ?_
    · unfold Box.Places.Small; decide
    · constructor <;> (try unfold Box.Apart) <;> decide
  refine ⟨⟨by rw [r]; decide, by rw [r, b]; exact good, fun i hi => ?_, by rw [b]; decide, ?_⟩, r, b, k⟩
  · rw [r, b, h _ (by omega)]; unfold ready; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [b]; unfold Sys.EG
    have B : BB = 0x10000000 := rfl
    have q : ∀ (x k : Nat), BB + 0x8000 ≤ x → x + k < BB + 0xA000 → m (Sys.BOS + (x + k - BB)) = gateByte (x + k - BB - 0x8000) := fun x k h1 h2 => by exact (congrArg m (by omega)).trans (g (x + k - BB - 0x8000) (by omega))
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · refine (q (BB + 0x8000) k (by omega) (by omega)).trans ?_; rw [show BB + 0x8000 + k - BB - 0x8000 = k by omega]; unfold gateByte; dsimp only; rw [if_pos hk]
    · refine (q (BB + 0x8100) k (by omega) (by omega)).trans ?_; rw [show BB + 0x8100 + k - BB - 0x8000 = 0x100 + k by omega]; unfold gateByte; dsimp only; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · refine (q (BB + 0x9000) k (by omega) (by omega)).trans ?_; rw [show BB + 0x9000 + k - BB - 0x8000 = 0x1000 + k by omega]; unfold gateByte; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem process_begins {s0 : X86KState} (R : Room s0) : ∃ (s : X86KState), (Room s) ∧ (pcOf s = busy.boss) ∧ (Begins 0 (cpuOf s)) := by
  have bo : busy.boss = 0x10000000 := by decide +kernel
  have nW : Code.W = 2382364672 := rfl; have bs : Sys.BOS = 0x20000000 := rfl
  let l : List UInt8 := (List.range 0x12000000).map ready; let g : List UInt8 := (List.range 0x2000).map gateByte
  have ll : l.length = 0x12000000 := by show (List.map _ _).length = _; rw [List.length_map, List.length_range]
  have lg : g.length = 0x2000 := by show (List.map _ _).length = _; rw [List.length_map, List.length_range]
  obtain ⟨s1, c1, _, c3⟩ := window_met R Code.W l 0 (by decide) (by rw [ll]; decide)
  obtain ⟨s2, d1, _, d3⟩ := boss_met (c1.room R) 0x8000 g 0 (Nat.le_refl _) (by rw [lg]; decide)
  have R2 := d1.room (c1.room R)
  let s : X86KState := { s2 with core := { s2.core with pc := ⟨⟨busy.boss.toBitVec⟩⟩, data := { s2.core.data with regs := (s2.core.data.regs.set64 .rcx (UInt64.ofNat (Code.W + Sys.PRC 0)).toBitVec).set64 .rdx (UInt64.ofNat (Code.W + Sys.TAB 0) + busy.add).toBitVec } } }
  have me : memOf s = memOf s2 := mem_same (F := busy.firm) fun _ => rfl
  have vm : ∀ (i : Nat), view (memOf s) i = Base.write (Base.write (memOf s0) Code.W l) (Code.W + Sys.BOS + 0x8000) g (Code.W + i) := fun i => by rw [me]; show memOf s2 _ = _; rw [d3, c3]
  obtain ⟨g1, g2, g3, g4⟩ := ready_right (m := view (memOf s)) (fun i hi => by
      rw [vm]; unfold Base.write; rw [if_neg (by omega), ll, if_pos (by omega), Nat.add_sub_cancel_left]; show ((List.range 0x12000000).map ready).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl) (fun k hk => by
      rw [vm]; unfold Base.write; rw [lg, if_pos (by omega), show Code.W + (Sys.BOS + 0x8000 + k) - (Code.W + Sys.BOS + 0x8000) = k by omega]; show ((List.range 0x2000).map gateByte).getD k 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl)
  refine ⟨s, ⟨R2.base, R2.own⟩, rfl, by decide, ⟨?_, ?_, by decide, by decide⟩, g1, g2, g3, g4⟩
  · show UInt64.ofBitVec (((s2.core.data.regs.set64 .rcx _).set64 .rdx _).get64 .rcx) = _; rw [get64_set64, if_neg (by decide), get64_set64]; rfl
  · show UInt64.ofBitVec (((s2.core.data.regs.set64 .rcx _).set64 .rdx _).get64 .rdx) = _; rw [get64_set64]; rfl
end Sand.Bytes
