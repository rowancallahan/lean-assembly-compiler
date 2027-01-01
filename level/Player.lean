-- SPDX-License-Identifier: GPL-2.0-only
import Replies
import Assumed
/-! # The machine of the example, and that it does what `Believed` says
`Plays c r r'`: one step, `c` is the key that is pressed then, if any. What comes from the firmware is a good answer (Replies.lean), what comes from a process is what its moves do (Mover.lean), and both are always the same for the same state. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (mover Goes3)
attribute [local instance] able six
/-- a block is read -/
def Reads1 (s : X86KState) : Prop := (¬ Flushing (cpuOf s)) ∧ (∃ (q : UInt64), (Calls (F := Boots.firm (B := able)) 0 q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := able)).read 0))
open Classical in
/-- the block that is read, if one is -/
noncomputable def block1 (r : Real) : List UInt8 := if Reads1 r.cpu then r.disks 0 ((cpuOf r.cpu).reg 8).toNat else []
/-- `s'` is a good answer to the call at `s`; `v`: the block -/
def Answer1 (c : Option Nat) (v : List UInt8) (s s' : X86KState) : Prop := (∀ (d : Disks), block1 ⟨s, d⟩ = v → Gate ⟨s, d⟩ ⟨s', after s d⟩) ∧ (Well c s s')
open Classical in
noncomputable def gate1 (c : Option Nat) (v : List UInt8) (s : X86KState) : X86KState := if h : ∃ s', Answer1 c v s s' then h.choose else s
open Classical in
noncomputable def boss1 (s : X86KState) : X86KState := if h : ∃ s', Enter s s' then h.choose else s
open Classical in
/-- what `begin` says: that the processor has all it needs. (It is called at the labels 122 and 124 only; at the others 0 would be the good answer) -/
noncomputable def clock1 (s : X86KState) : UInt64 := if ∃ n ∈ zeros, (cpuOf s).reg 15 = place n then 0 else 1
def Begun1 (s s' : X86KState) : Prop := (Begun s s') ∧ ((cpuOf s').reg 0 = clock1 s)
open Classical in
noncomputable def begun1 (s : X86KState) : X86KState := if h : ∃ s', Begun1 s s' then h.choose else s
/-- **one step** -/
def Plays (c : Option Nat) (r r' : Real) : Prop :=
  if pcOf r.cpu = able.gate then (r' = ⟨gate1 c (block1 r) r.cpu, after r.cpu r.disks⟩) ∧ (Gate r r') ∧ (Well c r.cpu r'.cpu)
  else if pcOf r.cpu = able.boss then (r' = ⟨boss1 r.cpu, r.disks⟩) ∧ (Enter r.cpu r'.cpu)
  else if pcOf r.cpu = able.boss + 16 then (r' = ⟨begun1 r.cpu, r.disks⟩) ∧ (Begun1 r.cpu r'.cpu)
  else (x86K.step r.cpu = some r'.cpu) ∧ (r'.disks = r.disks)
theorem able_three : (able.gate ≠ able.boss) ∧ (able.gate ≠ able.boss + 16) ∧ (able.boss ≠ able.boss + 16) := by
  rw [able_boss]; exact ⟨by decide, by decide, by decide⟩
theorem able_forward : ∀ (n i : Nat), n < 256 → able.w8 (able.block i + 32) ≠ able.boss + UInt64.ofNat (4 * n) + 0x5800 := fun n _ hn => able_write n hn
theorem plays_gate {c : Option Nat} {r r' : Real} (h : Plays c r r') (g : pcOf r.cpu = able.gate) : (r' = ⟨gate1 c (block1 r) r.cpu, after r.cpu r.disks⟩) ∧ (Gate r r') ∧ (Well c r.cpu r'.cpu) := by unfold Plays at h; rw [if_pos g] at h; exact h
theorem plays_boss {c : Option Nat} {r r' : Real} (h : Plays c r r') (g : pcOf r.cpu = able.boss) : (r' = ⟨boss1 r.cpu, r.disks⟩) ∧ (Enter r.cpu r'.cpu) := by unfold Plays at h; rw [if_neg (by rw [g]; exact able_three.1.symm), if_pos g] at h; exact h
theorem plays_begun {c : Option Nat} {r r' : Real} (h : Plays c r r') (g : pcOf r.cpu = able.boss + 16) : (r' = ⟨begun1 r.cpu, r.disks⟩) ∧ (Begun1 r.cpu r'.cpu) := by unfold Plays at h; rw [if_neg (by rw [g]; exact able_three.2.1.symm), if_neg (by rw [g]; exact able_three.2.2.symm), if_pos g] at h; exact h
theorem plays_code {c : Option Nat} {r r' : Real} (h : Plays c r r') (a : pcOf r.cpu ≠ able.gate) (b : pcOf r.cpu ≠ able.boss) (e : pcOf r.cpu ≠ able.boss + 16) : (x86K.step r.cpu = some r'.cpu) ∧ (r'.disks = r.disks) := by unfold Plays at h; rw [if_neg a, if_neg b, if_neg e] at h; exact h
/-- it is one step, never two -/
theorem plays_one {c : Option Nat} {r a b : Real} (h : Plays c r a) (h' : Plays c r b) : a = b := by
  by_cases g : pcOf r.cpu = able.gate
  · exact (plays_gate h g).1.trans (plays_gate h' g).1.symm
  by_cases g2 : pcOf r.cpu = able.boss
  · exact (plays_boss h g2).1.trans (plays_boss h' g2).1.symm
  by_cases g3 : pcOf r.cpu = able.boss + 16
  · exact (plays_begun h g3).1.trans (plays_begun h' g3).1.symm
  · obtain ⟨a1, a2⟩ := plays_code h g g2 g3; obtain ⟨b1, b2⟩ := plays_code h' g g2 g3
    obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; dsimp only at a1 a2 b1 b2; cases a1.symm.trans b1; rw [a2, b2]
/-- **the firmware always answers** -/
theorem plays_call {c : Option Nat} (hc : ∀ x ∈ c, x < 65536) {r : Real} (R : Room r.cpu) (g : pcOf r.cpu = able.gate) : ∃ (r' : Real), Plays c r r' := by
  have e : ∃ s', Answer1 c (block1 r) r.cpu s' := by
    obtain ⟨s', G, W⟩ := answers able_fair able_apart rfl able_forward R c hc (block1 r)
    refine ⟨s', fun d hd => G d fun i q ns cl e => ?_, W⟩
    obtain rfl : i = 0 := by have := cl.2.2.1; have : i < 1 := this; omega
    rw [← hd]; unfold block1; rw [if_pos ⟨ns, q, cl, e⟩, ← cl.2.2.2.2.2.1]
  have s := e.choose_spec
  have x : gate1 c (block1 r) r.cpu = e.choose := by unfold gate1; exact dif_pos e
  exact ⟨⟨gate1 c (block1 r) r.cpu, after r.cpu r.disks⟩, by unfold Plays; rw [if_pos g, x]; exact ⟨rfl, s.1 r.disks rfl, s.2⟩⟩
theorem plays_clock {c : Option Nat} {r : Real} (R : Room r.cpu) (g : pcOf r.cpu = able.boss + 16) : ∃ (r' : Real), Plays c r r' := by
  have e : ∃ s', Begun1 r.cpu s' := by
    obtain ⟨s', h1, h2, h3⟩ := window_met R Code.REC [] (clock1 r.cpu) (Nat.le_refl _) (by decide)
    exact ⟨s', ⟨h1, by rw [h3]; exact write_nil _ _⟩, h2⟩
  have x : begun1 r.cpu = e.choose := by unfold begun1; exact dif_pos e
  exact ⟨⟨begun1 r.cpu, r.disks⟩, by unfold Plays; rw [if_neg (by rw [g]; exact able_three.2.1.symm), if_neg (by rw [g]; exact able_three.2.2.symm), if_pos g, x]; exact ⟨rfl, e.choose_spec⟩⟩
open Sys (PRC TAB) in
/-- **a process that `sys` lets go on goes on** -/
theorem plays_ring {c : Option Nat} {r : Real} (R : Room r.cpu) (g : pcOf r.cpu = able.boss) {j : Nat} (hj : j < 4) (q : Question (PRC j) (TAB j) (cpuOf r.cpu)) (Rt : Sys.Right (view (memOf r.cpu)) j) (pu : Level.Put (view (memOf r.cpu))) : ∃ (r' : Real), Plays c r r' := by
  have e : ∃ s', Enter r.cpu s' := by
    obtain ⟨m9, h⟩ := Level.goes3_there hj Rt pu
    obtain ⟨s', E, _⟩ := enter_any (B := able) R q h (by obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, T⟩, _⟩ := h; exact T.boss)
    exact ⟨s', E⟩
  have x : boss1 r.cpu = e.choose := by unfold boss1; exact dif_pos e
  exact ⟨⟨boss1 r.cpu, r.disks⟩, by unfold Plays; rw [if_neg (by rw [g]; exact able_three.1.symm), if_pos g, x]; exact ⟨rfl, e.choose_spec⟩⟩
/-- **all that is assumed is so for this machine**, whatever is typed: `K k` is the key that is pressed at step `k` -/
theorem plays_believed {src : Nat → List UInt8} {comp : Nat → CompiledA} (s0 : X86KState) (K : Nat → Option Nat) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) :
    Believed (Pr := named src comp) (B := able) mover 36 src comp (fun k => Plays (K k)) (ableOf comp s0) := by
  obtain ⟨a0, a1, a2, a3, b1, b2, b3, b4, b5, b6, b7, _⟩ := able_loaded comp s0 made sem fit
  refine Believed.mk (Pr := named src comp) (B := able) Level.mover_own Level.mover_wide (fun k r r' h a b c => plays_code h a b c) (fun k r r' h a => (plays_gate h a).2.1) (fun k r r' h a => ?_) (fun _ _ _ _ h => h.1) (fun k r r' h a => ?_) (fun k r q r' q' e h1 h2 A => ?_) a2 (fun _ _ _ _ e => e) a0 a1 a3 ⟨b1, b2, b3, b4, b5⟩ b6 b7
  · obtain ⟨x, E⟩ := plays_boss h a; exact ⟨E, by rw [x]⟩
  · obtain ⟨x, E⟩ := plays_begun h a; exact ⟨E.1, by rw [x]⟩
  · by_cases g : pcOf r.cpu = able.gate
    · have x := (plays_gate h1 g).1; have y := (plays_gate h2 (e ▸ g)).1; rw [x, y, ← e]
      have v : block1 r = block1 q := by
        unfold block1; rw [← e]; split
        · rename_i z; obtain ⟨ns, p, cl, z⟩ := z
          have no : ∀ {C : Prop} (j : Nat), j < 13 → (cpuOf r.cpu).reg 0 = kinds (B := able) j → C := fun j hj x => absurd (z.symm.trans x) (able_apart.read 0 j hj)
          cases A g with
          | read i p' cl' _ h =>
            obtain rfl : i = 0 := by have := cl'.2.2.1; have : i < 1 := this; omega
            rw [cl'.2.2.2.2.2.1]; exact h
          | write i p' cl' z' _ => exact absurd (z.symm.trans z') (able_apart.both 0 i)
          | handle _ z' => exact no 3 (by decide) z'
          | copy _ _ z' => exact no 0 (by decide) z'
          | give _ _ _ z' => exact no 0 (by decide) z'
          | wait z' => exact no 2 (by decide) z'
          | stroke z' => exact no 11 (by decide) z'
          | stall z' => exact no 4 (by decide) z'
          | say z' => exact no 9 (by decide) z'
          | colour z' => exact no 10 (by decide) z'
          | flush n l h1 h2 _ => exact absurd ⟨(n, l), h1, h2⟩ ns
          | forward n hn z' => exact absurd (z.symm.trans z') ((able_apart.forward n hn).2 0)
        · rfl
      refine ⟨by rw [v], fun i b hb => ?_⟩
      show after r.cpu r.disks i b = after r.cpu q.disks i b
      unfold after; split
      · dsimp only; split
        · rfl
        · exact hb
      · exact hb
    · have f : ∀ (i b : Nat), r.disks i b = q.disks i b → r'.disks = r.disks → q'.disks = q.disks → r'.disks i b = q'.disks i b := fun i b hb d1 d2 => by rw [d1, d2]; exact hb
      by_cases g2 : pcOf r.cpu = able.boss
      · have x := (plays_boss h1 g2).1; have y := (plays_boss h2 (e ▸ g2)).1
        exact ⟨by rw [x, y, e], fun i b hb => f i b hb (by rw [x]) (by rw [y])⟩
      by_cases g3 : pcOf r.cpu = able.boss + 16
      · have x := (plays_begun h1 g3).1; have y := (plays_begun h2 (e ▸ g3)).1
        exact ⟨by rw [x, y, e], fun i b hb => f i b hb (by rw [x]) (by rw [y])⟩
      · obtain ⟨x1, x2⟩ := plays_code h1 g g2 g3; obtain ⟨y1, y2⟩ := plays_code h2 (e ▸ g) (e ▸ g2) (e ▸ g3)
        rw [← e] at y1; exact ⟨Option.some.inj (x1.symm.trans y1), fun i b hb => f i b hb x2 y2⟩
end Sand.Bytes
