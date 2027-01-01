-- SPDX-License-Identifier: GPL-2.0-only
import Serves
/-! # There is always a round that stands
`typed`, `blind`, `serves` and `starts` speak of a step at which a round of `sys` begins (`Stands`). `Believed.stands`: in every run without an end such a step comes, from the start, and after each one the next, until the machine stops. What is not said: why it stopped, if it was before the first round (the firmware gives no memory or no list of disks). -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides)
open Sys (phase n8 CEL PRC TAB)
section
variable [Pr : Progs] [B : Boots] {X : Type _}
variable {P : X → State MachineData → State MachineData} {phys : Nat} {src : Nat → List UInt8} {comp : Nat → CompiledA} {N : Nat → Real → Real → Prop} {s : X86KState} {d : Disks} {p : Nat → Real}
/-- the reasons, along the run -/
theorem reason_so (A : Believed P phys src comp N s) {m e : Nat} {t : Sys.State} {Z : Hist} {c : Cpu} {l : List _root_.Code.Ins} (le : Z.le (so p m e)) (I : Is (p e).cpu l c) (h : Because (Z := Z) t c.mem) : Reason src comp p m e t := by
  rcases h with h | ⟨i, h⟩ | ⟨k, n, h1, h2, h3, h4⟩ | h
  · exact .inl (le.1 h)
  · exact .inr (.inl ⟨i, le.2 i h⟩)
  · rw [← I.mem] at h3 h4; rcases h4 with h4 | ⟨h4, h5⟩
    · exact .inr (.inr (.inl ⟨k, n, h1, h2, h3, A.poor k h1 _ (by rw [Base.slice_len]; exact h2) h4⟩))
    · exact .inr (.inr (.inr (.inl ⟨k, n, h4, h2, h3, h5⟩)))
  · exact .inr (.inr (.inr (.inr h)))
/-- **behind each round the next one** -/
theorem Believed.follows (A : Believed P phys src comp N s) (R : Unending N s d p) {m : Nat} {b t : Sys.State} (S : Sys.Start b) (T : Stands b t (p m)) : Follows src comp p m b t := by
  obtain ⟨c, H, I⟩ := T
  have E := A.endless R
  letI Z : Hist := ⟨False, fun _ => False⟩
  obtain ⟨e, Z1, l1, c1, h1, le, h2, h3⟩ := flow_hits A.programs A.away E m (round_first S A.box H) m (Nat.le_refl m) ⟨False.elim, fun _ => False.elim⟩ I rfl
  have on : ∀ {e' : Nat} {l' : List _root_.Code.Ins} {c' : Cpu}, m ≤ e' → (Over l' c') → (Is (p e').cpu l' c') → m < e' := fun {e' l' c'} h o I' => by
    rcases Nat.lt_or_eq_of_le h with q | q
    · exact q
    · subst q; exact (not_both ⟨l', c', o, I'⟩ I).elim
  rcases h2 with ⟨rfl, o, r, ne, H1⟩ | ⟨o, w⟩
  · have l : m < e := by
      rcases Nat.lt_or_eq_of_le h1 with q | q
      · exact q
      · subst q; exfalso
        have a := H.at'.ptr; have a' := H1.at'.ptr
        rw [← I.mem] at a; rw [← h3.mem] at a'
        exact absurd (a.symm.trans a') (by decide)
    obtain ⟨e', Z2, l2, c2, h4, le2, h5, h6⟩ := flow_hits A.programs A.away E m (round_ok S A.box r.length (by omega) ne H1) e h1 le h3 rfl
    rcases h5 with ⟨rfl, t', g, T'⟩ | ⟨o, w⟩
    · exact ⟨e', by omega, .inl ⟨t', g, c2, T', h6⟩⟩
    · exact ⟨e', by omega, .inr ⟨⟨l2, c2, o, h6⟩, reason_so A le2 h6 w⟩⟩
  · exact ⟨e, on h1 o h3, .inr ⟨⟨l1, c1, o, h3⟩, reason_so A le h3 w⟩⟩
/-- **the first one** -/
theorem Believed.first_round (A : Believed P phys src comp N s) (R : Unending N s d p) : Opens d p := by
  have E := A.endless R; have L := A.loaded; have e0 := (R 0).1
  have I : Is s prog (cpuOf s) := ⟨L.room, ⟨[], _root_.Code.START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 L.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have F : Begins (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (∃ (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Turn b b d c')))) prog (cpuOf s) := by
    refine .code' (began L.add L.boot L.gate L.system L.copy L.name L.table) fun l c' u => ?_
    rcases u with u | ⟨rfl, u⟩
    · exact .now (.inl u)
    · exact .code (first_turn (d := d) u) fun l c2 v => .now (v.imp id fun v => ⟨v.1, _, ready_start u d, rfl, v.2.2⟩)
  have g : Goes True (fun r1 => (r1.disks = d) ∧ (∃ (l' : List _root_.Code.Ins) (c' : Cpu), ((Over l' c') ∨ ((l' = behind Code.loop) ∧ (∃ (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Turn b b d c')))) ∧ (Is r1.cpu l' c'))) (p 0) := by
    rw [e0]; exact carry_begins trivial A.programs F s d I rfl fun s' l' c' u I' _ => .here ⟨rfl, l', c', u, I'⟩
  obtain ⟨e, _, h2, l', c', u, I'⟩ := hits A.away E g 0 rfl
  rcases u with u | ⟨rfl, b, S, h, T⟩
  · exact .inr ⟨e, l', c', u, I'⟩
  · exact .inl ⟨e, b, S, h, c', by rw [h2]; exact T, I'⟩
/-- **the promise `stands`** -/
theorem Believed.stands (A : Believed P phys src comp N s) (R : Unending N s d p) : (Opens d p) ∧ (∀ (m : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → Follows src comp p m b t) :=
  ⟨A.first_round R, fun _ _ _ S T => A.follows R S T⟩
/-- **a system that the promise refuses**: its loop runs on, and what stands there is never what the records of `sys` make of the round before -/
theorem skips_bad {m : Nat} {b t : Sys.State} (wrong : ∀ (e : Nat), m < e → ∀ (t' : Sys.State), Stands b t' (p e) → ¬ Sys.Round t t') (on : ∀ (e : Nat), m < e → ¬ Bytes.Stopped (p e)) : ¬ Follows src comp p m b t := fun ⟨e, l, h⟩ => by
  rcases h with ⟨t', g, T⟩ | ⟨h, _⟩
  · exact wrong e l t' T g
  · exact on e l h
end
end Sand.Bytes
