-- SPDX-License-Identifier: GPL-2.0-only
import Serves
/-! # There is always a round that stands
`typed`, `blind`, `serves` and `starts` speak of a step at which a round of `sys` begins (`Stands`). `Believed.stands`: in every run without an end such a step comes, from the start, and after each one the next, until the machine stops. If it stops before the first round, then because of an answer at the start (`Denied`), or because the program for `sys` gave up on its first input. -/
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
  rcases h with h | ⟨i, h⟩ | ⟨k, n, h1, h2, h3, _, h4⟩ | h
  · exact .inl (le.1 h)
  · exact .inr (.inl ⟨i, le.2.1 i h⟩)
  · rw [← I.mem] at h3 h4; rcases h4 with h4 | ⟨h4, h5⟩
    · exact .inr (.inr (.inl ⟨k, n, h1, h2, h3, A.poor k h1 _ (by rw [Base.slice_len]; exact h2) h4⟩))
    · exact .inr (.inr (.inr (.inl ⟨k, n, h4, h2, h3, h5⟩)))
  · exact .inr (.inr (.inr (.inr h)))
/-- **behind each round the next one** -/
theorem Believed.follows (A : Believed P phys src comp N s) (R : Unending N s d p) {m : Nat} {b t : Sys.State} (S : Sys.Start b) (T : Stands b t (p m)) : Follows src comp p m b t := by
  obtain ⟨c, H, I⟩ := T
  have E := A.endless R
  letI Z : Hist := ⟨False, fun _ => False, fun _ => False, fun _ => False, False⟩
  obtain ⟨e, Z1, l1, c1, h1, le, h2, h3⟩ := flow_hits A.programs A.away E m (round_first (opened b) S A.box H) m (Nat.le_refl m) ⟨False.elim, fun _ => False.elim, fun _ => False.elim, fun _ => False.elim, False.elim⟩ I rfl
  have on : ∀ {e' : Nat} {l' : List _root_.Code.Ins} {c' : Cpu}, m ≤ e' → (Over l' c') → (Is (p e').cpu l' c') → m < e' := fun {e' l' c'} h o I' => by
    rcases Nat.lt_or_eq_of_le h with q | q
    · exact q
    · subst q; exact (not_both ⟨l', c', o, I'⟩ I).elim
  rcases h2 with ⟨rfl, o, r, ne, H1, K1⟩ | ⟨o, w⟩
  · have l : m < e := by
      rcases Nat.lt_or_eq_of_le h1 with q | q
      · exact q
      · subst q; exfalso
        have a := H.at'.ptr; have a' := H1.at'.ptr
        rw [← I.mem] at a; rw [← h3.mem] at a'
        exact absurd (a.symm.trans a') (by decide)
    obtain ⟨e', Z2, l2, c2, h4, le2, h5, h6⟩ := flow_hits A.programs A.away E m (round_ok (opened b) S A.box r.length (by omega) ne H1 K1) e h1 le h3 rfl
    rcases h5 with ⟨rfl, t', g, T', k⟩ | ⟨o, w⟩
    · exact ⟨e', by omega, .inl ⟨t', g, ⟨c2, T', h6⟩, fun f => le2.2.2.1 _ (k.1 f)⟩⟩
    · exact ⟨e', by omega, .inr ⟨⟨l2, c2, o, h6⟩, reason_so A le2 h6 w⟩⟩
  · exact ⟨e, on h1 o h3, .inr ⟨⟨l1, c1, o, h3⟩, reason_so A le h3 w⟩⟩
/-- **the first one** -/
theorem Believed.first_round (A : Believed P phys src comp N s) (R : Unending N s d p) : Opens src comp d p := by
  have E := A.endless R; have L := A.loaded; have e0 := (R 0).1
  have I : Is s prog (cpuOf s) := ⟨L.room, ⟨[], _root_.Code.START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 L.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have F : Begins (fun l c' => ((∃ (n : Nat), (l = behind n) ∧ (Broken n c')) ∨ ((Over l c') ∧ (Order c'.mem 0 512) ∧ (Pr.poor 0 (Base.slice (view c'.mem) 0 512)))) ∨ ((l = behind Code.loop) ∧ (∃ (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Turn b b d c')))) prog (cpuOf s) := by
    refine .code' (began_why L.add L.boot L.gate L.system L.copy L.name L.table) fun l c' u => ?_
    rcases u with u | ⟨rfl, u⟩
    · exact .now (.inl (.inl u))
    · refine .code (first_why (d := d) u) fun l c2 v => .now ?_
      rcases v with v | v
      · exact .inl (.inr v)
      · exact .inr ⟨v.1, _, ready_start u d, rfl, v.2⟩
  have g : Goes True (fun r1 => (r1.disks = d) ∧ (∃ (l' : List _root_.Code.Ins) (c' : Cpu), (((∃ (n : Nat), (l' = behind n) ∧ (Broken n c')) ∨ ((Over l' c') ∧ (Order c'.mem 0 512) ∧ (Pr.poor 0 (Base.slice (view c'.mem) 0 512)))) ∨ ((l' = behind Code.loop) ∧ (∃ (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Turn b b d c')))) ∧ (Is r1.cpu l' c'))) (p 0) := by
    rw [e0]; exact carry_begins trivial A.programs F s d I rfl fun s' l' c' u I' _ => .here ⟨rfl, l', c', u, I'⟩
  obtain ⟨e, _, h2, l', c', u, I'⟩ := hits A.away E g 0 rfl
  rcases u with (⟨n, rfl, bad, _, go⟩ | ⟨o, w, f⟩) | ⟨rfl, b, S, h, T⟩
  · have g2 : Goes True (fun r1 => Bytes.Stopped r1) (p e) := carry_leads A.programs go _ (p e).disks I' (E.code e) fun s' l2 c2 o I2 _ => .here ⟨l2, c2, o, I2⟩
    obtain ⟨e', h3, h4⟩ := hits A.away E g2 e rfl
    exact .inr ⟨e', h4, .inl ⟨e, h3, n, c', I', bad⟩⟩
  · refine .inr ⟨e, ⟨l', c', o, I'⟩, .inr ⟨0, 512, by decide, by decide, ?_, ?_⟩⟩
    · rw [I'.mem]; exact w
    · rw [I'.mem]; exact A.poor 0 (by decide) _ (by rw [Base.slice_len]; decide) f
  · exact .inl ⟨e, b, S, h, c', by rw [h2]; exact T, I'⟩
/-- **the promise `stands`** -/
theorem Believed.stands (A : Believed P phys src comp N s) (R : Unending N s d p) : (Opens src comp d p) ∧ (∀ (m : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → (OneUnit b t) ∧ (Follows src comp p m b t)) :=
  ⟨A.first_round R, fun _ _ _ S T => ⟨fun n => Sys.unit_kept T.same.2.2 S n, A.follows R S T⟩⟩
/-- **a system that halts at its first instruction**: it stands still from the start, no answer was a bad one, and no program gave up. It would keep each of the other lines; `Opens` says no -/
theorem halts_bad (still : ∀ (e : Nat), p e = p 0) (no_round : ∀ (b : Sys.State), ¬ Stands b b (p 0)) (fair : ¬ Denied (p 0)) (well : ¬ Full src comp (p 0)) : ¬ Opens src comp d p := fun h => by
  rcases h with ⟨e, b, _, _, T⟩ | ⟨e, _, ⟨i, _, w⟩ | w⟩
  · rw [still e] at T; exact no_round b T
  · rw [still i] at w; exact fair w
  · rw [still e] at w; exact well w
/-- **a system that the promise refuses**: its loop runs on, and what stands there is never what the records of `sys` make of the round before -/
theorem skips_bad {m : Nat} {b t : Sys.State} (wrong : ∀ (e : Nat), m < e → ∀ (t' : Sys.State), Stands b t' (p e) → ¬ Sys.Round t t') (on : ∀ (e : Nat), m < e → ¬ Bytes.Stopped (p e)) : ¬ Follows src comp p m b t := fun ⟨e, l, h⟩ => by
  rcases h with ⟨t', g, T⟩ | ⟨h, _⟩
  · exact wrong e l t' T.1 g
  · exact on e l h
/-- **a system that types by itself**: whenever `sys` looks at a key, it is one that the firmware has not reported -/
theorem invents_bad {m : Nat} {b t : Sys.State} (wrong : ∀ (e : Nat), m < e → ∀ (t' : Sys.State), Stands b t' (p e) → (phase t' = 3) ∧ (¬ Pressed p m e (Sys.Keyed.keyOf t'))) (on : ∀ (e : Nat), m < e → ¬ Bytes.Stopped (p e)) : ¬ Follows src comp p m b t := fun ⟨e, l, h⟩ => by
  rcases h with ⟨t', _, T, k⟩ | ⟨h, _⟩
  · exact (wrong e l t' T).2 (k (wrong e l t' T).1)
  · exact on e l h
/-- **a system that makes the unit 0 in some round**, where the base had counted at least one tick -/
theorem unit_bad {b t : Sys.State} (n : phase t ≠ 0) (some : n8 b.mem 0x1300008 ≠ 0) (w : n8 t.mem (CEL + 48) = 0) : ¬ OneUnit b t := fun h => some ((h n).symm.trans w)
end
end Sand.Bytes
