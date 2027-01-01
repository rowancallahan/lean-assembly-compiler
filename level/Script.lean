-- SPDX-License-Identifier: GPL-2.0-only
import First
/-! # A line is typed
`want i`: the key that is pressed in round `i`, 0: none. The run with these keys exists (`types`): in which steps they are pressed is found round by round, since what is pressed later changes nothing before. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Sys (phase)
attribute [local instance] able
/-- `n` rounds from `b` on, and the keys that `sys` has seen in them -/
structure Chain (b : Sys.State) (want : Nat → Nat) (n : Nat) (t : Nat → Sys.State) : Prop where
  first : t 0 = b
  round : ∀ (i : Nat), i < n → Sys.Round (t i) (t (i + 1))
  key : ∀ (i : Nat), i < n → phase (t (i + 1)) = 3 → Sys.Keyed.keyOf (t (i + 1)) = want i
section
variable [P : Progs] {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8}
/-- nothing in the round `t` stops the machine but a program of nano that gives up; and there is no record 14 -/
def Safe (t : Sys.State) : Prop := (No14 t) ∧ (¬ Refuses (F := Boots.firm (B := able)) t) ∧ (∀ (k n : Nat) (m : Sys.Mem), (k = 4 ∨ k = 5) → Calls3 t k n m → P.sem k (Base.slice m 0 n) ≠ [])
/-- the machine has stopped, because a program of nano has given up -/
def GaveUp (r : Real) : Prop := (Stopped r) ∧ (∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (Order (memOf r.cpu) k n) ∧ (P.poor k (Base.slice (view (memOf r.cpu)) 0 n)))
/-- pressed from step `m` on; before, what `K` says -/
def press1 (K : Nat → Option Nat) (m x : Nat) : Nat → Option Nat := fun k => if k < m then K k else if x = 0 then none else some x
theorem press_get {K : Nat → Option Nat} {m x k : Nat} (h : m ≤ k) : (press1 K m x k).getD 0 = x := by
  unfold press1; rw [if_neg (by omega)]; split
  · rename_i z; rw [z]; rfl
  · rfl
theorem press_small {K : Nat → Option Nat} {m x : Nat} (hx : x < 65536) (h : ∀ (k : Nat), ∀ y ∈ K k, y < 65536) : ∀ (k : Nat), ∀ y ∈ press1 K m x k, y < 65536 := fun k y hy => by
  unfold press1 at hy; split at hy
  · exact h k y hy
  · split at hy
    · cases hy
    · cases hy; exact hx
/-- a run with keys `K`, from the start to step `m`, each step one of the machine's -/
structure Upto (K : Nat → Option Nat) (r : Real) (m : Nat) (C : UInt64 → Option UInt8) : Prop where
  small : ∀ (k : Nat), ∀ x ∈ K k, x < 65536
  steps : Goes1 (fun _ => True) K (play K r) 0 m
  code : (play K r m).cpu.code = C
theorem Upto.press {K : Nat → Option Nat} {r : Real} {m x : Nat} (U : Upto K r m C) (hx : x < 65536) : (Upto (press1 K m x) r m C) ∧ (play (press1 K m x) r m = play K r m) := by
  have same : ∀ (k : Nat), k ≤ m → play (press1 K m x) r k = play K r k := play_same fun k hk => by unfold press1; rw [if_pos hk]
  refine ⟨⟨press_small hx U.small, fun k a b => ⟨?_, fun _ => trivial⟩, by rw [same m (Nat.le_refl m)]; exact U.code⟩, same m (Nat.le_refl m)⟩
  rw [same k (by omega), same (k + 1) (by omega), show press1 K m x k = K k by unfold press1; rw [if_pos b]]; exact (U.steps k a b).1
theorem Goes1.weak {W : Cpu → Prop} {K : Nat → Option Nat} {p : Nat → Real} {i j : Nat} (h : Goes1 W K p i j) : Goes1 (fun _ => True) K p i j := fun k a b => ⟨(h k a b).1, fun _ => trivial⟩
/-- **the rounds of a script, one after the other** -/
theorem types (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm (B := able))) {r : Real} {b : Sys.State} (S : Sys.Start b) (pu : Put1 b) {want : Nat → Nat} (wk : ∀ (i : Nat), want i < 65536) {N : Nat}
    (safe : ∀ (n : Nat) (t : Nat → Sys.State), n < N → Chain b want n t → Safe (t n)) {K0 : Nat → Option Nat} {m0 : Nat} (U : Upto K0 r m0 C) (T : Stands b b (play K0 r m0)) :
    ∀ (n : Nat), n ≤ N → ∃ (K : Nat → Option Nat) (m : Nat), (Upto K r m C) ∧ ((∃ (t : Nat → Sys.State), (Chain b want n t) ∧ (Stands b (t n) (play K r m))) ∨ (GaveUp (play K r m))) := by
  intro n; induction n with
  | zero => exact fun _ => ⟨K0, m0, U, .inl ⟨fun _ => b, ⟨rfl, fun i h => by omega, fun i h => by omega⟩, T⟩⟩
  | succ n ih =>
    intro hn; obtain ⟨K, m, U1, h⟩ := ih (by omega)
    rcases h with ⟨t, Ch, T1⟩ | h
    rotate_left
    · exact ⟨K, m, U1, .inr h⟩
    obtain ⟨U2, e⟩ := U1.press (x := want n) (wk n)
    obtain ⟨s14, sr, s45⟩ := safe n t (by omega) Ch
    obtain ⟨m', h1, G, hc, h2⟩ := round_plays (m := m) hP aw (play_runs (press1 K m (want n)) r) U2.small box S pu s14 (by rw [e]; exact T1) U2.code
    refine ⟨press1 K m (want n), m', ⟨U2.small, U2.steps.join G.weak, hc⟩, ?_⟩
    rcases h2 with ⟨t', R, T', k⟩ | ⟨st, ⟨k, n', a1, a2, a3, a4, a5⟩ | h⟩
    · refine .inl ⟨fun i => if i ≤ n then t i else t', ⟨by rw [if_pos (Nat.zero_le n)]; exact Ch.first, fun i hi => ?_, fun i hi f => ?_⟩, by dsimp only; rw [if_neg (by omega)]; exact T'⟩
      · rcases Nat.lt_or_ge i n with l | l
        · rw [if_pos (by omega), if_pos (by omega)]; exact Ch.round i l
        · obtain rfl : i = n := by omega
          rw [if_pos (Nat.le_refl i), if_neg (by omega)]; exact R
      · rcases Nat.lt_or_ge i n with l | l
        · rw [if_pos (by omega)] at f ⊢; exact Ch.key i l f
        · obtain rfl : i = n := by omega
          rw [if_neg (by omega)] at f ⊢; obtain ⟨j, j1, _, j2⟩ := k f; rw [← j2, press_get j1]
    · rcases a5 with a5 | ⟨a5, a6⟩
      · exact .inr ⟨st, k, n', a1, a2, a3, a5⟩
      · exact (s45 k n' _ a5 a4 a6).elim
    · exact (sr h).elim
end
end Sand.Bytes
