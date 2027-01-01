-- SPDX-License-Identifier: GPL-2.0-only
import Sure
import Deal
import Emptied
/-! # Rights within the limits are given
In state 17 `sys` looks whether the typed rights lie within the limits of the disk and are whole physical sectors. proofs/Typed.lean says: if not, the prompt comes back. Here the other way round: if they do (`Deal.Given`), it goes on and looks for the file. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights Space)
/-- a line gives at most 8 rights of each kind -/
theorem few_rights {l : Sandbox.Layout} : ∀ (ws : List Sandbox.Word) (k k' : Rights) (r : List Sandbox.Word), (k.read.length ≤ 8) → (k.write.length ≤ 8) → Sandbox.rights l ws k = some (k', r) → (k'.read.length ≤ 8) ∧ (k'.write.length ≤ 8) := by
  intro ws; induction ws with
  | nil => intro k k' r a b h; unfold Sandbox.rights at h; cases h; exact ⟨a, b⟩
  | cons w ws ih =>
    intro k k' r a b h; unfold Sandbox.rights at h; split at h
    · split at h
      · cases h
      · split at h
        · rename_i c; exact (fun x y => ih _ _ _ x y h) (by dsimp only; rw [List.length_append, List.length_singleton]; omega) b
        · split at h
          · rename_i c; exact (fun x y => ih _ _ _ x y h) a (by dsimp only; rw [List.length_append, List.length_singleton]; omega)
          · cases h
    · cases h; exact ⟨a, b⟩
theorem few_typed {l : Sandbox.Layout} {text : List UInt8} {k : Rights} {w : Sandbox.Word} {ws : List Sandbox.Word} (h : Sandbox.line l text = .runs k w ws) : (k.read.length ≤ 8) ∧ (k.write.length ≤ 8) := by
  unfold Sandbox.line Sandbox.meaning at h; split at h
  · cases h
  · cases h
  · rename_i e; split at h
    · cases h; unfold Sandbox.allRights at e; split at e <;> exact few_rights _ _ _ _ (by simp) (by simp) e
    · cases h
/-- nobody gets `screen:` from a line today -/
theorem same_screen {l : Sandbox.Layout} : ∀ (ws : List Sandbox.Word) (k k' : Rights) (r : List Sandbox.Word), Sandbox.rights l ws k = some (k', r) → k'.screen = k.screen := by
  intro ws; induction ws with
  | nil => intro k k' r h; unfold Sandbox.rights at h; cases h; rfl
  | cons w ws ih =>
    intro k k' r h; unfold Sandbox.rights at h; split at h
    · split at h
      · cases h
      · split at h
        · exact (ih _ _ _ h).trans rfl
        · split at h
          · exact (ih _ _ _ h).trans rfl
          · cases h
    · cases h; rfl
theorem typed_screen {l : Sandbox.Layout} {text : List UInt8} {k : Rights} {w : Sandbox.Word} {ws : List Sandbox.Word} (h : Sandbox.line l text = .runs k w ws) : k.screen = false := by
  unfold Sandbox.line Sandbox.meaning at h; split at h
  · cases h
  · cases h
  · rename_i e; split at h
    · cases h; unfold Sandbox.allRights at e; exact same_screen _ _ _ _ e
    · cases h
/-- a table and its word say all of the rights -/
theorem table_word {m : Mem} {a w : Nat} {k : Rights} (t : table m a = flat k) (e : n8 m w = wordOf k) (s : k.screen = false) : rightsIn m a w = k := by
  obtain ⟨r, u, x, y, z⟩ := k; change y = false at s; subst s; unfold rightsIn; rw [t, e]; cases x <;> cases z <;> simp [flat, wordOf]
/-- the other direction of `whole_of` -/
theorem whole_to (n : Nat) : ∀ (x : List UInt8) (p k l z : UInt64), k.toNat < n → z ≠ 0 → Whole l.toNat z.toNat (spaces k.toNat x p) → whole n x p k l z = 1 := by
  induction n with
  | zero => intro x p k l z h; omega
  | succ n ih =>
    intro x p k l z h z0 w; unfold whole; split
    · rfl
    · rename_i hk; have hk' : k ≠ 0 := by simpa using hk
      obtain ⟨e1, _⟩ := pred_nat k hk'
      rw [show k.toNat = (k - 1).toNat + 1 by omega, spaces] at w
      obtain ⟨a, b, c⟩ := w _ (List.mem_cons_self ..); dsimp only at a b c
      have a' : l ≤ l8 x p := UInt64.le_iff_toNat_le.2 a
      have b' : (l8 x p - l) % z = 0 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ a']; exact b)
      have c' : l8 x (p + 8) % z = 0 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod]; exact c)
      rw [if_pos (by rw [b', c']; simp [z0, a'])]
      exact ih _ _ _ _ _ (by omega) z0 fun s hs => w s (List.mem_cons_of_mem _ hs)
theorem spaces_len : ∀ (n : Nat) (x : List UInt8) (p : UInt64), (spaces n x p).length = n := fun n => by
  induction n with
  | zero => intro x p; rfl
  | succ n ih => intro x p; unfold spaces; rw [List.length_cons, ih]
/-- **they are given**: the prompt is not back after state 17 -/
theorem given_goes {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} (G : Good E Z L D d s) (f : phase s = 17) (few : ((typed s.next).read.length ≤ 8) ∧ ((typed s.next).write.length ≤ 8)) (w : Deal.Given s (typed s.next)) :
    After (m s.next) s (fun t => phase t = 5) := by
  have f' : n8 s.mem (CEL + 32) = 17 := f
  have sh : ∀ (j : Nat), j < 544 → look s.next (512 + j) = s.mem (NEW + j) := by intro j hj; rw [G.shown j (by unfold shows; rw [f']; simp; omega)]; unfold shows; rw [f']; simp
  have tl : ∀ (i : Nat), i < 272 → s.mem (LIM + i) = look s.next (784 + i) := by intro i hi; rw [show 784 + i = 512 + (272 + i) by omega, sh _ (by omega)]; congr 1; unfold LIM NEW; omega
  obtain ⟨t1, t2⟩ := table_congr tl G.inv.limit.2
  have n1 : (l8 s.next 784).toNat ≤ 8 := by rw [l8_look s.next 784 (by decide)]; exact t2.1
  have n2 : (l8 s.next 792).toNat ≤ 8 := by rw [l8_look s.next 792 (by decide)]; exact t2.2
  have li : limit s.next = table s.mem LIM := by unfold limit; rw [(table_look s.next 784 792 800 928 rfl rfl rfl (by decide) n1 n2).1]; exact t1.symm
  have m1 : (l8 s.next 512).toNat ≤ 8 := by have := few.1; unfold typed at this; rwa [spaces_len] at this
  have m2 : (l8 s.next 520).toNat ≤ 8 := by have := few.2; unfold typed at this; rwa [spaces_len] at this
  have c26 : (g s.next 26).toNat = n8 s.mem (CEL + 208) := cell G 26 (by decide)
  have c27 : (g s.next 27).toNat = n8 s.mem (CEL + 216) := cell G 27 (by decide)
  have wh : whole 9 s.next 656 (l8 s.next 520) (g s.next 26) (g s.next 27) = 1 := by
    by_cases z : l8 s.next 520 = 0
    · rw [z]; rfl
    have pos : 0 < (typed s.next).write.length := by
      unfold typed; rw [spaces_len]; exact Nat.pos_of_ne_zero fun e => z (UInt64.toNat_inj.1 e)
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos pos
    refine whole_to 9 _ _ _ _ _ (by omega) (fun e => (w.2 y hy).1 (by rw [← c27, e]; rfl)) fun v hv => ?_
    obtain ⟨_, a, b, c⟩ := w.2 v hv; rw [c26, c27]; exact ⟨a, b, c⟩
  rw [m_17 ((cell G 4 (by decide)).trans f), grants _ _ n1 n2, if_pos ⟨UInt64.le_iff_toNat_le.2 m1, UInt64.le_iff_toNat_le.2 m2, by rw [li]; exact w.1⟩, if_pos (by rw [wh]; rfl)]
  unfold ask; exact after_mono (nxt_st (Q := fun _ => True) (by decide) (.inr (by simp only [oUT]; decide)) (yes _ s)) fun t ⟨_, _, v, _⟩ => v
/-- a table that means few spaces says so -/
theorem few_table {m : Mem} {a : Nat} {k : Rights} (e : table m a = flat k) (h : (k.read.length ≤ 8) ∧ (k.write.length ≤ 8)) : Few m a := by
  have sl : ∀ (n : Nat) (a : Nat), (sp n m a).length = n := fun n => by induction n with | zero => intro a; rfl | succ n ih => intro a; unfold sp; rw [List.length_cons, ih]
  have h : ((table m a).read.length ≤ 8) ∧ ((table m a).write.length ≤ 8) := by rw [e]; exact h
  clear e; unfold table at h; dsimp only at h; rw [sl, sl] at h; exact h
/-- what the file is, while `sys` looks for it: nothing is lost if `Sandbox.program` names one. Either the prompt is not back, or 1938 sectors were asked for, and that was too much -/
theorem back_why {r : Mem} {D : Nat → List UInt8} {w f : List UInt8} {n : Nat} {t : State} (S : Sought r D (Sandbox.entry w) n t) (e : Sandbox.program (n8 r (CEL + 176)) D w = some f) (p : phase t = 3) (n1 : n ≠ 1) : ∃ (read : List Nat), (Way D (Sandbox.entry w) read) ∧ (1938 ≤ read.length) := by
  cases S with
  | rights _ n' => exact absurd n' n1
  | none read y _ _ q =>
    rcases why_none q with q | q
    · rw [q] at e; cases e
    · exact ⟨read, y, by omega⟩
  | asked _ _ _ _ _ _ H => have := H.phase; omega
  | wanted _ _ _ _ _ _ _ _ H => have := H.phase; omega
  | known _ _ _ _ _ _ _ _ H => have := H.phase; omega
theorem Seeks.rounds {b v t : State} {n : Nat} (r : Rounds b v) (h : Seeks n v t) : Rounds b t := by
  induction h with
  | first g => exact .more r g
  | more _ _ g ih => exact .more (ih r) g
/-- where the search ends with the prompt, it is a new one: nothing is typed yet -/
theorem Seeks.waits {b v t : State} {n : Nat} (B : Start b) (r : Rounds b v) (h : Seeks n v t) (n1 : n ≠ 1) (p : phase t = 3) : Waits t := by
  cases h with
  | first _ => exact absurd rfl n1
  | more q f g => exact round_waits B (q.rounds r) (.inl (by omega)) g p
end Sys
