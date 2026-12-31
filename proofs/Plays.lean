-- SPDX-License-Identifier: GPL-2.0-only
import Lone
/-! # Records that are really carried out
`Obey` says what a record may do. Here is one machine that does it (`act`), written so that Lean's kernel can compute what `sys` gets in each round: for examples of runs of `sys` (Booted.lean). -/
set_option autoImplicit false
namespace Sys
/-- `n` bytes from `a` on are those of `f` -/
def patch (a n : Nat) (f : Nat → UInt8) (m : Mem) : Mem := fun i => bif Nat.ble a i && Nat.blt i (a + n) then f (i - a) else m i
theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h
theorem ble_f {a b : Nat} (h : b < a) : Nat.ble a b = false := Bool.eq_false_iff.2 fun q => by have := Nat.le_of_ble_eq_true q; omega
theorem patch_in {a n : Nat} {f : Nat → UInt8} {m : Mem} (i : Nat) (h : i < n) : patch a n f m (a + i) = f i := by
  unfold patch Nat.blt; rw [ble_t (show a ≤ a + i by omega), ble_t (show (a + i).succ ≤ a + n by omega), Nat.add_sub_cancel_left]; rfl
theorem patch_out {a n : Nat} {f : Nat → UInt8} {m : Mem} (i : Nat) (h : i < a ∨ a + n ≤ i) : patch a n f m i = m i := by
  unfold patch Nat.blt; rcases h with h | h
  · rw [ble_f h]; rfl
  · rw [ble_f (show a + n < i.succ by omega), Bool.and_false]; rfl
/-- what the programs give here: `boxtables` and `boxgates` what they must, the others nothing -/
def gives' (a : Nat) (x : List UInt8) : List UInt8 := if a = 4 then Box.m x else if a = 5 then Gat.m x else []
def size' (a : Nat) : Nat := if a = 4 then 16384 else if a = 5 then 4256 else 0
/-- a number, 8 bytes, low one first -/
def digit8 (n i : Nat) : UInt8 := (n / 256 ^ i).toUInt8
/-- **one record**: what is in the memory and in the next input afterwards. `key`: the key that a record 5 gives; `D`: the blocks -/
def act (key : Nat) (D : Nat → Nat → List UInt8) (r : Rec) (s : Mem × List UInt8) : Mem × List UInt8 :=
  let k := r.1.toNat % 4294967296; let a := r.2.1.toNat % 4294967296; let b := r.2.2.1.toNat % 4294967296; let c := r.2.2.2.toNat % 4294967296
  if k = 1 then (patch b c (fun j => s.1 (a + j)) s.1, s.2)
  else if k = 2 then (patch a 8 (digit8 (b + 4294967296 * c)) s.1, s.2)
  else if k = 3 then (if a = 0 then (s.1, slice s.1 0 b) else (patch (CEL + 8) 8 (digit8 (size' a)) (patch 0x200000 (size' a) (fun j => (gives' a (slice s.1 0 b)).getD j 0) s.1), s.2))
  else if k = 4 then (patch BLK 512 (fun j => (D a (b + 4294967296 * c)).getD j 0) s.1, s.2)
  else if k = 5 then (patch (CEL + 16) 8 (digit8 key) s.1, s.2)
  else if k = 11 then (patch a c (fun _ => 0) s.1, s.2)
  else if k = 13 then (patch (BOS + b) c (fun j => s.1 (a + j)) s.1, s.2)
  else s
/-- such a record is one that it can do -/
def Can (D : Nat → Nat → List UInt8) (d : Nat → Nat → List UInt8) (r : Rec) (s : Mem × List UInt8) : Prop :=
  let k := r.1.toNat % 4294967296; let a := r.2.1.toNat % 4294967296; let b := r.2.2.1.toNat % 4294967296; let c := r.2.2.2.toNat % 4294967296
  (k = 1) ∨ (k = 2) ∨ (k = 3 ∧ a = 0) ∨ (k = 3 ∧ a = 1) ∨ (k = 3 ∧ (a = 4 ∨ a = 5) ∧ (gives' a (slice s.1 0 b)).length = size' a) ∨ (k = 4 ∧ d a (b + 4294967296 * c) = D a (b + 4294967296 * c)) ∨ (k = 5) ∨ (k = 8) ∨ (k = 11) ∨ (k = 13) ∨ (k = 16)
theorem act_obeys {key : Nat} {D d : Nat → Nat → List UInt8} {r : Rec} {s : Mem × List UInt8} (h : Can D d r s) :
    Obey (r.1.toNat % 4294967296) (r.2.1.toNat % 4294967296) (r.2.2.1.toNat % 4294967296) (r.2.2.2.toNat % 4294967296) ⟨s.1, d, s.2⟩ ⟨(act key D r s).1, d, (act key D r s).2⟩ := by
  unfold Can at h; unfold act; dsimp only at h ⊢
  generalize r.1.toNat % 4294967296 = k at *; generalize r.2.1.toNat % 4294967296 = a at *; generalize r.2.2.1.toNat % 4294967296 = b at *; generalize r.2.2.2.toNat % 4294967296 = c at *
  rcases h with rfl | rfl | ⟨rfl, rfl⟩ | h | h | ⟨rfl, h⟩ | rfl | rfl | rfl | rfl | rfl
  rotate_left 3; rotate_left 2
  all_goals first | simp only [Nat.reduceEqDiff, if_true, if_false] | skip
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, fun i h => by dsimp only; rw [patch_out _ h], fun i hi => by dsimp only; rw [patch_in _ hi, h]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, rfl, rfl, fun i h => by dsimp only; rw [patch_out _ h]⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, fun _ => ⟨fun i h => by dsimp only; rw [patch_out _ h], fun i h => by dsimp only; rw [patch_in _ h]⟩⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, fun i h => by dsimp only; rw [patch_out _ h], fun i h => by dsimp only; rw [patch_in _ h]⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inr rfl), rfl⟩)))))))
  · exact .inl ⟨rfl, rfl, rfl, fun i h => by dsimp only; rw [patch_out _ h], fun i h => by dsimp only; rw [patch_in _ h]⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl, fun i h => by dsimp only; rw [patch_out _ h], fun i h => by dsimp only; rw [patch_in _ h, digit8]⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  -- the programs
  all_goals
    have all : (k = 3) ∧ (a = 1 ∨ a = 4 ∨ a = 5) ∧ ((gives' a (slice s.1 0 b)).length = size' a) := by
      first | (obtain ⟨q, rfl⟩ := h; exact ⟨q, .inl rfl, by unfold gives' size'; simp only [Nat.reduceEqDiff, if_false, List.length_nil]⟩) | (obtain ⟨q, h, l⟩ := h; exact ⟨q, .inr h, l⟩)
    clear h; obtain ⟨rfl, ha, hl⟩ := all
    have small : size' a ≤ 16384 := by rcases ha with rfl | rfl | rfl <;> decide
    have a0 : a ≠ 0 := by omega
    simp only [Nat.reduceEqDiff, if_true, if_false, if_neg a0]
    have c1 : CEL = 0x1200000 := rfl
    refine .inr (.inr (.inr (.inl ⟨rfl, a0, rfl, rfl, ⟨gives' a (slice s.1 0 b), by omega, fun e => by unfold gives'; rw [if_pos e], fun e => by unfold gives'; rw [if_neg (by omega), if_pos e], fun e => by omega, fun e => by omega, fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩)))
    · dsimp only; rw [patch_out _ (by omega), patch_in _ (by omega)]
    · dsimp only; rw [patch_in _ hi, hl, digit8]
    · dsimp only; rw [patch_out _ (by omega), patch_out _ (by omega)]
    · dsimp only; rw [patch_out _ (by omega), patch_out _ (by omega)]
/-- records one after the other -/
def acts (key : Nat) (D : Nat → Nat → List UInt8) (l : List Rec) (s : Mem × List UInt8) : Mem × List UInt8 := l.foldl (fun s r => act key D r s) s
def Cans (key : Nat) (D d : Nat → Nat → List UInt8) : List Rec → Mem × List UInt8 → Prop
  | [], _ => True
  | r :: l, s => (Can D d r s) ∧ (Cans key D d l (act key D r s))
theorem acts_exec {key : Nat} {D d : Nat → Nat → List UInt8} {b : State} (l : List Rec) : ∀ {o : List UInt8} {s : Mem × List UInt8}, Cans key D d l s → Exec o b ⟨s.1, d, s.2⟩ → Exec (o ++ l.flatMap enc) b ⟨(acts key D l s).1, d, (acts key D l s).2⟩ := by
  induction l with
  | nil => intro o s _ h; rw [List.flatMap_nil, List.append_nil]; exact h
  | cons r l ih =>
    intro o s h e; rw [List.flatMap_cons, ← List.append_assoc]; obtain ⟨k, a, b', c⟩ := r
    exact ih h.2 (.snoc e (enc_length _) (by obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b' c; rw [f1, f2, f3, f4]; exact act_obeys h.1))
/-- **one round**: what `sys` has got is `x`, and it gives the records `l` -/
theorem round_acts {key : Nat} {D d : Nat → Nat → List UInt8} {s : Mem × List UInt8} {l : List Rec} (m' : m s.2 = l.flatMap enc) (h : Cans key D d l s) : Round ⟨s.1, d, s.2⟩ ⟨(acts key D l s).1, d, (acts key D l s).2⟩ := by
  unfold Round; dsimp only; rw [m']; exact acts_exec l (o := []) h (.nil _)
/-- a record that needs no look: no program but the one that says nothing here, and of the blocks only 0 and 1 of disk 0 -/
def easy (r : Rec) : Bool :=
  let k := r.1.toNat % 4294967296; let a := r.2.1.toNat % 4294967296
  k == 1 || k == 2 || (k == 3 && Nat.ble a 1) || (k == 4 && a == 0 && Nat.ble (r.2.2.1.toNat % 4294967296 + 4294967296 * (r.2.2.2.toNat % 4294967296)) 1) || k == 5 || k == 8 || k == 11 || k == 13 || k == 16
section
variable {key : Nat} {D d : Nat → Nat → List UInt8}
theorem can_easy (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D 0 q) {r : Rec} {s : Mem × List UInt8} (h : easy r = true) : Can D d r s := by
  unfold easy at h; unfold Can; dsimp only at h ⊢
  generalize r.1.toNat % 4294967296 = k at *; generalize r.2.1.toNat % 4294967296 = a at *; generalize r.2.2.1.toNat % 4294967296 + 4294967296 * (r.2.2.2.toNat % 4294967296) = q at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with ((((((((h | h) | ⟨h, l⟩) | ⟨⟨h, a0⟩, l⟩) | h) | h) | h) | h) | h)
  · exact .inl h
  · exact .inr (.inl h)
  · rcases (show a = 0 ∨ a = 1 by omega) with e | e
    · exact .inr (.inr (.inl ⟨h, e⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, e⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, by rw [a0]; exact same q l⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))
theorem cans_easy (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D 0 q) : ∀ {l : List Rec} {s : Mem × List UInt8}, l.all easy = true → Cans key D d l s := by
  intro l; induction l with
  | nil => intro _ _; trivial
  | cons r l ih => intro s h; rw [List.all_cons, Bool.and_eq_true] at h; exact ⟨can_easy same h.1, ih h.2⟩
theorem cans_append : ∀ {l l' : List Rec} {s : Mem × List UInt8}, Cans key D d l s → Cans key D d l' (acts key D l s) → Cans key D d (l ++ l') s := by
  intro l; induction l with
  | nil => intro _ _ _ h; exact h
  | cons r l ih => intro l' s h h'; exact ⟨h.1, ih h.2 h'⟩
/-- a round with `boxtables` in it, which says yes to these places -/
theorem cans_tables (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D 0 q) {l l1 l2 : List Rec} {s : Mem × List UInt8} {R B j : Nat} (e : l = l1 ++ (3, 4, 50, 0) :: l2) (h1 : l1.all easy = true) (h2 : l2.all easy = true) (small : (pl R B j).Small) (good : (pl R B j).Good)
    (w : slice (acts key D l1 s).1 0 50 = (pl R B j).write) : Cans key D d l s := by
  rw [e]; refine cans_append (cans_easy same h1) ⟨.inr (.inr (.inr (.inr (.inl ⟨by decide, .inl (by decide), ?_⟩)))), cans_easy same h2⟩
  show (gives' 4 (slice (acts key D l1 s).1 0 50)).length = size' 4
  rw [w]; unfold gives' size'; rw [if_pos rfl, if_pos rfl]; exact (Box.box_checked _ small).1.2 good
/-- the same with `boxgates` -/
theorem cans_gates (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D 0 q) {l l1 l2 : List Rec} {s : Mem × List UInt8} {B : Nat} (e : l = l1 ++ (3, 5, 24, 0) :: l2) (h1 : l1.all easy = true) (h2 : l2.all easy = true) (small : (ways B).Small) (w : slice (acts key D l1 s).1 0 24 = (ways B).write) : Cans key D d l s := by
  rw [e]; refine cans_append (cans_easy same h1) ⟨.inr (.inr (.inr (.inr (.inl ⟨by decide, .inr (by decide), ?_⟩)))), cans_easy same h2⟩
  show (gives' 5 (slice (acts key D l1 s).1 0 24)).length = size' 5
  rw [w]; unfold gives' size'; rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]; exact Gat.out_length _ small
end
end Sys
