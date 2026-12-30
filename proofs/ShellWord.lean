-- SPDX-License-Identifier: GPL-2.0-only
import ShellFind
/-! # nano/next/shell.lean: the value of a variable, a new value, and one word of the tape -/
namespace Script
open Shell (Word Piece State)
open Parse (Ok OkW)
theorem takeWhile_not {v : Vars} {a : Text} : ∀ p ∈ v.takeWhile (·.1 ≠ a), p.1 ≠ a := by
  induction v with
  | nil => simp
  | cons p v ih => rw [List.takeWhile_cons]; split
                   next h => intro q hq; rcases List.mem_cons.1 hq with hq | hq; (rw [hq]; simpa using h); exact ih q hq
                   next => simp
theorem lookup_skip {v : Vars} {a : Text} (w : Vars) (h : ∀ p ∈ v, p.1 ≠ a) : (v ++ w).lookup a = w.lookup a := by
  induction v with
  | nil => rfl
  | cons p v ih => rw [List.cons_append, List.lookup_cons, show (a == p.1) = false by simpa using Ne.symm (h p (by simp))]; exact (ih fun p q => h p (by simp [q]))
theorem drop_cases (v : Vars) (a : Text) : (v.dropWhile (·.1 ≠ a) = [] ∧ (∀ p ∈ v, p.1 ≠ a)) ∨ ∃ w r, v.dropWhile (·.1 ≠ a) = (a, w) :: r := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.dropWhile_cons]; by_cases q : p.1 = a
    · rw [if_neg (by simp [q])]; exact .inr ⟨p.2, v, by rw [← q]⟩
    · rw [if_pos (by simpa using q)]; rcases ih with ⟨h, h'⟩ | h
      · exact .inl ⟨h, fun p' hp => by rcases List.mem_cons.1 hp with rfl | hp; exact q; exact h' p' hp⟩
      · exact .inr h
theorem split (v : Vars) (a : Text) : v = v.takeWhile (·.1 ≠ a) ++ v.dropWhile (·.1 ≠ a) := List.takeWhile_append_dropWhile.symm
theorem lookup_eq (v : Vars) (a : Text) : v.lookup a = (v.dropWhile (·.1 ≠ a)).head?.map (·.2) := by
  conv => lhs; rw [split v a, lookup_skip _ takeWhile_not]
  rcases drop_cases v a with ⟨h, -⟩ | ⟨w, r, h⟩ <;> rw [h]
  · rfl
  · simp [List.lookup_cons]
theorem mem_drop {v : Vars} {a : Text} {p} (h : p ∈ v.dropWhile (·.1 ≠ a)) : p ∈ v := (List.dropWhile_suffix _).subset h
theorem vars_short {v : Vars} {n} (h : (codeV v).length ≤ n) : v.length ≤ n := by
  induction v generalizing n with
  | nil => simp
  | cons p v ih => rw [show p = (p.1, p.2) from rfl, codeV_cons] at h; simp only [List.length_append, List.length_cons] at h ⊢; have := ih (Nat.le_refl _); omega
theorem valueOf_eq {x : List UInt8} {i e : UInt64} {a r : List UInt8} (h : Seg x i e (a ++ 4 :: r)) (ha : 4 ∉ a) {v : Vars} (hv : OkV v) (hl : (codeV v).length < 2 ^ 32) (o : List UInt8) :
    valueOf x i (codeV v) o = o ++ (v.lookup a).getD [] := by
  obtain ⟨h1, h2⟩ := entry_eq h ha v (len' (codeV v)) hv (Seg.all _ hl) (vars_short (Nat.le_refl _))
  unfold valueOf; dsimp only; rw [lookup_eq]
  generalize entry (len' (codeV v)) x i (codeV v) 0 = j at *
  rcases drop_cases v a with ⟨k, -⟩ | ⟨w, r, k⟩ <;> rw [k] at h2 ⊢
  · rw [if_neg h2.nil]; simp
  · rw [codeV_cons] at h2; rw [if_pos (h2.pos (by simp))]
    obtain ⟨-, k2, -⟩ := find_eq 4 a (len' (codeV v)) h2 ha (by have := h2.fuel; simp at this; omega)
    rw [show (4 : UInt64) = (4 : UInt8).toUInt64 from rfl, show (15 : UInt64) = (15 : UInt8).toUInt64 from rfl]
    rw [value_eq 15 w _ (r := codeV r) o k2 (big_not (hv.value (a, w) (mem_drop (by rw [k]; simp))) 15 (by simp [big])) (by have := k2.fuel; simp at this; omega)]; rfl
theorem filter_eq {v : Vars} (h : (v.map (·.1)).Nodup) (a : Text) : v.filter (·.1 ≠ a) = v.takeWhile (·.1 ≠ a) ++ (v.dropWhile (·.1 ≠ a)).tail := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    by_cases q : p.1 = a
    · rw [List.filter_cons, if_neg (by simp [q]), List.takeWhile_cons, if_neg (by simp [q]), List.dropWhile_cons, if_neg (by simp [q])]
      exact List.filter_eq_self.2 fun p' hp => by simp only [ne_eq, decide_eq_true_eq]; intro z; exact h1 (List.mem_map.2 ⟨p', hp, z.trans q.symm⟩)
    · rw [List.filter_cons, if_pos (by simpa using q), List.takeWhile_cons, if_pos (by simpa using q), List.dropWhile_cons, if_pos (by simpa using q), ih h2]; rfl
theorem codeV_app (v w : Vars) : codeV (v ++ w) = codeV v ++ codeV w := by simp [codeV]
/-- **a new value**: it stands in front, and the old one is away -/
theorem store_eq {x : List UInt8} {i e : UInt64} {a r w : List UInt8} (h : Seg x i e (a ++ 4 :: r)) (ha : 4 ∉ a) {v : Vars} (hv : OkV v) (hl : (codeV v).length < 2 ^ 32) (hw : w.length < 2 ^ 32) :
    store x i w (codeV v) = codeV ((a, w) :: v.filter (·.1 ≠ a)) := by
  obtain ⟨h1, h2⟩ := entry_eq h ha v (len' (codeV v)) hv (Seg.all _ hl) (vars_short (Nat.le_refl _))
  unfold store; dsimp only; rw [codeV_cons, filter_eq hv.once, codeV_app]
  obtain ⟨g1, g2, g3⟩ := upto_eq 4 a (len' x) h ha (by have := h.fuel; simp at this; omega)
  rw [show (4 : UInt8).toUInt64 = 4 from rfl] at g1 g2 g3
  have one : Seg x i (upto (len' x) x i 4 + 1) (a ++ [4]) := by
    have a1 := g1.le; have a2 := g2.le; have a3 := h.le; simp only [List.length_append, List.length_cons] at a3
    refine ⟨h.1, ?_, ?_, ?_⟩
    · rw [g2.2.1, h.2.1]; simp
    all_goals simp; omega
  rw [cut_eq _ _ [] one one.fuel, app_all w _ hw]
  generalize entry (len' (codeV v)) x i (codeV v) 0 = j at *
  rcases drop_cases v a with ⟨k, k'⟩ | ⟨u, r, k⟩ <;> rw [k] at h2 ⊢
  · rw [if_neg h2.nil, app_all _ _ hl, show v.takeWhile (·.1 ≠ a) = v by have := split v a; rw [k] at this; simpa using this.symm]; simp [codeV, put_eq]
  · rw [codeV_cons] at h2; rw [if_pos (h2.pos (by simp))]
    have y15 : 15 ∉ a ++ 4 :: u := by
      have m := mem_drop (v := v) (a := a) (p := (a, u)) (by rw [k]; simp)
      have := big_not (name_big (hv.name _ m)) 15 (by simp [big]); have := big_not (hv.value _ m) 15 (by simp [big]); simp_all
    obtain ⟨-, k2, -⟩ := find_eq 15 (a ++ 4 :: u) (len' (codeV v)) (r := codeV r) (h2.of_eq (by simp)) y15 (by have := h2.fuel; simp at this ⊢; omega)
    rw [show (15 : UInt8).toUInt64 = 15 from rfl] at k2
    rw [app_eq _ _ _ h1 h1.fuel, app_eq _ _ _ k2 k2.fuel]; simp [put_eq]
/-! ## One word -/
/-- a letter as it stands in the row, while the word is not ready -/
def codeP : UInt8 × Bool → UInt8 := fun (b, q) => if q then b else if b = 42 then 1 else if b = 63 then 2 else b
/-- a letter that stands for names -/
def star : UInt8 × Bool → Bool := fun (b, q) => !q && (b = 42 || b = 63)
theorem value_cons (σ : State) (p : Piece) (w : Word) : Shell.value σ (p :: w) = Shell.value σ [p] ++ Shell.value σ w := by simp [Shell.value]
theorem codeP_true (l : Text) : (l.map (·, true)).map codeP = l := by rw [List.map_map]; exact List.map_id'' (fun _ => rfl) _
theorem star_true (l : Text) : (l.map (·, true)).any star = false := by simp [star]
theorem flag (b f : UInt64) (c : UInt8) (h : b = c.toUInt64) : (if b == 1 || b == 2 then 1 else f) = if c = 1 ∨ c = 2 then 1 else f := by
  subst h; have a : ∀ c : UInt8, (c.toUInt64 == 1 || c.toUInt64 == 2) = decide (c = 1 ∨ c = 2) := allBytes (by decide +kernel)
  rw [a]; by_cases q : c = 1 ∨ c = 2 <;> simp [q]
theorem lit_code (b : UInt8) (q : Bool) : (Piece.lit b q).code = [codeP (b, q)] := by by_cases a : q = true <;> by_cases c : b = 42 <;> by_cases d : b = 63 <;> simp [Piece.code, codeP, a, c, d]
theorem lit_fine {b q} (h : Ok (.lit b q)) : codeP (b, q) ≠ 15 ∧ codeP (b, q) ≠ 3 ∧ codeP (b, q) ≠ 5 ∧ ((codeP (b, q) = 1 ∨ codeP (b, q) = 2) ↔ star (b, q) = true) := by
  cases q with
  | true => have a : ∀ b : UInt8, (32 ≤ b ∨ b = 10) → codeP (b, true) ≠ 15 ∧ codeP (b, true) ≠ 3 ∧ codeP (b, true) ≠ 5 ∧ ((codeP (b, true) = 1 ∨ codeP (b, true) = 2) ↔ star (b, true) = true) := allBytes (by decide +kernel)
            exact a b h
  | false => have a : ∀ b : UInt8, Shell.plain b = true → codeP (b, false) ≠ 15 ∧ codeP (b, false) ≠ 3 ∧ codeP (b, false) ≠ 5 ∧ ((codeP (b, false) = 1 ∨ codeP (b, false) = 2) ↔ star (b, false) = true) := allBytes (by decide +kernel)
             exact a b h
theorem word_eq {x : List UInt8} {e : UInt64} {σ : State} (hv : OkV σ.vars) (hl : (codeV σ.vars).length ≤ 60000) (w : Word) : OkW w → ∀ (n : Nat) (i f : UInt64) (o r : List UInt8), Seg x i e (w.flatMap Piece.code ++ 15 :: r) →
    (w.flatMap Piece.code).length < n → o.length ≤ 120000 →
    let y := word n x i σ.status.toUInt64 (codeV σ.vars) f o
    if (o ++ (Shell.value σ w).map codeP).length ≤ 60000 then y.o = o ++ (Shell.value σ w).map codeP ∧ Seg x y.i e r ∧ y.f = if (Shell.value σ w).any star then 1 else f else 60000 < y.o.length ∧ y.o.length ≤ 200000 := by
  have long : ∀ o : List UInt8, o.length ≤ 200000 → ((room < len o) ↔ 60000 < o.length) := fun o h => by
    rw [UInt64.lt_iff_toNat_lt, Parse.len_eq (by omega)]; exact Iff.rfl
  have early : ∀ (n : Nat) (i f : UInt64) (o : List UInt8), 60000 < o.length → o.length ≤ 200000 → 0 < n → 60000 < (word n x i σ.status.toUInt64 (codeV σ.vars) f o).o.length ∧ (word n x i σ.status.toUInt64 (codeV σ.vars) f o).o.length ≤ 200000 := fun n i f o h h' hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [word, if_pos (by simp [(long o h').2 h])]; exact ⟨h, h'⟩
  have look : ∀ a, ((σ.vars.lookup a).getD []).length ≤ 60000 := fun a => by
    rw [lookup_eq]; rcases drop_cases σ.vars a with ⟨k, -⟩ | ⟨w, r, k⟩
    · rw [k]; simp
    · have := split σ.vars a; rw [k] at this ⊢; rw [this, codeV_app, codeV_cons] at hl; simp at hl ⊢; omega
  induction w with
  | nil =>
    intro _ n i f o r h hn ho; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    intro y; have : y = { o := o, i := i + 1, f := f } := by show word _ _ _ _ _ _ _ = _; rw [word, h2, if_pos (by simp)]
    rw [this]; simp only [Shell.value, List.flatMap_nil, List.map_nil, List.append_nil, List.any_nil, Bool.false_eq_true, if_false]
    split
    · exact ⟨trivial, h3, trivial⟩
    · exact ⟨by omega, by omega⟩
  | cons p w ih =>
    intro ok n i f o r h hn ho
    have ok' : OkW w := fun q hq => ok q (by simp [hq])
    by_cases ho' : 60000 < o.length
    · intro y; rw [if_neg (by simp; omega)]; exact early n i f o ho' (by omega) (by omega)
    have small : ¬ room < len o := by rw [long o (by omega)]; exact ho'
    rw [value_cons]
    have okp := ok p (by simp)
    cases p with
    | quote => exact ih ok' n i f o r (h.of_eq (by simp [Piece.code])) (by simpa [Piece.code] using hn) ho
    | lit b q =>
      have hn' := hn; rw [List.flatMap_cons, lit_code] at h hn'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨c1, c2, c3, c4⟩ := lit_fine okp
      obtain ⟨-, h2, h3, -⟩ := Seg.cons (b := codeP (b, q)) (l := w.flatMap Piece.code ++ 15 :: r) (h.of_eq (by simp))
      have g := ih ok' n (i + 1) (if codeP (b, q) = 1 ∨ codeP (b, q) = 2 then 1 else f) (o ++ [codeP (b, q)]) r h3 (by simpa using hn') (by simp; omega)
      have e1 : word (n + 1) x i σ.status.toUInt64 (codeV σ.vars) f o = word n x (i + 1) σ.status.toUInt64 (codeV σ.vars) (if codeP (b, q) = 1 ∨ codeP (b, q) = 2 then 1 else f) (o ++ [codeP (b, q)]) := by
        rw [word, h2, if_neg (by simp [eqn, c1, small]), if_neg (by simp [eqn, c2]), if_neg (by simp [eqn, c3]), flag _ f _ rfl, put_eq, u8]
      rw [e1]; have v1 : Shell.value σ [.lit b q] = [(b, q)] := rfl
      rw [v1]; simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at g ⊢
      split at g
      · next z => rw [if_pos z]; refine ⟨g.1, g.2.1, g.2.2.trans ?_⟩
                  by_cases s1 : star (b, q) = true
                  · simp [c4.2 s1, s1]
                  · rw [if_neg (fun h => s1 (c4.1 h))]; simp only [s1, Bool.false_or]
      · next z => rw [if_neg z]; exact g
    | var a =>
      have hn' := hn; have an : Shell.isName a = true := okp
      have a4 : 4 ∉ a := big_not (name_big an) 4 (by simp [big])
      rw [List.flatMap_cons] at h hn'; simp only [Piece.code, List.cons_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, List.nil_append] at h hn'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨-, h2, h3, -⟩ := Seg.cons h
      have h' : Seg x i e ((3 :: a) ++ 4 :: (w.flatMap Piece.code ++ 15 :: r)) := h.of_eq (by simp)
      obtain ⟨-, k2, -⟩ := upto_eq 4 (3 :: a) (len' x) h' (by simp [a4]) (by have := h'.fuel; simp at this ⊢; omega)
      have g := ih ok' n _ f (o ++ (σ.vars.lookup a).getD []) r k2 (by omega) (by have := look a; simp; omega)
      have e1 : word (n + 1) x i σ.status.toUInt64 (codeV σ.vars) f o = word n x (upto (len' x) x i 4 + 1) σ.status.toUInt64 (codeV σ.vars) f (o ++ (σ.vars.lookup a).getD []) := by
        rw [word, h2, if_neg (by simp [small]), if_pos (by simp), valueOf_eq h3 a4 hv (by omega)]
      rw [e1]; have v1 : Shell.value σ [.var a] = ((σ.vars.lookup a).getD []).map (·, true) := by simp [Shell.value]
      rw [v1, List.map_append, codeP_true, List.any_append, star_true, Bool.false_or, ← List.append_assoc]; exact g
    | status =>
      have hn' := hn; rw [List.flatMap_cons] at h hn'; simp only [Piece.code, List.cons_append, List.nil_append, List.length_cons] at h hn'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨-, h2, h3, -⟩ := Seg.cons h
      have s1 : σ.status.toNat < 256 := σ.status.toNat_lt
      have d := dec_eq 3 x σ.status.toUInt64 o (by simp; omega) (by omega)
      rw [UInt8.toNat_toUInt64] at d
      have dl := digits_len 3 σ.status.toNat (by omega)
      have g := ih ok' n (i + 1) f (o ++ digits σ.status.toNat) r h3 (by omega) (by simp; omega)
      have e1 : word (n + 1) x i σ.status.toUInt64 (codeV σ.vars) f o = word n x (i + 1) σ.status.toUInt64 (codeV σ.vars) f (o ++ digits σ.status.toNat) := by
        rw [word, h2, if_neg (by simp [small]), if_neg (by simp), if_pos (by simp), d]
      rw [e1]; have v1 : Shell.value σ [.status] = (digits σ.status.toNat).map (·, true) := by simp [Shell.value]
      rw [v1, List.map_append, codeP_true, List.any_append, star_true, Bool.false_or, ← List.append_assoc]; exact g
