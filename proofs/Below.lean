-- SPDX-License-Identifier: GPL-2.0-only
import Truth
/-! # `find` in `drive`: directory after directory, and what it writes is what spec/Find.lean says -/
namespace Base
open Volumes (Volume)
open Tree (enc question Path one_ok)
/-- what `tree` gets to see of a directory -/
def seenText : Found → Option Text
  | .yes t => if t.length ≤ 500000 then some t else none
  | _ => none
def Found.none' : Found → Bool | .no => true | _ => false
/-- the loop of `find`: `n` directories may come, `room` bytes, `ls` is to be looked into. `none`: `tree` gave up -/
def finding (O : Outside) (M : Machine) (lim : UInt64) : Nat → Nat → List Text → UInt64 → Cache → Option Text
  | _, _, [], _, _ => some []
  | 0, _, _ :: _, _, _ => some []
  | n + 1, room, p :: todo, c, C =>
    let r := lookAt O M lim p c C
    let t := seenText r.1
    if O.program 14 (question n room p todo t) = none then none else
      (finding O M lim n (room - (Find.one n room p todo t).2.length) (Find.one n room p todo t).1 r.2.1 r.2.2).map ((Find.one n room p todo t).2 ++ ·)
/-- at which of them, counted from the last, nothing was found -/
def slows (O : Outside) (M : Machine) (lim : UInt64) : Nat → Nat → List Text → UInt64 → Cache → Nat → Bool
  | _, _, [], _, _, _ => false
  | 0, _, _ :: _, _, _, _ => false
  | n + 1, room, p :: todo, c, C, k =>
    let r := lookAt O M lim p c C
    let t := seenText r.1
    if k = n then r.1.none' else slows O M lim n (room - (Find.one n room p todo t).2.length) (Find.one n room p todo t).1 r.2.1 r.2.2 k
theorem walk_congr (ls : Text → Option Text) (f g : Nat → Bool) (n : Nat) : ∀ room todo, (∀ k < n, f k = g k) → Find.walk ls f n room todo = Find.walk ls g n room todo := by
  induction n with
  | zero => intro room todo _; cases todo <;> rfl
  | succ n ih =>
    intro room todo h
    cases todo with
    | nil => rfl
    | cons p todo => rw [Find.walk, Find.walk, h n (by omega)]; dsimp only; rw [ih _ _ fun k hk => h k (by omega)]
theorem not_list {vs : List Volume} {p : Text} (h : Path vs p) : ¬(p = txt "/" ∧ Volumes.alone vs = false) := fun z => h.2.2.2.elim (fun a => by rw [z.2] at a; cases a) fun w => w z.1
theorem seen_small {O M} (R : Ours O) (T : Steady O M) (lim : UInt64) {p : Text} (hp : Path M.vols p) (c : UInt64) (C : Cache) :
    seenText (lookAt O M lim p c C).1 = Find.small (if (lookAt O M lim p c C).1.none' then none else Volumes.look M.vols p) := by
  have h := look_true R T lim p hp.2.1 (not_list hp) c C
  generalize (lookAt O M lim p c C).1 = r at h
  cases r with
  | no => rfl
  | big => obtain ⟨t, h, b⟩ := h; show none = Find.small (Volumes.look M.vols p); rw [h]; exact (Option.filter_eq_none_iff.2 fun a ha => by cases ha; simp; omega).symm
  | yes t =>
    obtain ⟨u, h, cut⟩ := h
    show (if t.length ≤ 500000 then some t else none) = Find.small (Volumes.look M.vols p); rw [h, Find.small, Option.filter_some]; simp only [decide_eq_true_eq]
    by_cases b : t.length ≤ 500000
    · cases cut.same (by omega); rfl
    · rw [if_neg b, if_neg (by have := cut.le; omega)]
theorem seen_lines {O M} (R : Ours O) (T : Steady O M) (lim : UInt64) {p : Text} (hp : Path M.vols p) (c : UInt64) (C : Cache) : ∀ u, seenText (lookAt O M lim p c C).1 = some u → Tree.Lines u ∧ u.length ≤ 500000 := by
  intro u h; rw [seen_small R T lim hp] at h; unfold Find.small at h
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  split at a
  · cases a
  · exact ⟨Tree.look_good _ p hp u a, by simpa using b⟩
/-- the text of the loop is the one of the specification -/
theorem finding_true {O M} (R : Ours O) (T : Steady O M) (lim : UInt64) (n : Nat) : ∀ (room : Nat) (ls : List Text) (c : UInt64) (C : Cache) (a : Text), n ≤ 1000 → (∀ q ∈ ls, Path M.vols q) → (enc ls).length + room ≤ 501000 → finding O M lim n room ls c C = some a →
    a = Find.walk (Volumes.look M.vols) (slows O M lim n room ls c C) n room ls := by
  induction n with
  | zero => intro room ls c C a _ _ _ h; cases ls <;> (simp [finding] at h; subst h; rfl)
  | succ n ih =>
    intro room ls c C a hn hp hs h
    cases ls with
    | nil => simp [finding] at h; subst h; rfl
    | cons p todo =>
      have k0 := hp p (by simp)
      rw [finding] at h; split at h
      · cases h
      obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨o1, o2, _⟩ := one_ok M.vols n room p todo _ (by omega) hp hs (seen_lines R T lim k0 c C)
      have e := ih _ _ _ _ _ (by omega) o1 (by omega) h1
      rw [Find.walk]; dsimp only
      rw [show slows O M lim (n + 1) room (p :: todo) c C n = (lookAt O M lim p c C).1.none' by rw [slows]; simp, ← seen_small R T lim k0, ← h2, e]
      congr 1; exact walk_congr _ _ _ _ _ _ fun k hk => by conv => rhs; rw [slows]; dsimp only; rw [if_neg (by omega)]
/-- `tree` never gives up: its room is at most 500000 bytes -/
theorem finding_ends {O M} (R : Ours O) (T : Steady O M) (lim : UInt64) (n : Nat) : ∀ (room : Nat) (ls : List Text) (c : UInt64) (C : Cache), n ≤ 1000 → room ≤ 500000 → (∀ q ∈ ls, Path M.vols q) → (enc ls).length + room ≤ 501000 → finding O M lim n room ls c C ≠ none := by
  induction n with
  | zero => intro room ls c C _ _ _ _; cases ls <;> simp [finding]
  | succ n ih =>
    intro room ls c C hn hr hp hs
    cases ls with
    | nil => simp [finding]
    | cons p todo =>
      obtain ⟨o1, o2, o3, _⟩ := one_ok M.vols n room p todo _ (by omega) hp hs (seen_lines R T lim (hp p (by simp)) c C)
      have small := R.tree' (question n room p todo (seenText (lookAt O M lim p c C).1)) (by omega) (by
        rw [show ∀ x, rd x 3 = (x.getD 3 0).toUInt64 from fun _ => rfl, show ∀ x, rd x 4 = (x.getD 4 0).toUInt64 from fun _ => rfl, show ∀ x, rd x 5 = (x.getD 5 0).toUInt64 from fun _ => rfl]
        simp only [question, List.getD_cons_succ, List.getD_cons_zero, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.toUInt8, UInt8.toNat_ofNat']; omega)
      rw [finding]; rw [if_neg small]
      generalize Find.one n room p todo (seenText (lookAt O M lim p c C).1) = q at *
      have e := ih (room - q.2.length) q.1 (lookAt O M lim p c C).2.1 (lookAt O M lim p c C).2.2 (by omega) (by omega) o1 (by omega)
      rw [ne_eq, Option.map_eq_none_iff]; exact e
/-- all this text is not long -/
theorem finding_len {O M} (R : Ours O) (T : Steady O M) (lim : UInt64) (n : Nat) : ∀ (room : Nat) (ls : List Text) (c : UInt64) (C : Cache) (a : Text), n ≤ 1000 → (∀ q ∈ ls, Path M.vols q) → (enc ls).length + room ≤ 501000 → finding O M lim n room ls c C = some a → a.length ≤ room + 58 := by
  induction n with
  | zero => intro room ls c C a _ _ _ h; cases ls <;> (simp [finding] at h; subst h; simp)
  | succ n ih =>
    intro room ls c C a hn hp hs h
    cases ls with
    | nil => simp [finding] at h; subst h; simp
    | cons p todo =>
      rw [finding] at h; split at h
      · cases h
      obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨o1, o2, _, _, _, o3, o4⟩ := one_ok M.vols n room p todo _ (by omega) hp hs (seen_lines R T lim (hp p (by simp)) c C)
      have e := ih _ _ _ _ _ (by omega) o1 (by omega) h1
      generalize Find.one n room p todo (seenText (lookAt O M lim p c C).1) = q at *
      rw [← h2, List.length_append]
      by_cases z : q.1 = []
      · rw [z] at h1; have : b = [] := by cases n <;> (simp [finding] at h1; exact h1)
        subst this; simpa using o3
      · have := o4 z; omega
/-- a path that means something can be seen -/
theorem letters_seen (n : Nat) : ∀ (t : Text) {L}, t.length ≤ n → Volumes.letters t = some L → ∀ c ∈ t, 32 ≤ c ∧ c < 127 := by
  induction n with
  | zero => intro t L h _; rw [List.eq_nil_of_length_eq_zero (l := t) (by omega)]; intro c hc; cases hc
  | succ n ih =>
    intro t L hn h c hc
    rcases Path.letters_cases h with ⟨rfl, _⟩ | ⟨b, u, M, rfl, q, h2, _⟩ | ⟨v, x, a, b, u, M, rfl, q, h2, _⟩
    · cases hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · have q := (Path.fair c).2 q; exact ⟨UInt8.le_of_lt q.1, q.2.1⟩
      · exact ih u (by simp at hn; omega) h2 c hc
    · have hc : c ∈ [92, x, a, b] ++ u := hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [← Path.mark_some q] at hc; have := (Entries.byteText_eq v).2 c hc; exact ⟨UInt8.le_of_lt this.1, this.2.1⟩
      · exact ih u (by simp at hn; omega) h2 c hc
theorem name_seen {t : Text} {b} (h : Volumes.name t = some b) : ∀ c ∈ t, 32 ≤ c ∧ c < 127 := by
  obtain ⟨_, _, _, _, h1, h2, _⟩ := Path.name_parts h
  have e := List.takeWhile_append_dropWhile (p := (· != 46)) (l := t); rw [Path.drop_cut] at e
  intro c hc; rw [← e] at hc; rcases List.mem_append.1 hc with hc | hc
  · exact letters_seen _ _ (Nat.le_refl _) h1 c hc
  · split at hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · exact letters_seen _ _ (Nat.le_refl _) h2 c hc
    · cases hc
theorem names_seen (n : Nat) : ∀ (t : Text) (l : List (List UInt8)), t.length ≤ n → Volumes.names t = some l → Tree.Visible t := by
  induction n with
  | zero => intro t l h _; rw [List.eq_nil_of_length_eq_zero (l := t) (by omega)]; intro c hc; cases hc
  | succ n ih =>
    intro t l hl h; unfold Volumes.names at h; rw [Path.split_at] at h; split at h
    · rename_i m
      rw [List.mapM_cons] at h
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨b, h2, _⟩ := Option.bind_eq_some_iff.1 h
      have e := List.takeWhile_append_dropWhile (p := (· != 47)) (l := t); rw [Path.drop_cut, if_pos m] at e
      have k := congrArg List.length e; rw [List.length_append, List.length_cons] at k
      have s := ih _ b (by omega) h2
      intro c hc; rw [← e] at hc; rcases List.mem_append.1 hc with hc | hc
      · exact name_seen h1 c hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · decide
        · exact s c hc
    · rw [List.mapM_cons] at h; obtain ⟨a, h1, _⟩ := Option.bind_eq_some_iff.1 h; exact name_seen h1
theorem meaning_seen (n : Nat) (path : Text) (r) (h : Volumes.meaning n path = some r) : Tree.Visible path := by
  have num : Tree.Visible (Volumes.number path).2 → Tree.Visible path := by
    obtain ⟨a, e, ha⟩ := Path.number_cut path; intro s c hc; rw [e] at hc; rcases List.mem_append.1 hc with hc | hc
    · have := ha c hc; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
    · exact s c hc
  refine num ?_
  unfold Volumes.meaning at h; dsimp only at h
  generalize (Volumes.number path).2 = p at *; generalize (if (Volumes.number path).1 = 0 ∧ n = 1 then 1 else (Volumes.number path).1) = k at h
  have tail : Tree.Visible (if p.head? = some 47 then p.tail else p) → Tree.Visible p := by
    split
    · cases p with
      | nil => exact id
      | cons a p => rename_i q; have q : a = 47 := by simpa using q
                    subst q; intro s c hc; rcases List.mem_cons.1 hc with rfl | hc
                    · decide
                    · exact s c hc
    · exact id
  refine tail ?_
  have lst : p.getLast? = some 47 → ∀ c ∈ (if p.head? = some 47 then p.tail else p), c ∈ (if p.head? = some 47 then p.tail else p).dropLast ∨ c = 47 := by
    intro q c hc
    have ne : (if p.head? = some 47 then p.tail else p) ≠ [] := List.ne_nil_of_mem hc
    rw [← List.dropLast_concat_getLast ne] at hc; rcases List.mem_append.1 hc with hc | hc
    · exact .inl hc
    · right; rw [List.mem_singleton.1 hc]
      have g : (if p.head? = some 47 then p.tail else p).getLast? = p.getLast? := by
        split
        · rename_i hd
          cases p with
          | nil => rfl
          | cons a p => cases p with
                        | nil => exact absurd (by simpa using hd) (by simpa [hd] using ne)
                        | cons b p => simp
        · rfl
      rw [q, List.getLast?_eq_some_getLast ne] at g; exact Option.some.inj g
  generalize (if p.head? = some 47 then p.tail else p) = q at *
  split at h
  · cases h
  split at h
  · rename_i z; obtain ⟨l, h, _⟩ := Option.map_eq_some_iff.1 h
    intro c hc; rcases lst z c hc with hc | rfl
    · split at h
      · rename_i e; rw [e] at hc; cases hc
      · exact names_seen _ _ _ (Nat.le_refl _) h c hc
    · decide
  · obtain ⟨l, h, _⟩ := Option.map_eq_some_iff.1 h; exact names_seen _ _ _ (Nat.le_refl _) h
end Base
