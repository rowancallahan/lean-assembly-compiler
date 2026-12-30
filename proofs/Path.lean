-- SPDX-License-Identifier: GPL-2.0-only
import ProgramPath
import Volumes
import Once
import Drawn
/-! # nano/path.lean says what a path means, as spec/Volumes.lean does; and what is then found is `disk` -/
namespace Path
open Volumes (Volume cut capital pad name)
theorem add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 40) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
theorem same8 (a b : UInt8) : (a.toUInt64 == b.toUInt64) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
/-- without the end there is nothing -/
theorem seg_out {x i e t} (h : Seg x i e t) (h0 : t = []) : ¬ i < e := by subst h0; exact h.nil
theorem upto_eq (c : UInt8) (t : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e t → t.length ≤ n →
    Seg x i (upto n x c.toUInt64 i e) (t.takeWhile (· != c)) ∧ Seg x (upto n x c.toUInt64 i e) e (t.dropWhile (· != c)) := by
  induction t with
  | nil =>
    intro n x i e h _
    have : upto n x c.toUInt64 i e = i := by cases n <;> simp [upto, h.nil]
    rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b t ih =>
    intro n x i e h hn; obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [upto, if_pos h1, h2, same8]
      by_cases q : b = c
      · rw [if_pos (by simpa using q), List.takeWhile_cons, List.dropWhile_cons, if_neg (by simpa using q), if_neg (by simpa using q)]
        exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
      · rw [if_neg (by simpa using q), List.takeWhile_cons, List.dropWhile_cons, if_pos (by simpa using q), if_pos (by simpa using q)]
        obtain ⟨g1, g2⟩ := ih n x _ e h3 (by simpa using hn)
        refine ⟨⟨h.1, ?_, by have := g1.2.2.1; rw [List.length_cons]; omega, g1.2.2.2⟩, g2⟩
        have a1 := h.2.1; have a2 := h3.2.1; have a3 := g1.2.1
        rw [a1, List.cons_append, ← a2, a3]; rfl
theorem vis_eq (t : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e t → t.length ≤ n → vis n x i e = if t.all (fun b => 32 < b ∧ b < 127 ∧ b ≠ 92) then 1 else 0 := by
  have v : ∀ b : UInt8, (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127) && (b.toUInt64 != 92)) = decide (32 < b ∧ b < 127 ∧ b ≠ 92) := allBytes (by decide +kernel)
  induction t with
  | nil => intro n x i e h _; cases n <;> simp [vis, h.nil]
  | cons b t ih =>
    intro n x i e h hn; obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [vis, if_pos h1, h2, v, List.all_cons, ih n x _ e h3 (by simpa using hn)]
      by_cases q : (32 < b ∧ b < 127 ∧ b ≠ 92) <;> simp [q]
/-! ## Cutting -/
theorem drop_cut (c : UInt8) (t : List UInt8) : t.dropWhile (· != c) = if c ∈ t then c :: (t.dropWhile (· != c)).drop 1 else [] := by
  induction t with
  | nil => rfl
  | cons b t ih => rw [List.dropWhile_cons]; by_cases q : b = c
                   · subst q; simp
                   · have : ¬ c = b := fun z => q z.symm
                     rw [if_pos (by simpa using q)]; simpa [this] using ih
theorem take_all (c : UInt8) (t : List UInt8) : c ∉ t → t.takeWhile (· != c) = t := by
  intro h; have := List.takeWhile_append_dropWhile (p := (· != c)) (l := t); rw [drop_cut, if_neg h, List.append_nil] at this; exact this
theorem split_at (c : UInt8) (t : List UInt8) : t.splitOn c = if c ∈ t then t.takeWhile (· != c) :: ((t.dropWhile (· != c)).drop 1).splitOn c else [t] := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    have e : (b :: t).splitOn c = if b = c then [] :: t.splitOn c else (t.splitOn c).modifyHead (b :: ·) := by
      show List.splitOnP _ _ = _; rw [List.splitOnP_cons_eq_if_modifyHead]; simp [List.splitOn]
    rw [e, List.takeWhile_cons, List.dropWhile_cons]
    by_cases q : b = c
    · subst q; simp
    · have : ¬ c = b := fun z => q z.symm
      rw [if_neg q, ih]; by_cases k : c ∈ t <;> simp [q, k, this]
theorem name_eq (t : List UInt8) : name t = if t.takeWhile (· != 46) ≠ [] ∧ (t.takeWhile (· != 46)).length ≤ 8 ∧ ((t.dropWhile (· != 46)).drop 1).length ≤ 3 ∧ 46 ∉ (t.dropWhile (· != 46)).drop 1 ∧ t.all (fun b => 32 < b ∧ b < 127 ∧ b ≠ 92)
    then some (pad 8 (t.takeWhile (· != 46)) ++ pad 3 ((t.dropWhile (· != 46)).drop 1)) else none := by
  unfold name cut; dsimp only
  have : (if (46 : UInt8) ∈ t then some ((t.dropWhile (· != 46)).drop 1) else none).getD [] = (t.dropWhile (· != 46)).drop 1 := by
    by_cases h : (46 : UInt8) ∈ t
    · rw [if_pos h]; rfl
    · rw [if_neg h, drop_cut, if_neg h]; rfl
  rw [this]
theorem name_len (t : List UInt8) (l : List UInt8) (h : name t = some l) : l.length = 11 := by
  rw [name_eq] at h; split at h
  · rename_i q; cases h; simp only [pad, List.length_append, List.length_map, List.length_replicate]; omega
  · simp at h
/-- where the parts of a name are -/
theorem parts {x i e t} (h : Seg x i e t) (hl : t.length < 2 ^ 20) :
    let d := upto (len' x) x 46 i e
    Seg x i d (t.takeWhile (· != 46)) ∧ (d < e ↔ 46 ∈ t) ∧ (46 ∈ t → Seg x (d + 1) e ((t.dropWhile (· != 46)).drop 1)) ∧ (46 ∉ t → d = e ∧ ¬ d + 1 < e ∧ (t.dropWhile (· != 46)).drop 1 = []) ∧ (d + 1).toNat = d.toNat + 1 := by
  obtain ⟨h1, h2⟩ := upto_eq 46 t (len' x) x i e h h.fuel
  dsimp only; rw [show (46 : UInt8).toUInt64 = 46 from rfl] at h1 h2
  generalize upto (len' x) x 46 i e = d at *
  have hd := h1.le; have he := h2.le
  have s1 : (d + 1).toNat = d.toNat + 1 := add d 1 (by simp; omega)
  have q := drop_cut 46 t
  by_cases k : 46 ∈ t
  · rw [if_pos k] at q; rw [q] at h2; obtain ⟨g1, _, g3, _⟩ := h2.cons
    exact ⟨h1, ⟨fun _ => k, fun _ => g1⟩, fun _ => g3, fun z => absurd k z, s1⟩
  · rw [if_neg k] at q; rw [q] at h2; have g := h2.nil_eq; subst g
    exact ⟨h1, ⟨fun z => absurd z (by rw [lt64]; omega), fun z => absurd z k⟩, fun z => absurd z k, fun _ => ⟨rfl, by rw [lt64]; omega, by rw [q]; rfl⟩, s1⟩
theorem fine_eq {x i e t} (h : Seg x i e t) (hl : t.length < 2 ^ 20) : (fine x i e == 1) = (name t).isSome := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := parts h hl
  unfold fine; dsimp only at h1 h2 h3 h4 h5 ⊢
  rw [vis_eq t _ x i e h h.fuel, name_eq]
  generalize upto (len' x) x 46 i e = d at *
  have b1 := h1.le; have b := h.le
  have n9 : (i + 9).toNat = i.toNat + 9 := add i 9 (by simp; omega)
  have n5 : (d + 5).toNat = d.toNat + 5 := add d 5 (by simp; omega)
  have c1 : i < d ↔ t.takeWhile (· != 46) ≠ [] := by rw [lt64, ← List.length_pos_iff]; omega
  have c2 : d < i + 9 ↔ (t.takeWhile (· != 46)).length ≤ 8 := by rw [lt64, n9]; omega
  have c34 : e < d + 5 ↔ ((t.dropWhile (· != 46)).drop 1).length ≤ 3 := by
    rw [lt64, n5]; by_cases k : 46 ∈ t
    · have := (h3 k).le; omega
    · have := h4 k; rw [this.2.2, this.1]; simp
  have c5 : (upto (len' x) x 46 (d + 1) e == if d < e then e else d + 1) = decide (46 ∉ (t.dropWhile (· != 46)).drop 1) := by
    by_cases k : 46 ∈ t
    · rw [if_pos (h2.2 k)]
      have g := h3 k
      obtain ⟨u1, u2⟩ := upto_eq 46 _ (len' x) x _ e g g.fuel
      rw [show (46 : UInt8).toUInt64 = 46 from rfl] at u1 u2
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro z y; rw [drop_cut, if_pos y, z] at u2; exact absurd u2.cons.1 (by rw [lt64]; omega)
      · intro y; rw [drop_cut, if_neg y] at u2; exact u2.nil_eq
    · obtain ⟨g1, g2, g3⟩ := h4 k
      rw [if_neg (fun z => k (h2.1 z)), g3]
      have : upto (len' x) x 46 (d + 1) e = d + 1 := by cases len' x <;> simp [upto, g2]
      rw [this]; simp
  rw [c5]
  by_cases a1 : t.takeWhile (· != 46) ≠ [] <;> by_cases a2 : (t.takeWhile (· != 46)).length ≤ 8 <;> by_cases a3 : ((t.dropWhile (· != 46)).drop 1).length ≤ 3 <;> by_cases a4 : 46 ∉ (t.dropWhile (· != 46)).drop 1 <;>
    cases a5 : t.all (fun b => 32 < b ∧ b < 127 ∧ b ≠ 92) <;> simp only [c1, c2, c34, a1, a2, a3, a4, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, if_true, if_false, true_and, false_and, and_false, and_true, Bool.false_eq_true, Option.isSome_some, Option.isSome_none] <;> first | rfl | simp [a1]
/-! ## The names -/
theorem names_at (t : Text) : Volumes.names t = if 47 ∈ t then (name (t.takeWhile (· != 47))).bind fun a => (Volumes.names ((t.dropWhile (· != 47)).drop 1)).map (a :: ·) else (name t).map ([·]) := by
  unfold Volumes.names; rw [split_at]; split
  · rw [List.mapM_cons]; cases name (t.takeWhile (· != 47)) with
    | none => rfl
    | some a => show (List.mapM name _ >>= fun l => pure (a :: l)) = _; cases List.mapM name _ <;> rfl
  · rw [List.mapM_cons]; cases name t <;> rfl
theorem slash {x i e t} (h : Seg x i e t) :
    let j := upto (len' x) x 47 i e
    Seg x i j (t.takeWhile (· != 47)) ∧ (j < e ↔ 47 ∈ t) ∧ (47 ∈ t → Seg x (j + 1) e ((t.dropWhile (· != 47)).drop 1)) ∧ (47 ∉ t → Seg x i j t) := by
  obtain ⟨h1, h2⟩ := upto_eq 47 t (len' x) x i e h h.fuel
  dsimp only; rw [show (47 : UInt8).toUInt64 = 47 from rfl] at h1 h2
  generalize upto (len' x) x 47 i e = j at *
  have q := drop_cut 47 t
  by_cases k : 47 ∈ t
  · rw [if_pos k] at q; rw [q] at h2; obtain ⟨g1, _, g3, _⟩ := h2.cons
    exact ⟨h1, ⟨fun _ => k, fun _ => g1⟩, fun _ => g3, fun z => absurd k z⟩
  · rw [if_neg k] at q; rw [q] at h2; have g := h2.nil
    exact ⟨h1, ⟨fun z => absurd z g, fun z => absurd z k⟩, fun z => absurd z k, fun _ => by rw [take_all 47 t k] at h1; exact h1⟩
theorem rest_short (t : List UInt8) (h : (47 : UInt8) ∈ t) : ((t.dropWhile (· != 47)).drop 1).length < t.length := by
  have := congrArg List.length (List.takeWhile_append_dropWhile (p := (· != (47 : UInt8))) (l := t)); rw [List.length_append, drop_cut, if_pos h, List.length_cons] at this
  omega
theorem names_count (n : Nat) : ∀ (t : Text) (x : List UInt8) (i e a : UInt64), Seg x i e t → t.length < n → t.length < 2 ^ 20 → a.toNat + t.length < 2 ^ 30 →
    match Volumes.names t with | none => names n x i e a = 0 | some l => (names n x i e a).toNat = a.toNat + l.length ∧ 0 < l.length ∧ l.length ≤ t.length + 1 ∧ ∀ b ∈ l, b.length = 11 := by
  induction n with
  | zero => intro t x i e a _ h; omega
  | succ n ih =>
    intro t x i e a h hn hl ha
    obtain ⟨h1, h2, h3, h4⟩ := slash h
    have s1 : (a + 1).toNat = a.toNat + 1 := add a 1 (by simp; omega)
    rw [names_at]; rw [names]; try dsimp only at h1 h2 h3 h4 ⊢
    by_cases k : (47 : UInt8) ∈ t
    · have sh := rest_short t k
      have tl : (t.takeWhile (· != 47)).length ≤ t.length := (List.takeWhile_sublist _).length_le
      rw [if_pos k, fine_eq h1 (by omega)]
      cases q : name (t.takeWhile (· != 47)) with
      | none => simp
      | some b =>
        rw [if_pos (by rfl), if_pos (h2.2 k), Option.bind_some]
        have r := ih _ x _ e (a + 1) (h3 k) (by omega) (by omega) (by omega)
        cases y : Volumes.names ((t.dropWhile (· != 47)).drop 1) with
        | none => rw [y] at r; exact r
        | some l => rw [y] at r; dsimp only [Option.map_some]; simp only [List.length_cons, List.mem_cons]; exact ⟨by rw [r.1, s1]; omega, by omega, by omega, fun c hc => by rcases hc with rfl | hc; exact name_len _ _ q; exact r.2.2.2 c hc⟩
    · rw [if_neg k, fine_eq (h4 k) hl]
      cases q : name t with
      | none => simp
      | some b => rw [if_pos (by rfl), if_neg (fun z => k (h2.1 z))]; dsimp only [Option.map_some]; exact ⟨by rw [s1]; rfl, by simp, by simp, fun c hc => by simp at hc; subst hc; exact name_len _ _ q⟩
theorem cap_eq : ∀ b : UInt8, (if 97 ≤ b.toUInt64 && b.toUInt64 ≤ 122 then (b.toUInt64 - 32).toUInt8 else b.toUInt64.toUInt8) = capital b := allBytes (by decide +kernel)
theorem caps_eq (k : Nat) : ∀ (t : List UInt8) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e t → t.length ≤ k → caps k x i e o = o ++ pad k t := by
  induction k with
  | zero => intro t x i e o h hk; have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; simp [caps, pad]
  | succ k ih =>
    intro t x i e o h hk
    cases t with
    | nil => rw [caps, if_neg h.nil, ih [] x i e _ h (by simp)]; simp [pad, put, List.replicate_succ]
    | cons b t =>
      obtain ⟨h1, h2, h3, _⟩ := h.cons
      have c := cap_eq b
      rw [caps, if_pos h1, h2]
      have : (if 97 ≤ b.toUInt64 && b.toUInt64 ≤ 122 then put o (b.toUInt64 - 32) else put o b.toUInt64) = o ++ [capital b] := by rw [← c]; split <;> rfl
      rw [this, ih t x _ e _ h3 (by simpa using hk)]; simp [pad]
theorem caps_none (k : Nat) (x : List UInt8) (i e : UInt64) (h : ¬ i < e) : ∀ o, caps k x i e o = o ++ List.replicate k 32 := by
  induction k with
  | zero => intro o; simp [caps]
  | succ k ih => intro o; rw [caps, if_neg h, ih]; simp [put, List.replicate_succ]
/-- one name is written -/
theorem put_name {x i e t l} (h : Seg x i e t) (hl : t.length < 2 ^ 20) (hn : name t = some l) (o : List UInt8) :
    caps 3 x (upto (len' x) x 46 i e + 1) e (caps 8 x i (upto (len' x) x 46 i e) o) = o ++ l := by
  obtain ⟨h1, _, h3, h4, _⟩ := parts h hl
  rw [name_eq] at hn; split at hn
  · rename_i q; cases hn; try dsimp only at h1 h3 h4
    rw [caps_eq 8 _ x _ _ o h1 q.2.1]
    by_cases k : (46 : UInt8) ∈ t
    · rw [caps_eq 3 _ x _ _ _ (h3 k) q.2.2.1, List.append_assoc]
    · rw [caps_none 3 x _ _ (h4 k).2.1, (h4 k).2.2]; simp [pad]
  · simp at hn
theorem write_eq (n : Nat) : ∀ (t : Text) (l : List (List UInt8)) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e t → t.length < n → t.length < 2 ^ 20 → Volumes.names t = some l → write n x i e o = o ++ l.flatten := by
  induction n with
  | zero => intro t l x i e o _ h; omega
  | succ n ih =>
    intro t l x i e o h hn hl hq
    obtain ⟨h1, h2, h3, h4⟩ := slash h
    rw [names_at] at hq; rw [write]; try dsimp only at h1 h2 h3 h4 ⊢
    by_cases k : (47 : UInt8) ∈ t
    · have sh := rest_short t k
      have tl : (t.takeWhile (· != 47)).length ≤ t.length := (List.takeWhile_sublist _).length_le
      rw [if_pos k] at hq
      obtain ⟨a, q1, q2⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨r, q3, rfl⟩ := Option.map_eq_some_iff.1 q2
      rw [if_pos (h2.2 k), put_name h1 (by omega) q1, ih _ r x _ e _ (h3 k) (by omega) (by omega) q3]; simp
    · rw [if_neg k] at hq
      obtain ⟨a, q1, rfl⟩ := Option.map_eq_some_iff.1 hq
      rw [if_neg (fun z => k (h2.1 z)), put_name (h4 k) hl q1]; simp
/-! ## The list of the volumes -/
def four (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]
/-- what is passed on about a volume -/
def info (D : Volume) : List UInt8 := (if D.reads then 1 else 0) :: (four D.bytes ++ four D.has ++ ((D.sector 0).drop 11).take 2 ++ ((D.sector 0).drop 32).take 4)
/-- the question to `path` -/
def question (vs : List Volume) (path : Text) : List UInt8 := vs.length.toUInt8 :: ((vs.take 254).flatMap info ++ path)
/-- a sector has 512 bytes, and the firmware's numbers have 32 bits -/
def Sound (D : Volume) : Prop := (∀ s, (D.sector s).length = 512) ∧ D.bytes < 2 ^ 32 ∧ D.has < 2 ^ 32
theorem lit_eq (n : Nat) : ∀ (x : List UInt8) (s : UInt64) (o : List UInt8), lit n x s o = o ++ Step.letters n s := by
  induction n with
  | zero => intro x s o; simp [lit, Step.letters]
  | succ n ih => intro x s o; rw [lit, Step.letters]; simp only [beq_iff_eq]; split
                 · simp
                 · rw [ih]; simp [put]
theorem four_eq (n : Nat) (h : n < 2 ^ 32) : ((four n).getD 0 0).toNat + 256 * ((four n).getD 1 0).toNat + 65536 * ((four n).getD 2 0).toNat + 16777216 * ((four n).getD 3 0).toNat = n := by
  simp only [four, List.getD_cons_zero, List.getD_cons_succ, Nat.toUInt8, UInt8.toNat_ofNat']; omega
theorem l4_nat (x : List UInt8) (p : UInt64) : (l4 x p).toNat = (rd x p).toNat + 256 * (rd x (p + 1)).toNat + 65536 * (rd x (p + 2)).toNat + 16777216 * (rd x (p + 3)).toNat := by
  have r := fun q => Fat.rd_lt x q
  have r0 := r p; have r1 := r (p + 1); have r2 := r (p + 2); have r3 := r (p + 3)
  unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
section
variable (vs : List Volume) (hv : vs.length ≤ 255) (hD : ∀ D ∈ vs, Sound D) (path : Text) (hp : path.length < 255)
theorem info_len (D : Volume) (h : Sound D) : (info D).length = 15 := by simp [info, four, h.1 0]
theorem sizes_len : ∀ vs : List Volume, (∀ D ∈ vs, Sound D) → ((vs.take 254).flatMap info).length = 15 * min 254 vs.length := fun vs h => by
  rw [Step.flat_len _ 15 _ fun D hd => info_len D (h D (List.mem_of_mem_take hd)), List.length_take]
include hv in
theorem rd0 : (rd (question vs path) 0).toNat = vs.length := by
  show (vs.length.toUInt8.toUInt64).toNat = _; simp [Nat.toUInt8]; omega
include hv in
theorem top_eq : (top (question vs path)).toNat = min 254 vs.length := by
  have := rd0 vs hv path; unfold top; split <;> rename_i h <;> rw [lt64, this] at h <;> simp at h ⊢ <;> omega
theorem at_eq (k : UInt64) (h : k.toNat ≤ 255) : (at' k).toNat = 1 + 15 * k.toNat := by unfold at'; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
include hv hD hp in
theorem path_at : (question vs path).length < 2 ^ 32 ∧ (at' (top (question vs path))).toNat = 1 + 15 * min 254 vs.length ∧ Seg (question vs path) (at' (top (question vs path))) (len (question vs path)) path := by
  have z := sizes_len vs hD
  have l : (question vs path).length = 1 + 15 * min 254 vs.length + path.length := by simp only [question, List.length_cons, List.length_append, z]; omega
  have s1 : (at' (top (question vs path))).toNat = 1 + 15 * min 254 vs.length := by rw [at_eq _ (by rw [top_eq vs hv path]; omega), top_eq vs hv path]
  have e1 : (len (question vs path)).toNat = (question vs path).length := by simp only [len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, s1, by omega, ?_, by rw [s1, e1, l], by rw [e1]; exact Nat.le_refl _⟩
  rw [s1, e1, List.drop_length, List.append_nil, question, Nat.add_comm, List.drop_succ_cons, List.drop_left' z]
include hv hD in
theorem byte_at (k : Nat) (hk : k < min 254 vs.length) (p : UInt64) (hq : p.toNat = 1 + 15 * k) (j : Nat) (hj : j < 15) (q : UInt64) (e : q.toNat = p.toNat + j) :
    (rd (question vs path) q).toNat = ((info (vs[k]'(by omega))).getD j 0).toNat := by
  have g := Step.flat_get info 15 (vs.take 254) (fun D hd => info_len D (hD D (List.mem_of_mem_take hd))) k j (by rw [List.length_take]; exact hk) hj
  have z := sizes_len vs hD
  rw [show rd (question vs path) q = ((question vs path).getD q.toNat 0).toUInt64 from rfl, e, hq, show 1 + 15 * k + j = 15 * k + j + 1 by omega, question, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, g]
  simp [List.getElem_take]
/-- what `why` and `state` read of a volume -/
theorem facts (D : Volume) (h : Sound D) (x : List UInt8) (p : UInt64) (hp : p.toNat < 2 ^ 20) (hb : ∀ j < 15, ∀ q : UInt64, q.toNat = p.toNat + j → (rd x q).toNat = ((info D).getD j 0).toNat) :
    (rd x p == 0) = !D.reads ∧ (l4 x (p + 1)).toNat = D.bytes ∧ (l4 x (p + 5)).toNat = D.has ∧ (rd x (p + 9)).toNat + 256 * (rd x (p + 10)).toNat = Fat.le (D.sector 0) 11 2 ∧ (l4 x (p + 11)).toNat = Fat.total D.sector := by
  have a : ∀ n : UInt64, n.toNat < 100 → (p + n).toNat = p.toNat + n.toNat := fun n hn => add p n (by omega)
  have a2 : ∀ m n : UInt64, m.toNat < 100 → n.toNat < 100 → (p + m + n).toNat = p.toNat + (m.toNat + n.toNat) := fun m n hm hn => by rw [add _ n (by rw [a m hm]; omega), a m hm]; omega
  have s := h.1 0
  have g : ∀ i n j, j < n → (((D.sector 0).drop i).take n).getD j 0 = (D.sector 0).getD (i + j) 0 := by
    intro i n j hj; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
  have i1 : ∀ j < 4, (info D).getD (1 + j) 0 = (four D.bytes).getD j 0 := by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [info, four]
  have i2 : ∀ j < 4, (info D).getD (5 + j) 0 = (four D.has).getD j 0 := by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [info, four]
  have t2 : (((D.sector 0).drop 11).take 2).length = 2 := by simp [s]
  have i3 : ∀ j < 2, (info D).getD (9 + j) 0 = (D.sector 0).getD (11 + j) 0 := by
    intro j hj; rw [← g 11 2 j hj, show 9 + j = (8 + j) + 1 by omega, info, List.getD_cons_succ, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [four]), List.getElem?_append_left (by simp [four, s]; omega), ← List.getD_eq_getElem?_getD]
    simp [four]
  have i4 : ∀ j < 4, (info D).getD (11 + j) 0 = (D.sector 0).getD (32 + j) 0 := by
    intro j hj; rw [← g 32 4 j hj, show 11 + j = (10 + j) + 1 by omega, info, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [four, s]), ← List.getD_eq_getElem?_getD]
    simp [four, s]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hb 0 (by omega) p rfl
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, this]; cases q : D.reads <;> simp [info, q]
  · rw [l4_nat, hb 1 (by omega) _ (a 1 (by decide)), hb 2 (by omega) _ (a2 1 1 (by decide) (by decide)), hb 3 (by omega) _ (a2 1 2 (by decide) (by decide)), hb 4 (by omega) _ (a2 1 3 (by decide) (by decide)), i1 0 (by omega), i1 1 (by omega), i1 2 (by omega), i1 3 (by omega)]; exact four_eq _ h.2.1
  · rw [l4_nat, hb 5 (by omega) _ (a 5 (by decide)), hb 6 (by omega) _ (a2 5 1 (by decide) (by decide)), hb 7 (by omega) _ (a2 5 2 (by decide) (by decide)), hb 8 (by omega) _ (a2 5 3 (by decide) (by decide)), i2 0 (by omega), i2 1 (by omega), i2 2 (by omega), i2 3 (by omega)]; exact four_eq _ h.2.2
  · rw [hb 9 (by omega) _ (a 9 (by decide)), hb 10 (by omega) _ (a 10 (by decide)), i3 0 (by omega), i3 1 (by omega)]; simp only [Fat.le, Nat.reduceAdd, Nat.add_zero, Nat.mul_zero]
  · rw [l4_nat, hb 11 (by omega) _ (a 11 (by decide)), hb 12 (by omega) _ (a2 11 1 (by decide) (by decide)), hb 13 (by omega) _ (a2 11 2 (by decide) (by decide)), hb 14 (by omega) _ (a2 11 3 (by decide) (by decide)), i4 0 (by omega), i4 1 (by omega), i4 2 (by omega), i4 3 (by omega)]; simp only [Fat.total, Fat.le, Nat.reduceAdd, Nat.add_zero, Nat.mul_zero]; omega
/-- **Which volumes are not opened**, and what is said of them -/
theorem why_eq (D : Volume) (h : Sound D) (x : List UInt8) (p : UInt64) (hp : p.toNat < 2 ^ 20) (hb : ∀ j < 15, ∀ q : UInt64, q.toNat = p.toNat + j → (rd x q).toNat = ((info D).getD j 0).toNat) :
    (why x p == 0) = (Volumes.refused D).isNone ∧ ∀ o, state x p o = o ++ Volumes.state D := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := facts D h x p hp hb
  have c : (l4 x (p + 1) == 512 && rd x (p + 9) == 0 && rd x (p + 10) == 2) = decide (D.bytes = 512 ∧ Fat.le (D.sector 0) 11 2 = 512) := by
    have r9 := Fat.rd_lt x (p + 9); have r10 := Fat.rd_lt x (p + 10)
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj, f2, ← f4]; simp; omega
  have d : (l4 x (p + 5) < l4 x (p + 11)) ↔ D.has < Fat.total D.sector := by rw [lt64, f3, f5]
  have t1 : (l4 x (p + 11) / 2048).toNat = Fat.total D.sector / 2048 := by rw [UInt64.toNat_div, f5]; rfl
  have w0 : txt " MiB" = Step.letters 8 0x42694d20 := by decide +kernel
  have w1 : txt "not opened: " = Step.letters 8 0x6e65706f20746f6e ++ Step.letters 8 0x203a6465 := by decide +kernel
  have w2 : txt "its first sector cannot be read" = Step.letters 8 0x7372696620737469 ++ Step.letters 8 0x726f746365732074 ++ Step.letters 8 0x20746f6e6e616320 ++ Step.letters 8 0x64616572206562 := by decide +kernel
  have w3 : txt "its sectors are not 512 bytes long" = Step.letters 8 0x7463657320737469 ++ Step.letters 8 0x206572612073726f ++ Step.letters 8 0x2032313520746f6e ++ Step.letters 8 0x6f6c207365747962 ++ Step.letters 8 0x676e := by decide +kernel
  have w4 : txt "it claims more sectors than it has" = Step.letters 8 0x6d69616c63207469 ++ Step.letters 8 0x732065726f6d2073 ++ Step.letters 8 0x742073726f746365 ++ Step.letters 8 0x68207469206e6168 ++ Step.letters 8 0x7361 := by decide +kernel
  unfold state Volumes.state Volumes.refused; dsimp only
  have y : why x p = if D.reads = false then 1 else if D.bytes ≠ 512 ∨ Fat.le (D.sector 0) 11 2 ≠ 512 then 2 else if D.has < Fat.total D.sector then 3 else 0 := by
    unfold why; rw [f1, c]; simp only [d]
    cases D.reads <;> by_cases a : D.bytes = 512 <;> by_cases b : Fat.le (D.sector 0) 11 2 = 512 <;> simp [a, b]
  rw [y]
  by_cases a1 : D.reads = false
  · simp only [if_pos a1]; refine ⟨rfl, fun o => ?_⟩
    rw [if_neg (by decide), if_pos (by decide)]; simp only [lit_eq, w1, w2, List.append_assoc]
  · simp only [if_neg a1]
    by_cases a2 : D.bytes ≠ 512 ∨ Fat.le (D.sector 0) 11 2 ≠ 512
    · simp only [if_pos a2]; refine ⟨rfl, fun o => ?_⟩
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; simp only [lit_eq, w1, w3, List.append_assoc]
    · simp only [if_neg a2]
      by_cases a3 : D.has < Fat.total D.sector
      · simp only [if_pos a3]; refine ⟨rfl, fun o => ?_⟩
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp only [lit_eq, w1, w4, List.append_assoc]
      · simp only [if_neg a3]; refine ⟨rfl, fun o => ?_⟩
        rw [if_pos (by decide), lit_eq, dec20, t1, w0, List.append_assoc]
include hv hD in
theorem volume_at (k : UInt64) (hk : k.toNat < min 254 vs.length) :
    (why (question vs path) (at' k) == 0) = (Volumes.refused (vs[k.toNat]'(by omega))).isNone ∧ ∀ o, state (question vs path) (at' k) o = o ++ Volumes.state (vs[k.toNat]'(by omega)) :=
  why_eq _ (hD _ (List.getElem_mem _)) _ _ (by rw [at_eq k (by omega)]; omega) fun j hj q e => byte_at vs hv hD path k.toNat hk _ (at_eq k (by omega)) j hj q e
include hv hD in
theorem list_eq (n : Nat) : ∀ (k : UInt64) (o : List UInt8), min 254 vs.length - k.toNat < n → k.toNat ≤ min 254 vs.length →
    list n (question vs path) k o = o ++ (((vs.take 254).drop k.toNat).zipIdx (k.toNat + 1)).flatMap (fun (D, k) => digits k ++ txt ":/ " ++ Volumes.state D ++ [10]) ++
      if 254 < vs.length then txt "more volumes, without a number\n" else [] := by
  have lt : (vs.take 254).length = min 254 vs.length := List.length_take
  induction n with
  | zero => intro k o h1 h2; omega
  | succ n ih =>
    intro k o h1 h2
    rw [list]
    by_cases q : k.toNat < min 254 vs.length
    · have k1 := add k 1 (by simp; omega)
      rw [if_pos (by rw [lt64, top_eq vs hv path]; exact q), ih _ _ (by rw [k1]; simp; omega) (by rw [k1]; simp; omega), List.drop_eq_getElem_cons (i := k.toNat) (by rw [lt]; exact q), List.zipIdx_cons, List.flatMap_cons, k1, (volume_at vs hv hD path k q).2]
      dsimp only; rw [dec20, k1, show txt ":/ " = [58, 47, 32] by decide]; simp [put, List.getElem_take]
    · rw [if_neg (by rw [lt64, top_eq vs hv path]; exact q), List.drop_eq_nil_of_le (by omega)]
      have w : txt "more volumes, without a number\n" = [109] ++ Step.letters 8 0x756c6f762065726f ++ Step.letters 8 0x746977202c73656d ++ Step.letters 8 0x6e20612074756f68 ++ Step.letters 8 0x0a7265626d75 := by decide +kernel
      have r0 := rd0 vs hv path
      by_cases m : 254 < vs.length
      · rw [if_pos (by rw [lt64, r0]; exact m), if_pos m, w]; simp only [lit_eq]; simp [put]
      · rw [if_neg (by rw [lt64, r0]; exact m), if_neg m]; simp
/-- what the program answers for a meaning -/
def answer : Option (Nat × Bool × List (List UInt8)) → List UInt8
  | none => [0]
  | some (k, dir, l) => 1 :: k.toUInt8 :: (if dir then 1 else 0) :: l.length.toUInt8 :: l.flatten
theorem rd_none {x : List UInt8} {p : UInt64} (h : x.length ≤ p.toNat) : rd x p = 0 := by
  show (x.getD p.toNat 0).toUInt64 = 0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
/-- digits before a `:`, one after the other; `a`: what stood before them -/
theorem num_eq (n : Nat) : ∀ (t : Text) (x : List UInt8) (i a : UInt64), Seg x i (len x) t → n ≤ 4 → a.toNat < 10 ^ (4 - n) →
    (number n x i a).toNat = if (t.takeWhile (· != 58)).length < n ∧ 58 ∈ t ∧ (t.takeWhile (· != 58)).all (fun d => 48 ≤ d ∧ d ≤ 57) ∧ (a = 0 → (t.takeWhile (· != 58)).head? ≠ some 48)
      then (t.takeWhile (· != 58)).foldl (fun n d => 10 * n + (d.toNat - 48)) a.toNat else 0 := by
  induction n with
  | zero => intro t x i a h _ _; rw [number, if_neg (by omega)]; rfl
  | succ n ih =>
    intro t x i a h h1 h2
    have dig : ∀ d : UInt8, (d.toUInt64 == 58) = (d == 58) ∧ (d.toUInt64 < 48 || 57 < d.toUInt64) = !decide (48 ≤ d ∧ d ≤ 57) ∧ (d.toUInt64 == 48) = (d == 48) ∧ (48 ≤ d ∧ d ≤ 57 → (d.toUInt64 - 48).toNat = d.toNat - 48 ∧ d.toNat - 48 ≤ 9) := allBytes (by decide +kernel)
    cases t with
    | nil =>
      have e1 : (len x).toNat = x.length := by have := h.1; simp only [len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have b := h.le; rw [number, rd_none (by simp at b; omega)]; simp
    | cons d t =>
      obtain ⟨_, g2, g3, _⟩ := h.cons; obtain ⟨d1, d2, d3, d4⟩ := dig d
      rw [number, g2]; simp only [d1, d2, d3]
      by_cases q : d = 58
      · subst q; simp
      have q' : (d == 58) = false := by simpa using q
      have tw : (d :: t).takeWhile (· != 58) = d :: t.takeWhile (· != 58) := List.takeWhile_cons_of_pos (by simpa using q)
      rw [tw, q', if_neg (by simp)]
      by_cases r : 48 ≤ d ∧ d ≤ 57
      · obtain ⟨d4, d5⟩ := d4 r
        by_cases z : a = 0 ∧ d = 48
        · rw [if_pos (by simp [z.1, z.2]), if_neg (by rintro ⟨_, _, _, y⟩; exact y z.1 (by simp [z.2]))]; rfl
        · have n1 : 10 * a.toNat + 10 ≤ 10 ^ (4 - n) := by rw [show 4 - n = (4 - (n + 1)) + 1 by omega, Nat.pow_succ]; omega
          have n2 : 10 ^ (4 - n) ≤ 10000 := Nat.pow_le_pow_right (by decide) (show 4 - n ≤ 4 by omega)
          have e : (10 * a + (d.toUInt64 - 48)).toNat = 10 * a.toNat + (d.toNat - 48) := by rw [UInt64.toNat_add, UInt64.toNat_mul, d4, show UInt64.toNat 10 = 10 from rfl]; omega
          have nz : 10 * a + (d.toUInt64 - 48) ≠ 0 := by
            intro y; have y := congrArg UInt64.toNat y; rw [e] at y; simp only [UInt64.toNat_zero] at y
            exact z ⟨UInt64.toNat_inj.1 (by simp; omega), UInt8.toNat_inj.1 (by have := UInt8.le_iff_toNat_le.1 r.1; simp at this ⊢; omega)⟩
          rw [if_neg (by simp [r]; intro z1 z2; exact z ⟨z1, z2⟩), ih t x (i + 1) _ g3 (by omega) (by rw [e]; omega), e]
          simp only [List.length_cons, List.mem_cons, List.all_cons, List.head?_cons, List.foldl_cons, nz, false_implies, and_true]
          by_cases y : (t.takeWhile (· != 58)).length < n ∧ 58 ∈ t ∧ (t.takeWhile (· != 58)).all (fun d => 48 ≤ d ∧ d ≤ 57)
          · rw [if_pos y, if_pos ⟨by omega, .inr y.2.1, by simp only [r, and_self, decide_true, Bool.true_and]; exact y.2.2, fun z1 z2 => z ⟨z1, by simpa using z2⟩⟩]
          · rw [if_neg y, if_neg]; rintro ⟨y1, y2, y3, _⟩; rw [Bool.and_eq_true] at y3
            exact y ⟨by omega, y2.resolve_left fun w => q w.symm, y3.2⟩
      · rw [if_pos (by simp [r]), if_neg (by rintro ⟨_, _, y, _⟩; simp at y; exact r y.1)]; rfl
theorem seg_drop {x e} : ∀ (j : Nat) {i : UInt64} {t : Text}, Seg x i e t → j ≤ t.length → Seg x (i + UInt64.ofNat j) e (t.drop j)
  | 0, i, t, h, _ => by simpa using h
  | j + 1, i, [], h, l => by simp at l
  | j + 1, i, d :: t, h, l => by
    have := seg_drop j h.cons.2.2.1 (by simpa using l)
    rw [List.drop_succ_cons, show i + UInt64.ofNat (j + 1) = i + 1 + UInt64.ofNat j by rw [UInt64.add_assoc]; congr 1; rw [UInt64.ofNat_add, UInt64.add_comm]; rfl]; exact this
theorem cut_drop (t : Text) (h : 58 ∈ t) : (t.takeWhile (· != 58)).length < t.length ∧ (t.dropWhile (· != 58)).drop 1 = t.drop ((t.takeWhile (· != 58)).length + 1) := by
  induction t with
  | nil => simp at h
  | cons d t ih =>
    by_cases q : d = 58
    · subst q; simp
    · have q' : (d != 58) = true := by simpa using q
      obtain ⟨a, b⟩ := ih (by simpa [Ne.symm q] using h)
      rw [List.takeWhile_cons_of_pos (by exact q'), List.dropWhile_cons_of_pos (by exact q')]; exact ⟨by simpa using a, by rw [b]; simp⟩
/-- the number in front -/
theorem number_eq {x s t} (h : Seg x s (len x) t) :
    (number 4 x s 0).toNat = (Volumes.number t).1 ∧ (Volumes.number t).1 ≤ 999 ∧ Seg x (s + wide (number 4 x s 0)) (len x) (Volumes.number t).2 := by
  have N := num_eq 4 t x s 0 h (by omega) (by decide)
  have zero : (number 4 x s 0).toNat = 0 → Seg x (s + wide (number 4 x s 0)) (len x) t := fun z => by
    rw [show number 4 x s 0 = 0 from UInt64.toNat_inj.1 z, show wide 0 = 0 from rfl, UInt64.add_zero]; exact h
  unfold Volumes.number Volumes.cut; dsimp only
  have CD := cut_drop t
  generalize hu : t.takeWhile (· != 58) = u at *
  by_cases c : 58 ∈ t
  · obtain ⟨c1, c2⟩ := CD c
    rw [if_pos c]; dsimp only [Option.isSome_some, Option.getD_some]; rw [c2]
    by_cases q : u ≠ [] ∧ u.length ≤ 3 ∧ u.head? ≠ some 48 ∧ u.all (fun d => 48 ≤ d ∧ d ≤ 57)
    · obtain ⟨q1, q2, q3, q4⟩ := q
      rw [if_pos ⟨by omega, c, q4, fun _ => q3⟩] at N
      rw [if_pos ⟨q1, q2, q3, q4, rfl⟩]; dsimp only
      have sd := seg_drop (u.length + 1) h (by omega)
      have bd : ∀ d : UInt8, 48 ≤ d ∧ d ≤ 57 → 48 ≤ d.toNat ∧ d.toNat ≤ 57 := fun d y => ⟨by simpa using UInt8.le_iff_toNat_le.1 y.1, by simpa using UInt8.le_iff_toNat_le.1 y.2⟩
      have key : u.foldl (fun n d => 10 * n + (d.toNat - 48)) 0 ≤ 999 ∧ wide (number 4 x s 0) = UInt64.ofNat (u.length + 1) := by
        have w : ∀ (k : UInt64) (j : Nat), (1 ≤ k.toNat ∧ k.toNat < 10 ∧ j = 2) ∨ (10 ≤ k.toNat ∧ k.toNat < 100 ∧ j = 3) ∨ (100 ≤ k.toNat ∧ j = 4) → wide k = UInt64.ofNat j := by
          intro k j y; unfold wide
          have k0 : ¬ (k == 0) = true := by rw [beq_iff_eq]; rintro rfl; simp at y
          rw [if_neg k0]
          rcases y with ⟨_, y, rfl⟩ | ⟨y1, y, rfl⟩ | ⟨y, rfl⟩
          · rw [if_pos (by rw [lt64]; exact y)]; rfl
          · rw [if_neg (by rw [lt64]; simp; omega), if_pos (by rw [lt64]; exact y)]; rfl
          · rw [if_neg (by rw [lt64]; simp; omega), if_neg (by rw [lt64]; simp; omega)]; rfl
        have h0 : ∀ d r, u = d :: r → d.toNat ≠ 48 := fun d r y z => q3 (by rw [y, List.head?_cons, show d = 48 from UInt8.toNat_inj.1 z])
        have F := N
        match u, q1, q2, q4, h0, F with
        | [a], _, _, q4, h0, F =>
          simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at q4
          have := bd a q4; have := h0 a _ rfl; simp only [List.foldl_cons, List.foldl_nil, UInt64.toNat_zero] at F ⊢
          exact ⟨by omega, w _ _ (.inl ⟨by omega, by omega, rfl⟩)⟩
        | [a, b], _, _, q4, h0, F =>
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at q4
          have := bd a q4.1; have := bd b q4.2; have := h0 a _ rfl; simp only [List.foldl_cons, List.foldl_nil, UInt64.toNat_zero] at F ⊢
          exact ⟨by omega, w _ _ (.inr (.inl ⟨by omega, by omega, rfl⟩))⟩
        | [a, b, c], _, _, q4, h0, F =>
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at q4
          have := bd a q4.1; have := bd b q4.2.1; have := bd c q4.2.2; have := h0 a _ rfl; simp only [List.foldl_cons, List.foldl_nil, UInt64.toNat_zero] at F ⊢
          exact ⟨by omega, w _ _ (.inr (.inr ⟨by omega, rfl⟩))⟩
        | _ :: _ :: _ :: _ :: _, _, q2, _, _, _ => simp at q2
      rw [key.2]; exact ⟨N, key.1, sd⟩
    · rw [if_neg (by rintro ⟨y1, y2, y3, y4, _⟩; exact q ⟨y1, y2, y3, y4⟩)]
      have : (number 4 x s 0).toNat = 0 := by
        rw [N]; split
        · rename_i y; have : u = [] := Classical.byContradiction fun z => q ⟨z, by omega, y.2.2.2 rfl, y.2.2.1⟩
          rw [this]; rfl
        · rfl
      exact ⟨this, by simp, zero this⟩
  · rw [if_neg (by rintro ⟨_, _, _, _, y⟩; rw [if_neg c] at y; cases y)]
    have : (number 4 x s 0).toNat = 0 := by rw [N, if_neg (fun y => c y.2.1)]
    exact ⟨this, by simp, zero this⟩
/-- what `number` takes away is digits and a `:` -/
theorem number_cut (t : Text) : ∃ a, t = a ++ (Volumes.number t).2 ∧ ∀ c ∈ a, 48 ≤ c ∧ c ≤ 58 := by
  unfold Volumes.number Volumes.cut; dsimp only
  by_cases c : 58 ∈ t
  · rw [if_pos c]; split
    · rename_i h; refine ⟨t.takeWhile (· != 58) ++ [58], ?_, fun x hx => ?_⟩
      · have e := List.takeWhile_append_dropWhile (p := (· != 58)) (l := t); rw [drop_cut, if_pos c] at e
        dsimp only [Option.getD_some]; rw [List.append_assoc]; exact e.symm
      · rcases List.mem_append.1 hx with hx | hx
        · have := List.all_eq_true.1 h.2.2.2.1 x hx; simp only [decide_eq_true_eq] at this; exact ⟨this.1, UInt8.le_trans this.2 (by decide)⟩
        · rw [List.mem_singleton.1 hx]; decide
    · exact ⟨[], rfl, by simp⟩
  · rw [if_neg c, if_neg (by rintro ⟨_, _, _, _, y⟩; cases y)]; exact ⟨[], rfl, by simp⟩
theorem number_len (path : Text) : (Volumes.number path).2.length ≤ path.length := by
  obtain ⟨a, h, _⟩ := number_cut path; have := congrArg List.length h; rw [List.length_append] at this; omega
theorem alone_len (vs : List Volume) (h : Volumes.alone vs = true) : vs.length = 1 := by unfold Volumes.alone at h; split at h; rfl; cases h
/-- the meaning of a path, if its volume is opened -/
def which (vs : List Volume) (path : Text) : Option (Nat × Bool × List (List UInt8)) :=
  if (vs[(if (Volumes.number path).1 = 0 ∧ vs.length = 1 then 1 else (Volumes.number path).1) - 1]?.bind Volumes.refused).isNone then Volumes.meaning vs.length path else none
theorem which_eq (vs : List Volume) (path : Text) : ((Volumes.meaning vs.length path).filter fun (k, _) => (vs[k]?.bind Volumes.refused).isNone) = which vs path := by
  have h : ∀ r, Volumes.meaning vs.length path = some r → r.1 = (if (Volumes.number path).1 = 0 ∧ vs.length = 1 then 1 else (Volumes.number path).1) - 1 := by
    intro r h; unfold Volumes.meaning at h; dsimp only at h; generalize (if (Volumes.number path).1 = 0 ∧ vs.length = 1 then 1 else (Volumes.number path).1) = W at h ⊢; split at h
    · cases h
    · split at h <;> (obtain ⟨_, _, z⟩ := Option.map_eq_some_iff.1 h; rw [← z])
  unfold which
  cases q : Volumes.meaning vs.length path with
  | none => simp
  | some r => rw [← h r q, Option.filter_some]
include hv hD hp in
/-- **What a path means**, by the program and by the specification -/
theorem m_eq : m (question vs path) = if path = txt "/" ∧ Volumes.alone vs = false then 2 :: Volumes.list vs else
    answer ((Volumes.meaning vs.length path).filter fun (k, _) => (vs[k]?.bind Volumes.refused).isNone) := by
  obtain ⟨hx, s1, S⟩ := path_at vs hv hD path hp
  have r0 := rd0 vs hv path
  obtain ⟨n1, n2, n3⟩ := number_eq S
  have li := list_eq vs hv hD path 256 0 (put [] 2) (by simp; omega) (by simp)
  have va := volume_at vs hv hD path
  rw [which_eq vs path]
  unfold m; dsimp only at n1 n3 ⊢
  have tp := top_eq vs hv path
  generalize question vs path = x at *
  have r1 : (rd x 0 == 1) = decide (vs.length = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, r0]; rfl
  have al : (rd x 0 != 1 || why x 1 != 0) = decide (Volumes.alone vs = false) := by
    rw [bne, r1, bne]
    by_cases h : vs.length = 1
    · obtain ⟨D, rfl⟩ := List.length_eq_one_iff.1 h
      rw [show why x 1 = why x (at' 0) from rfl, (va 0 (by simp)).1]; cases q : Volumes.refused D <;> simp [Volumes.alone, q]
    · have : Volumes.alone vs = false := by cases q : Volumes.alone vs; rfl; exact absurd (alone_len vs q) h
      simp [h, this]
  generalize top x = tx at *; generalize at' tx = s at *
  have b := S.le
  have c0 : (s + 1 == len x && rd x s == 47 && (rd x 0 != 1 || why x 1 != 0)) = decide (path = txt "/" ∧ Volumes.alone vs = false) := by
    have : (s + 1 == len x && rd x s == 47) = decide (path = txt "/") := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, show txt "/" = [47] by decide]
      have t1 := add s 1 (by simp; omega)
      cases path with
      | nil => simp only [List.length_nil] at b; constructor
               · rintro ⟨z, _⟩; have := congrArg UInt64.toNat z; rw [t1] at this; simp at this; omega
               · intro z; simp at z
      | cons d t =>
        obtain ⟨_, g2, g3, _⟩ := S.cons; rw [g2, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, u8c]
        constructor
        · rintro ⟨z, y⟩; rw [y, (g3.empty_iff).1 z]
        · intro z; simp at z; exact ⟨(g3.empty_iff).2 z.2, z.1⟩
    rw [this, al, Bool.decide_and]
  rw [c0]
  by_cases q0 : path = txt "/" ∧ Volumes.alone vs = false
  · rw [if_pos (by simpa using q0), if_pos q0, li]; simp [Volumes.list, put]
  rw [if_neg (by simpa using q0), if_neg q0]; clear li c0
  -- the volume
  unfold which Volumes.meaning
  have pl : (Volumes.number path).2.length ≤ path.length := by exact number_len path
  generalize number 4 x s 0 = k at *
  generalize Volumes.number path = N at *; obtain ⟨K, p⟩ := N; dsimp only at n1 n2 n3 pl ⊢
  generalize s + wide k = a at *
  have k0 : (k == 0) = decide (K = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, n1]; rfl
  have w1 : (if (k == 0) = true then (if (rd x 0 == 1) = true then 1 else 0) else if k ≤ tx then k else 0 : UInt64).toNat = if (if K = 0 ∧ vs.length = 1 then 1 else K) = 0 ∨ min 254 vs.length < (if K = 0 ∧ vs.length = 1 then 1 else K) then 0 else (if K = 0 ∧ vs.length = 1 then 1 else K) := by
    rw [k0, r1]
    by_cases h1 : K = 0
    · by_cases h2 : vs.length = 1 <;> simp [h1, h2]
    · simp only [h1, decide_false, Bool.false_eq_true, if_false, false_and, false_or, UInt64.le_iff_toNat_le, n1, tp]
      by_cases h2 : K ≤ min 254 vs.length
      · rw [if_pos h2, if_neg (by omega)]; exact n1
      · rw [if_neg h2, if_pos (by omega)]; rfl
  generalize (if (k == 0) = true then (if (rd x 0 == 1) = true then 1 else 0) else if k ≤ tx then k else 0 : UInt64) = w at *
  generalize (if K = 0 ∧ vs.length = 1 then 1 else K) = W at *
  by_cases h1 : W = 0 ∨ min 254 vs.length < W
  · rw [if_pos h1] at w1; rw [if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, w1]; rfl), if_pos (c := W = 0 ∨ min 254 vs.length < W ∨ p = []) (by rcases h1 with h | h; exact .inl h; exact .inr (.inl h))]; split <;> rfl
  rw [if_neg h1] at w1
  rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, w1]; simp; omega)]
  have w2 : (w - 1).toNat = W - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [w1]; simp; omega)), w1]; rfl
  have go := (va (w - 1) (by rw [w2]; omega)).1
  have wr : vs[W - 1]?.bind Volumes.refused = Volumes.refused (vs[(w - 1).toNat]'(by rw [w2]; omega)) := by simp only [w2]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  rw [wr, ← go]
  by_cases h0 : (why x (at' (w - 1)) == 0) = false
  · rw [if_pos (by rw [bne, h0]; rfl), if_neg (by rw [h0]; simp)]; rfl
  rw [Bool.not_eq_false] at h0; rw [if_neg (by rw [bne, h0]; simp), if_pos h0]
  have wv : (w - 1).toUInt8 = (W - 1).toUInt8 := by
    apply UInt8.toNat_inj.1; simp only [UInt64.toNat_toUInt8, Nat.toUInt8, UInt8.toNat_ofNat']
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [w1]; simp; omega)), w1]; rfl
  by_cases h2 : p = []
  · rw [if_neg (seg_out n3 h2), if_pos (.inr (.inr h2))]; rfl
  rw [if_pos (n3.pos h2), if_neg (c := W = 0 ∨ min 254 vs.length < W ∨ p = []) (by rintro (h | h | h); exact h1 (.inl h); exact h1 (.inr h); exact h2 h)]
  -- the first and the last `/`
  have last : (rd x (len x - 1) == 47) = decide (p.getLast? = some 47) := by
    have := (n3.of_eq (List.dropLast_concat_getLast h2).symm).snoc.2.1
    rw [this, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, same8, List.getLast?_eq_some_getLast h2]; simp
  have Q : Seg x (if (rd x a == 47) = true then a + 1 else a) (len x) (if p.head? = some 47 then p.tail else p) := by
    cases p with
    | nil => exact absurd rfl h2
    | cons d t =>
      obtain ⟨_, g2, g3, _⟩ := n3.cons
      rw [g2, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, same8]
      by_cases y : d = 47
      · simp only [y, decide_true, if_true, List.head?_cons, List.tail_cons]; exact g3
      · simp only [y, decide_false, Bool.false_eq_true, if_false, List.head?_cons, Option.some.injEq]; exact n3
  have ql : (if p.head? = some 47 then p.tail else p).length ≤ p.length := by split <;> simp
  rw [last]
  generalize (if (rd x a == 47) = true then a + 1 else a) = i at *
  generalize (if p.head? = some 47 then p.tail else p) = q at *
  have ask : ∀ (e : UInt64) (t : Text) (f : UInt64) (dir : Bool), Seg x i e t → t.length < 255 → t.length ≤ path.length → (f.toUInt8 = if dir then 1 else 0) →
      (if (names (len' x) x i e 0 == 0) = true then put [] 0 else write (len' x) x i e (put (put (put (put [] 1) (w - 1)) f) (names (len' x) x i e 0))) = answer ((Volumes.names t).map fun l => (W - 1, dir, l)) := by
    intro e t f dir h ht hb hf
    have fu : t.length < len' x := by simp only [len']; omega
    have c := names_count (len' x) t x i e 0 h fu (by omega) (by simp; omega)
    cases y : Volumes.names t with
    | none => rw [y] at c; rw [c]; rfl
    | some l =>
      rw [y] at c; obtain ⟨c1, c2, _, _⟩ := c
      have cn : (names (len' x) x i e 0).toNat = l.length := by rw [c1]; simp
      rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, cn]; exact fun z => by have : l.length = 0 := z; omega), write_eq (len' x) t l x i e _ h fu (by omega) y]
      have : (names (len' x) x i e 0).toUInt8 = l.length.toUInt8 := by apply UInt8.toNat_inj.1; simp [cn, Nat.toUInt8]
      simp only [put, wv, hf, this, Option.map_some, answer]; rfl
  by_cases h3 : p.getLast? = some 47
  · rw [if_pos (by simpa using h3), if_pos h3]
    by_cases h4 : q = []
    · have : ¬ i < len x - 1 := by have := Q.le; have := S.le; rw [h4] at *; rw [lt64, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by have := n3.le; have := List.length_pos_iff.2 h2; simp; omega))]; simp at *; omega
      rw [if_neg this, h4]; simp [answer, put, wv]
    · have Q' := (Q.of_eq (List.dropLast_concat_getLast h4).symm).snoc.2.2
      by_cases h5 : q.dropLast = []
      · rw [if_neg (seg_out Q' h5), if_pos h5]; simp [answer, put, wv]
      · rw [if_pos (Q'.pos h5), if_neg h5]
        exact ask _ _ 1 true Q' (by simp; omega) (by simp; omega) rfl
  · rw [if_neg (by simpa using h3), if_neg h3]
    exact ask _ _ 0 false Q (by omega) (by omega) rfl
end
/-- a path that means something: one of the volumes, of those with a number, and fewer than 256 names of 11 bytes -/
theorem meaning_ok (n : Nat) (path : Text) (hp : path.length < 255) {k dir l} (hm : Volumes.meaning n path = some (k, dir, l)) : k < n ∧ k < 254 ∧ (dir = false → l ≠ []) ∧ l.length < 256 ∧ ∀ b ∈ l, b.length = 11 := by
  have pl : (Volumes.number path).2.length ≤ path.length := by exact number_len path
  -- the names of a short path: each 11 bytes, fewer than 256
  have ok : ∀ t l, Volumes.names t = some l → t.length < 255 → 0 < l.length ∧ l.length < 256 ∧ ∀ b ∈ l, b.length = 11 := by
    intro t l h ht
    have sg := Seg.all t (by omega)
    have := names_count (t.length + 1) t t 0 (len t) 0 sg (by omega) (by omega) (by simp; omega)
    rw [h] at this; exact ⟨this.2.1, by omega, this.2.2.2⟩
  have key : k < n ∧ k < 254 ∧ (dir = false → l ≠ []) ∧ l.length < 256 ∧ ∀ b ∈ l, b.length = 11 := by
    unfold Volumes.meaning at hm; dsimp only at hm
    have ql : (if (Volumes.number path).2.head? = some 47 then (Volumes.number path).2.tail else (Volumes.number path).2).length ≤ (Volumes.number path).2.length := by split <;> simp
    generalize (if (Volumes.number path).2.head? = some 47 then (Volumes.number path).2.tail else (Volumes.number path).2) = Q at *
    generalize (if (Volumes.number path).1 = 0 ∧ n = 1 then 1 else (Volumes.number path).1) = W at *
    split at hm
    · simp at hm
    · rename_i w; simp only [not_or] at w
      split at hm
      · obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 hm; cases h2
        refine ⟨by omega, by omega, by simp, ?_⟩
        split at h1
        · cases h1; simp
        · exact (ok _ _ h1 (by simp; omega)).2
      · obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 hm; cases h2
        have o := ok _ _ h1 (by omega)
        exact ⟨by omega, by omega, fun _ => List.length_pos_iff.1 o.1, o.2⟩
  exact key
/-- **What the loop finds is `disk`.** The program answers a path with a text, which is what `disk` has there; or with nothing, and then `disk` has nothing there; or with a volume `D` and the first question for `fat` or `dir`; these, started again with each sector they want, and then `list` for a directory, give what `disk` has there; of a directory with more than 900000 bytes of text only a beginning. -/
theorem disk_shows (vs : List Volume) (hv : vs.length ≤ 255) (hD : ∀ D ∈ vs, Sound D) (path : Text) (hp : path.length < 255) :
    (∃ t, m (question vs path) = 2 :: t ∧ Volumes.look vs path = some t) ∨ (m (question vs path) = [0] ∧ Volumes.look vs path = none) ∨
    ∃ (k : Nat) (D : Volume) (l : List (List UInt8)) (directory : Bool), vs[k]? = some D ∧ Volumes.refused D = none ∧ m (question vs path) = 1 :: k.toUInt8 :: (if directory then 1 else 0) :: Fat.ask D.sector l [] ∧
      if Once.loop D.sector (Fat.total D.sector + 2) l then
        (if directory then (match (Dir.around D.sector l (Fat.total D.sector + 2) []).map (·.map Entries.m), Volumes.look vs path with | some none, none => True | some (some a), some b => Entries.Cut a b | _, _ => False) else Fat.host D.sector l (Fat.total D.sector + 2) [] = some (Volumes.look vs path))
      else Volumes.look vs path = none := by
  rw [m_eq vs hv hD path hp]; unfold Volumes.look
  by_cases q : path = txt "/" ∧ Volumes.alone vs = false
  · rw [if_pos q, if_pos q]; exact .inl ⟨_, rfl, rfl⟩
  rw [if_neg q, if_neg q]
  cases hm : Volumes.meaning vs.length path with
  | none => exact .inr (.inl ⟨rfl, rfl⟩)
  | some r =>
    obtain ⟨k, dir, l⟩ := r
    obtain ⟨k1, _, k2, k3, k4⟩ := meaning_ok vs.length path hp hm
    have e := List.getElem?_eq_getElem k1
    cases rf : Volumes.refused vs[k] with
    | some y => refine .inr (.inl ⟨?_, ?_⟩) <;> simp [e, rf, answer, Option.filter_some]
    | none =>
    refine .inr (.inr ⟨k, vs[k], l, dir, e, rf, ?_⟩)
    have hd := (hD vs[k] (List.getElem_mem _)).1
    have a : Fat.ask vs[k].sector l [] = l.length.toUInt8 :: l.flatten := by simp [Fat.ask, Nat.toUInt8]
    simp only [Option.filter_some, Option.bind_some, e, rf, a, true_and, Option.isNone_none, if_true, Once.loop_eq vs[k].sector hd l k4 k3]
    refine ⟨by cases dir <;> rfl, ?_⟩
    cases Volumes.once vs[k].sector l with
    | false => rfl
    | true =>
      cases dir with
      | true => exact Entries.listing_shows _ hd l k4 k3
      | false => exact Fat.host_file _ hd l (k2 rfl) k4 k3
/-! ## What `ls` shows can be typed -/
theorem plain (a : List UInt8) (h : 92 ∉ a.flatMap Dir.byteText) : a.flatMap Dir.byteText = a ∧ a.map capital = a ∧ 46 ∉ a := by
  have one : ∀ b : UInt8, 92 ∈ Dir.byteText b ∨ (Dir.byteText b = [b] ∧ capital b = b ∧ b ≠ 46) := allBytes (by decide +kernel)
  induction a with
  | nil => simp
  | cons b a ih =>
    rw [List.flatMap_cons, List.mem_append, not_or] at h
    obtain ⟨h1, h2, h3⟩ := (one b).resolve_left h.1; obtain ⟨i1, i2, i3⟩ := ih h.2
    refine ⟨by rw [List.flatMap_cons, h1, i1]; rfl, by rw [List.map_cons, h2, i2], ?_⟩
    rw [List.mem_cons, not_or]; exact ⟨Ne.symm h3, i3⟩
theorem trim_pad (a : List UInt8) : Dir.trim a ++ List.replicate (a.length - (Dir.trim a).length) 32 = a := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    rw [Entries.trim_cons]; split
    · rename_i h; rw [h.1] at ih; rw [h.2]; simpa [List.replicate_succ] using ih
    · simpa using ih
/-- **A name in `ls` means its entry:** for all bytes, if the name as `ls` shows it can be typed, it stands for exactly the 11 bytes of this entry, and for no other. -/
theorem shown_means (e m : List UInt8) (he : e.length = 32) (h : name (Dir.nameText e) = some m) : m = e.take 11 := by
  have l1 : (e.take 8).length = 8 := by simp; omega
  have l2 : ((e.drop 8).take 3).length = 3 := by simp; omega
  have e11 : e.take 11 = e.take 8 ++ (e.drop 8).take 3 := by rw [show 11 = 8 + 3 from rfl, List.take_add]
  have p1 := trim_pad (e.take 8); have p2 := trim_pad ((e.drop 8).take 3); rw [l1] at p1; rw [l2] at p2
  rw [name_eq] at h; split at h
  case isFalse => cases h
  rename_i c; have no : 92 ∉ Dir.nameText e := fun q => by have := List.all_eq_true.1 c.2.2.2.2 _ q; simp at this
  cases h; unfold Dir.nameText at no ⊢; dsimp only at no ⊢; rw [List.mem_append, not_or] at no
  obtain ⟨a1, a2, a3⟩ := plain _ no.1; rw [a1]
  have tw : ∀ l : List UInt8, (Dir.trim (e.take 8) ++ 46 :: l).takeWhile (· != 46) = Dir.trim (e.take 8) ∧ (Dir.trim (e.take 8) ++ 46 :: l).dropWhile (· != 46) = 46 :: l := by
    have all : ∀ b ∈ Dir.trim (e.take 8), (b != 46) = true := fun b hb => by simp only [bne_iff_ne]; rintro rfl; exact a3 hb
    intro l; rw [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]; simp
  by_cases k : Dir.trim ((e.drop 8).take 3) = []
  · have all : ∀ b ∈ Dir.trim (e.take 8), (b != 46) = true := fun b hb => by simp only [bne_iff_ne]; rintro rfl; exact a3 hb
    have t1 : (Dir.trim (e.take 8)).takeWhile (· != 46) = Dir.trim (e.take 8) := by have := List.takeWhile_append_of_pos all (l₂ := []); simpa using this
    have t2 : (Dir.trim (e.take 8)).dropWhile (· != 46) = [] := by have := List.dropWhile_append_of_pos all (l₂ := []); simpa using this
    rw [if_pos k, List.append_nil, t1, t2, e11]; rw [k] at p2
    unfold pad; rw [a2, p1]; congr 1
  · rw [if_neg k] at no ⊢; obtain ⟨b1, b2, _⟩ := plain _ (fun q => no.2 (List.mem_cons_of_mem _ q))
    rw [b1, (tw _).1, (tw _).2, e11]; unfold pad; rw [a2, p1, List.drop_succ_cons, List.drop_zero, b2, p2]
theorem walk_into (D : Nat → List UInt8) (V : Fat.Vol) (m e : List UInt8) (l : List (List UInt8)) : ∀ c, Fat.walk D V (l ++ [m]) c = some e → ∃ c', Dir.into D V l c = some c' ∧ Fat.find D V m 4096 c' = some e := by
  induction l with
  | nil =>
    intro c h; rw [List.nil_append, Fat.walk] at h; obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [if_pos rfl] at h2; split at h2
    · cases h2
    · cases h2; exact ⟨c, rfl, h1⟩
  | cons n l ih =>
    intro c h; rw [List.cons_append, Fat.walk] at h; obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [if_neg (by simp)] at h2; split at h2
    · rename_i d; obtain ⟨c', g1, g2⟩ := ih _ h2; exact ⟨c', by rw [Dir.into, h1, Option.bind_some, if_pos d]; exact g1, g2⟩
    · cases h2
/-- **What is typed as `ls` shows it opens the entry that was shown, or nothing.** `e` is listed in the directory at `l`; its name, as `ls` shows it, can be typed and means `m`; this path passes `once`. Then the file at this path is the one of `e`. -/
theorem shown_opens (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (V : Fat.Vol) (hV : Fat.vol (D 0) = some V) (l : List (List UInt8)) (es : List (List UInt8)) (hes : Dir.inside D l = some es) (e : List UInt8) (he : e ∈ es) (hl : Dir.listed e = true)
    (m : List UInt8) (hm : name (Dir.nameText e) = some m) (ho : Volumes.once D (l ++ [m]) = true) (e' : List UInt8) (h : Fat.walk D V (l ++ [m]) V.root = some e') : e' = e := by
  have he32 := (Entries.inside_ok D hD l es hes).1 e he
  obtain ⟨c, g1, g2⟩ := walk_into D V m e' l V.root h
  have hall : Dir.all D V 4096 c = some es := by unfold Dir.inside at hes; rw [hV, Option.bind_some, g1, Option.bind_some] at hes; exact hes
  have top : V.top ≤ 0x0FFFFFF7 := by obtain ⟨q, _⟩ := Fat.vol_some _ V hV; rw [q]; exact Nat.min_le_right _ _
  obtain ⟨f1, f2⟩ := Dir.found_listed D V top m e' 4096 c es g2 hall
  have one := List.all_eq_true.1 ho l.length (by simp)
  rw [List.take_left' rfl, hes] at one
  simp only [Option.map_some, decide_eq_true_eq, Option.some.injEq, show (l ++ [m]).getD l.length [] = m by simp] at one
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 one
  have a1 : e ∈ es.filter (fun e => Dir.listed e ∧ e.take 11 = m) := List.mem_filter.2 ⟨he, by simp [hl, shown_means e m he32 hm]⟩
  have a2 : e' ∈ es.filter (fun e => Dir.listed e ∧ e.take 11 = m) := by obtain ⟨b1, b2⟩ := List.mem_filter.1 f1; exact List.mem_filter.2 ⟨b1, by simp [b2, f2]⟩
  rw [hu] at a1 a2; rw [List.mem_singleton.1 a1, List.mem_singleton.1 a2]
end Path
