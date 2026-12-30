-- SPDX-License-Identifier: GPL-2.0-only
import NanoAsk
/-! # nano = Lean, 29: `rmdir`: is there anything in the directory that shall go? -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-- something that keeps its directory from being removed -/
def Keeps (r : List UInt8) : Prop := Dir.listed r ∧ r.take 11 ∉ dots
theorem left_says (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p e : UInt64) (R : List (List UInt8)) (b : Buf), R.length ≤ m → (∀ i r, R[i]? = some r → r.length = 32 ∧ At x (p.toNat + 32 * i) r) → e.toNat = p.toNat + 32 * R.length → e.toNat < 2 ^ 40 → 64 ≤ b.length →
    nb (Change.left m x p e b) 56 = 1 ∨ (Change.left m x p e b = b ∧ R.all live = true ∧ ∀ r ∈ R, ¬ Keeps r) ∨ (Change.left m x p e b = bset b 13 1 ∧ (¬ R.all live = true) ∧ ∀ r ∈ R.takeWhile live, ¬ Keeps r) := by
  induction m with
  | zero => intro p e R b h _ _ _ _; have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; exact .inr (.inl ⟨rfl, rfl, by simp⟩)
  | succ m ih =>
    intro p e R b h hr he e40 l; unfold Change.left; cases R with
    | nil => rw [if_neg (by rw [Fat.lt', he]; simp)]; exact .inr (.inl ⟨rfl, rfl, by simp⟩)
    | cons r R =>
      rw [List.length_cons] at h he
      obtain ⟨rl, ra⟩ := hr 0 r rfl; rw [Nat.mul_zero, Nat.add_zero] at ra
      rw [if_pos (by rw [Fat.lt', he]; omega)]
      have p32 : (p + 32).toNat = p.toNat + 32 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have b0 := Fat.At.byte ra hx 0 (by rw [rl]; decide); rw [UInt64.add_zero] at b0; have b0 : rd x p = (r.getD 0 0).toUInt64 := b0
      have b11 : rd x (p + 11) = (r.getD 11 0).toUInt64 := Fat.At.byte ra hx 11 (by rw [rl]; decide)
      by_cases z : r.getD 0 0 = 0
      · rw [if_pos (by rw [b0, z]; rfl)]; refine .inr (.inr ⟨rfl, by rw [List.all_cons, show live r = false by unfold live; rw [z]; rfl]; simp, ?_⟩)
        rw [List.takeWhile_cons_of_neg (by unfold live; rw [z]; decide)]; simp
      · rw [if_neg (by rw [b0, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, byte_is]; simpa using z)]
        have lv : live r = true := by unfold live; simpa using z
        have go := ih (p + 32) e R b (by omega) (fun i r' h' => by have := hr (i + 1) r' (by simpa using h'); rw [p32, show p.toNat + 32 + 32 * i = p.toNat + 32 * (i + 1) by omega]; exact this) (by omega) e40 l
        have on : ¬ Keeps r → nb (Change.left m x (p + 32) e b) 56 = 1 ∨ (Change.left m x (p + 32) e b = b ∧ (r :: R).all live = true ∧ ∀ r' ∈ r :: R, ¬ Keeps r') ∨ (Change.left m x (p + 32) e b = bset b 13 1 ∧ (¬ (r :: R).all live = true) ∧ ∀ r' ∈ (r :: R).takeWhile live, ¬ Keeps r') := fun k => by
          rcases go with g | ⟨g1, g2, g3⟩ | ⟨g1, g3, g2⟩
          · exact .inl g
          · exact .inr (.inl ⟨g1, by rw [List.all_cons, lv, g2]; rfl, fun r' m => by rcases List.mem_cons.1 m with m | m; rw [m]; exact k; exact g3 r' m⟩)
          · refine .inr (.inr ⟨g1, by rw [List.all_cons, lv, Bool.true_and]; exact g3, fun r' m => ?_⟩); rw [List.takeWhile_cons_of_pos lv] at m; rcases List.mem_cons.1 m with m | m; rw [m]; exact k; exact g2 r' m
        have skip : (rd x p == 0xE5 || rd x (p + 11) &&& 8 != 0) = !(Dir.listed r) := by
          unfold Dir.listed; rw [b0, b11, show (0xE5 : UInt64) = (0xE5 : UInt8).toUInt64 from rfl, byte_is, bne, and8]
          by_cases q1 : r.getD 0 0 = 0xE5 <;> by_cases q2 : r.getD 11 0 &&& 8 = 0 <;> simp [q1, q2]
        rw [skip]; cases li : Dir.listed r with
        | false => rw [if_pos (show (!false) = true from rfl)]; exact on fun k => by have := k.1; rw [li] at this; cases this
        | true =>
          rw [if_neg (by decide), dot_eq hx rl ra]; by_cases dt : r.take 11 ∈ dots
          · rw [if_pos (by simpa using dt)]; exact on fun k => k.2 dt
          · rw [if_neg (by simpa using dt)]; left; simp [nbs, l]
theorem lefts_says (W : View x n D V) (per : V.per ≤ 128) {list : List Nat} (C : Came x D V list) (o : ∀ c ∈ list, ok V c) (m : Nat) :
    ∀ (i : UInt64) (d r : List Nat) (b : Buf), list = d ++ r → d.length = i.toNat → r.length ≤ m → 64 ≤ b.length → nb b 13 = 0 → nb b 56 = 0 → ((places V d).map (row D)).all live = true → (∀ r ∈ (places V d).map (row D), ¬ Keeps r) →
      nb (Change.lefts m x i (512 * Change.g x 4) b) 56 = 1 ∨ (Change.lefts m x i (512 * Change.g x 4) b = b ∧ ((places V list).map (row D)).all live = true ∧ ∀ r ∈ (places V list).map (row D), ¬ Keeps r) ∨
      (Change.lefts m x i (512 * Change.g x 4) b = bset b 13 1 ∧ ∀ R, ∀ r ∈ ((places V (list ++ R)).map (row D)).takeWhile live, ¬ Keeps r) := by
  have hD := W.fits.full; have sm := W.small; have few2 := C.few; have tp := W.top
  have g4 : (Change.g x 4).toNat = V.per := W.per; have g15 : (Change.g x 15).toNat = list.length := C.count
  induction m with
  | zero => intro i d r b h dl rl _ _ _ a1 a2; have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rw [List.append_nil] at h; subst h; exact .inr (.inl ⟨rfl, a1, a2⟩)
  | succ m ih =>
    intro i d r b h dl rl l b13 b56 a1 a2; unfold Change.lefts
    have c1 : (bget b 13 == 0 && bget b 56 == 0) = true := by rw [Bool.and_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat]; exact ⟨b13, b56⟩
    have ll : list.length = d.length + r.length := by rw [h, List.length_append]
    rw [Bool.and_assoc, c1, Bool.and_true]
    cases r with
    | nil => rw [if_neg (by rw [decide_eq_true_eq, Fat.lt', g15, ll]; simp; omega)]; rw [List.append_nil] at h; subst h; exact .inr (.inl ⟨rfl, a1, a2⟩)
    | cons v r =>
      rw [List.length_cons] at rl ll
      have il : i.toNat < list.length := by omega
      rw [if_pos (by rw [decide_eq_true_eq, Fat.lt', g15]; exact il)]
      have gd : list.getD i.toNat 0 = v := by rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), dl, Nat.sub_self]; rfl
      have ov2 := (o v (by rw [h]; simp)).2
      have R := C.rows i.toNat il; rw [gd, show low31 v = v by unfold low31; omega] at R
      have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have pc : i.toNat * (512 * V.per) ≤ 1024 * (512 * 128) := Nat.mul_le_mul (by omega) (by omega)
      have an := (ans_ge x).2
      have z1 : (512 * Change.g x 4).toNat = 512 * V.per := by rw [UInt64.toNat_mul, g4]; simp only [UInt64.reduceToNat]; omega
      have p1 : (Change.ans x + i * (512 * Change.g x 4)).toNat = (Change.ans x).toNat + i.toNat * (512 * V.per) := by rw [UInt64.toNat_add, UInt64.toNat_mul, z1]; omega
      have p2 : (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4).toNat = (Change.ans x + i * (512 * Change.g x 4)).toNat + 512 * V.per := by rw [UInt64.toNat_add, p1, z1]; omega
      rw [← p1] at R
      have rl2 : ((places V [v]).map (row D)).length = V.per * 16 := by rw [List.length_map, places_len]; simp
      have L := left_says (by omega) 4096 (Change.ans x + i * (512 * Change.g x 4)) (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) ((places V [v]).map (row D)) b (by omega) (rows_at hD R) (by rw [p2, rl2]; omega) (by have := R.1; rw [p2]; omega) l
      generalize Change.left 4096 x (Change.ans x + i * (512 * Change.g x 4)) (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) b = e at L ⊢
      have stop : ∀ {b : Buf}, nb b 56 = 1 ∨ nb b 13 = 1 → Change.lefts m x (i + 1) (512 * Change.g x 4) b = b := fun {b} q => by
        cases m with
        | zero => rfl
        | succ m => unfold Change.lefts; rw [if_neg]
                    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat, bget_nb, bget_nb]; simp only [UInt64.reduceToNat]; omega
      have pv : (places V (d ++ [v])).map (row D) = (places V d).map (row D) ++ (places V [v]).map (row D) := by rw [places_append, List.map_append]
      rcases L with L | ⟨L1, L2, L3⟩ | ⟨L1, al, L2⟩
      · rw [stop (.inl L)]; exact .inl L
      · rw [L1]; exact ih (i + 1) (d ++ [v]) r b (by rw [h]; simp) (by rw [List.length_append, List.length_singleton]; omega) (by omega) l b13 b56 (by rw [pv, List.all_append, a1, L2]; rfl) fun r' m => by
          rw [pv] at m; rcases List.mem_append.1 m with m | m
          · exact a2 r' m
          · exact L3 r' m
      · have e13 : nb e 13 = 1 := by rw [L1]; simp [nbs, l]
        rw [stop (.inr e13)]
        refine .inr (.inr ⟨L1, fun R r' m => ?_⟩)
        rw [h, show d ++ v :: r ++ R = d ++ ([v] ++ (r ++ R)) by simp, places_append, places_append, List.map_append, List.map_append] at m
        rw [List.takeWhile_append_of_pos (fun q hq => List.all_eq_true.1 a1 q hq)] at m
        rcases List.mem_append.1 m with m | m
        · exact a2 r' m
        · refine L2 r' ?_
          have g : ∀ (a b : List (List UInt8)), ¬ a.all live = true → (a ++ b).takeWhile live = a.takeWhile live := by
            intro a b h; induction a with
            | nil => exact absurd rfl h
            | cons r a ih => rw [List.cons_append]; by_cases q : live r = true
                             · rw [List.takeWhile_cons_of_pos q, List.takeWhile_cons_of_pos q, ih (by rw [List.all_cons, q] at h; simpa using h)]
                             · rw [List.takeWhile_cons_of_neg q, List.takeWhile_cons_of_neg q]
          rw [g _ _ al] at m; exact m
end Files
