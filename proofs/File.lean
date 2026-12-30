-- SPDX-License-Identifier: GPL-2.0-only
import Reading
/-! # `drive` reads the clusters of a file -/
namespace Base
theorem file_app (f : Nat) : ∀ (x : List UInt8) (p e a z : UInt64) (o : List UInt8), Drive.file f x p e a z o = o ++ Drive.file f x p e a z [] := by
  induction f with
  | zero => intros; simp [Drive.file]
  | succ f ih =>
    intro x p e a z o; rw [Drive.file, Drive.file]; split
    · rw [ih, ih (o := Drive.cp ..)]; app1
    · simp
/-- the sectors at `s`, in `n` bytes; or none -/
def bringsAll (O : Outside) (d : UInt64) (z : Nat) (cs : List UInt64) : Bool := cs.all fun s => (O.fetch (low d) (low s) z).isSome
def brought (O : Outside) (d : UInt64) (z : Nat) (cs : List UInt64) : List UInt8 := cs.flatMap fun s => (O.fetch (low d) (low s) z).getD []
theorem file_run {O : Outside} (hS : Short O) (hL : ∀ d s n l, O.fetch d s n = some l → l.length = n) (x : List UInt8) (hd' : low (Drive.g x 25) < O.devs) (d : List (Nat × Nat × List UInt8)) (r : List UInt8) (out) (t z : UInt64) (s : Nat) (e : UInt64) (hz : 0 < z.toNat) (hz' : z.toNat ≤ 65536) (hs : s ≤ 900000)
    (h46 : (Drive.g x 46).toNat = s) (h14 : Drive.g x 14 = t) (ht : NEW + 65536 ≤ t.toNat) (ht' : t.toNat + s ≤ size) (cs : List UInt64) :
    ∀ (f : Nat) (n : Int) (p a : UInt64) (w : Mem) (c : Cells) (done : List UInt8), cs.length ≤ f → e.toNat = p.toNat + 4 * cs.length → e.toNat < 2 ^ 32 → (∀ j (h : j < cs.length), ∀ q : UInt64, q.toNat = p.toNat + 4 * j → Drive.b4 x q = cs[j]) →
      a.toNat = done.length → (cs ≠ [] → a.toNat + z.toNat * (cs.length - 1) < s) → a.toNat ≤ s + z.toNat → Holds w c → slice w t.toNat (min a.toNat s) = done.take s → (c 2).toNat + cs.length < 2 ^ 32 →
      Comes O n ⟨w, d⟩ (Drive.file f x p e a z [] ++ r) out →
      ∃ m ≤ n, ∃ w' c', Holds w' c' ∧ Comes O m ⟨w', d⟩ r out ∧ (∀ i, i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < t.toNat ∨ t.toNat + s ≤ i → w' i = w i) ∧ (∀ j, j ≠ 2 → c' j = c j) ∧
        if bringsAll O (Drive.g x 25) z.toNat cs then c' 2 = c 2 ∧ slice w' t.toNat (min (a.toNat + z.toNat * cs.length) s) = (done ++ brought O (Drive.g x 25) z.toNat cs).take s else (c 2).toNat < (c' 2).toNat := by
  induction cs with
  | nil =>
    intro f n p a w c done _ h1 _ _ _ _ _ H hd _ hr
    have : Drive.file f x p e a z [] = [] := by
      cases f with
      | zero => rfl
      | succ f => rw [Drive.file, if_neg (by rw [lt64]; simp at h1; omega)]
    rw [this] at hr
    exact ⟨n, Int.le_refl _, w, c, H, hr, fun _ _ _ _ => rfl, fun _ _ => rfl, by simp [bringsAll, brought]; exact hd⟩
  | cons y cs ih =>
    intro f n p a w c done hf h1 h2 hb ha hlt hle H hd hc hr
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons] at hf h1 hc
      have hlt := hlt (by simp); simp only [List.length_cons, Nat.add_sub_cancel] at hlt
      have as : a.toNat < s := by omega
      rw [Drive.file, if_pos (by rw [lt64]; omega), file_app, sEC_eq, h14, hb 0 (by simp) p (by omega), show Drive.rcd x 4 (Drive.g x 25) (y :: cs)[0] z [] = bytes [.load (Drive.g x 25) y z] from load_b x _ _ _ [], cp_b, List.append_assoc] at hr
      simp only [List.cons_append, nil_app'] at hr
      have n1 : (Drive.least x z (Drive.g x 46 - a)).toNat = min z.toNat (s - a.toNat) := by
        have q : (Drive.g x 46 - a).toNat = s - a.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h46]
        rw [Drive.least]; split <;> rename_i w <;> rw [lt64, q] at w
        · omega
        · rw [q]; omega
      generalize hln : Drive.least x z (Drive.g x 46 - a) = ln at hr n1
      have b1 : s + 65536 ≤ 965536 := by omega
      have t1 : t.toNat + a.toNat < 33554432 := by simp only [size] at ht'; omega
      have ta : (t + a).toNat = t.toNat + a.toNat := by rw [UInt64.toNat_add]; omega
      have lta : low (t + a) = t.toNat + a.toNat := by rw [low_of _ (by omega), ta]
      have lz : low z = z.toNat := low_of _ (by omega)
      have lln : low ln = min z.toNat (s - a.toNat) := by rw [low_of _ (by omega), n1]
      have t2 : 20381696 ≤ t.toNat := by simp only [NEW] at ht; omega
      have fine : allFine O (w, c) [.load (Drive.g x 25) y z, .cp 0x1320000 (t + a) ln] := ⟨⟨⟨fun l hl => hL _ _ _ l hl, hd'⟩, by show low z ≤ _; omega⟩, ⟨.inl (by rw [lta]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lta, lln, show low 0x1320000 = SEC from rfl]; simp only [SEC, size] at *; omega⟩, trivial⟩
      obtain ⟨h3, m, hm, hr⟩ := run_more (d := d) hS _ _ H fine hr
      obtain ⟨w1, c1, e1, e2, e3, e4, e5⟩ : ∃ w1 c1, Act.on O (w, c) (.load (Drive.g x 25) y z) = (w1, c1) ∧ (∀ i, i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → w1 i = w i) ∧ (∀ j, j ≠ 2 → c1 j = c j) ∧
          (∀ dt, O.fetch (low (Drive.g x 25)) (low y) z.toNat = some dt → c1 2 = c 2 ∧ slice w1 SEC z.toNat = dt) ∧ (O.fetch (low (Drive.g x 25)) (low y) z.toNat = none → (c1 2).toNat = (c 2).toNat + 1) := by
        have := hL (low (Drive.g x 25)) (low y) z.toNat
        rw [Act.on, lz]
        cases hq : O.fetch (low (Drive.g x 25)) (low y) z.toNat with
        | none => exact ⟨_, _, rfl, fun i i1 _ => write_off _ _ _ _ (by rw [word_len]; omega), fun j hj => set_other _ _ _ _ hj, fun _ h => by simp at h, fun _ => by rw [set_same, UInt64.toNat_add]; simp; omega⟩
        | some dt =>
          have dl := this dt hq
          exact ⟨_, _, rfl, fun i _ i2 => write_off _ _ _ _ (by omega), fun _ _ => rfl, fun dt' h => by cases h; exact ⟨rfl, by rw [← dl]; exact slice_write ..⟩, fun h => by simp at h⟩
      have ef : effect O (w, c) [.load (Drive.g x 25) y z, .cp 0x1320000 (t + a) ln] = (write w1 (t.toNat + a.toNat) (slice w1 SEC (min z.toNat (s - a.toNat))), c1) := by
        rw [act2, e1, Act.on, lta, lln, low_sec]
      rw [ef] at h3 hr; dsimp only at h3 hr
      have nb := Nat.min_le_left z.toNat (s - a.toNat); have nb' := Nat.min_le_right z.toNat (s - a.toNat)
      have X : ∀ i, i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < t.toNat + a.toNat ∨ t.toNat + s ≤ i → write w1 (t.toNat + a.toNat) (slice w1 SEC (min z.toNat (s - a.toNat))) i = w i := fun i i1 i2 i3 => by
        rw [write_off _ _ _ _ (by rw [slice_len]; omega), e2 i i1 i2]
      have p4 : (p + 4).toNat = p.toNat + 4 := by rw [UInt64.toNat_add]; simp; omega
      have az : (a + z).toNat = a.toNat + z.toNat := by rw [UInt64.toNat_add]; omega
      have dl : done.take s = done := List.take_of_length_le (by omega)
      have hd' : slice (write w1 (t.toNat + a.toNat) (slice w1 SEC (min z.toNat (s - a.toNat)))) t.toNat (min (a + z).toNat s) = (done ++ slice w1 SEC z.toNat).take s := by
        rw [az, show min (a.toNat + z.toNat) s = a.toNat + min z.toNat (s - a.toNat) by omega, slice_append, List.take_append, dl]; congr 1
        · rw [slice_congr (w := w) fun i i1 i2 => X i (.inr (by simp only [CELLS]; omega)) (.inr (by simp only [SEC]; omega)) (.inl (by omega))]
          rw [Nat.min_eq_left (by omega), dl] at hd; exact hd
        · have := slice_write w1 (t.toNat + a.toNat) (slice w1 SEC (min z.toNat (s - a.toNat))); rw [slice_len] at this; rw [this]
          rw [show s - done.length = s - a.toNat by omega]
          apply List.ext_getElem (by simp [slice]; omega)
          intro j j1 j2; simp [slice]
      have c12 : (c1 2).toNat ≤ (c 2).toNat + 1 ∧ (c 2).toNat ≤ (c1 2).toNat := by
        cases hq : O.fetch (low (Drive.g x 25)) (low y) z.toNat with
        | none => have := e5 hq; omega
        | some dt => rw [(e4 dt hq).1]; omega
      obtain ⟨m2, hm2, w', c', q1, q2, q3, q4, q5⟩ := ih f m (p + 4) (a + z) _ c1 (done ++ slice w1 SEC z.toNat) (by omega) (by omega) h2 (fun j hj q hq => by
          have := hb (j + 1) (by simp; omega) q (by omega); simpa using this) (by rw [az, List.length_append, slice_len, ha]) (fun hne => by
          have : 0 < cs.length := List.length_pos_iff.2 hne
          rw [az]; have e : z.toNat * cs.length = z.toNat + z.toNat * (cs.length - 1) := by rw [show cs.length = (cs.length - 1) + 1 by omega, Nat.mul_add, Nat.add_sub_cancel]; omega
          omega) (by omega) h3 hd' (by omega) hr
      refine ⟨m2, by omega, w', c', q1, q2, fun i i1 i2 i3 => (q3 i i1 i2 i3).trans (X i i1 i2 (by omega)), fun j hj => (q4 j hj).trans (e3 j hj), ?_⟩
      cases hq : O.fetch (low (Drive.g x 25)) (low y) z.toNat with
      | none =>
        have e6 := e5 hq
        rw [if_neg (by simp [bringsAll, hq])]; split at q5
        · rw [q5.1]; omega
        · omega
      | some dt =>
        obtain ⟨e6, e7⟩ := e4 dt hq
        have ba : bringsAll O (Drive.g x 25) z.toNat (y :: cs) = bringsAll O (Drive.g x 25) z.toNat cs := by simp [bringsAll, hq]
        rw [ba]; split at q5
        · rename_i hh; rw [if_pos hh]; refine ⟨q5.1.trans e6, ?_⟩
          have := q5.2; rw [az, e7] at this
          rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (z.toNat * cs.length), ← Nat.add_assoc, this, List.append_assoc]; congr 2
          unfold brought; rw [List.flatMap_cons, hq]; rfl
        · rename_i hh; rw [if_neg hh]; rw [e6] at q5; exact q5
end Base
