-- SPDX-License-Identifier: GPL-2.0-only
import NanoStep
/-! # nano = Lean, 24: all clusters of a directory that were read -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
/-- the places of one sector -/
def spots16 (s : Nat) : List (Nat × Nat) := (List.range 16).map fun i => (s, i)
theorem places_scan {q s : UInt64} {a : Name} {c : Option Name} (N : Names x q a c) (hD : Full D) (m : Nat) : ∀ (i p : UInt64) (P : List (Nat × Nat)) (b : Buf), i.toNat + m = 16 → (∀ j < m, At x (p.toNat + 32 * j) (row D (s.toNat, i.toNat + j))) → 64 ≤ b.length → P.length + m < 2 ^ 31 →
    nb b 42 = (Dir.sumOf a).toNat → (∀ h ≤ P.length, Spots P (s.toNat, i.toNat) h (nb b 51) (nb b 52)) → Scan D a c P b →
    Scan D a c (P ++ (List.range' i.toNat m).map fun i => (s.toNat, i)) (Change.places m x q s i p b) ∧ Moves b (Change.places m x q s i p b) ∧ (s.toNat < 2 ^ 32 → Small b → Small (Change.places m x q s i p b)) := by
  induction m with
  | zero => intro i p P b _ _ _ _ _ _ H; simp only [List.range'_zero, List.map_nil, List.append_nil]; exact ⟨H, .refl _, fun _ h => h⟩
  | succ m ih =>
    intro i p P b hi hr l sh su sp H
    rw [places_step m l]
    have h0 := hr 0 (by omega); rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h0
    have r32 : (row D (s.toNat, i.toNat)).length = 32 := ent_len (hD _) (by show i.toNat < 16; omega)
    have hx := N.small; have := h0.1; rw [r32] at this
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have p1 : (p + 32).toNat = p.toNat + 32 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    obtain ⟨H', M⟩ := step_scan N r32 h0 l (by omega) su sp H
    obtain ⟨A, B, B'⟩ := ih (i + 1) (p + 32) _ _ (by omega) (fun j hj => by have := hr (j + 1) (by omega); rw [p1, i1]; rw [show p.toNat + 32 + 32 * j = p.toNat + 32 * (j + 1) by omega, show i.toNat + 1 + j = i.toNat + (j + 1) by omega]; exact this)
      (by rw [M.1]; exact l) (by simp; omega) (by rw [M.2 42 (by decide)]; exact su) (fun h hh => by
        rw [M.2 51 (by decide), M.2 52 (by decide), i1]; rw [List.length_append, List.length_singleton] at hh
        exact (sp (h - 1) (by omega)).next (by omega)) H'
    refine ⟨?_, M.trans B, fun hs h => B' hs (h.step l hs (by omega) fun n33 n32 => ?_)⟩; rotate_left
    · rcases H with L | ⟨X, z, Y, _, O⟩
      · have r1 := run_le (D := D) a P; have r2 := List.length_filter_le (isA D a) P
        have r3 : newOf D c P ≤ P.length := by cases c with | none => exact Nat.zero_le _ | some c => exact List.length_filter_le _ _
        rw [L.count, L.runs, L.hits.often, L.hits.other]; omega
      · exact absurd O.on n32
    rw [List.range'_succ, List.map_cons, ← i1, show ∀ (p : Nat × Nat) l, P ++ p :: l = P ++ [p] ++ l by simp]; exact A
/-- the last two sectors -/
def Prev (S : List Nat) (b : Buf) : Prop := (∀ A s, S = A ++ [s] → nb b 50 = s) ∧ ∀ A r s, S = A ++ [r, s] → nb b 51 = r
theorem spots16_len (s) : (spots16 s).length = 16 := by simp [spots16]
theorem flat16 (S : List Nat) : (S.flatMap spots16).length = 16 * S.length := by
  induction S with
  | nil => rfl
  | cons s S ih => rw [List.flatMap_cons, List.length_append, ih, spots16_len, List.length_cons]; omega
theorem rev16 (A : List Nat) (r : Nat) : ((A ++ [r]).flatMap spots16).reverse = back r 16 ++ (A.flatMap spots16).reverse := by
  rw [List.flatMap_append, List.reverse_append]; simp [back, spots16]
theorem Prev.spots {S : List Nat} {b : Buf} (P : Prev S b) {s : Nat} (nd : (S ++ [s]).Nodup) (h : Nat) (hh : h ≤ (S.flatMap spots16).length) : Spots (S.flatMap spots16) (s, 0) h (nb b 50) (nb b 51) := by
  rw [flat16] at hh; refine ⟨_, (List.nil_append _).symm, ?_⟩; dsimp only
  rcases List.eq_nil_or_concat S with e | ⟨A, r, e⟩
  · subst e; left; simpa using hh
  · rw [List.concat_eq_append] at e; subst e
    have nr : r ≠ s := fun e => by rw [e] at nd; simp [List.nodup_append] at nd
    refine .inr ⟨_, by rw [P.1 A r rfl]; exact rev16 A r, by rw [P.1 A r rfl]; exact nr, ?_⟩
    rcases List.eq_nil_or_concat A with e | ⟨B, t, e⟩
    · subst e; left; simp at hh; omega
    · rw [List.concat_eq_append] at e; subst e
      have p := P.2 B t r (by simp)
      refine .inr ⟨_, by rw [p]; exact rev16 B t, ?_, ?_⟩
      · rw [p]; intro e; rw [e] at nd; simp [List.nodup_append] at nd
      · rw [p, P.1 _ r rfl]; intro e; rw [e] at nd; simp [List.nodup_append] at nd
/-- what moves while a directory is looked through -/
def Stir (b b' : Buf) : Prop := b'.length = b.length ∧ (∀ j, j ∉ [50, 51, 52] ++ moved → nb b' j = nb b j) ∧ (Small b → Small b')
theorem Stir.refl (b) : Stir b b := ⟨rfl, fun _ _ => rfl, id⟩
theorem Stir.trans {b b' b''} (A : Stir b b') (B : Stir b' b'') : Stir b b'' := ⟨B.1.trans A.1, fun j h => (B.2.1 j h).trans (A.2.1 j h), fun h => B.2.2 (A.2.2 h)⟩
theorem secs_scan {q : UInt64} {a : Name} {c : Option Name} (N : Names x q a c) (hD : Full D) (m : Nat) : ∀ (s k p : UInt64) (S : List Nat) (b : Buf), k.toNat ≤ m → s.toNat + k.toNat < 2 ^ 32 → At x p.toNat ((List.range' s.toNat k.toNat).flatMap D) → 64 ≤ b.length →
    16 * (S.length + k.toNat) < 2 ^ 31 → nb b 42 = (Dir.sumOf a).toNat → (S ++ List.range' s.toNat k.toNat).Nodup → Prev S b → Scan D a c (S.flatMap spots16) b →
    Scan D a c ((S ++ List.range' s.toNat k.toNat).flatMap spots16) (Change.secs m x q s k p b) ∧ Prev (S ++ List.range' s.toNat k.toNat) (Change.secs m x q s k p b) ∧ Stir b (Change.secs m x q s k p b) := by
  induction m with
  | zero => intro s k p S b hk _ _ _ _ _ _ P H; rw [show k.toNat = 0 by omega, List.range'_zero, List.append_nil]; exact ⟨H, P, .refl _⟩
  | succ m ih =>
    intro s k p S b hk sk hr l sh su nd P H; unfold Change.secs
    by_cases k0 : k.toNat = 0
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact k0), k0, List.range'_zero, List.append_nil]; exact ⟨H, P, .refl _⟩
    rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact k0)]; dsimp only
    have hx := N.small
    have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
    have rs : List.range' s.toNat k.toNat = s.toNat :: List.range' (s.toNat + 1) (k.toNat - 1) := by rw [show k.toNat = (k.toNat - 1) + 1 by omega, List.range'_succ]; rfl
    rw [rs, List.flatMap_cons] at hr
    have h1 := hr.1; rw [List.length_append, hD] at h1
    have s1 : (s + 1).toNat = s.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have p1 : (p + 512).toNat = p.toNat + 512 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have r1 := hr.sub 0 512 (by rw [List.length_append, hD]; omega); rw [List.drop_zero, Nat.add_zero, List.take_left' (hD _)] at r1
    have r2 := hr.sub 512 ((List.range' (s.toNat + 1) (k.toNat - 1)).flatMap D).length (by rw [List.length_append, hD]; omega); rw [List.drop_left' (hD _), List.take_length, ← p1, ← s1, ← k1] at r2
    generalize hb : bset (bset (bset b 50 s) 51 (bget b 50)) 52 (bget b 51) = d
    have dl : d.length = b.length := by rw [← hb]; simp only [set_len]
    have dk : ∀ j, j ∉ [50, 51, 52] → nb d j = nb b j := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      rw [← hb, nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
    have d50 : nb d 50 = s.toNat := by rw [← hb]; simp [nbs, set_len, l]
    have d51 : nb d 51 = nb b 50 := by rw [← hb]; simp [nbs, set_len, l, bget_nb]
    have d52 : nb d 52 = nb b 51 := by rw [← hb]; simp [nbs, set_len, l, bget_nb]
    have hits : ∀ {X}, Hits D a c X b → Hits D a c X d := fun h => h.keep fun j hj => dk j fun m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj m; omega
    have rooms : ∀ {C}, Rooms a C b → Rooms a C d := fun h => h.keep fun j hj => dk j fun m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj m; omega
    have H1 : Scan D a c (S.flatMap spots16) d := by
      rcases H with L | ⟨X, z, Y, e, O⟩
      · exact .inl ⟨L.lives, by rw [dk 32 (by decide), dk 33 (by decide)]; exact L.on, by rw [dk 37 (by decide)]; exact L.count, by rw [dk 38 (by decide)]; exact L.piece, by rw [dk 48 (by decide)]; exact L.runs, hits L.hits, rooms L.rooms⟩
      · exact .inr ⟨X, z, Y, e, O.lives, O.zero, by rw [dk 32 (by decide)]; exact O.on, hits O.hits, rooms O.rooms, by rw [dk 33 (by decide), dk 34 (by decide), dk 35 (by decide), dk 36 (by decide)]; exact O.next⟩
    have nd1 : (S ++ [s.toNat]).Nodup := by rw [rs, show ∀ (a : Nat) l, S ++ a :: l = S ++ [a] ++ l by simp] at nd; exact (List.nodup_append.1 nd).1
    obtain ⟨A, M, Q⟩ := places_scan (s := s) N hD 16 0 p (S.flatMap spots16) d rfl (fun j hj => by
        have := r1.sub (32 * j) 32 (by rw [hD]; omega); simp only [UInt64.reduceToNat, Nat.zero_add]; exact this)
      (by rw [dl]; exact l) (by rw [flat16]; omega) (by rw [dk 42 (by decide)]; exact su) (fun h hh => by rw [d51, d52]; exact P.spots nd1 h hh) H1
    have e16 : (S.flatMap spots16 ++ (List.range' (UInt64.toNat 0) 16).map fun i => (s.toNat, i)) = (S ++ [s.toNat]).flatMap spots16 := by
      rw [List.flatMap_append]; congr 1
    rw [e16] at A
    generalize Change.places 16 x q s 0 p d = e at A M Q
    have P1 : Prev (S ++ [s.toNat]) e := by
      refine ⟨fun B r h => ?_, fun B r t h => ?_⟩
      · rw [M.2 50 (by decide), d50]; have := (List.append_inj' h rfl).2; injection this
      · rw [M.2 51 (by decide), d51]; rw [show B ++ [r, t] = B ++ [r] ++ [t] by simp] at h
        exact P.1 B r (List.append_inj' h rfl).1
    obtain ⟨Z1, Z2, Z3⟩ := ih (s + 1) (k - 1) (p + 512) _ e (by omega) (by omega) r2 (by rw [M.1, dl]; exact l) (by simp; omega) (by rw [M.2 42 (by decide), dk 42 (by decide)]; exact su)
      (by rw [s1, k1]; rw [rs] at nd; simpa using nd) P1 A
    rw [s1, k1, show S ++ [s.toNat] ++ List.range' (s.toNat + 1) (k.toNat - 1) = S ++ List.range' s.toNat k.toNat by rw [rs]; simp] at Z1 Z2
    exact ⟨Z1, Z2, Stir.trans ⟨M.1.trans dl, fun j hj => (M.2 j fun m => hj (List.mem_append_right _ m)).trans (dk j fun m => hj (List.mem_append_left _ m)), fun h => Q (by omega) (by rw [← hb]; exact ((h.set _ (by omega)).set _ (h.all 50 (by decide))).set _ (h.all 51 (by decide)))⟩ Z3⟩
theorem secs_spots (V : Vol) (mine : List Nat) : places V mine = (secs V mine).flatMap spots16 := by unfold places secs; rw [List.flatMap_assoc]; rfl
theorem secs_append (V : Vol) (a b : List Nat) : secs V (a ++ b) = secs V a ++ secs V b := by simp [secs]
theorem secs_single {n : Nat} (F : Fits n D V) {mine : List Nat} (nd : mine.Nodup) (o : ∀ c ∈ mine, ok V c) : (secs V mine).Nodup := by
  have h := places_single F mine nd o; rw [secs_spots] at h; have h := h.filter fun p => p.2 == 0
  have e : ∀ S : List Nat, (S.flatMap spots16).filter (fun p => p.2 == 0) = S.map fun s => (s, 0) := by
    intro S; induction S with
    | nil => rfl
    | cons s S ih => rw [List.flatMap_cons, List.filter_append, ih, List.map_cons, ← List.singleton_append]; congr 1
  rw [e] at h; exact (List.pairwise_map.1 h).imp fun h e => h (by rw [e])
/-- **All clusters of the directory that were read** -/
theorem came_scan (W : View x n D V) (per : V.per ≤ 128) (p32 : ∀ c, ok V c → first V c + V.per < 2 ^ 32) {q : UInt64} {a : Name} {c : Option Name} (N : Names x q a c) {list : List Nat} (C : Came x D V list) (o : ∀ c ∈ list, ok V c) {done : List Nat} (few : done.length ≤ 4096) (nd : (secs V (done ++ list)).Nodup) (m : Nat) :
    ∀ (i : UInt64) (d r : List Nat) (b : Buf), list = d ++ r → d.length = i.toNat → r.length ≤ m → 64 ≤ b.length → nb b 42 = (Dir.sumOf a).toNat → Prev (secs V (done ++ d)) b → Scan D a c (places V (done ++ d)) b →
      Scan D a c (places V (done ++ list)) (Change.came m x q i (512 * Change.g x 4) b) ∧ Prev (secs V (done ++ list)) (Change.came m x q i (512 * Change.g x 4) b) ∧ Stir b (Change.came m x q i (512 * Change.g x 4) b) := by
  have hD := W.fits.full; have sm := W.small; have few2 := C.few; have tp := W.top
  have g4 : (Change.g x 4).toNat = V.per := W.per; have g8 : (Change.g x 8).toNat = V.data := W.data; have g15 : (Change.g x 15).toNat = list.length := C.count
  have fin : ∀ {d r : List Nat} {b}, list = d ++ r → r = [] → Prev (secs V (done ++ d)) b → Scan D a c (places V (done ++ d)) b → Scan D a c (places V (done ++ list)) b ∧ Prev (secs V (done ++ list)) b ∧ Stir b b := fun h e P H => by
    subst e; rw [List.append_nil] at h; subst h; exact ⟨H, P, .refl _⟩
  induction m with
  | zero => intro i d r b h dl rl _ _ P H; exact fin h (List.eq_nil_of_length_eq_zero (by omega)) P H
  | succ m ih =>
    intro i d r b h dl rl l su P H; unfold Change.came
    have ll : list.length = d.length + r.length := by rw [h, List.length_append]
    cases r with
    | nil => rw [if_neg (by rw [Fat.lt', g15, ll]; simp; omega)]; exact fin h rfl P H
    | cons v r =>
      rw [List.length_cons] at rl ll
      have il : i.toNat < list.length := by omega
      rw [if_pos (by rw [Fat.lt', g15]; exact il)]
      have gd : list.getD i.toNat 0 = v := by rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), dl, Nat.sub_self]; rfl
      have hv := C.item i il; rw [gd] at hv
      have ov := o v (by rw [h]; simp); have ov1 := ov.1; have ov2 := ov.2; have pv := p32 v ov
      have R := C.rows i.toNat il; rw [gd, show low31 v = v by unfold low31; omega] at R
      have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have pc : i.toNat * (512 * V.per) ≤ 1024 * (512 * 128) := Nat.mul_le_mul (by omega) (by omega)
      have an := (ans_ge x).2
      have z1 : (512 * Change.g x 4).toNat = 512 * V.per := by rw [UInt64.toNat_mul, g4]; simp only [UInt64.reduceToNat]; omega
      have p1 : (Change.ans x + i * (512 * Change.g x 4)).toNat = (Change.ans x).toNat + i.toNat * (512 * V.per) := by rw [UInt64.toNat_add, UInt64.toNat_mul, z1]; omega
      have fv : first V v = V.data + (v - 2) * V.per := rfl
      have pm : (v - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
      have s1 : (Change.g x 8 + (Change.l4 x (Change.bat x + 4 * i) - 2) * Change.g x 4).toNat = first V v := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hv]; exact ov1), hv, g8, g4]; simp only [UInt64.reduceToNat]; omega
      rw [← p1] at R
      generalize Change.g x 8 + (Change.l4 x (Change.bat x + 4 * i) - 2) * Change.g x 4 = s at s1 ⊢
      have sv : secs V (done ++ (d ++ [v])) = secs V (done ++ d) ++ List.range' s.toNat (Change.g x 4).toNat := by rw [s1, g4, ← List.append_assoc, secs_append V (done ++ d)]; simp [secs]
      have pl : (places V (done ++ d)).length = (done ++ d).length * (V.per * 16) := places_len _ _
      have sl : 16 * (secs V (done ++ d)).length = (done ++ d).length * (V.per * 16) := by rw [← pl, secs_spots, flat16]
      have sl2 : (done ++ d).length * (V.per * 16) ≤ 8192 * (128 * 16) := Nat.mul_le_mul (by simp; omega) (by omega)
      rw [secs_spots] at H
      obtain ⟨A, P', M⟩ := secs_scan N hD 128 s (Change.g x 4) (Change.ans x + i * (512 * Change.g x 4)) _ b (by omega) (by omega) (by rw [s1, g4]; exact R) l (by omega) su
        (by rw [← sv]; rw [h, show done ++ (d ++ v :: r) = done ++ (d ++ [v]) ++ r by simp, secs_append] at nd; exact (List.nodup_append.1 nd).1) P H
      rw [← sv] at A P'; rw [← secs_spots] at A
      obtain ⟨Z1, Z2, Z3⟩ := ih (i + 1) (d ++ [v]) r _ (by rw [h]; simp) (by rw [List.length_append, List.length_singleton]; omega) (by omega) (by rw [M.1]; exact l) (by rw [M.2.1 42 (by decide)]; exact su) P' A
      exact ⟨Z1, Z2, M.trans Z3⟩
end Files
