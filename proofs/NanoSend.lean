-- SPDX-License-Identifier: GPL-2.0-only
import NanoRight
/-! # nano: the content of a file, for `cp`
`read` is no operation of the library: no order, and the disk stays. The program names the sectors of the file, one after the other (record 7), and then its length (8). -/
namespace Files
open Fat (Vol le ok first isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-! ## The records -/
/-- the sectors `l`, as records -/
def loads (l : List Nat) : List UInt8 := l.flatMap fun s => four s 0 0 7
theorem loads_len (l : List Nat) : (loads l).length = 16 * l.length := by
  unfold loads; induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, four_len, List.length_cons]; omega
/-- what comes of them -/
theorem act_loads (hD : Full D) {z : Nat} (hz : z < 2 ^ 32) (l : List Nat) : ∀ {data : List UInt8} {k : Nat}, (∀ s ∈ l, s < 2 ^ 32) → data.length + 512 * l.length ≤ 2097152 → z ≤ data.length + 512 * l.length → l.length < k →
    act D data k (loads l ++ four z 0 0 8) = ([], [], .got ((data ++ l.flatMap D).take z)) := by
  induction l with
  | nil =>
    intro data k _ _ h2 hk; obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get z 0 0 8 [] hz (by decide) (by decide) (by decide)
    simp only [List.append_nil] at a1 a4 a5 a6
    have rc : record D data (four z 0 0 8) = some (.got z, []) := by unfold record; rw [if_neg a6, a4]; dsimp only; rw [a1, a5]; rfl
    show act D data (k + 1) (four z 0 0 8) = _
    have un : ∀ b : List UInt8, b ≠ [] → act D data (k + 1) b = match record D data b with
        | none => ([], [], .broken)
        | some (.stop r, _) => ([], [], .over r)
        | some (.got z, _) => if z ≤ data.length then ([], [], .got (data.take z)) else ([], [], .broken)
        | some (.load s, t) => if data.length + 512 ≤ 2097152 then (let (l, os, e) := act D (data ++ D s) k t; (l, os, if e = .more then .lost else e)) else ([], [], .broken)
        | some (.read s, t) => let (l, os, e) := act D data k t; (s :: l, os, e)
        | some (.order o, t) => let (l, os, e) := act (done D [o]) data k t; (l, o :: os, e) := fun b hb => by cases b; exact absurd rfl hb; rfl
    rw [un _ (by intro h; rw [h] at a6; simp at a6), rc]; dsimp only
    rw [if_pos (by simpa using h2)]; simp
  | cons s l ih =>
    intro data k h h1 h2 hk; obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [List.length_cons] at h1 h2 hk
    obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get s 0 0 7 (loads l ++ four z 0 0 8) (h s (by simp)) (by decide) (by decide) (by decide)
    have e : loads (s :: l) ++ four z 0 0 8 = four s 0 0 7 ++ (loads l ++ four z 0 0 8) := by unfold loads; rw [List.flatMap_cons, List.append_assoc]
    rw [e]; generalize four s 0 0 7 ++ (loads l ++ four z 0 0 8) = b at a1 a4 a5 a6 ⊢
    have rc : record D data b = some (.load s, loads l ++ four z 0 0 8) := by unfold record; rw [if_neg a6, a4]; dsimp only; rw [a1, a5]; rfl
    have ln : (data ++ D s).length = data.length + 512 := by rw [List.length_append, hD]
    have r := ih (data := data ++ D s) (k := k) (fun t m => h t (by simp [m])) (by rw [ln]; omega) (by rw [ln]; omega) (by omega)
    cases b with
    | nil => simp at a6
    | cons y t => unfold act; rw [rc]; dsimp only; rw [if_pos (by omega), r]; simp [List.append_assoc]
/-! ## The program names the sectors of the file -/
attribute [local irreducible] Change.gone Change.fits Change.last Change.zeros Change.nums Change.tAB Change.ans Change.need Change.send
theorem round_send (h : nr x 0 = 5) (h6 : Change.g x 47 = 6) : Change.m x = Change.send x (Change.tAB x) := by
  have e : Change.g x 0 = 5 := (u64_nat _ _).2 h
  have k : ∀ i : UInt64, i ≠ 5 → (Change.g x 0 == i) = false := fun i hi => by rw [e, Bool.eq_false_iff, ne_eq, beq_iff_eq]; exact fun q => hi q.symm
  unfold Change.m; dsimp only; rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 6 (by decide), show (Change.g x 0 != 5) = false by rw [bne, e]; rfl, h6]; rfl
/-- from sector `j` of the first cluster on, `k` sectors -/
theorem gets_eq (W : View x n D V) (per : V.per ≤ 128) (m : Nat) : ∀ {c : UInt64} {l : List Nat} {j k : UInt64} {o : List UInt8}, Chained D V c.toNat l → (k ≠ 0 → j.toNat < V.per ∧ j.toNat + k.toNat ≤ l.length * V.per) → k.toNat ≤ m →
    Change.gets m x (Change.tAB x) c j k o = o ++ loads (((l.flatMap fun c => List.range' (first V c) V.per).drop j.toNat).take k.toNat) := by
  induction m with
  | zero =>
    intro c l j k o _ _ hk
    have : k.toNat = 0 := by omega
    rw [this, List.take_zero]; simp [Change.gets, loads]
  | succ m ih =>
    intro c l j k o ch lt hk; unfold Change.gets
    by_cases k0 : k = 0
    · subst k0; simp [loads]
    · obtain ⟨j1, j2⟩ := lt k0
      have kp : 0 < k.toNat := Nat.pos_of_ne_zero fun h => k0 (UInt64.toNat_inj.1 h)
      rw [if_neg (by simpa using k0)]; dsimp only
      cases l with
      | nil => simp at j2; omega
      | cons d l =>
        obtain ⟨rfl, okc, ch'⟩ := ch
        have g4 : (Change.g x 4).toNat = V.per := W.per
        have g8 : (Change.g x 8).toNat = V.data := W.data
        have n32 := W.n32; have ce := W.fits.end' _ okc
        have c2 := okc.1; have ct := okc.2; have tp := W.top
        have fs : (Change.g x 8 + (c - 2) * Change.g x 4 + j).toNat = first V c.toNat + j.toNat := by
          have s2 : (c - 2).toNat = c.toNat - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact c2)]; rfl
          have mu : (c.toNat - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
          unfold first; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, s2, g4, g8]; unfold first at ce; omega
        have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact kp)]; rfl
        have jj : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        rw [List.flatMap_cons]
        have sec : ((List.range' (first V c.toNat) V.per ++ l.flatMap fun c => List.range' (first V c) V.per).drop j.toNat) = (first V c.toNat + j.toNat) :: ((List.range' (first V c.toNat) V.per ++ l.flatMap fun c => List.range' (first V c) V.per).drop (j.toNat + 1)) := by
          rw [List.drop_eq_getElem_cons (by rw [List.length_append, List.length_range']; omega)]; congr 1
          rw [List.getElem_append_left (by rw [List.length_range']; exact j1)]; simp
        have tk : k.toNat = (k.toNat - 1) + 1 := by omega
        rw [sec, tk, List.take_succ_cons]
        have ro : ∀ r, Change.rcd o 7 (Change.g x 8 + (c - 2) * Change.g x 4 + j) 0 ++ loads r = o ++ loads ((first V c.toNat + j.toNat) :: r) := fun r => by
          rw [rcd_num, fs]; unfold loads; rw [List.flatMap_cons]; simp only [four, List.append_assoc]; rfl
        split
        · rename_i q; rw [beq_iff_eq, u64_nat, jj, g4] at q
          rw [ih (l := l) (by rw [W.nx ct]; exact ch') (fun h => ⟨by show 0 < V.per; omega, by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at j2; show 0 + _ ≤ _; omega⟩) (by omega), ro, k1]
          congr 3; rw [show UInt64.toNat 0 = 0 from rfl, List.drop_zero, List.drop_left' (by rw [List.length_range']; exact q.symm)]
        · rename_i q; rw [beq_iff_eq, u64_nat, jj, g4] at q
          rw [ih (l := c.toNat :: l) ⟨rfl, okc, ch'⟩ (fun h => ⟨by omega, by omega⟩) (by omega), ro, k1, jj, List.flatMap_cons]
/-! ## All together -/
attribute [local irreducible] Dir.all Fat.find run
theorem sectors_take (hD : Full D) : ∀ (l : List Nat) (k : Nat), (l.take k).flatMap D = (l.flatMap D).take (512 * k)
  | [], k => by simp
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, sectors_take hD l k, List.take_append, hD, List.take_of_length_le (l := D a) (by rw [hD]; omega)]; congr 2
/-- **`read` gives the content of the file**: the first round that has something to say writes nothing, and what it calls the content is what the tree has at the name -/
theorem nano_reads {p : Path} (hD : Full D) (h : Sent n (.read p)) {k : Nat} {os : List Order} {e : After} (hr : strikes Change.m D [] k (begin' n (.read p)) = some (os, e)) :
    ∃ data, os = [] ∧ e = .got data ∧ data.length ≤ most ∧ tree D p = some (.file data) := by
  obtain ⟨x, k, V, w, op', C, sound, ne, typed, size, tu, A, r5⟩ := run_comes (Run := Strikes D (Op.read p).data (os, e)) hD h (by unfold Strikes; exact hr)
  rcases tu with rfl | ⟨_, q, _⟩
  rotate_left
  · cases q
  obtain ⟨s, i, fs, nd, sz⟩ := A.text rfl
  have W := A.ends.view; have tp := W.top; have per := vol_per C.vol; have pos := W.fits.per
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here hD C.vol tp sound A.seek
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have em : named D V w.dir w.a = [(s, i)] := by
    rcases fd with ⟨fn, _⟩ | ⟨s', i', fs', em⟩
    · rw [fs] at fn; cases fn
    · rw [Option.some.inj (fs.symm.trans fs')]; exact em
  have U := named_alone (D := D) (V := V) (fine_dots fa) em
  have T : tree D p = some (.file (body D V s.e)) := by
    have : tree D p = if isDir s.e then some .dir else some (.file (body D V s.e)) := by change p = _ at pe; rw [pe, H.tree_name (fine_dots fa) U]; simp [look]
    rw [this, if_neg nd]
  obtain ⟨old, ho⟩ : ∃ old, own D V s.e = some old := by
    obtain ⟨_, _, files, _, _, _, _, mp, _⟩ := H.at
    obtain ⟨old, _, o⟩ := mapM_mem (own D V) _ _ mp s.e (List.mem_filter.1 (show s.e ∈ those w.a _ by rw [U]; simp)).1
    exact ⟨old, o⟩
  obtain ⟨o1, o2, o3⟩ := own_zero W.fits nd ho
  obtain ⟨_, _, h21, h22, _⟩ := A.ends.here s i fs
  have g21 : (Change.g x 21).toNat = cluster s.e := h21
  have g22 : (Change.g x 22).toNat = le s.e 28 4 := h22
  have ms : most = 900000 := rfl; rw [ms] at sz
  rw [T, body_of ho]; generalize hz : le s.e 28 4 = z at *
  have kn : ((Change.g x 22 + 511) / 512).toNat = (z + 511) / 512 := by rw [UInt64.toNat_div, UInt64.toNat_add, g22]; simp only [UInt64.reduceToNat]; omega
  have en := clusters_enough pos z; rw [← o1] at en
  have all : (old.flatMap fun c => List.range' (first V c) V.per).length = old.length * V.per := flat_range old
  have run : Change.gets 2048 x (Change.tAB x) (Change.g x 21) 0 ((Change.g x 22 + 511) / 512) (Change.w4 [] 0) = Change.w4 [] 0 ++ loads ((old.flatMap fun c => List.range' (first V c) V.per).take ((z + 511) / 512)) := by
    by_cases z0 : z = 0
    · have : (Change.g x 22 + 511) / 512 = 0 := by rw [← UInt64.toNat_inj, kn, z0]; rfl
      rw [this, z0]; simp [Change.gets, loads]
    · have on : old ≠ [] := fun q => z0 (o2.2 q)
      have := gets_eq (o := Change.w4 [] 0) W per 2048 (j := 0) (k := (Change.g x 22 + 511) / 512) (by rw [g21]; exact o3 on) (fun _ => ⟨pos, by rw [kn]; show 0 + _ ≤ _; omega⟩) (by rw [kn]; omega)
      rw [this, kn]; rfl
  generalize hl : (old.flatMap fun c => List.range' (first V c) V.per).take ((z + 511) / 512) = sec at run
  have sl : sec.length = (z + 511) / 512 := by rw [← hl, List.length_take, all]; omega
  have m : Change.m x = num 4 0 ++ (loads sec ++ four z 0 0 8) := by
    rw [round_send A.ends.round ((u64_nat _ _).2 A.ends.code)]; unfold Change.send
    rw [run, rcd_num, w4_num, g22]; simp [four]
  have l0 : le (Change.m x) 0 4 = 0 := by rw [m]; have := num_le (n := 4) 0 (by decide) [] (loads sec ++ four z 0 0 8) rfl; simpa using this
  have dr : (Change.m x).drop 4 = loads sec ++ four z 0 0 8 := by rw [m]; exact List.drop_left' rfl
  have low : ∀ s ∈ sec, s < 2 ^ 32 := fun s hs => by
    rw [← hl] at hs; obtain ⟨c, hc, q⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hs)
    have := W.fits.end' c (own_ok ho c hc); have := W.n32; rw [List.mem_range'_1] at q; omega
  have a := act_loads hD (z := z) (by omega) sec (data := []) (k := (Change.m x).length) low (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega) (by rw [m]; simp only [List.length_append, loads_len, num_len]; omega)
  unfold Strikes strikes at r5; dsimp only at r5; rw [l0, Nat.add_zero, dr, show (Op.read p).data = [] from rfl, a] at r5
  have r5 := Option.some.inj r5; injection r5 with r5 r6
  have co : (([] : List UInt8) ++ sec.flatMap D).take z = (old.flatMap (Fat.bytes D V)).take z := by
    rw [List.nil_append, ← hl, sectors_take hD, List.take_take, Nat.min_eq_left (by omega), List.flatMap_assoc]; rfl
  exact ⟨_, r5.symm, r6.symm, by rw [List.length_take]; omega, by rw [co]⟩
end Files
