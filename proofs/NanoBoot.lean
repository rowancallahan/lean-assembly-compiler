-- SPDX-License-Identifier: GPL-2.0-only
import NanoOut
/-! # nano = Lean, 15: the first two rounds: the first sector is read and looked at -/
namespace Files
open Fat (At le Vol ok first vol)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
/-- the last name of `rename`, which stands behind the path -/
def Op.extra : Op → List UInt8 | .rename _ q => q.getLastD [] | _ => []
/-- what the one who starts the program promises: at most 255 names of 11 bytes; for `rename` a new name of 11 bytes in the same directory; and content of less than 4 GiB -/
structure Sent (n : Nat) (op : Op) : Prop where
  few : op.path.length ≤ 255
  names : ∀ a ∈ op.path, a.length = 11
  other : ∀ p q, op = .rename p q → p.dropLast = q.dropLast ∧ q ≠ [] ∧ (q.getLastD []).length = 11
  data : op.data.length < 2 ^ 32
  range : n < 2 ^ 32
def Op.names (op : Op) : List UInt8 := op.path.flatten ++ op.extra
theorem flat11 (l : Path) (h : ∀ a ∈ l, a.length = 11) : l.flatten.length = 11 * l.length := Fat.flat_len l h
theorem Sent.length {op : Op} (h : Sent n op) : op.names.length = 11 * op.path.length + (if op.code = 3 then 11 else 0) := by
  unfold Op.names; rw [List.length_append, flat11 _ h.names]; congr 1
  cases op with
  | rename p q => exact (h.other p q rfl).2.2
  | _ => rfl
/-- the numbers of the first state -/
def zeroth (n : Nat) (op : Op) (i : Nat) : Nat := if i = 1 then n else if i = 2 then op.data.length else if i = 3 then op.path.length else if i = 47 then op.code else 0
theorem four_num (a : Nat) : ([.ofNat a, .ofNat (a / 256), .ofNat (a / 65536), .ofNat (a / 16777216)] : List UInt8) = num 4 a := by simp [num, Nat.div_div_eq_div_mul]
theorem code_lt (op : Op) : op.code < 6 := by cases op <;> exact Nat.lt_of_sub_pos (by simp [Op.code])
theorem begin_st {op : Op} (h : Sent n op) : St (begin' n op) (zeroth n op) op.names [] [] [] [] := by
  refine ⟨?_, fun i _ => ?_, by rw [h.length]; rfl, rfl, by simp, rfl, rfl⟩
  · unfold begin' bytesOf Op.names; simp only [List.flatMap_nil, List.append_nil, List.append_assoc]
    cases op <;> simp only [Op.data, Op.code, Op.extra, zeroth, four_num, List.append_nil, List.length_nil] <;> rfl
  · have := h.few; have := h.data; have := h.range; have := code_lt op; unfold zeroth; split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega
/-- the numbers of the second state -/
def oneth (n : Nat) (op : Op) (i : Nat) : Nat := if i = 0 then 1 else zeroth n op i
theorem names_low {op : Op} (h : Sent n op) : op.names.length ≤ 2816 := by have := h.length; have := h.few; split at * <;> omega
theorem range_first (f : Nat → Nat) : (List.range 64).flatMap (fun i => num 4 (f i)) = num 4 (f 0) ++ (List.range' 1 63).flatMap fun i => num 4 (f i) := by
  rw [List.range_eq_range', List.range'_succ, List.flatMap_cons]
/-- a refusal is no orders -/
theorem stop_not {m : List UInt8 → List UInt8} {x data : List UInt8} {k : Nat} {r : UInt64} {os : List Order} (h : m x = Change.stop r) (hr : 1 ≤ r.toNat ∧ r.toNat ≤ 6) : rounds m D data (k + 1) x ≠ some (.ok os) := by
  rw [tells_stop (q := r.toNat - 1) h (by omega) (by omega)]; intro e
  have : r.toNat - 1 = 0 ∨ r.toNat - 1 = 1 ∨ r.toNat - 1 = 2 ∨ r.toNat - 1 = 3 ∨ r.toNat - 1 = 4 ∨ r.toNat - 1 = 5 := by omega
  rcases this with q | q | q | q | q | q <;> rw [q] at e <;> cases e
theorem bytesOf_first (N : Nat → Nat) (names : List UInt8) : bytesOf N names [] [] [] = num 4 (N 0) ++ ((List.range' 1 63).flatMap (fun i => num 4 (N i)) ++ names) := by
  unfold bytesOf; rw [range_first]; simp
/-- round 0: the first sector is asked for -/
theorem round_zero {op : Op} (h : Sent n op) {data : List UInt8} {k : Nat} {r} (h' : rounds Change.m D data (k + 1) (begin' n op) = some (.ok r)) :
    (op.code = 0 → op.data.length ≤ most) ∧ St (bytesOf (oneth n op) op.names [] [] [] ++ D 0) (oneth n op) op.names [] [] [] (D 0) ∧ rounds Change.m D data k (bytesOf (oneth n op) op.names [] [] [] ++ D 0) = some (.ok r) := by
  have S := begin_st (n := n) h; have nl := names_low h; have hx := S.length; simp only [List.length_nil] at hx
  have hx' : (begin' n op).length < 2 ^ 42 := by omega
  have g0 : (Change.g (begin' n op) 0).toNat = 0 := S.nr hx' (i := 0) (by decide)
  have g2 : (Change.g (begin' n op) 2).toNat = op.data.length := S.nr hx' (i := 2) (by decide)
  have g47 : (Change.g (begin' n op) 47).toNat = op.code := S.nr hx' (i := 47) (by decide)
  have pb := (S.places hx').2.1
  have S1 : St (bytesOf (oneth n op) op.names [] [] [] ++ D 0) (oneth n op) op.names [] [] [] (D 0) := ⟨rfl, fun i hi => by unfold oneth; split; decide; exact S.low i hi, S.named, rfl, by simp, rfl, rfl⟩
  have M : Change.m (begin' n op) = if Change.g (begin' n op) 47 == 0 && 900000 < Change.g (begin' n op) 2 then Change.stop 6 else Change.rcd (Change.copy 4096 (begin' n op) 4 (Change.bat (begin' n op)) (Change.w4 (Change.w4 [] (Change.bat (begin' n op))) 1)) 1 0 0 := by
    unfold Change.m; dsimp only; rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact g0)]
  by_cases big : op.code = 0 ∧ most < op.data.length
  · rw [if_pos (by rw [Bool.and_eq_true, beq_iff_eq, u64_nat, g47, decide_eq_true_iff, Fat.lt', g2]; exact big)] at M
    exact absurd h' (stop_not M (by decide))
  rw [if_neg (by rw [Bool.and_eq_true, beq_iff_eq, u64_nat, g47, decide_eq_true_iff, Fat.lt', g2]; exact big)] at M
  refine ⟨fun c => by omega, S1, ?_⟩
  have A : At (begin' n op) 4 ((List.range' 1 63).flatMap (fun i => num 4 (zeroth n op i)) ++ op.names) := by
    have := at_mid (num 4 (zeroth n op 0)) ((List.range' 1 63).flatMap (fun i => num 4 (zeroth n op i)) ++ op.names) [] (num_len _ _)
    rw [List.append_nil, ← bytesOf_first] at this; have e := S.eq; rw [List.append_nil] at e; rw [e]; exact this
  have lA : ((List.range' 1 63).flatMap (fun i => num 4 (zeroth n op i)) ++ op.names).length = 252 + op.names.length := by
    have := nums_length 64 (zeroth n op); rw [range_first, List.length_append, num_len] at this; rw [List.length_append]; omega
  have lo : (bytesOf (oneth n op) op.names [] [] []).length = 256 + op.names.length := by have := S1.length; rw [List.length_append] at this; simp only [List.length_nil] at this; omega
  rw [copy_eq hx' 4096 4 _ _ _ A (by rw [pb, lA]; simp only [UInt64.reduceToNat]; omega) (by rw [lA]; omega), w4_num, w4_num, pb] at M
  have rest : (List.range' 1 63).flatMap (fun i => num 4 (zeroth n op i)) = (List.range' 1 63).flatMap fun i => num 4 (oneth n op i) := flatMap_same _ _ _ fun i m => by
    rw [List.mem_range'_1] at m; unfold oneth; rw [if_neg (by omega)]
  rw [rest] at M
  have G := goes_on_with (st := bytesOf (oneth n op) op.names [] [] []) (l := [0]) (D := D) (data := data) (by rw [lo]; omega) M (by
    have := Wants'.one (D := D) (data := data) (o := num 4 (bytesOf (oneth n op) op.names [] [] []).length ++ bytesOf (oneth n op) op.names [] [] []) (s := 0) (by decide)
    rw [lo, bytesOf_first] at this ⊢; rw [List.nil_append, List.append_assoc]; exact this) h'
  have := G.2; rw [List.flatMap_singleton] at this; exact this
/-! ## Buffers -/
theorem nb_set (b : Buf) (i v : UInt64) (j : Nat) (h : i.toNat < b.length) : nb (bset b i v) j = if j = i.toNat then v.toNat else nb b j := by
  unfold bset nb; rw [List.getD_eq_getElem?_getD]; by_cases q : j = i.toNat
  · subst q; rw [List.getElem?_set_self h, if_pos rfl]; rfl
  · rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, if_neg q]
theorem set_len (b : Buf) (i v : UInt64) : (bset b i v).length = b.length := by unfold bset; rw [List.length_set]
theorem nb_nums (x : List UInt8) (r : Buf) (j : Nat) (h : j < 64) : nb (Change.nums 64 x 0 bnew ++ r) j = nr x (.ofNat j) := by
  have e : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; omega
  have := congrArg UInt64.toNat (nums_get x r (.ofNat j) (by rw [e]; exact h)); rw [bget_nb, e] at this; exact this
theorem cells_of {b : Buf} {f : Nat → Nat} (h : ∀ j < 64, nb b j = f j) (q : List UInt8) : Change.cells 64 0 b q = q ++ (List.range 64).flatMap fun i => num 4 (f i) := by
  rw [cells_eq]; congr 1; refine flatMap_same _ _ _ fun j hj => ?_
  rw [List.mem_range] at hj; rw [← h j hj]; congr 1; show nb b _ = _; congr 1; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
/-! ## The first sector -/
/-- the numbers of the third state -/
def second (n : Nat) (D : Disk) (V : Vol) (op : Op) (i : Nat) : Nat :=
  if i = 41 then (if le (D 0) 48 2 < V.table then le (D 0) 48 2 else 0) else if i = 11 then (V.top + 127) / 128 else if i = 10 then V.root else if i = 9 then V.top else if i = 8 then V.data else
  if i = 7 then le (D 0) 36 4 else if i = 6 then le (D 0) 16 1 else if i = 5 then V.table else if i = 4 then V.per else if i = 0 then 2 else oneth n op i
/-- what the program has found out about the volume -/
structure Checked (n : Nat) (D : Disk) (V : Vol) : Prop where
  vol : vol (D 0) = some V
  top : V.top ≤ 65536
  total : Fat.total D ≤ n
  table : V.table ≠ 0
  copies : le (D 0) 16 1 ≤ 2
  mirror : le (D 0) 40 4 = 0
theorem le1 (b : List UInt8) (i : Nat) : le b i 1 = (b.getD i 0).toNat := by simp [le]
attribute [local irreducible] Change.copy Change.cells Change.rds Change.nums bset
theorem round_one (hD : Full D) {op : Op} (h : Sent n op) {data : List UInt8} {k : Nat} {r} (h' : rounds Change.m D data (k + 1) (bytesOf (oneth n op) op.names [] [] [] ++ D 0) = some (.ok r)) :
    ∃ V, Checked n D V ∧ St (bytesOf (second n D V op) op.names [] [] ((List.range' V.table ((V.top + 127) / 128)).flatMap D) ++ []) (second n D V op) op.names [] [] ((List.range' V.table ((V.top + 127) / 128)).flatMap D) [] ∧
      rounds Change.m D data k (bytesOf (second n D V op) op.names [] [] ((List.range' V.table ((V.top + 127) / 128)).flatMap D) ++ []) = some (.ok r) := by
  have S0 := begin_st (n := n) h
  have S : St (bytesOf (oneth n op) op.names [] [] [] ++ D 0) (oneth n op) op.names [] [] [] (D 0) := ⟨rfl, fun i hi => by unfold oneth; split; decide; exact S0.low i hi, S0.named, rfl, by simp, rfl, rfl⟩
  generalize hxe : bytesOf (oneth n op) op.names [] [] [] ++ D 0 = x at S h'
  have nl := names_low h; have hx := S.length; rw [hD] at hx; simp only [List.length_nil] at hx
  have hx' : x.length < 2 ^ 42 := by omega
  have g0 : (Change.g x 0).toNat = 1 := S.nr hx' (i := 0) (by decide)
  have g1 : (Change.g x 1).toNat = n := S.nr hx' (i := 1) (by decide)
  have pb := (S.places hx').2.1
  have A := S.at_rest; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at A; rw [← pb] at A
  have b1 := fun (i : UInt64) (hi : i.toNat < 512) => (A.rd hx' i (by rw [hD]; exact hi)).trans (le1 (D 0) i.toNat).symm
  have b2 := fun (i : UInt64) (hi : i.toNat + 2 ≤ 512) => A.l2 hx' i (by rw [hD]; exact hi)
  have b4 := fun (i : UInt64) (hi : i.toNat + 4 ≤ 512) => A.l4 hx' i (by rw [hD]; exact hi)
  rw [show Fat.l2 = Change.l2 from rfl] at b2; rw [show Fat.l4 = Change.l4 from rfl] at b4
  have M : Change.m x = Change.boot x := by
    unfold Change.m; dsimp only; rw [if_neg (by rw [beq_iff_eq, u64_nat, g0]; decide), if_pos (by rw [beq_iff_eq, u64_nat, g0]; rfl)]
  have no : ∀ {r' : UInt64}, Change.m x = Change.stop r' → 1 ≤ r'.toNat ∧ r'.toNat ≤ 6 → False := fun e q => stop_not e q h'
  have q13 := b1 13 (by decide); have q16 := b1 16 (by decide); have q14 := b2 14 (by decide); have q36 := b4 36 (by decide); have q32 := b4 32 (by decide); have q510 := b2 510 (by decide)
  have q11 := b2 11 (by decide); have q17 := b2 17 (by decide); have q22 := b2 22 (by decide); have q40 := b4 40 (by decide); have q48 := b2 48 (by decide); have q44 := b4 44 (by decide)
  simp only [UInt64.reduceToNat] at q13 q16 q14 q36 q32 q510 q11 q17 q22 q40 q48 q44
  have M2 := M; unfold Change.boot at M2; dsimp only at M2
  generalize rd x (Change.bat x + 13) = s at q13 M2
  generalize rd x (Change.bat x + 16) = c at q16 M2
  generalize Change.l2 x (Change.bat x + 14) = t at q14 M2
  generalize Change.l4 x (Change.bat x + 36) = l at q36 M2
  generalize Change.l4 x (Change.bat x + 32) = u at q32 M2
  have l13 := Fat.le_lt (D 0) 1 13; have l16 := Fat.le_lt (D 0) 1 16; have l14 := Fat.le_lt (D 0) 2 14; have l36 := Fat.le_lt (D 0) 4 36; have l32 := Fat.le_lt (D 0) 4 32
  have ml : le (D 0) 16 1 * le (D 0) 36 4 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  have dn : (t + c * l).toNat = le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 := by rw [UInt64.toNat_add, UInt64.toNat_mul, q14, q16, q36]; omega
  split at M2
  · exact (no M2 (by decide)).elim
  rename_i c1; simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq, not_or, Decidable.not_not, UInt64.le_iff_toNat_le, dn, q32] at c1
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := c1
  have se : s = UInt64.ofNat (le (D 0) 13 1) := by rw [u64_nat, q13, UInt64.toNat_ofNat']; omega
  have pw : le (D 0) 13 1 ∈ [1, 2, 4, 8, 16, 32, 64, 128] := (Fat.pow2 ⟨le (D 0) 13 1, l13⟩).1 ⟨by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; exact se ▸ e5, by rw [beq_iff_eq]; exact se ▸ e6⟩
  have s0 : 0 < le (D 0) 13 1 := by apply Nat.pos_of_ne_zero; intro z; exact e5 (by rw [u64_nat, q13, z]; rfl)
  have c0 : le (D 0) 16 1 ≠ 0 := fun z => e7 (by rw [u64_nat, q16, z]; rfl)
  have vs : vol (D 0) = some ⟨le (D 0) 13 1, le (D 0) 14 2, le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4, min (min ((le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2) (le (D 0) 36 4 * 128)) 0x0FFFFFF7, le (D 0) 44 4⟩ := by
    unfold vol; dsimp only
    rw [u64_nat, q510] at e1; rw [u64_nat, q11] at e2; rw [u64_nat, q17] at e3; rw [u64_nat, q22] at e4
    rw [if_pos ⟨e1, e2, e3, e4, pw, by omega, c0⟩]
  -- the clusters
  have ud : (u - (t + c * l)).toNat = le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4) := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, dn, q32]; omega), dn, q32]
  have an : ((u - (t + c * l)) / s + 2).toNat = (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2 := by
    have := Nat.div_le_self (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) (le (D 0) 13 1)
    rw [UInt64.toNat_add, UInt64.toNat_div, ud, q13]; generalize (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 = z at this ⊢; simp only [UInt64.reduceToNat]; omega
  have ln : (l * 128).toNat = le (D 0) 36 4 * 128 := by rw [UInt64.toNat_mul, q36]; simp only [UInt64.reduceToNat]; omega
  have en : (if (u - (t + c * l)) / s + 2 < l * 128 then (u - (t + c * l)) / s + 2 else l * 128).toNat = min ((le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2) (le (D 0) 36 4 * 128) := by
    split
    · rename_i a; rw [Fat.lt', an, ln] at a; rw [an]; omega
    · rename_i a; rw [Fat.lt', an, ln] at a; rw [ln]; omega
  generalize (if (u - (t + c * l)) / s + 2 < l * 128 then (u - (t + c * l)) / s + 2 else l * 128) = e at en M2
  split at M2
  · exact (no M2 (by decide)).elim
  rename_i w; rw [Fat.lt', en] at w; simp only [UInt64.reduceToNat] at w
  split at M2
  · exact (no M2 (by decide)).elim
  rename_i c2; simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq, not_or, Decidable.not_not, UInt64.lt_iff_toNat_lt, u64_nat, g1, q32, q14, q16, q40, en, UInt64.reduceToNat] at c2
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := c2
  generalize hV : (⟨le (D 0) 13 1, le (D 0) 14 2, le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4, min (min ((le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2) (le (D 0) 36 4 * 128)) 0x0FFFFFF7, le (D 0) 44 4⟩ : Vol) = V at vs
  have vp : V.per = le (D 0) 13 1 := by rw [← hV]
  have vt : V.table = le (D 0) 14 2 := by rw [← hV]
  have vd : V.data = le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 := by rw [← hV]
  have vo : V.top = min ((le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2) (le (D 0) 36 4 * 128) := by rw [← hV]; dsimp only; omega
  have vr : V.root = le (D 0) 44 4 := by rw [← hV]
  rw [← vo] at w t5 en
  have ck : Checked n D V := ⟨vs, by omega, by unfold Fat.total; omega, by rw [vt]; exact t2, by omega, t4⟩
  have zn : ((e + 127) / 128).toNat = (V.top + 127) / 128 := by rw [UInt64.toNat_div, UInt64.toNat_add, en]; simp only [UInt64.reduceToNat]; omega
  have cc : (if Change.l2 x (Change.bat x + 48) < t then Change.l2 x (Change.bat x + 48) else 0).toNat = if le (D 0) 48 2 < V.table then le (D 0) 48 2 else 0 := by
    rw [vt]; split
    · rename_i a; rw [Fat.lt', q48, q14] at a; rw [if_pos a, q48]
    · rename_i a; rw [Fat.lt', q48, q14] at a; rw [if_neg a]; rfl
  have bl := nums_len x
  generalize hb : Change.nums 64 x 0 bnew = b at bl M2
  have bn : ∀ j < 64, nb b j = oneth n op j := fun j hj => by
    have e1 : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; omega
    have := nb_nums x [] j hj; rw [List.append_nil, hb] at this; rw [this, S.nr hx' (by rw [e1]; exact hj), e1]
  have nums2 : ∀ q : List UInt8, Change.cells 64 0 (bset (bset (bset (bset (bset (bset (bset (bset (bset (bset b 0 2) 4 s) 5 t) 6 c) 7 l) 8 (t + c * l)) 9 e) 10 (Change.l4 x (Change.bat x + 44))) 11 ((e + 127) / 128)) 41 (if Change.l2 x (Change.bat x + 48) < t then Change.l2 x (Change.bat x + 48) else 0)) q = q ++ (List.range 64).flatMap fun i => num 4 (second n D V op i) := fun q => by
    refine cells_of (fun j hj => ?_) q
    repeat rw [nb_set _ _ _ _ (by simp only [set_len, bl]; decide)]
    rw [bn j hj, cc, zn, q44, en, dn, q36, q16, q14, q13, ← vr, ← vd, ← vt, ← vp]; rfl
  rw [nums2, copy_eq hx' 4096 256 _ op.names _ S.at_names (by rw [pb]; rfl) (by omega), w4_num, pb] at M2
  have low2 : ∀ i < 64, second n D V op i < 2 ^ 32 := fun i hi => by
    have a := S.low i hi; have b := Fat.le_lt (D 0) 2 48; have b2 := Fat.le_lt (D 0) 4 44; have en := (Fat.vol_some (D 0) V vs).2.2.1
    have M : ∀ {c : Prop} [Decidable c] {a b : Nat}, a < 2 ^ 32 → b < 2 ^ 32 → (if c then a else b) < 2 ^ 32 := fun ha hb => by split <;> assumption
    have a' : oneth n op i < 2 ^ 32 := a
    exact M (M (by omega) (by omega)) (M (by omega) (M (by rw [vr]; omega) (M (by omega) (M (by rw [vd]; omega) (M (by omega) (M (by omega) (M (by rw [vt]; omega) (M (by rw [vp]; omega) (M (by omega) a'))))))))) 
  have bl' := flat_blocks hD ((V.top + 127) / 128) V.table
  have S2 : St (bytesOf (second n D V op) op.names [] [] ((List.range' V.table ((V.top + 127) / 128)).flatMap D) ++ []) (second n D V op) op.names [] [] ((List.range' V.table ((V.top + 127) / 128)).flatMap D) [] :=
    ⟨rfl, low2, S.named, rfl, by simp, rfl, by rw [bl'.1]; rfl⟩
  refine ⟨V, ck, S2, ?_⟩
  have lo : (bytesOf (second n D V op) op.names [] [] []).length = 256 + op.names.length := by unfold bytesOf; simp only [List.length_append, nums_length, List.flatMap_nil, List.length_nil]; omega
  have G := goes_on_with (st := bytesOf (second n D V op) op.names [] [] []) (l := List.range' V.table ((V.top + 127) / 128)) (D := D) (data := data) (by rw [lo]; omega) M2 (by
    have := rds_says (D := D) (data := data) 512 t ((e + 127) / 128) (num 4 (bytesOf (second n D V op) op.names [] [] []).length ++ bytesOf (second n D V op) op.names [] [] []) (by rw [zn]; omega) (by rw [zn, q14]; omega)
    rw [zn, q14, ← vt, lo] at this; rw [lo]; simpa [bytesOf, List.append_assoc] using this) h'
  have := G.2; unfold bytesOf at this ⊢; simpa [List.append_assoc] using this
end Files
