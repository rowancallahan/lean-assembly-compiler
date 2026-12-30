-- SPDX-License-Identifier: GPL-2.0-only
import NanoRound
/-! # nano = Lean, 13: the state goes out and comes back with the sectors that were asked for -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {D : Disk} {V : Vol} {data : List UInt8}
/-! ## The parts of a state -/
/-- the bytes of a state: 64 numbers, the names, the clusters that are read, a byte for each cluster, the table -/
def bytesOf (N : Nat → Nat) (names : List UInt8) (list : List Nat) (marks tab : List UInt8) : List UInt8 := (List.range 64).flatMap (fun i => num 4 (N i)) ++ names ++ list.flatMap (num 4) ++ marks ++ tab
theorem nums_length (k : Nat) (f : Nat → Nat) : ((List.range k).flatMap fun i => num 4 (f i)).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [num_len]; omega
theorem list_length (l : List Nat) : (l.flatMap (num 4)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, num_len, List.length_cons]; omega
/-- `x` is this state, and `rest` behind it -/
structure St (x : List UInt8) (N : Nat → Nat) (names : List UInt8) (list : List Nat) (marks tab rest : List UInt8) : Prop where
  eq : x = bytesOf N names list marks tab ++ rest
  low : ∀ i < 64, N i < 2 ^ 32
  named : names.length = 11 * N 3 + (if N 47 = 3 then 11 else 0)
  listed : list.length = N 15
  lows : ∀ a ∈ list, a < 2 ^ 32
  marked : marks.length = if N 0 = 2 then 0 else N 9
  tabled : tab.length = 512 * N 11
theorem at_mid (a b c : List UInt8) {p : Nat} (h : a.length = p) : At (a ++ b ++ c) p b := by
  subst h; exact ⟨by simp, by rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]⟩
theorem le_flat (f : Nat → Nat) (k : Nat) (r : List UInt8) (low : ∀ i < k, f i < 2 ^ 32) (i : Nat) (h : i < k) : le (((List.range k).flatMap fun i => num 4 (f i)) ++ r) (4 * i) 4 = f i := by
  have e : List.range k = List.range i ++ i :: (List.range' (i + 1) (k - i - 1)) := by
    rw [List.range_eq_range', List.range_eq_range', show k = i + (1 + (k - i - 1)) by omega, ← List.range'_append_1, Nat.zero_add]; congr 1
    rw [Nat.add_comm 1, List.range'_succ]; congr 2; omega
  rw [e, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc, ← List.append_assoc]
  exact num_le (f i) (low i h) _ _ (nums_length i f)
theorem at_whole (x : List UInt8) : At x 0 x := ⟨by omega, by simp⟩
theorem l4_le (hx : x.length < 2 ^ 42) (p : UInt64) (h : p.toNat + 4 ≤ x.length) : (Change.l4 x p).toNat = le x p.toNat 4 := by
  have := (at_whole x).l4 (p := 0) hx p h; rw [UInt64.zero_add] at this; exact this
section
variable {N : Nat → Nat} {names : List UInt8} {list : List Nat} {marks tab rest : List UInt8}
theorem St.length (S : St x N names list marks tab rest) : x.length = 256 + names.length + 4 * list.length + marks.length + tab.length + rest.length := by
  rw [S.eq]; unfold bytesOf; simp only [List.length_append, nums_length, list_length]
theorem St.nr (S : St x N names list marks tab rest) (hx : x.length < 2 ^ 42) {i : UInt64} (h : i.toNat < 64) : nr x i = N i.toNat := by
  have l := S.length; have p : (4 * i).toNat = 4 * i.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  unfold Files.nr Change.g; rw [l4_le hx _ (by omega), p, S.eq]; unfold bytesOf; simp only [List.append_assoc]
  exact le_flat N 64 _ S.low _ h
theorem St.places (S : St x N names list marks tab rest) (hx : x.length < 2 ^ 42) :
    (Change.nam x).toNat = 256 + 11 * N 3 ∧ (Change.bat x).toNat = 256 + names.length ∧ (Change.mAP x).toNat = 256 + names.length + 4 * list.length ∧ (Change.tAB x).toNat = 256 + names.length + 4 * list.length + marks.length ∧ (Change.ans x).toNat = 256 + names.length + 4 * list.length + marks.length + tab.length := by
  have g := fun i h => S.nr hx (i := i) h
  have a3 := g 3 (by decide); have a15 := g 15 (by decide); have a9 := g 9 (by decide); have a11 := g 11 (by decide); have a47 := g 47 (by decide); have a0 := g 0 (by decide)
  simp only [UInt64.reduceToNat] at a3 a15 a9 a11 a47 a0
  have l := S.length; have e1 := S.named; have e2 := S.listed; have e3 := S.marked; have e4 := S.tabled
  have nm : (Change.nam x).toNat = 256 + 11 * N 3 := by rw [nam_nat, a3]
  have b : (Change.bat x).toNat = 256 + names.length := by
    unfold Change.bat; rw [UInt64.toNat_add, nm, e1]
    have : (Change.g x 47 == 3) = decide (N 47 = 3) := by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, decide_eq_true_iff]; rw [← a47]; exact Iff.rfl
    rw [this]; by_cases q : N 47 = 3
    · simp only [q, decide_true, if_true, UInt64.reduceToNat]; rw [if_pos q] at e1; omega
    · simp only [q, decide_false, Bool.false_eq_true, if_false, UInt64.reduceToNat]; rw [if_neg q] at e1; omega
  have m : (Change.mAP x).toNat = 256 + names.length + 4 * list.length := by
    unfold Change.mAP; rw [UInt64.toNat_add, UInt64.toNat_mul, b, show (Change.g x 15).toNat = N 15 from a15, ← e2]; simp only [UInt64.reduceToNat]; omega
  have t : (Change.tAB x).toNat = 256 + names.length + 4 * list.length + marks.length := by
    unfold Change.tAB; rw [UInt64.toNat_add, m, e3]
    have : (Change.g x 0 == 2) = decide (N 0 = 2) := by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, decide_eq_true_iff]; rw [← a0]; exact Iff.rfl
    rw [this]; by_cases q : N 0 = 2
    · simp only [q, decide_true, if_true, UInt64.reduceToNat]; omega
    · simp only [q, decide_false, Bool.false_eq_true, if_false]; rw [if_neg q] at e3; rw [show (Change.g x 9).toNat = N 9 from a9]; omega
  refine ⟨nm, b, m, t, ?_⟩
  unfold Change.ans; rw [UInt64.toNat_add, UInt64.toNat_mul, t, show (Change.g x 11).toNat = N 11 from a11, e4]; simp only [UInt64.reduceToNat]; omega
theorem St.at_names (S : St x N names list marks tab rest) : At x 256 names := by
  rw [S.eq]; unfold bytesOf; have := at_mid ((List.range 64).flatMap fun i => num 4 (N i)) names (list.flatMap (num 4) ++ marks ++ tab ++ rest) (nums_length 64 N); simpa [List.append_assoc] using this
theorem St.at_list (S : St x N names list marks tab rest) : At x (256 + names.length) (list.flatMap (num 4)) := by
  rw [S.eq]; unfold bytesOf; have := at_mid ((List.range 64).flatMap (fun i => num 4 (N i)) ++ names) (list.flatMap (num 4)) (marks ++ tab ++ rest) (by rw [List.length_append, nums_length]); simpa [List.append_assoc] using this
theorem St.at_marks (S : St x N names list marks tab rest) : At x (256 + names.length + 4 * list.length) marks := by
  rw [S.eq]; unfold bytesOf; have := at_mid ((List.range 64).flatMap (fun i => num 4 (N i)) ++ names ++ list.flatMap (num 4)) marks (tab ++ rest) (by rw [List.length_append, List.length_append, nums_length, list_length]); simpa [List.append_assoc] using this
theorem St.at_table (S : St x N names list marks tab rest) : At x (256 + names.length + 4 * list.length + marks.length) tab := by
  rw [S.eq]; unfold bytesOf; have := at_mid ((List.range 64).flatMap (fun i => num 4 (N i)) ++ names ++ list.flatMap (num 4) ++ marks) tab rest (by rw [List.length_append, List.length_append, List.length_append, nums_length, list_length]); simpa [List.append_assoc] using this
theorem St.at_rest (S : St x N names list marks tab rest) : At x (256 + names.length + 4 * list.length + marks.length + tab.length) rest := by
  have h : (bytesOf N names list marks tab).length = 256 + names.length + 4 * list.length + marks.length + tab.length := by unfold bytesOf; simp only [List.length_append, nums_length, list_length]
  have := at_mid (bytesOf N names list marks tab) rest [] h; rw [List.append_nil] at this; rw [S.eq]; exact this
theorem list_num (l : List Nat) (low : ∀ a ∈ l, a < 2 ^ 32) (i : Nat) (h : i < l.length) (r : List UInt8) : le (l.flatMap (num 4) ++ r) (4 * i) 4 = l[i] := by
  have e : l.flatMap (num 4) = (List.range l.length).flatMap fun i => num 4 (l.getD i 0) := by
    have : l = (List.range l.length).map fun i => l.getD i 0 := by
      apply List.ext_getElem (by simp); intro j a b; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]
    conv => lhs; rw [this]
    rw [List.flatMap_map]
  rw [e, le_flat _ _ _ (fun j hj => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact low _ (List.getElem_mem hj)) i h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem St.listed_get (S : St x N names list marks tab rest) (hx : x.length < 2 ^ 42) {i : UInt64} (h : i.toNat < list.length) : (Change.l4 x (Change.bat x + 4 * i)).toNat = list[i.toNat] := by
  have b := (S.places hx).2.1; have l := S.length; have A := S.at_list; rw [← b] at A
  have p : (4 * i).toNat = 4 * i.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have := A.l4 hx (4 * i) (by rw [p, list_length]; omega)
  rw [show Change.l4 = Fat.l4 from rfl, this, p]; have := list_num list S.lows i.toNat h []; rwa [List.append_nil] at this
end
/-! ## The records of a round that goes on: sectors to read -/
def Asks (D : Disk) (data r : List UInt8) (l : List Nat) : Prop := ∀ n t, r.length ≤ n → obey D data n (r ++ t) = (obey D data (n - l.length) t).map fun (l', os, e) => (l ++ l', os, e)
def Wants' (D : Disk) (data o o' : List UInt8) (l : List Nat) : Prop := ∃ r, o' = o ++ r ∧ Asks D data r l ∧ l.length ≤ r.length
theorem Wants'.refl (o) : Wants' D data o o [] := ⟨[], by simp, fun n t _ => by simp, by simp⟩
theorem Wants'.trans {o o' o'' l l'} (a : Wants' D data o o' l) (b : Wants' D data o' o'' l') : Wants' D data o o'' (l ++ l') := by
  obtain ⟨r, rfl, a1, a2⟩ := a; obtain ⟨r', rfl, b1, b2⟩ := b
  refine ⟨r ++ r', by simp, fun n t h => ?_, by simp only [List.length_append]; omega⟩
  rw [List.length_append] at h
  rw [List.append_assoc, a1 n _ (by omega), b1 _ t (by omega), Option.map_map]; simp only [List.length_append, Nat.sub_sub]
  congr 1; funext ⟨_, _, _⟩; simp
theorem Wants'.one {o : List UInt8} {s : UInt64} (hs : s.toNat < 2 ^ 32) : Wants' D data o (Change.rcd o 1 s 0) [s.toNat] := by
  refine ⟨four s.toNat 0 0 1, by rw [rcd_num]; rfl, fun n t h => ?_, by simp [four_len]⟩
  rw [four_len] at h; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get s.toNat 0 0 1 t hs (by decide) (by decide) (by decide)
  have rc : record D data (four s.toNat 0 0 1 ++ t) = some (.read s.toNat, t) := by simp only [record, a6, if_false, a4, a1, a5]
  cases e : four s.toNat 0 0 1 ++ t with
  | nil => have := congrArg List.length e; rw [List.length_append, four_len] at this; simp at this
  | cons y ys => rw [obey, ← e, rc]; · rfl
                 · simp
theorem rds_says (n : Nat) : ∀ (s k : UInt64) (o : List UInt8), k.toNat ≤ n → s.toNat + k.toNat ≤ 2 ^ 32 → Wants' D data o (Change.rds n s k o) (List.range' s.toNat k.toNat) := by
  induction n with
  | zero => intro s k o h _; rw [show k.toNat = 0 by omega]; exact .refl o
  | succ n ih =>
    intro s k o h z; unfold Change.rds; by_cases e : k.toNat = 0
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact e), e]; exact .refl o
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact e)]
      have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
      have r : List.range' s.toNat k.toNat = [s.toNat] ++ List.range' (s.toNat + 1) (k.toNat - 1) := by rw [show k.toNat = (k.toNat - 1) + 1 by omega, List.range'_succ]; rfl
      rw [r]; refine (Wants'.one (by omega)).trans ?_
      by_cases q : k.toNat = 1
      · have : Change.rds n (s + 1) (k - 1) (Change.rcd o 1 s 0) = Change.rcd o 1 s 0 := by
          have z : k - 1 = 0 := by rw [u64_nat, k1, q]; rfl
          rw [z]; cases n <;> simp [Change.rds]
        rw [this, q]; exact .refl _
      · have s1 : (s + 1).toNat = s.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have := ih (s + 1) (k - 1) (Change.rcd o 1 s 0) (by omega) (by omega); rw [s1, k1] at this; exact this
/-- **One round that goes on**: what comes in at the next one -/
theorem more_obeys {m : List UInt8 → List UInt8} {st : List UInt8} {l : List Nat} (hs : st.length < 2 ^ 32) {o : List UInt8} (h : m x = o) (w : Wants' D data (num 4 st.length ++ st) o l) :
    le (m x) 0 4 = st.length ∧ ((m x).drop 4).take st.length = st ∧ obey D data (m x).length ((m x).drop (4 + st.length)) = some (l, [], none) := by
  obtain ⟨q, rfl, a, b⟩ := w
  have l0 : le (m x) 0 4 = st.length := by rw [h, List.append_assoc]; have := num_le (n := 4) st.length hs [] (st ++ q) rfl; simpa using this
  have dr : (m x).drop (4 + st.length) = q := by rw [h]; exact List.drop_left' (by rw [List.length_append, num_len])
  have tk : ((m x).drop 4).take st.length = st := by rw [h, List.append_assoc, List.drop_left' (num_len _ _), List.take_left' rfl]
  have ob : obey D data (m x).length q = some (l, [], none) := by
    have := a (m x).length [] (by rw [h]; simp only [List.length_append]; omega); rw [List.append_nil] at this; rw [this]
    have e : ∀ n, obey D data n [] = some ([], [], none) := fun n => by cases n <;> rfl
    rw [e]; simp
  rw [dr]; exact ⟨l0, tk, ob⟩
/-- **What is asked of a way to run the program**: `Run k x`, with at most `k` rounds from the input `x` on, has to do with rounds, refusals and questions as whoever runs it. All that follows is for each such way; proofs/NanoRight.lean has two -/
class Runs (D : outParam Disk) (data : outParam (List UInt8)) (Run : Nat → List UInt8 → Prop) : Prop where
  zero : ∀ x, ¬ Run 0 x
  refused : ∀ {x r k}, Change.m x = Change.stop r → 1 ≤ r.toNat ∧ r.toNat ≤ 6 → ¬ Run (k + 1) x
  more : ∀ {x st l o k}, st.length < 2 ^ 32 → Change.m x = o → Wants' D data (num 4 st.length ++ st) o l → Run (k + 1) x → Run k (st ++ l.flatMap D)
theorem stop_not {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} {r : UInt64} (h : Change.m x = Change.stop r) (hr : 1 ≤ r.toNat ∧ r.toNat ≤ 6) : ¬ Run (k + 1) x := Runs.refused h hr
theorem run_zero {Run : Nat → List UInt8 → Prop} [Runs D data Run] {P : Prop} (h : Run 0 x) : P := absurd h (Runs.zero x)
/-! ## `out` -/
theorem cells_eq (b : Buf) (n : Nat) (i : UInt64) (o : List UInt8) : Change.cells n i b o = o ++ (List.range n).flatMap fun j => num 4 (bget b (i + .ofNat j)).toNat :=
  loop (f := fun n i o => Change.cells n i b o) (h := fun i => num 4 (bget b i).toNat) (fun _ _ => rfl) (fun n i o => by simp only [Change.cells]; rw [w4_num]) n i o
theorem words_eq (b : Buf) (n : Nat) : ∀ (i e : UInt64) (o : List UInt8), e.toNat ≤ i.toNat + n → e.toNat < 2 ^ 63 → Change.words n i e b o = o ++ (List.range' i.toNat (e.toNat - i.toNat)).flatMap fun j => num 4 (nb b j) := by
  induction n with
  | zero => intro i e o h _; rw [show e.toNat - i.toNat = 0 by omega]; simp [Change.words]
  | succ n ih =>
    intro i e o h z; unfold Change.words; by_cases q : i.toNat < e.toNat
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [if_pos (by rw [Fat.lt']; exact q), ih _ _ _ (by omega) z, w4_num, i1, show e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]; rfl
    · rw [if_neg (by rw [Fat.lt']; exact q), show e.toNat - i.toNat = 0 by omega]; simp
theorem byts_eq (b : Buf) (n : Nat) : ∀ (i e : UInt64) (o : List UInt8), e.toNat ≤ i.toNat + n → e.toNat < 2 ^ 63 → Change.byts n i e b o = o ++ (List.range' i.toNat (e.toNat - i.toNat)).map fun j => (b.getD j 0).toUInt8 := by
  induction n with
  | zero => intro i e o h _; rw [show e.toNat - i.toNat = 0 by omega]; simp [Change.byts]
  | succ n ih =>
    intro i e o h z; unfold Change.byts; by_cases q : i.toNat < e.toNat
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [if_pos (by rw [Fat.lt']; exact q), ih _ _ _ (by omega) z, i1, show e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ, List.map_cons]; unfold _root_.put; rw [List.append_assoc]; rfl
    · rw [if_neg (by rw [Fat.lt']; exact q), show e.toNat - i.toNat = 0 by omega]; simp
/-- the clusters of a list with marks 2^31 -/
def low31 (a : Nat) : Nat := a % 2 ^ 31
theorem and31b (a : UInt64) : (a &&& 0x7FFFFFFF).toNat = low31 a.toNat := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 31
theorem rcs_says {b : Buf} (b4 : (bget b 4).toNat = V.per) (b8 : (bget b 8).toNat = V.data) (per : V.per ≤ 128) (n : Nat) : ∀ (i e : UInt64) (o : List UInt8), e.toNat ≤ i.toNat + n → e.toNat < 2 ^ 63 → (∀ j, i.toNat ≤ j → j < e.toNat → 2 ≤ low31 (nb b j) ∧ low31 (nb b j) ≤ 65536 ∧ first V (low31 (nb b j)) + V.per < 2 ^ 32) →
    Wants' D data o (Change.rcs n i e b o) ((List.range' i.toNat (e.toNat - i.toNat)).flatMap fun j => List.range' (first V (low31 (nb b j))) V.per) := by
  induction n with
  | zero => intro i e o h _ _; rw [show e.toNat - i.toNat = 0 by omega]; exact .refl o
  | succ n ih =>
    intro i e o h z k; unfold Change.rcs; by_cases q : i.toNat < e.toNat
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [if_pos (by rw [Fat.lt']; exact q), show e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
      obtain ⟨k1, k2, k3⟩ := k i.toNat (Nat.le_refl _) q
      have cp : (low31 (nb b i.toNat) - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
      have fs : (bget b 8 + ((bget b i &&& 0x7FFFFFFF) - 2) * bget b 4).toNat = first V (low31 (nb b i.toNat)) := by
        have c2 : ((bget b i &&& 0x7FFFFFFF) - 2).toNat = low31 (nb b i.toNat) - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, and31b]; exact k1), and31b]; rfl
        unfold first at k3 ⊢; rw [UInt64.toNat_add, UInt64.toNat_mul, c2, b4, b8]; omega
      have R := rds_says (D := D) (data := data) 128 (bget b 8 + ((bget b i &&& 0x7FFFFFFF) - 2) * bget b 4) (bget b 4) o (by omega) (by rw [fs, b4]; omega)
      rw [fs, b4] at R; refine R.trans ?_
      have := ih (i + 1) e (Change.rds 128 (bget b 8 + ((bget b i &&& 0x7FFFFFFF) - 2) * bget b 4) (bget b 4) o) (by omega) z fun j a c => k j (by omega) c
      rw [i1] at this; exact this
    · rw [if_neg (by rw [Fat.lt']; exact q), show e.toNat - i.toNat = 0 by omega]; exact .refl o
end Files
