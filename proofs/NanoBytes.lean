-- SPDX-License-Identifier: GPL-2.0-only
import Strikes
import ProgramChange
import Marks
import Filled
/-! # nano = Lean, 1: bytes, numbers and loops of files/nano/change.lean -/
namespace Files
open Fat (At le)
theorem num_byte (n : Nat) : ∀ a j, j < n → (num n a).getD j 0 = .ofNat (a / 256 ^ j) := by
  induction n with
  | zero => intro a j h; omega
  | succ n ih =>
    intro a j h; cases j with
    | zero => simp [num]
    | succ j => rw [num, List.getD_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
theorem shr8 (a : UInt64) : (a >>> 8).toUInt8 = .ofNat (a.toNat / 256) ∧ (a >>> 16).toUInt8 = .ofNat (a.toNat / 65536) ∧ (a >>> 24).toUInt8 = .ofNat (a.toNat / 16777216) := by
  refine ⟨?_, ?_, ?_⟩ <;> · apply UInt8.toNat_inj.1; simp [Nat.shiftRight_eq_div_pow]
theorem low8 (a : UInt64) : a.toUInt8 = .ofNat a.toNat := by apply UInt8.toNat_inj.1; simp
theorem w4_num (o : List UInt8) (a : UInt64) : Change.w4 o a = o ++ num 4 a.toNat := by
  obtain ⟨h1, h2, h3⟩ := shr8 a
  simp only [Change.w4, _root_.put, h1, h2, h3, low8, num, Nat.div_div_eq_div_mul, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceMul]
theorem rcd_num (o : List UInt8) (k a b : UInt64) : Change.rcd o k a b = o ++ (num 4 a.toNat ++ num 4 b.toNat ++ num 4 0 ++ num 4 k.toNat) := by simp [Change.rcd, w4_num]
/-! ## Loops that put bytes -/
theorem loop {f : Nat → UInt64 → List UInt8 → List UInt8} {h : UInt64 → List UInt8} (z : ∀ i o, f 0 i o = o) (s : ∀ n i o, f (n + 1) i o = f n (i + 1) (o ++ h i)) :
    ∀ n i o, f n i o = o ++ (List.range n).flatMap fun j => h (i + .ofNat j)
  | 0, i, o => by simp [z]
  | n + 1, i, o => by
    rw [s, loop z s n, List.range_succ_eq_map, List.flatMap_cons, List.append_assoc, List.flatMap_map]; congr 2
    · simp
    · congr 1; funext j; show h _ = h _; congr 1; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.1; simp; omega
theorem flat_one (f : Nat → UInt8) (l : List Nat) : (l.flatMap fun j => [f j]) = l.map f := by induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
/-- a list given by its bytes -/
theorem by_bytes {k : Nat} {f : Nat → UInt8} {b : List UInt8} (l : b.length = k) (h : ∀ j < k, f j = b.getD j 0) : (List.range k).map f = b := by
  apply List.ext_getElem (by simp [l]); intro j h1 h2; simp at h1; simp [h j h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem at_byte {x l : List UInt8} {p : UInt64} (h : At x p.toNat l) (hx : x.length < 2 ^ 42) (i : UInt64) (hi : i.toNat < l.length) : (rd x (p + i)).toUInt8 = l.getD i.toNat 0 := by
  rw [Fat.At.byte h hx i hi]; simp
theorem copy_eq {x : List UInt8} (hx : x.length < 2 ^ 42) (n : Nat) : ∀ (p e : UInt64) (l o : List UInt8), At x p.toNat l → e.toNat = p.toNat + l.length → l.length ≤ n → Change.copy n x p e o = o ++ l := by
  induction n with
  | zero =>
    intro p e l o a b c; have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [Change.copy]
  | succ n ih =>
    intro p e l o a b c; have := a.1; unfold Change.copy
    cases l with
    | nil => rw [if_neg (by rw [Fat.lt']; simp at b; omega)]; simp
    | cons y l =>
      rw [if_pos (by rw [Fat.lt']; simp at b; omega)]
      have p1 : (p + 1).toNat = p.toNat + 1 := by rw [Fat.ad _ _ (by simp at this ⊢; omega)]; rfl
      have q := at_byte a hx 0 (by simp); rw [UInt64.add_zero] at q
      have s := a.sub 1 l.length (by simp; omega)
      rw [ih _ e l _ (by rw [p1]; simpa using s) (by rw [p1, b]; simp; omega) (by simpa using c)]
      unfold _root_.put; rw [q]; simp
/-! ## Records -/
theorem num_le {n : Nat} (a : Nat) (h : a < 256 ^ n) (l r : List UInt8) {i : Nat} (e : l.length = i) : le (l ++ num n a ++ r) i n = a := by
  subst e; rw [le_num n a _ _ fun j k => ?_, Nat.mod_eq_of_lt h]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [num_len]; exact k), ← List.getD_eq_getElem?_getD]
/-- the four numbers of a record -/
def four (a b c k : Nat) : List UInt8 := num 4 a ++ num 4 b ++ num 4 c ++ num 4 k
theorem four_len (a b c k) : (four a b c k).length = 16 := rfl
theorem four_get (a b c k : Nat) (r : List UInt8) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k < 2 ^ 32) :
    le (four a b c k ++ r) 0 4 = a ∧ le (four a b c k ++ r) 4 4 = b ∧ le (four a b c k ++ r) 8 4 = c ∧ le (four a b c k ++ r) 12 4 = k ∧ (four a b c k ++ r).drop 16 = r ∧ ¬ (four a b c k ++ r).length < 16 := by
  refine ⟨?_, ?_, ?_, ?_, List.drop_left' rfl, by simp [four_len]⟩
  · have := num_le (n := 4) a ha [] (num 4 b ++ num 4 c ++ num 4 k ++ r) rfl; simpa [four] using this
  · have := num_le (n := 4) b hb (num 4 a) (num 4 c ++ num 4 k ++ r) (i := 4) rfl; simpa [four] using this
  · have := num_le (n := 4) c hc (num 4 a ++ num 4 b) (num 4 k ++ r) (i := 8) rfl; simpa [four] using this
  · have := num_le (n := 4) k hk (num 4 a ++ num 4 b ++ num 4 c) r (i := 12) rfl; simpa [four] using this
/-! `strikes` reads the disk as it is then, `rounds` as it was before the operation. For a record of kind 6 this is the same if block `b` was not written before. It is a block of a cluster in use; so it is enough that blocks of free clusters are written before all blocks in use, and that no block in use is written twice. -/
/-- a block of a cluster that the table calls used, or free -/
def Busy (D : Disk) (s : Nat) : Prop := ∃ V c, Fat.vol (D 0) = some V ∧ Fat.ok V c ∧ Fat.after D V c ≠ 0 ∧ Fat.first V c ≤ s ∧ s < Fat.first V c + V.per
def Free (D : Disk) (s : Nat) : Prop := ∃ V c, Fat.vol (D 0) = some V ∧ Fat.ok V c ∧ Fat.after D V c = 0 ∧ Fat.first V c ≤ s ∧ s < Fat.first V c + V.per
/-- the blocks that are written, in their order -/
def written (os : List Order) : List Nat := os.filterMap fun | .write s _ => some s | .flush => none
/-- `a` may be written before `b` -/
def Before (D : Disk) (a b : Nat) : Prop := Busy D a → ¬Free D b ∧ (Busy D b → a ≠ b)
/-- the disk `E` of now, where the blocks `W` have been written -/
def Now (D E : Disk) (W : List Nat) (os : List Order) : Prop := (∀ b, Busy D b → b ∉ W → E b = D b) ∧ (∀ a ∈ W, ∀ b ∈ written os, Before D a b) ∧ (written os).Pairwise (Before D)
theorem written_append (a b : List Order) : written (a ++ b) = written a ++ written b := List.filterMap_append ..
theorem done_other (os : List Order) : ∀ {D : Disk} {b : Nat}, b ∉ written os → done D os b = D b := by
  induction os with
  | nil => intro D b _; rfl
  | cons o a ih =>
    intro D b h; cases o with
    | write s x => simp only [written, List.filterMap_cons, List.mem_cons, not_or] at h; rw [done, ih h.2, set, if_neg h.1]
    | flush => exact ih (by simpa [written] using h)
theorem Now.next {D E : Disk} {W os os'} (h : Now D E W (os ++ os')) : Now D E W os ∧ Now D (done E os) (W ++ written os) os' := by
  obtain ⟨a, b, c⟩ := h; rw [written_append] at b c; obtain ⟨c1, c2, c3⟩ := List.pairwise_append.1 c
  refine ⟨⟨a, fun x m y m' => b x m y (List.mem_append_left _ m'), c1⟩, fun x m n => ?_, fun x m y m' => ?_, c2⟩
  · rw [List.mem_append, not_or] at n; rw [done_other _ n.2]; exact a x m n.1
  · rcases List.mem_append.1 m with m | m
    · exact b x m y (List.mem_append_right _ m')
    · exact c3 x m y m'
/-- the bytes `r` are records that say these orders, whatever follows -/
def Tells (D : Disk) (data : List UInt8) (r : List UInt8) (os : List Order) : Prop :=
  (∀ n t, r.length ≤ n → obey D data n (r ++ t) = (obey D data (n - os.length) t).map fun (l, os', e) => (l, os ++ os', e)) ∧
  ∀ E W, Now D E W os → ∀ n t, r.length ≤ n → act E data n (r ++ t) = ((act (done E os) data (n - os.length) t).1, os ++ (act (done E os) data (n - os.length) t).2.1, (act (done E os) data (n - os.length) t).2.2)
variable {D : Disk} {data : List UInt8}
theorem Tells.nil : Tells D data [] [] := ⟨fun n t _ => by simp, fun E W _ n t _ => rfl⟩
theorem Tells.append {r r' os os'} (a : Tells D data r os) (b : Tells D data r' os') (z : os.length ≤ r.length) : Tells D data (r ++ r') (os ++ os') := by
  refine ⟨?_, fun E W h n t l => ?_⟩
  rotate_left
  · rw [List.length_append] at l; obtain ⟨h1, h2⟩ := h.next
    rw [List.append_assoc, a.2 E W h1 n _ (by omega), b.2 _ _ h2 _ t (by omega), done_append]; simp only [List.length_append, Nat.sub_sub, List.append_assoc]
  replace a := a.1; replace b := b.1; intro n t h
  rw [List.length_append] at h
  rw [List.append_assoc, a n _ (by omega), b _ t (by omega), Option.map_map]; simp only [List.length_append, Nat.sub_sub]
  congr 1; funext ⟨_, _, _⟩; simp
theorem tells_some {r : List UInt8} {o : Order} (l : 0 < r.length) (h : ∀ t, record D data (r ++ t) = some (.order o, t)) (h' : ∀ E W, Now D E W [o] → ∀ t, record E data (r ++ t) = some (.order o, t)) : Tells D data r [o] := by
  refine ⟨?_, fun E W hE n t k => ?_⟩
  rotate_left
  · cases n with
    | zero => omega
    | succ n =>
      cases e : r ++ t with
      | nil => rw [List.append_eq_nil_iff] at e; rw [e.1] at l; simp at l
      | cons y ys => rw [act, ← e, h' E W hE]; · rfl
                     · simp
  intro n t k
  cases n with
  | zero => omega
  | succ n =>
    cases e : r ++ t with
    | nil => rw [List.append_eq_nil_iff] at e; rw [e.1] at l; simp at l
    | cons y ys => rw [obey, ← e, h]; · rfl
                   · simp
theorem tells_one {r : List UInt8} {o : Order} (l : 0 < r.length) (h : ∀ (D : Disk) t, record D data (r ++ t) = some (.order o, t)) : Tells D data r [o] := tells_some l (h D) fun E _ _ => h E
theorem tells_write {s : Nat} {b : List UInt8} (hs : s < 2 ^ 32) (h : b.length = 512) : Tells D data (four s 0 0 2 ++ b) [.write s b] := tells_one (by simp only [List.length_append, four_len]; omega) fun _ t => by
  obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get s 0 0 2 (b ++ t) hs (by decide) (by decide) (by decide)
  have n : ¬ (b ++ t).length < 512 := by simp [h]
  rw [List.append_assoc]; simp only [record, a6, if_false, a4, a1, a5, n, List.take_left' h, List.drop_left' h]
theorem tells_flush : Tells D data (four 0 0 0 4) [.flush] := tells_one (by simp [four_len]) fun _ t => by
  obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get 0 0 0 4 t (by decide) (by decide) (by decide) (by decide)
  simp only [record, a6, if_false, a4, a5]
theorem tells_text {s b : Nat} (hs : s < 2 ^ 32) (hb : b < 2 ^ 32) : Tells D data (four s b 0 3) [.write s (cutTo 512 (data.drop b))] := tells_one (by simp [four_len]) fun _ t => by
  obtain ⟨a1, a2, _, a4, a5, a6⟩ := four_get s b 0 3 t hs hb (by decide) (by decide)
  simp only [record, a6, if_false, a4, a1, a2, a5]
/-- `b` is in use, and it is `s` itself or `s` is free -/
theorem tells_both {s b c : Nat} (hs : s < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (use : Busy D b) (or : b = s ∨ Free D s) : Tells D data (four s b c 6) [.write s (cutTo 512 ((D b).take c ++ data))] := by
  have g : ∀ (E : Disk) t, record E data (four s b c 6 ++ t) = some (.order (.write s (cutTo 512 ((E b).take c ++ data))), t) := fun E t => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := four_get s b c 6 t hs hb hc (by decide)
    simp only [record, a6, if_false, a4, a1, a2, a3, a5]
  refine tells_some (by simp [four_len]) (g D) fun E W h t => ?_
  rw [g, h.1 b use fun m => ?_]
  have := h.2.1 b m s (by simp [written]) use
  rcases or with e | f
  · subst e; exact this.2 use rfl
  · exact this.1 f
/-- the writes of a group -/
def wr (g : Writes) : List Order := g.map fun (s, b) => .write s b
/-- `o'` is `o` and then records that say these orders -/
def Says (D : Disk) (data o o' : List UInt8) (os : List Order) : Prop := ∃ r, o' = o ++ r ∧ Tells D data r os ∧ os.length ≤ r.length
theorem Says.refl (o) : Says D data o o [] := ⟨[], by simp, .nil, by simp⟩
theorem Says.trans {o o' o'' os os'} (a : Says D data o o' os) (b : Says D data o' o'' os') : Says D data o o'' (os ++ os') := by
  obtain ⟨r, rfl, a1, a2⟩ := a; obtain ⟨r', rfl, b1, b2⟩ := b
  exact ⟨r ++ r', by simp, a1.append b1 a2, by simp only [List.length_append]; omega⟩
theorem Says.write {o : List UInt8} {s : Nat} {b : List UInt8} (hs : s < 2 ^ 32) (h : b.length = 512) : Says D data o (o ++ (four s 0 0 2 ++ b)) [.write s b] := ⟨_, rfl, tells_write hs h, by simp only [List.length_append, four_len]; simp; omega⟩
theorem Says.flush (o : List UInt8) : Says D data o (Change.rcd o 4 0 0) [.flush] := ⟨_, by rw [rcd_num]; rfl, tells_flush, by decide⟩
/-- An answer of the last round: no state, records, and the end. -/
theorem fin_obeys {m : List UInt8 → List UInt8} {x r : List UInt8} {os : List Order} (h : m x = num 4 0 ++ r ++ four 0 0 0 5) (t : Tells D data r os) (z : os.length ≤ r.length) : le (m x) 0 4 = 0 ∧ obey D data (m x).length ((m x).drop 4) = some ([], os, some 0) := by
  have l0 : le (m x) 0 4 = 0 := by rw [h]; have := num_le (n := 4) 0 (by decide) [] (r ++ four 0 0 0 5) rfl; simpa using this
  have dr : (m x).drop 4 = r ++ four 0 0 0 5 := by rw [h, List.append_assoc]; exact List.drop_left' rfl
  have ln : (m x).length = 4 + r.length + 16 := by rw [h]; simp only [List.length_append, four_len, num_len]
  have e : obey D data (m x).length (r ++ four 0 0 0 5) = some ([], os, some 0) := by
    rw [t.1 _ _ (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, (m x).length - os.length = n + 1 := ⟨(m x).length - os.length - 1, by omega⟩
    rw [hn]; obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get 0 0 0 5 [] (by decide) (by decide) (by decide) (by decide)
    simp only [List.append_nil] at *
    have rc : record D data (four 0 0 0 5) = some (.stop 0, []) := by simp only [record, a6, if_false, a4, a1, a5]
    have : obey D data (n + 1) (four 0 0 0 5) = some ([], [], some 0) := by
      cases e : four 0 0 0 5 with
      | nil => have := congrArg List.length e; simp [four_len] at this
      | cons y ys => rw [obey, ← e, rc]; · rfl
                     · simp
    rw [this]; simp
  rw [dr]; exact ⟨l0, e⟩
/-- the same for one who carries out each record at once -/
theorem fin_acts {m : List UInt8 → List UInt8} {x r : List UInt8} {os : List Order} (h : m x = num 4 0 ++ r ++ four 0 0 0 5) (t : Tells D data r os) (z : os.length ≤ r.length) (now : (written os).Pairwise (Before D)) : act D data (m x).length ((m x).drop 4) = ([], os, .over 0) := by
  have dr : (m x).drop 4 = r ++ four 0 0 0 5 := by rw [h, List.append_assoc]; exact List.drop_left' rfl
  have ln : (m x).length = 4 + r.length + 16 := by rw [h]; simp only [List.length_append, four_len, num_len]
  rw [dr, t.2 D [] ⟨fun _ _ _ => rfl, by simp, now⟩ _ _ (by omega)]
  obtain ⟨n, hn⟩ : ∃ n, (m x).length - os.length = n + 1 := ⟨(m x).length - os.length - 1, by omega⟩
  rw [hn]; generalize done D os = E; obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get 0 0 0 5 [] (by decide) (by decide) (by decide) (by decide)
  simp only [List.append_nil] at *
  have rc : record E data (four 0 0 0 5) = some (.stop 0, []) := by simp only [record, a6, if_false, a4, a1, a5]
  have : act E data (n + 1) (four 0 0 0 5) = ([], [], .over 0) := by
    cases e : four 0 0 0 5 with
    | nil => have := congrArg List.length e; simp [four_len] at this
    | cons y ys => rw [act, ← e, rc]; simp
  rw [this]; simp
theorem tells_fin {m : List UInt8 → List UInt8} {x r : List UInt8} {os : List Order} {k : Nat} (h : m x = num 4 0 ++ r ++ four 0 0 0 5) (t : Tells D data r os) (z : os.length ≤ r.length) : rounds m D data (k + 1) x = some (.ok os) := by
  obtain ⟨l0, e⟩ := fin_obeys h t z; unfold rounds; dsimp only; rw [l0, Nat.add_zero, e]
theorem Says.fin {m : List UInt8 → List UInt8} {x o : List UInt8} {os : List Order} {k : Nat} (h : m x = Change.fin o) (t : Says D data (Change.w4 [] 0) o os) : rounds m D data (k + 1) x = some (.ok os) := by
  obtain ⟨r, rfl, a, b⟩ := t; exact tells_fin (by rw [h]; unfold Change.fin; rw [rcd_num, w4_num]; simp [four]) a b
end Files
