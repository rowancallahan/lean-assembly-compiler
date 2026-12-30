-- SPDX-License-Identifier: GPL-2.0-only
import NanoTree
/-! # nano = Lean, 20: the names, and all rounds up to the path -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-! ## A name that can be typed -/
def okc (b : UInt8) : Bool := decide (32 < b ∧ b < 127 ∧ b ≠ 92 ∧ b ≠ 46 ∧ ¬(97 ≤ b ∧ b ≤ 122))
def goodL : List UInt8 → Bool → Bool
  | [], _ => true
  | a :: l, w => if a = 32 then goodL l true else !w && okc a && goodL l false
theorem goodL_true (l : List UInt8) : goodL l true = l.all (· == 32) := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold goodL; by_cases h : a = 32 <;> simp [h, ih]
theorem drop_nil (p : UInt8 → Bool) (l : List UInt8) : l.dropWhile p = [] ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a = true <;> simp [h, ih]
theorem trim_cons (a : UInt8) (l : List UInt8) : Dir.trim (a :: l) = if l.all (· == 32) then (if a = 32 then [] else [a]) else a :: Dir.trim l := by
  unfold Dir.trim; rw [List.reverse_cons]
  by_cases h : l.all (· == 32) = true
  · rw [if_pos h, List.dropWhile_append, List.isEmpty_iff.2 (by rw [drop_nil]; simpa using h)]; by_cases q : a = 32 <;> simp [q]
  · rw [if_neg h, List.dropWhile_append, if_neg]
    · simp
    · rw [List.isEmpty_iff, drop_nil]; simpa using h
theorem goodL_false (l : List UInt8) : goodL l false = (Dir.trim l).all okc := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim_cons]; unfold goodL; by_cases h : a = 32
    · subst h; rw [if_pos rfl, goodL_true]; by_cases q : l.all (· == 32) = true
      · rw [if_pos q, if_pos rfl, q]; rfl
      · rw [if_neg q, List.all_cons, show okc 32 = false by decide, Bool.false_and]; simpa using q
    · rw [if_neg h, ih]; by_cases q : l.all (· == 32) = true
      · have t : Dir.trim l = [] := by unfold Dir.trim; rw [(drop_nil _ _).2 (by simpa using q)]; rfl
        rw [if_pos q, if_neg h, t]; simp
      · rw [if_neg q]; simp
theorem good_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p w : UInt64) (l : List UInt8), l.length = m → At x p.toNat l → w = 0 ∨ w = 1 → (Change.good m x p w = 1 ↔ goodL l (w == 1) = true) := by
  induction m with
  | zero => intro p w l h _ _; rw [List.eq_nil_of_length_eq_zero h]; simp [Change.good, goodL]
  | succ m ih =>
    intro p w l h a hw; obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at h)
    have a1 := a.1; rw [List.length_cons] at a1 h
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have q := Fat.At.byte a hx 0 (by simp); rw [UInt64.add_zero] at q; have q : rd x p = c.toUInt64 := q
    have s := a.sub 1 l.length (by simp; omega); rw [← p1] at s; have s : At x (p + 1).toNat l := by simpa using s
    unfold Change.good goodL; dsimp only; rw [q, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, byte_is]
    by_cases e : c = 32
    · simp only [e, decide_true, if_true]; exact ih _ 1 l (by omega) s (.inr rfl)
    · simp only [e, decide_false, Bool.false_eq_true, if_false]
      rcases hw with rfl | rfl
      · have i := ih (p + 1) 0 l (by omega) s (.inl rfl)
        have o : (((32 : UInt8).toUInt64 < c.toUInt64 && c.toUInt64 < 127 && c.toUInt64 != 92 && c.toUInt64 != 46 && (c.toUInt64 < 97 || 122 < c.toUInt64)) : Bool) = okc c := by
          unfold okc; rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, u64_nat, UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_toUInt64, UInt8.reduceToNat, UInt64.reduceToNat]; omega
        rw [if_neg (by decide), show ((0 : UInt64) == 1) = false from rfl, Bool.not_false, Bool.true_and, o]
        cases okc c
        · simp
        · simpa using i
      · simp
theorem fine_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p e : UInt64) (l : List Name), l.length ≤ m → (∀ a ∈ l, a.length = 11) → At x p.toNat l.flatten → e.toNat = p.toNat + 11 * l.length → Change.fine m x p e ≠ 0 → l.all fineB = true := by
  induction m with
  | zero => intro p e l h _ _ _ _; rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]; rfl
  | succ m ih =>
    intro p e l h n11 a he hf; cases l with
    | nil => rfl
    | cons c l =>
      have cl := n11 c (by simp); have a1 := a.1
      rw [List.flatten_cons, List.length_append, cl] at a1; rw [List.length_cons] at h he
      have p11 : (p + 11).toNat = p.toNat + 11 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have p8 : (p + 8).toNat = p.toNat + 8 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have s := a.sub 11 l.flatten.length (by simp [cl]); rw [← p11, List.flatten_cons, List.drop_left' cl, List.take_length] at s
      have t := a.sub 0 11 (by simp [cl]); rw [List.drop_zero, List.flatten_cons, List.take_left' cl, Nat.add_zero] at t
      have t1 := t.sub 0 8 (by omega); have t2 := t.sub 8 3 (by omega); rw [← p8] at t2
      rw [List.drop_zero, Nat.add_zero] at t1; rw [show (c.drop 8).take 3 = c.drop 8 by rw [List.take_of_length_le (by simp; omega)]] at t2
      have q := Fat.At.byte t hx 0 (by rw [cl]; decide); rw [UInt64.add_zero] at q
      have g1 := good_eq hx 8 p 0 (c.take 8) (by simp; omega) t1 (.inl rfl)
      have g2 := good_eq hx 3 (p + 8) 0 (c.drop 8) (by simp; omega) t2 (.inl rfl)
      rw [show ((0 : UInt64) == 1) = false from rfl, goodL_false] at g1 g2
      unfold Change.fine at hf; rw [if_pos (by rw [Fat.lt']; omega)] at hf
      split at hf
      · exact absurd rfl hf
      rename_i h32; split at hf
      · rename_i gg; simp only [Bool.and_eq_true, beq_iff_eq, g1, g2] at gg
        rw [List.all_cons, ih (p + 11) e l (by omega) (fun a m => n11 a (by simp [m])) s (by omega) hf, Bool.and_true]
        unfold fineB; dsimp only
        simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨cl, ?_, gg.1, gg.2⟩
        obtain ⟨y, c, rfl⟩ := List.exists_cons_of_ne_nil (l := c) (by rintro rfl; simp at cl)
        intro z; have z : y = 32 := by simpa using z
        rw [q, z] at h32; exact h32 rfl
      · exact absurd rfl hf
/-! ## All rounds up to the path -/
/-- the disk is sound, the names can be typed, and with this buffer the way through the path begins -/
structure Walked (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (d : Buf) : Prop where
  ex : ∃ N list marks rest, St x N op.names list marks (tabOf D V) rest ∧ Const n D V op N
  small : x.length < 2 ^ 21
  sound : sound n D V = true
  path : op.path ≠ []
  fine : op.path.all fineB = true ∧ op.typed = true ∧ ∀ p q, op = .rename p q → fineB (q.getLastD []) = true
  long : d.length = 64 + V.top
  nums : Const n D V op (nb d)
  next : Change.m x = Change.look x (Change.tAB x) 0 (Change.g x 10) d
theorem names_flat (h : Sent n op) : ∃ l : List Name, op.names = l.flatten ∧ (∀ a ∈ l, a.length = 11) ∧ l.length ≤ 256 ∧ (l.all fineB = true → op.path.all fineB = true ∧ op.typed = true ∧ ∀ p q, op = .rename p q → fineB (q.getLastD []) = true) := by
  have few := h.few
  cases op with
  | rename p q =>
    obtain ⟨o1, o2, o3⟩ := h.other p q rfl
    refine ⟨p ++ [q.getLastD []], by simp [Op.names, Op.path, Op.extra], fun a m => ?_, by simp [Op.path] at few ⊢; omega, fun f => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact h.names a m
      · rw [List.mem_singleton.1 m]; exact o3
    · rw [List.all_append, Bool.and_eq_true] at f; have f2 : fineB (q.getLastD []) = true := by simpa using f.2
      refine ⟨f.1, ?_, fun p' q' e => by cases e; exact f2⟩
      show q.all fineB = true
      have e : q = q.dropLast ++ [q.getLastD []] := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast o2]; exact (List.dropLast_concat_getLast o2).symm
      rw [e, ← o1, List.all_append, Bool.and_eq_true]; refine ⟨List.all_eq_true.2 fun a m => List.all_eq_true.1 f.1 a (List.dropLast_subset p m), by simpa using f2⟩
  | _ => exact ⟨_, by simp [Op.names, Op.extra], h.names, by omega, fun f => ⟨f, rfl, nofun⟩⟩
theorem Bad.plan (m : Nat) {b : Buf} (h : Bad b) (x f k) : Change.plan m x f k b = b := by
  cases m with
  | zero => rfl
  | succ m => unfold Change.plan; rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq (a := bget b 40), u64_nat (bget b 40)]; exact .inr h.1)]
/-- a damaged disk is refused -/
theorem Bad.tree {b : Buf} (h : Bad b) (x f) : Change.tree x f b = Change.stop 1 := by
  have h' := h.set (i := 0) (by decide) (by decide) 3
  unfold Change.tree; rw [h'.plan]; dsimp only; rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact h'.1)]
theorem Base.after (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N) {d : Buf}
    (h : sound n D V = true ∧ op.path ≠ [] ∧ Change.fine 256 x 256 (Change.bat x) ≠ 0 ∧ d.length = 64 + V.top ∧ Const n D V op (nb d) ∧ Change.m x = Change.look x (Change.tAB x) 0 (Change.g x 10) d) : Walked x n D V op d := by
  obtain ⟨a, b, c, d, e, f⟩ := h; obtain ⟨l, l1, l2, l3, l4⟩ := names_flat B.sent
  have hx' : x.length < 2 ^ 42 := by omega
  refine ⟨⟨N, list, marks, rest, S, cN⟩, hx, a, b, l4 (fine_eq hx' 256 256 (Change.bat x) l l3 l2 ?_ ?_ c), d, e, f⟩
  · rw [← l1]; exact S.at_names
  · rw [(S.places hx').2.1, l1, Fat.flat_len l l2]; rfl
attribute [local irreducible] Change.look Change.plan Change.load Change.out Change.fine Change.tAB Change.seen Change.tree Change.dir Change.nums
theorem code_no {k : Nat} (h : nr x 0 = k) (w : UInt64) (hw : w.toNat ≠ k) : ¬ (Change.g x 0 == w) = true := by rw [beq_iff_eq, u64_nat]; intro e; exact hw (e.symm.trans h)
theorem code_yes {k : Nat} (h : nr x 0 = k) (w : UInt64) (hw : w.toNat = k) : (Change.g x 0 == w) = true := by rw [beq_iff_eq, u64_nat, hw]; exact h
theorem spread_len (f : Nat → Nat) (k : Nat) (t : List Nat) : (t.flatMap fun a => List.range' (f a) k).length = t.length * k := by
  induction t with
  | nil => simp
  | cons a t ih => rw [List.flatMap_cons, List.length_append, ih, List.length_range', List.length_cons, Nat.succ_mul]; omega
/-- the clusters of the list lie behind the table -/
theorem St.came (hD : Full D) {N : Nat → Nat} {names : List UInt8} {list : List Nat} {marks tab : List UInt8} (S : St x N names list marks tab ((list.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D)) (hx' : x.length < 2 ^ 42) (few : list.length ≤ 1024) : Came x D V list := by
  refine ⟨(S.nr hx' (i := 15) (by decide)).trans S.listed.symm, by omega, fun i hi => ?_, fun i hi => ?_⟩
  · rw [S.listed_get hx' hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · have A := S.at_rest; rw [← (S.places hx').2.2.2.2] at A
    have g : ∀ (l : List Nat) (i : Nat), i < l.length → ∀ p, At x p ((l.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D) → At x (p + i * (512 * V.per)) ((List.range' (first V (low31 (l.getD i 0))) V.per).flatMap D) := by
      intro l; induction l with
      | nil => intro i h; simp at h
      | cons a l ih =>
        intro i h p A; rw [List.flatMap_cons, List.flatMap_append] at A
        have fl : ((List.range' (first V (low31 a)) V.per).flatMap D).length = 512 * V.per := by rw [flat_len hD, List.length_range', Nat.mul_comm]
        cases i with
        | zero => have := A.sub 0 (512 * V.per) (by rw [List.length_append]; omega); rw [List.drop_zero, List.take_left' fl] at this; simpa using this
        | succ i =>
          have := A.sub (512 * V.per) ((l.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D).length (by rw [List.length_append]; omega)
          rw [List.drop_left' fl, List.take_length] at this
          have := ih i (by simpa using h) _ this; rw [Nat.succ_mul, Nat.add_comm (i * _), ← Nat.add_assoc]; exact this
    exact g list i hi _ A
/-- phase 3: the clusters that were read are looked at -/
theorem trees_next (B : Base n D V op) (T : Trees x n D V op) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some (.ok r)) :
    (∃ x', Trees x' n D V op ∧ rounds Change.m D data k x' = some (.ok r)) ∨ ∃ d, Walked x n D V op d := by
  obtain ⟨N, list, marks, L, o, G, Z, Q, S, N0, cN, ne, few, W, e⟩ := T.ex
  have per := B.per; have pos := B.fits.per; have tp := B.checked.top
  have ll : list.length ≤ 512 := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) few
  have ml : marks.length = V.top := by have := S.marked; rw [N0, if_neg (by decide), cN.val.2.2.2.2.2.2.2.2.1] at this; exact this
  have rl : ((list.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D).length = list.length * V.per * 512 := by
    rw [flat_len B.full, spread_len, Nat.mul_comm]
  have rl' := Nat.mul_le_mul_right 512 few
  have hx := S.short B (by omega) (by omega) (by rw [rl]; exact Nat.le_trans rl' (by decide))
  have hx' : x.length < 2 ^ 42 := by omega
  have Vw := B.view S hx cN
  have r0 : nr x 0 = 3 := (S.nr hx' (i := 0) (by decide)).trans N0
  have m3 : Change.m x = Change.tree x (Change.tAB x) (Change.seen 512 x (Change.tAB x) 0 (512 * Change.g x 4) (Change.load x)) := by
    unfold Change.m; dsimp only; rw [if_neg (code_no r0 0 (by decide)), if_neg (code_no r0 1 (by decide)), if_neg (code_no r0 2 (by decide)), if_pos (code_yes r0 3 rfl)]
  have C := S.came B.full hx' (by omega)
  obtain ⟨q1, q2, _⟩ := load_eq S hx' (by rw [N0]; decide) (by rw [cN.val.2.2.2.2.2.2.2.2.1]; exact tp)
  rw [cN.val.2.2.2.2.2.2.2.2.1] at q1
  rcases seen_walk Vw per C 512 0 list _ _ _ _ _ _ (by simp) (by simp) ll W e with a | ⟨⟨L', o', Z', Q', W', w'⟩, E1⟩
  · exact absurd h' (stop_not (m3.trans (a.tree _ _)) (by decide))
  · have fx : ∀ i ∈ fixed, i ∉ [13, 43] ∧ i < 64 := by decide
    have s2 : Const n D V op (nb (Change.seen 512 x (Change.tAB x) 0 (512 * Change.g x 4) (Change.load x))) := fun i hi => by rw [E1.2 i (fx i hi).2 (fx i hi).1, q2 i (fx i hi).2]; exact cN i hi
    rcases tree_next B S hx cN W' w' (E1.1.trans q1) s2 m3 h' with a | ⟨a, b, c, d, d1, d2, d3⟩
    · exact .inl a
    · exact .inr ⟨d, B.after S hx cN ⟨a, b, c, d1, d2, d3⟩⟩
/-- phase 2: the root is the first directory to look at -/
theorem first_tree (B : Base n D V op) (S : St x (second n D V op) op.names [] [] (tabOf D V) []) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some (.ok r)) :
    (∃ x', Trees x' n D V op ∧ rounds Change.m D data k x' = some (.ok r)) ∨ ∃ d, Walked x n D V op d := by
  have tp := B.checked.top
  have hx := S.short B (by simp) (by simp) (by simp)
  have hx' : x.length < 2 ^ 42 := by omega
  have cN : Const n D V op (second n D V op) := .ref
  have Vw := B.view S hx cN
  have r0 : nr x 0 = 2 := S.nr hx' (i := 0) (by decide)
  have m2 : Change.m x = Change.tree x (Change.tAB x) (Change.dir (Change.g x 10) (bset (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) 43 65536)) := by
    unfold Change.m; dsimp only; rw [if_neg (code_no r0 0 (by decide)), if_neg (code_no r0 1 (by decide)), if_pos (code_yes r0 2 rfl)]
  have g9 : (Change.g x 9).toNat = V.top := Vw.below
  have g10 : (Change.g x 10).toNat = V.root := S.nr hx' (i := 10) (by decide)
  have ze := zeros_eq 65536 (Change.g x 9) (Change.nums 64 x 0 bnew) (by omega)
  have nl := nums_len x
  have wo := zero_words Vw
  generalize hb : bset (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) 43 65536 = b at m2
  have bl : b.length = 64 + V.top := by rw [← hb, set_len, ze, List.length_append, nl, List.length_replicate, g9]
  have bn : ∀ i < 64, i ≠ 43 → nb b i = second n D V op i := fun i hi h => by
    have e1 : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat']; omega
    rw [← hb, nb_other _ (by simpa using h), ze, nb_nums _ _ _ hi, S.nr hx' (by rw [e1]; exact hi), e1]
  have b43 : nb b 43 = 65536 := by rw [← hb]; exact num_set _ 43 _ (by rw [ze, List.length_append, nl]; simp only [UInt64.reduceToNat]; omega)
  have K : Marks V b fun _ => 0 := ⟨by omega, fun c hc => by rw [← hb, nb_other _ (by simp only [UInt64.reduceToNat]; omega)]; exact wo.word c hc⟩
  have cb : ∀ i ∈ fixed, i ≠ 43 ∧ i < 64 := by decide
  rcases dir_marks tp (c := Change.g x 10) K (bn 9 (by decide) (by decide)) with a | ⟨o1, _, o3, o4, o5⟩
  · exact absurd h' (stop_not (m2.trans (a.tree _ _)) (by decide))
  generalize Change.dir (Change.g x 10) b = d at m2 o3 o4 o5
  have dn : ∀ i < 64, i ≠ 43 → nb d i = second n D V op i := fun i hi h => by rw [o4.2 i hi (by simpa using h), bn i hi h]
  rw [g10] at o1 o3 o5
  have W : Walk D V d [] none [] [V.root] [V.root] := by
    refine ⟨⟨o3.long, fun c hc => by rw [o3.mark c hc]; simp [used]⟩, dn 9 (by decide) (by decide), dn 4 (by decide) (by decide), by simp [used], by simpa [used] using o1, by simp [found, heads], fun k' l' K => ⟨k', l', K, by simp⟩, ?_, by simp, nofun, .inl ⟨rfl, dn 12 (by decide) (by decide)⟩, ?_⟩
    · intro c m; rw [List.mem_singleton.1 m, o5]; omega
    · rw [dn 12 (by decide) (by decide), dn 14 (by decide) (by decide), dn 13 (by decide) (by decide), o5]
      exact ⟨by show (0:Nat) ≤ _; omega, by show (0:Nat) ≤ _; omega, by omega, by show (0:Nat) ≤ _; omega⟩
  rcases tree_next B S hx cN W rfl (o4.1.trans bl) (fun i hi => dn i (cb i hi).2 (cb i hi).1) m2 h' with a | ⟨a, b, c, d, d1, d2, d3⟩
  · exact .inl a
  · exact .inr ⟨d, B.after S hx cN ⟨a, b, c, d1, d2, d3⟩⟩
/-- **Part 2: if the program gives orders, the disk is sound**, the names can be typed, and one of the rounds begins the path -/
theorem to_path (B : Base n D V op) (S : St x (second n D V op) op.names [] [] (tabOf D V) []) {k : Nat} {r} (h' : rounds Change.m D data k x = some (.ok r)) :
    ∃ x' d k', Walked x' n D V op d ∧ rounds Change.m D data (k' + 1) x' = some (.ok r) := by
  have go : ∀ (k : Nat) (x : List UInt8), Trees x n D V op → rounds Change.m D data k x = some (.ok r) → ∃ x' d k', Walked x' n D V op d ∧ rounds Change.m D data (k' + 1) x' = some (.ok r) := by
    intro k; induction k with
    | zero => intro x _ h; simp [rounds] at h
    | succ k ih =>
      intro x T h; rcases trees_next B T h with ⟨x', a, b⟩ | ⟨d, a⟩
      · exact ih x' a b
      · exact ⟨x, d, k, a, h⟩
  cases k with
  | zero => simp [rounds] at h'
  | succ k => rcases first_tree B S h' with ⟨x', a, b⟩ | ⟨d, a⟩
              · exact go k x' a b
              · exact ⟨x, d, k, a, h'⟩
end Files
