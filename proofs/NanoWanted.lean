-- SPDX-License-Identifier: GPL-2.0-only
import ProgramWanted
import Wanted
import NanoBoot
import Path
/-! # nano = Lean: files/nano/wanted.lean says what spec/Wanted.lean says -/
namespace Files
/-- the byte for each command -/
def Cmd.byte : Cmd → UInt8 | save => 16 | add => 17 | rm => 18 | mv => 19 | mkdir => 20 | rmdir => 21 | touch => 22 | cp => 23
def Unclear.code : Unclear → Nat | missing => 10 | name => 11 | elsewhere => 12 | many => 13 | long => 14
/-- the input: the command, then the words, a 0 behind each -/
def lineIn (k : UInt8) (l : List _root_.Text) : List UInt8 := k :: l.flatMap (· ++ [0])
/-- the names as the output has them: how many, then they; for `mv` the new one behind them -/
def block (p : Path) (more : List UInt8) : List UInt8 := .ofNat p.length :: (p.flatten ++ more)
def answer (r : Nat) (b data : List UInt8) : List UInt8 := num 4 r ++ num 4 b.length ++ b ++ data
/-- the output for what is wanted. For `cp` the content is not in it: it is there already -/
def outOf (c : Cmd) : Except Unclear Op → List UInt8
  | .error r => answer r.code [] []
  | .ok op => match c with | .cp => answer 6 (block op.path op.extra) [] | _ => answer op.code (block op.path op.extra) op.data
/-! ## Pieces -/
section
open Path (number_eq names_count write_eq upto_eq same8)
theorem w4_eq (o : List UInt8) (a : UInt64) : Wanted.fou o a = o ++ num 4 a.toNat := by
  rw [← four_num]; simp only [Wanted.fou, _root_.put, List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
theorem no_eq (r : UInt64) : Wanted.no r = answer r.toNat [] [] := by unfold Wanted.no answer; rw [w4_eq, w4_eq]; simp
theorem copied (n : Nat) : ∀ (y l : List UInt8) (i e : UInt64) (o : List UInt8), Seg y i e l → l.length ≤ n → Wanted.cop n y i e o = o ++ l := by
  induction n with
  | zero => intro y l i e o _ h; rw [List.eq_nil_of_length_eq_zero (l := l) (by omega)]; simp [Wanted.cop]
  | succ n ih =>
    intro y l i e o h hl; unfold Wanted.cop; cases l with
    | nil => rw [if_neg h.nil]; simp
    | cons b l => obtain ⟨h1, h2, h3, _⟩ := h.cons; rw [if_pos h1, h2, ih y l _ _ _ h3 (by simpa using hl)]; simp [_root_.put]
theorem same_part (n : Nat) : ∀ (y a b : List UInt8) (d i e i' e' : UInt64), Seg y i e a → Seg y i' e' b → i' = i + d → a.length = b.length → a.length ≤ n → (Wanted.same' n y d i e == 0) = decide (a ≠ b) := by
  induction n with
  | zero => intro y a b d i e i' e' _ _ _ l hl; rw [List.eq_nil_of_length_eq_zero (l := a) (by omega), List.eq_nil_of_length_eq_zero (l := b) (by omega)]; rfl
  | succ n ih =>
    intro y a b d i e i' e' h g q l hl; unfold Wanted.same'
    cases a with
    | nil => rw [if_neg h.nil, List.eq_nil_of_length_eq_zero (l := b) (by simpa using l.symm)]; rfl
    | cons c a =>
      cases b with
      | nil => simp at l
      | cons f b =>
        obtain ⟨h1, h2, h3, _⟩ := h.cons; obtain ⟨_, g2, g3, _⟩ := g.cons
        rw [if_pos h1, h2, ← q, g2, same8]; by_cases z : c = f
        · subst z; simp only [decide_true, if_true]; rw [ih _ _ _ _ _ _ _ _ h3 g3 (by rw [q]; ac_rfl) (by simpa using l) (by simpa using hl)]; simp
        · simp [z]
/-- the content, letter by letter -/
def conv : List UInt8 → List UInt8
  | [] => []
  | b :: s => (if b = 0 then (if s = [] then 10 else 32) else b) :: conv s
theorem line_eq (n : Nat) : ∀ (x l : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → Wanted.line n x i e o = o ++ conv l := by
  induction n with
  | zero => intro x l i e o _ h; rw [List.eq_nil_of_length_eq_zero (l := l) (by omega)]; simp [Wanted.line, conv]
  | succ n ih =>
    intro x l i e o h hl; unfold Wanted.line; cases l with
    | nil => rw [if_neg h.nil]; simp [conv]
    | cons b l =>
      obtain ⟨h1, h2, h3, _⟩ := h.cons
      have q : (i + 1 == e) = decide (l = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact h3.empty_iff
      rw [if_pos h1, h2, ih x l _ _ _ h3 (by simpa using hl), show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, same8, q]
      by_cases z : b = 0
      · by_cases w : l = [] <;> simp [z, w, conv, _root_.put]
      · simp [z, conv, _root_.put]
theorem conv_word (w : List UInt8) (h : 0 ∉ w) (s : List UInt8) : conv (w ++ 0 :: s) = w ++ (if s = [] then 10 else 32) :: conv s := by
  induction w with
  | nil => simp [conv]
  | cons b w ih => rw [List.cons_append, conv, if_neg (fun e => h (by simp [e])), ih (fun m => h (by simp [m]))]; rfl
theorem conv_line : ∀ (l : List _root_.Text), (∀ w ∈ l, 0 ∉ w) → conv (l.flatMap (· ++ [0])) = lineOf l
  | [], _ => rfl
  | [w], h => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [conv_word w (h w (by simp))]; simp [conv, lineOf]
  | w :: v :: l, h => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, conv_word w (h w (by simp)), if_neg (by simp), conv_line (v :: l) fun a m => h a (.tail _ m)]
    simp [lineOf, List.intersperse]
/-! ## A path -/
/-- the names that a word means, if it means any -/
def path? (f : Bool) (t : _root_.Text) : Option Path := match Volumes.meaning 1 t with | none => none | some (_, dir, l) => if l = [] ∨ (f ∧ dir) then none else some l
theorem pathOf_eq (f : Bool) (t : _root_.Text) : pathOf f t = match path? f t with | none => .error .name | some l => if 255 < l.length then .error .long else .ok l := by
  unfold pathOf path?; cases Volumes.meaning 1 t with
  | none => rfl
  | some m => obtain ⟨_, dir, l⟩ := m; dsimp only; split <;> rfl
theorem number_word (t r : List UInt8) : Volumes.number (t ++ 0 :: r) = ((Volumes.number t).1, (Volumes.number t).2 ++ 0 :: r) := by
  by_cases c : (58 : UInt8) ∈ t
  · unfold Volumes.number Volumes.cut; dsimp only
    obtain ⟨g1, g2⟩ := Path.cut_app 58 (0 :: r) t c
    have e : ((t.dropWhile (· != 58)) ++ 0 :: r).drop 1 = (t.dropWhile (· != 58)).drop 1 ++ 0 :: r := by rw [Path.drop_cut, if_pos c]; rfl
    rw [if_pos (c := (58 : UInt8) ∈ t ++ 0 :: r) (by simp [c]), if_pos c, g1, g2, e]; simp only [Option.isSome_some, Option.getD_some, and_true]
    split <;> rfl
  · have a : Volumes.number t = (0, t) := by unfold Volumes.number Volumes.cut; dsimp only; rw [if_neg c, if_neg (by rintro ⟨_, _, _, _, y⟩; cases y)]
    rw [a]; unfold Volumes.number Volumes.cut; dsimp only; rw [if_neg]
    rintro ⟨_, _, _, y, _⟩
    have : (t ++ 0 :: r).takeWhile (· != 58) = t ++ 0 :: r.takeWhile (· != 58) := by rw [List.takeWhile_append_of_pos (fun b m => by simp only [bne_iff_ne]; rintro rfl; exact c m)]; rfl
    rw [this] at y; have := List.all_eq_true.1 y 0 (by simp); revert this; decide
variable {x : List UInt8}
theorem word_eq {i j : UInt64} {t r : List UInt8} (hx : x.length < 2 ^ 20) (hi : 1 ≤ i.toNat) (h : Seg x i j t) (h0 : Seg x j (len x) (0 :: r)) (f : Bool) :
    match path? f t with
    | none => Wanted.many x i j (if f then 1 else 0) = 0
    | some l => (Wanted.many x i j (if f then 1 else 0)).toNat = l.length ∧ 0 < l.length ∧ l.length < 2 ^ 20 ∧ (∀ b ∈ l, b.length = 11) ∧ ∀ o, Path.write (len' x) x (Wanted.beg x i j) (Wanted.til x j) o = o ++ l.flatten := by
  obtain ⟨n1, n2, n3⟩ := number_eq (h.join h0)
  rw [number_word] at n1 n2 n3; dsimp only at n1 n2 n3
  have pl := Path.number_len t; have hle := h.le
  unfold path? Volumes.meaning Wanted.many Wanted.beg; dsimp only
  generalize hN : Volumes.number t = N at *; obtain ⟨K, p⟩ := N; dsimp only at *
  generalize Path.number 4 x i 0 = k at *
  have k0 : (k == 0) = decide (K = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, n1]; rfl
  by_cases big : 1 < K
  · have g : (1 < k) := by rw [lt64, n1]; exact big
    rw [if_pos (c := _ ∨ _ ∨ _) (.inr (.inl (by rw [if_neg (by omega)]; simp; omega)))]
    simp [g]
  have W : (if K = 0 ∧ 1 = 1 then 1 else K) = 1 := by split <;> omega
  have g : ¬ (1 < k) := by rw [lt64, n1]; exact big
  have a2 : (if (k == 0) = true then i else i + 2) = i + Path.wide k := by
    rw [k0]; by_cases z : K = 0
    · have : k = 0 := UInt64.toNat_inj.1 (by rw [n1, z]; rfl)
      subst this; simp [z, Path.wide]
    · have : k = 1 := UInt64.toNat_inj.1 (by rw [n1]; show K = 1; omega)
      subst this; simp [z, Path.wide]
  rw [a2, W]; generalize i + Path.wide k = a at *
  have P := n3.front h0; have Pl := P.le
  have ap : i.toNat ≤ a.toNat := by
    have := congrArg List.length (Path.number_cut t).choose_spec.1; omega
  by_cases e : p = []
  · rw [if_pos (c := _ ∨ _ ∨ _) (.inr (.inr e))]; subst e; have : j ≤ a := by rw [UInt64.le_iff_toNat_le]; simp at Pl; omega
    simp [this]
  rw [if_neg (c := _ ∨ _ ∨ _) (by simp [e])]
  have a3 : ¬ j ≤ a := by have := P.pos e; rw [lt64] at this; rw [UInt64.le_iff_toNat_le]; omega
  rw [if_neg (c := (decide (1 < k) || decide (j ≤ a)) = true) (by simp [g, a3])]
  -- the first and the last `/`
  have last : (rd x (j - 1) == 47) = decide (p.getLast? = some 47) := by
    have := (P.of_eq (List.dropLast_concat_getLast e).symm).snoc.2.1
    rw [this, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, same8, List.getLast?_eq_some_getLast e]; simp
  have Q : Seg x (if (rd x a == 47) = true then a + 1 else a) j (if p.head? = some 47 then p.tail else p) := by
    cases p with
    | nil => exact absurd rfl e
    | cons d t =>
      obtain ⟨_, g2, g3, _⟩ := P.cons
      rw [g2, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, same8]
      by_cases y : d = 47
      · simp only [y, decide_true, if_true, List.head?_cons, List.tail_cons]; exact g3
      · simp only [y, decide_false, Bool.false_eq_true, if_false, List.head?_cons, Option.some.injEq]; exact P
  have ql : (if p.head? = some 47 then p.tail else p).length ≤ p.length := by split <;> simp
  have qz : (if p.head? = some 47 then p.tail else p) = [] → p.getLast? = some 47 := by
    cases p with
    | nil => exact absurd rfl e
    | cons d t => by_cases y : d = 47
                  · subst y; simp only [List.head?_cons, if_true, List.tail_cons]; rintro rfl; rfl
                  · simp [y]
  have q1 : a.toNat ≤ (if (rd x a == 47) = true then a + 1 else a).toNat := by
    split
    · rename_i y; rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    · exact Nat.le_refl _
  generalize (if (rd x a == 47) = true then a + 1 else a) = b at *
  generalize (if p.head? = some 47 then p.tail else p) = q at *
  have b0 : (b == 0) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; simp at q1; omega
  -- the names between b and e
  have ask : ∀ (e : UInt64) (t : _root_.Text), Seg x b e t → t ≠ [] → match Volumes.names t with
      | none => Path.names (len' x) x b e 0 = 0
      | some l => (Path.names (len' x) x b e 0).toNat = l.length ∧ 0 < l.length ∧ l.length < 2 ^ 20 ∧ (∀ b ∈ l, b.length = 11) ∧ ∀ o, Path.write (len' x) x b e o = o ++ l.flatten := by
    intro e t s ne; have sl := s.le
    have fu : t.length < len' x := by simp only [len']; omega
    have c := names_count (len' x) t x b e 0 s fu (by omega) (by simp; omega)
    cases y : Volumes.names t with
    | none => rw [y] at c; exact c
    | some l => rw [y] at c; obtain ⟨c1, c2, c3, c4⟩ := c; exact ⟨by rw [c1]; simp, c2, by omega, c4, fun o => write_eq (len' x) t l x b e o s fu (by omega) y⟩
  have j1 : (j - 1).toNat = j.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
  unfold Wanted.til; rw [last, b0]
  by_cases h3 : p.getLast? = some 47
  · rw [if_pos h3]; simp only [h3, decide_true, if_true]
    have lt : j - 1 < j := by rw [lt64, j1]; omega
    have fd : ((if f = true then (1 : UInt64) else 0) == 1 && decide (j - 1 < j)) = f := by cases f <;> simp [lt]
    rw [fd]
    by_cases h4 : q = []
    · have : j - 1 ≤ b := by have := Q.le; rw [h4] at this; rw [UInt64.le_iff_toNat_le, j1]; simp at this; omega
      simp [h4, this]
    · have Q' := (Q.of_eq (List.dropLast_concat_getLast h4).symm).snoc.2.2
      by_cases h5 : q.dropLast = []
      · have : j - 1 ≤ b := by have := Q'.le; rw [h5] at this; rw [UInt64.le_iff_toNat_le]; simp at this; omega
        simp [h5, this]
      · have : ¬ j - 1 ≤ b := by have := Q'.pos h5; rw [lt64] at this; rw [UInt64.le_iff_toNat_le]; omega
        rw [if_neg h5]; have c := ask _ _ Q' h5
        cases y : Volumes.names q.dropLast with
        | none => rw [y] at c; simp [c]
        | some l =>
          rw [y] at c; have ne : l ≠ [] := List.length_pos_iff.1 c.2.1
          cases f
          · simp only [Option.map_some, ne, Bool.false_eq_true, false_and, or_self, if_false, this, decide_false, Bool.or_false]; exact c
          · simp
  · rw [if_neg h3]; simp only [h3, decide_false, Bool.false_eq_true, if_false]
    have nl : ¬ j < j := by rw [lt64]; omega
    by_cases h4 : q = []
    · exact absurd (qz h4) h3
    · have : ¬ j ≤ b := by have := Q.pos h4; rw [lt64] at this; rw [UInt64.le_iff_toNat_le]; omega
      have c := ask _ _ Q h4
      cases y : Volumes.names q with
      | none => rw [y] at c; simp [this, nl, c]
      | some l =>
        rw [y] at c; have ne : l ≠ [] := List.length_pos_iff.1 c.2.1
        simp only [Option.map_some, ne, Bool.false_eq_true, and_false, or_self, if_false, this, nl, decide_false, Bool.or_false, Bool.and_false]; exact c
/-! ## The answers -/
theorem head_eq (r a n : UInt64) (ha : a.toNat ≤ 255) (hn : n.toNat ≤ 255) : Wanted.head r a n = num 4 r.toNat ++ num 4 (1 + 11 * a.toNat + n.toNat) ++ [.ofNat a.toNat] := by
  have e : (1 + 11 * a + n).toNat = 1 + 11 * a.toNat + n.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  unfold Wanted.head; rw [w4_eq, w4_eq, e]; simp only [_root_.put, List.nil_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.1; simp
/-- what `one` gives for a word -/
def oneOut (r : Nat) : Except Unclear Path → List UInt8 | .error u => answer u.code [] [] | .ok l => answer r (block l []) []
theorem long_iff {a : UInt64} {l : Path} (h : a.toNat = l.length) : (255 < a) ↔ 255 < l.length := by rw [lt64, h]; rfl
theorem one_eq {i j : UInt64} {t r : List UInt8} (hx : x.length < 2 ^ 20) (hi : 1 ≤ i.toNat) (h : Seg x i j t) (h0 : Seg x j (len x) (0 :: r)) (k : UInt64) (f : Bool) : Wanted.one x k (if f then 1 else 0) i j = oneOut k.toNat (pathOf f t) := by
  have w := word_eq hx hi h h0 f; rw [pathOf_eq]; unfold Wanted.one; dsimp only
  cases y : path? f t with
  | none => rw [y] at w; rw [w]; exact no_eq 11
  | some l =>
    rw [y] at w; obtain ⟨w1, w2, _, w4, w5⟩ := w; dsimp only
    generalize Wanted.many x i j (if f then 1 else 0) = a at *
    rw [if_neg (by rw [beq_iff_eq]; rintro rfl; simp at w1; omega)]
    by_cases big : 255 < l.length
    · rw [if_pos ((long_iff w1).2 big), if_pos big]; exact no_eq 14
    · rw [if_neg (fun g => big ((long_iff w1).1 g)), if_neg big, w5, head_eq _ _ _ (by omega) (by decide), w1]
      have len : l.flatten.length = 11 * l.length := Fat.flat_len l w4
      simp only [oneOut, answer, block, List.append_nil, List.length_cons, len, List.append_assoc, List.singleton_append]
      rw [show 1 + 11 * l.length + (0 : UInt64).toNat = 11 * l.length + 1 by simp; omega]
theorem flat_inj : ∀ (p q : Path), (∀ a ∈ p, a.length = 11) → (∀ a ∈ q, a.length = 11) → p.length = q.length → p.flatten = q.flatten → p = q
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: p, b :: q, hp, hq, h, e => by
    rw [List.flatten_cons, List.flatten_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hp a (by simp), hq b (by simp)])
    rw [e1, flat_inj p q (fun a m => hp a (.tail _ m)) (fun a m => hq a (.tail _ m)) (by simpa using h) e2]
theorem two_eq {i j k m : UInt64} {t u r s : List UInt8} (hx : x.length < 2 ^ 20) (hi : 1 ≤ i.toNat) (hk : 1 ≤ k.toNat) (h : Seg x i j t) (h0 : Seg x j (len x) (0 :: r)) (g : Seg x k m u) (g0 : Seg x m (len x) (0 :: s)) :
    Wanted.two x i j k m = match pathOf false t, pathOf false u with
      | .error e, _ => answer e.code [] []
      | _, .error e => answer e.code [] []
      | .ok p, .ok q => if p.dropLast = q.dropLast then answer 3 (block p (q.getLastD [])) [] else answer 12 [] [] := by
  have w := word_eq hx hi h h0 false; have z := word_eq hx hk g g0 false; rw [pathOf_eq, pathOf_eq]; unfold Wanted.two; dsimp only
  simp only [Bool.false_eq_true, if_false] at w z
  generalize Wanted.many x i j 0 = a at *; generalize Wanted.many x k m 0 = b at *
  cases y : path? false t with
  | none => rw [y] at w; rw [w]; exact no_eq 11
  | some p =>
    rw [y] at w; obtain ⟨w1, w2, _, w4, w5⟩ := w; dsimp only
    rw [if_neg (by rw [beq_iff_eq]; rintro rfl; simp at w1; omega)]
    by_cases big : 255 < p.length
    · rw [if_pos ((long_iff w1).2 big), if_pos big]; exact no_eq 14
    rw [if_neg (fun g => big ((long_iff w1).1 g)), if_neg big]
    cases y' : path? false u with
    | none => rw [y'] at z; rw [z]; exact no_eq 11
    | some q =>
      rw [y'] at z; obtain ⟨z1, z2, _, z4, z5⟩ := z; dsimp only
      rw [if_neg (by rw [beq_iff_eq]; rintro rfl; simp at z1; omega)]
      by_cases big' : 255 < q.length
      · rw [if_pos ((long_iff z1).2 big'), if_pos big']; exact no_eq 14
      rw [if_neg (fun g => big' ((long_iff z1).1 g)), if_neg big']; dsimp only
      by_cases n : p.length = q.length
      rotate_left
      · rw [if_pos (by rw [bne_iff_ne]; rintro rfl; omega), if_neg (fun e => n (by have := congrArg List.length e; simp at this; omega))]; exact no_eq 12
      have ab : a = b := UInt64.toNat_inj.1 (by omega)
      rw [if_neg (by rw [bne_iff_ne]; simp [ab]), w5, z5, List.nil_append]
      have pe : p = p.dropLast ++ [p.getLastD []] := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.length_pos_iff.1 w2)]; exact (List.dropLast_concat_getLast _).symm
      have qe : q = q.dropLast ++ [q.getLastD []] := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.length_pos_iff.1 z2)]; exact (List.dropLast_concat_getLast _).symm
      have pf : p.flatten = p.dropLast.flatten ++ p.getLastD [] := by conv => lhs; rw [pe]
                                                                      simp
      have qf : q.flatten = q.dropLast.flatten ++ q.getLastD [] := by conv => lhs; rw [qe]
                                                                      simp
      have p4 : ∀ a ∈ p.dropLast, a.length = 11 := fun a m => w4 a (List.dropLast_subset _ m)
      have q4 : ∀ a ∈ q.dropLast, a.length = 11 := fun a m => z4 a (List.dropLast_subset _ m)
      have pl : p.flatten.length = 11 * p.length := Fat.flat_len p w4
      have ql : q.flatten.length = 11 * q.length := Fat.flat_len q z4
      have pd : p.dropLast.flatten.length = 11 * (p.length - 1) := by rw [Fat.flat_len _ p4, List.length_dropLast]
      have qd : q.dropLast.flatten.length = 11 * (q.length - 1) := by rw [Fat.flat_len _ q4, List.length_dropLast]
      have d1 : (11 * a).toNat = 11 * p.length := by rw [UInt64.toNat_mul, w1]; simp only [UInt64.reduceToNat]; omega
      generalize 11 * a = d at *
      have d2 : (d + d).toNat = 22 * p.length := by rw [UInt64.toNat_add, d1]; omega
      have eleven : (11 : UInt64).toNat = 11 := rfl
      have e : (d - 11).toNat = 11 * (p.length - 1) := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [d1, eleven]; omega)), d1, eleven]; omega
      have e2 : (d + d - 11).toNat = 22 * p.length - 11 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [d2, eleven]; omega)), d2, eleven]
      have Y := Seg.all (p.flatten ++ q.flatten) (by rw [List.length_append]; omega)
      generalize hy : p.flatten ++ q.flatten = y at *
      have at' : ∀ {s f : UInt64} {b c : List UInt8}, Seg y s f (b ++ c) → ∀ m : UInt64, m.toNat = s.toNat + b.length → Seg y s m b ∧ Seg y m f c := by
        intro s f b c h m e; obtain ⟨k, k1, k2⟩ := h.append
        have : k = m := UInt64.toNat_inj.1 (by have := k1.le; omega)
        subst this; exact ⟨k1, k2⟩
      obtain ⟨P, Q⟩ := at' (Y.of_eq hy.symm) d (by rw [d1, pl]; simp)
      obtain ⟨P1, _⟩ := at' (P.of_eq pf) (d - 11) (by rw [e, pd]; simp)
      obtain ⟨Q1, Q2⟩ := at' (Q.of_eq qf) (d + d - 11) (by rw [e2, qd, d1]; omega)
      have l1 : (q.getLastD []).length = 11 := by have := congrArg List.length qf; rw [List.length_append] at this; omega
      have en : len y = d + d := UInt64.toNat_inj.1 (by have := Q2.le; rw [d2]; omega)
      rw [en] at Q2
      rw [same_part (len' y) _ _ _ d _ _ _ _ P1 Q1 (by simp) (by omega) P1.fuel]
      by_cases same : p.dropLast = q.dropLast
      · rw [if_neg (by simp [same]), if_pos same, copied _ _ _ _ _ _ P P.fuel, copied _ _ _ _ _ _ Q2 Q2.fuel, head_eq _ _ _ (by omega) (by decide), w1]
        simp only [answer, block, List.length_cons, List.length_append, l1, pl, List.append_assoc, List.singleton_append, List.append_nil]
        rw [show 1 + 11 * p.length + (11 : UInt64).toNat = 11 * p.length + 11 + 1 by simp; omega]; rfl
      · rw [if_pos (by simp only [ne_eq, decide_eq_true_eq]; exact fun e => same (flat_inj _ _ p4 q4 (by simp [n]) e)), if_neg same]; exact no_eq 12
/-- the first word, and what is behind it -/
theorem first_word {i : UInt64} {w r : List UInt8} (h : Seg x i (len x) (w ++ 0 :: r)) (hw : 0 ∉ w) : Seg x i (Path.upto (len' x) x 0 i (len x)) w ∧ Seg x (Path.upto (len' x) x 0 i (len x)) (len x) (0 :: r) ∧ Seg x (Path.upto (len' x) x 0 i (len x) + 1) (len x) r ∧ (Path.upto (len' x) x 0 i (len x) + 1).toNat = i.toNat + w.length + 1 := by
  obtain ⟨a, b⟩ := upto_eq 0 _ (len' x) x i (len x) h h.fuel
  have all : ∀ b ∈ w, (b != 0) = true := fun b m => by simp only [bne_iff_ne]; rintro rfl; exact hw m
  rw [List.takeWhile_append_of_pos all] at a; rw [List.dropWhile_append_of_pos all] at b
  simp only [List.takeWhile_cons, List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, if_false, List.append_nil] at a b
  obtain ⟨_, _, c, d⟩ := b.cons; exact ⟨a, b, c, by have := a.le; exact d.trans (by omega)⟩
theorem outs {k : Nat} (hk : k < 256) {b d : List UInt8} : rd (answer k b d) 0 = UInt64.ofNat k := by
  unfold answer num rd; simp; apply UInt64.toNat_inj.1; simp; omega
/-- **nano = Lean**: the program gives the operation that is meant, or the reason why it is unclear -/
theorem wanted_eq (old : List UInt8) (c : Cmd) (l : List _root_.Text) (hl : ∀ w ∈ l, 0 ∉ w) (hx : (lineIn c.byte l).length < 2 ^ 20) : Wanted.wanted (lineIn c.byte l) = outOf c (wanted old c l) := by
  generalize ex : lineIn c.byte l = x at *
  have A := Seg.all x (by omega); have A' := A.of_eq ex.symm; unfold lineIn at A'
  obtain ⟨_, r0, B, _⟩ := A'.cons; rw [UInt64.zero_add] at B
  unfold Wanted.wanted; dsimp only; rw [r0]
  cases l with
  | nil =>
    have : len x ≤ 1 := by have := B.le; rw [UInt64.le_iff_toNat_le]; simp at this; simp; omega
    rw [if_pos this]; cases c <;> exact no_eq 10
  | cons w l =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at B
    have w0 : 0 ∉ w := hl w (by simp)
    obtain ⟨W, W0, R, tn⟩ := first_word B w0
    rw [if_neg (by have := B.le; rw [UInt64.le_iff_toNat_le]; simp at this; simp; omega)]
    generalize Path.upto (len' x) x 0 1 (len x) = j at *
    have O := fun k f => one_eq (t := w) (r := l.flatMap (· ++ [0])) hx (by simp) W W0 k f
    have O1 := fun k => O k true; have O0 := fun k => O k false; simp only [if_true, Bool.false_eq_true, if_false] at O1 O0
    -- are there more words?
    have more : (j + 1 < len x) ↔ l ≠ [] := by
      constructor
      · rintro h rfl; exact R.nil h
      · intro h; exact R.pos (by obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp)
    have none' : (len x ≤ j + 1) ↔ l = [] := by rw [← UInt64.not_lt, more]; simp
    have saves : ∀ k : UInt64, k.toNat < 10 → (if (rd (Wanted.one x k 1 1 j) 0 == k) = true then Wanted.line (len' x) x (j + 1) (len x) (Wanted.one x k 1 1 j) else Wanted.one x k 1 1 j) =
        match pathOf true w with | .error u => answer u.code [] [] | .ok p => answer k.toNat (block p []) (lineOf l) := by
      intro k hk; rw [O1]
      cases pathOf true w with
      | error u =>
        have : u.code < 256 ∧ 10 ≤ u.code := by cases u <;> decide
        rw [if_neg]; rfl
        show ¬ (rd (answer u.code [] []) 0 == k) = true
        rw [outs this.1, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
      | ok p =>
        have z : (rd (oneOut k.toNat (.ok p)) 0 == k) = true := by
          show (rd (answer k.toNat (block p []) []) 0 == k) = true
          rw [outs (by omega), beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
        rw [if_pos z, line_eq _ _ _ _ _ _ R R.fuel, conv_line l fun a m => hl a (.tail _ m)]
        simp [answer, oneOut]
    cases c with
    | save =>
      rw [show Cmd.save.byte.toUInt64 - 16 = 0 from rfl]
      simp only [show (((0 : UInt64) ≤ 1) = True) by simp, show ((0 : UInt64) == 3) = false by decide, show ((0 : UInt64) == 7) = false by decide, show ((0 : UInt64) == 10) = false by decide, show ((0 : UInt64) == 9) = false by decide, show ((0 : UInt64) == 8) = false by decide, show ((0 : UInt64) == 6) = false by decide, show ((0 : UInt64) == 4) = false by decide, show ((0 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if (rd (Wanted.one x 0 1 1 j) 0 == 0) = true then Wanted.line (len' x) x (j + 1) (len x) (Wanted.one x 0 1 1 j) else Wanted.one x 0 1 1 j) = _
      rw [saves 0 (by decide)]; simp only [wanted]; cases pathOf true w <;> rfl
    | add =>
      rw [show Cmd.add.byte.toUInt64 - 16 = 1 from rfl]
      simp only [show (((1 : UInt64) ≤ 1) = True) by simp, show ((1 : UInt64) == 3) = false by decide, show ((1 : UInt64) == 7) = false by decide, show ((1 : UInt64) == 10) = false by decide, show ((1 : UInt64) == 9) = false by decide, show ((1 : UInt64) == 8) = false by decide, show ((1 : UInt64) == 6) = false by decide, show ((1 : UInt64) == 4) = false by decide, show ((1 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if (rd (Wanted.one x 1 1 1 j) 0 == 1) = true then Wanted.line (len' x) x (j + 1) (len x) (Wanted.one x 1 1 1 j) else Wanted.one x 1 1 1 j) = _
      rw [saves 1 (by decide)]; simp only [wanted]; cases pathOf true w <;> rfl
    | rm =>
      rw [show Cmd.rm.byte.toUInt64 - 16 = 2 from rfl]
      simp only [show (((2 : UInt64) ≤ 1) = False) by simp, show ((2 : UInt64) == 3) = false by decide, show ((2 : UInt64) == 7) = false by decide, show ((2 : UInt64) == 10) = false by decide, show ((2 : UInt64) == 9) = false by decide, show ((2 : UInt64) == 8) = false by decide, show ((2 : UInt64) == 6) = false by decide, show ((2 : UInt64) == 4) = false by decide, show ((2 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if j + 1 < len x then Wanted.no 13 else Wanted.one x 2 1 1 j) = _
      cases l with
      | nil => rw [if_neg (by rw [more]; simp), O1]; simp only [wanted]; cases pathOf true w <;> rfl
      | cons v l => rw [if_pos (more.2 (by simp))]; exact no_eq 13
    | mkdir =>
      rw [show Cmd.mkdir.byte.toUInt64 - 16 = 4 from rfl]
      simp only [show (((4 : UInt64) ≤ 1) = False) by simp, show ((4 : UInt64) == 3) = false by decide, show ((4 : UInt64) == 7) = false by decide, show ((4 : UInt64) == 10) = false by decide, show ((4 : UInt64) == 9) = false by decide, show ((4 : UInt64) == 8) = false by decide, show ((4 : UInt64) == 6) = false by decide, show ((4 : UInt64) == 4) = true by decide, show ((4 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if j + 1 < len x then Wanted.no 13 else Wanted.one x 4 0 1 j) = _
      cases l with
      | nil => rw [if_neg (by rw [more]; simp), O0]; simp only [wanted]; cases pathOf false w <;> rfl
      | cons v l => rw [if_pos (more.2 (by simp))]; exact no_eq 13
    | rmdir =>
      rw [show Cmd.rmdir.byte.toUInt64 - 16 = 5 from rfl]
      simp only [show (((5 : UInt64) ≤ 1) = False) by simp, show ((5 : UInt64) == 3) = false by decide, show ((5 : UInt64) == 7) = false by decide, show ((5 : UInt64) == 10) = false by decide, show ((5 : UInt64) == 9) = false by decide, show ((5 : UInt64) == 8) = false by decide, show ((5 : UInt64) == 6) = false by decide, show ((5 : UInt64) == 4) = false by decide, show ((5 : UInt64) == 5) = true by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if j + 1 < len x then Wanted.no 13 else Wanted.one x 5 0 1 j) = _
      cases l with
      | nil => rw [if_neg (by rw [more]; simp), O0]; simp only [wanted]; cases pathOf false w <;> rfl
      | cons v l => rw [if_pos (more.2 (by simp))]; exact no_eq 13
    | touch =>
      rw [show Cmd.touch.byte.toUInt64 - 16 = 6 from rfl]
      simp only [show (((6 : UInt64) ≤ 1) = False) by simp, show ((6 : UInt64) == 3) = false by decide, show ((6 : UInt64) == 7) = false by decide, show ((6 : UInt64) == 10) = false by decide, show ((6 : UInt64) == 9) = false by decide, show ((6 : UInt64) == 8) = false by decide, show ((6 : UInt64) == 6) = true by decide, show ((6 : UInt64) == 4) = false by decide, show ((6 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if j + 1 < len x then Wanted.no 13 else Wanted.one x 1 1 1 j) = _
      cases l with
      | nil => rw [if_neg (by rw [more]; simp), O1]; simp only [wanted]; cases pathOf true w <;> rfl
      | cons v l => rw [if_pos (more.2 (by simp))]; exact no_eq 13
    | mv =>
      rw [show Cmd.mv.byte.toUInt64 - 16 = 3 from rfl]
      simp only [show (((3 : UInt64) ≤ 1) = False) by simp, show ((3 : UInt64) == 3) = true by decide, show ((3 : UInt64) == 7) = false by decide, show ((3 : UInt64) == 10) = false by decide, show ((3 : UInt64) == 9) = false by decide, show ((3 : UInt64) == 8) = false by decide, show ((3 : UInt64) == 6) = false by decide, show ((3 : UInt64) == 4) = false by decide, show ((3 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if len x ≤ j + 1 then Wanted.no 10 else if Path.upto (len' x) x 0 (j + 1) (len x) + 1 < len x then Wanted.no 13 else Wanted.two x 1 j (j + 1) (Path.upto (len' x) x 0 (j + 1) (len x))) = _
      cases l with
      | nil => rw [if_pos (none'.2 rfl)]; exact no_eq 10
      | cons v l =>
        rw [if_neg (by rw [none']; simp)]
        have R' := R; rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at R'
        obtain ⟨V, V0, Z, _⟩ := first_word R' (hl v (by simp))
        cases l with
        | nil =>
          rw [if_neg Z.nil, two_eq hx (by simp) (by omega) W W0 V V0]; simp only [wanted]
          cases pathOf false w with
          | error u => rfl
          | ok p => cases pathOf false v with
            | error u => rfl
            | ok q => simp only [bind, Except.bind]; split <;> rfl
        | cons _ _ => rw [if_pos (Z.pos (by simp))]; exact no_eq 13
    | cp =>
      rw [show Cmd.cp.byte.toUInt64 - 16 = 7 from rfl]
      simp only [show (((7 : UInt64) ≤ 1) = False) by simp, show ((7 : UInt64) == 3) = false by decide, show ((7 : UInt64) == 7) = true by decide, show ((7 : UInt64) == 10) = false by decide, show ((7 : UInt64) == 9) = false by decide, show ((7 : UInt64) == 8) = false by decide, show ((7 : UInt64) == 6) = false by decide, show ((7 : UInt64) == 4) = false by decide, show ((7 : UInt64) == 5) = false by decide, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, if_false, if_true]
      show (if len x ≤ j + 1 then Wanted.no 10 else if Path.upto (len' x) x 0 (j + 1) (len x) + 1 < len x then Wanted.no 13 else Wanted.one x 6 1 (j + 1) (Path.upto (len' x) x 0 (j + 1) (len x))) = _
      cases l with
      | nil => rw [if_pos (none'.2 rfl)]; exact no_eq 10
      | cons v l =>
        rw [if_neg (by rw [none']; simp)]
        have R' := R; rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at R'
        obtain ⟨V, V0, Z, _⟩ := first_word R' (hl v (by simp))
        cases l with
        | nil =>
          have := one_eq hx (by omega) V V0 6 true; simp only [if_true] at this
          rw [if_neg Z.nil, this]; simp only [wanted]; cases pathOf true v <;> rfl
        | cons _ _ => rw [if_pos (Z.pos (by simp))]; exact no_eq 13
/-- the same for the first name of `cp`, command 26: the path, or the reason why it is unclear -/
theorem first_eq (l : List _root_.Text) (hl : ∀ w ∈ l, 0 ∉ w) (hx : (lineIn 26 l).length < 2 ^ 20) : Wanted.wanted (lineIn 26 l) = oneOut 7 (first l) := by
  generalize ex : lineIn 26 l = x at *
  have A := Seg.all x (by omega); have A' := A.of_eq ex.symm; unfold lineIn at A'
  obtain ⟨_, r0, B, _⟩ := A'.cons; rw [UInt64.zero_add] at B
  unfold Wanted.wanted; dsimp only; rw [r0]
  cases l with
  | nil =>
    have : len x ≤ 1 := by have := B.le; rw [UInt64.le_iff_toNat_le]; simp at this; simp; omega
    rw [if_pos this]; exact no_eq 10
  | cons w l =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at B
    obtain ⟨W, W0, R, tn⟩ := first_word B (hl w (by simp))
    rw [if_neg (by have := B.le; rw [UInt64.le_iff_toNat_le]; simp at this; simp; omega)]
    generalize Path.upto (len' x) x 0 1 (len x) = j at *
    have O := one_eq (t := w) (r := l.flatMap (· ++ [0])) hx (by simp) W W0 7 true; simp only [if_true] at O
    exact O
end
end Files
