/- Nano/Lexer/Scan: **one scanner for all "this text has nothing to rewrite" checks**, so that the kernel can check a long text one def at a time (used by Nano/Expr/SrcFacts
on C's own text).  `DsSpec.ds_id` and `LexSpec.lexesN_bal` ask for 18 checks, each a walk over the tokens.  In one kernel run over all of C's words each needs more than 10 GB, and
the kernel goes to the end of the text for every number (`8 ≤ r.length` in `splitTok`).
`go` walks over the tokens of one def and does all of them at once (`test`, with the state `Q`); it stops before the next `def` and asks for the state of a new start.
`Good ts`: all checks hold from a new start on `ts`, a text that starts with a def or is empty.  `good_def`: if `go` gets through one def and the rest is good, all is good.
Proof only: nothing here is trusted. -/
import Nano.Lexer.DsTop
import Nano.Lexer.NameSound
namespace Scan
open DsSpec

/-! ## the helpers without a look at the length of the rest -/
/-- `splitTok` -/
def tk : List UInt64 → Option (List UInt64 × List UInt64)
  | [] => none
  | k :: r =>
    if k = 5 then (match r with | a :: b :: c :: d :: e :: f :: g :: h :: r => some ([5, a, b, c, d, e, f, g, h], r) | _ => none)
    else if k = 14 then (identTok r).map fun (w, r') => (14 :: w, r')
    else some ([k], r)
theorem tk_eq : ∀ ts, tk ts = splitTok ts
  | [] => rfl
  | k :: r => by
    by_cases h : k = 5
    · subst h
      rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, r⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [tk, splitTok]
    · simp [tk, splitTok, h]

/-- `DsSpec.scan` -/
def scan : Nat → List UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _ => 0
  | f + 1, ts, d, n, w, l, o, i =>
    match tk ts with
    | none => cls n w l o i
    | some (a, r) =>
      if a = [6] then scan f r (d + 1) n w l o i
      else if a = [7] then (if d = 0 then cls n w l o i else scan f r (d - 1) n w l o i)
      else if d ≠ 0 then scan f r d n w l o i
      else if a = [33] then cls n w l o i
      else match a with
        | [k] =>
          if isCmp k then scan f r d (n + 1) (if cmpNeg k = 1 then 1 else w) l o i
          else if k = 64 ∨ k = 66 then scan f r d n w 1 o i
          else if k = 65 then scan f r d n w 1 1 i
          else if k = 32 then scan f r d n w l o 1
          else scan f r d n w l o i
        | _ => scan f r d n w l o i
theorem tok_lt {ts a r : List UInt64} (h : splitTok ts = some (a, r)) : r.length < ts.length := by
  have h1 := splitTok_len h; have h2 := splitTok_app h; subst h2; simp; omega
theorem scan_eq : ∀ (f g : Nat) (ts : List UInt64) (d n w l o i : Nat), ts.length < f → ts.length < g → scan f ts d n w l o i = DsSpec.scan g ts d n w l o i
  | 0, _, _, _, _, _, _, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, _, _, _, _, _, _, h => absurd h (by omega)
  | f + 1, g + 1, ts, d, n, w, l, o, i, h1, h2 => by
    unfold scan DsSpec.scan; rw [tk_eq]
    rcases hs : splitTok ts with _ | ⟨a, r⟩
    · rfl
    have hl := tok_lt hs
    have ih := fun d n w l o i => scan_eq f g r d n w l o i (by omega) (by omega)
    simp only [ih]
    rcases a with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> rfl

/-- `plusP` -/
def plus : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match tk ts with | some (a, r) => a == [10] || (a != [19] && plus f r) | none => false
theorem plus_eq : ∀ (f g : Nat) (ts : List UInt64), ts.length < f → ts.length < g → plus f ts = plusP g ts
  | 0, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, h => absurd h (by omega)
  | f + 1, g + 1, ts, h1, h2 => by
    unfold plus plusP; rw [tk_eq]
    rcases hs : splitTok ts with _ | ⟨a, r⟩
    · rfl
    have hl := tok_lt hs
    simp only [plus_eq f g r (by omega) (by omega)]
/-- `FunSpec.dup` -/
def dup : Nat → List UInt64 → List UInt64 → Bool
  | 0, _, _ => true
  | f + 1, ts, a => match tk ts with
    | some (b, r) => if b = [19] ∨ b = [9] then false else b == a || dup f r a
    | none => false
theorem dup_eq : ∀ (f g : Nat) (ts a : List UInt64), ts.length < f → ts.length < g → dup f ts a = FunSpec.dup g ts a
  | 0, _, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, _, h => absurd h (by omega)
  | f + 1, g + 1, ts, a, h1, h2 => by
    unfold dup FunSpec.dup; rw [tk_eq]
    rcases hs : splitTok ts with _ | ⟨b, r⟩
    · rfl
    have hl := tok_lt hs
    simp only [dup_eq f g r a (by omega) (by omega)]
/-- `OpSpec.two` -/
def two (r : List UInt64) : Option (List UInt64 × List UInt64 × List UInt64) :=
  (tk r).bind fun (x, r1) => if PipeSpec.cls x = 0 then
    (tk r1).bind fun (y, r2) => if PipeSpec.cls y = 0 ∧ r2.head? ≠ some 55 then some (x, y, r2) else none
  else none
theorem two_eq (r : List UInt64) : two r = OpSpec.two r := by simp only [two, OpSpec.two, tk_eq]
/-- `AscSpec.asc1` gives something -/
def asc (a r : List UInt64) : Bool :=
  if a = [2] ∨ a = [6] then (match tk r with | some (n, r1) => n.head? == some (if a = [2] then 14 else 5) && (r1.head? == some 8 && (r1.tail.head? == some 3 || r1.tail.head? == some 35 || r1.tail.head? == some 38 || r1.tail.head? == some 135) && (r1.drop 2).head? == some (if a = [2] then 9 else 7)) | none => false) else false
theorem asc_eq {a r : List UInt64} (h : asc a r = false) : AscSpec.asc1 a r = none := by
  have H : ∀ (x z : UInt64) (l : List UInt64), (l.head? == some 8 && (l.tail.head? == some 3 || l.tail.head? == some 35 || l.tail.head? == some 38 || l.tail.head? == some 135) && (l.drop 2).head? == some z) = false →
      l.take 3 ≠ [8, 3, z] ∧ l.take 3 ≠ [8, 38, z] ∧ l.take 3 ≠ [8, 35, z] ∧ l.take 3 ≠ [8, 135, z] := by
    intro x z l h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h1 h2; subst h1 h2; simpa using h)
  unfold AscSpec.asc1; unfold asc at h
  by_cases h2 : a = [2]
  · subst h2
    simp only [true_or, ite_true] at h ⊢
    unfold AscSpec.ascHead; rw [tk_eq] at h
    rcases hs : splitTok r with _ | ⟨n, r1⟩
    · rfl
    rw [hs] at h; by_cases hn : n.head? = some 14
    · have := H 0 9 r1 (by simpa [hn] using h); simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
    · simp [hn]
  by_cases h6 : a = [6]
  · subst h6
    simp only [or_true, ite_true] at h ⊢
    unfold AscSpec.ascHead; rw [tk_eq] at h
    rcases hs : splitTok r with _ | ⟨n, r1⟩
    · simp
    rw [hs] at h; by_cases hn : n.head? = some 5
    · have := H 0 7 r1 (by simpa [hn] using h); simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
    · simp [hn]
  simp [h2, h6]

/-! ## `BldSpec.anyBare`: a def's input list never stands alone where it would have to be copied -/
/-- behind this word a value starts: `:=`, `then`, `else`, `=>`, `;` -/
def beg (p : List UInt64) : Bool := p == [9] || p == [33] || p == [34] || p == [19] || p == [13]
/-- the name `a` has the type `List UInt8`, `r` the words behind it -/
def lst (a r : List UInt64) : Bool := a.head? == some 14 && r.take 3 == [8, 37, 38]
/-- a value may end here -/
def fin (r : List UInt64) : Bool := match r with | [] => true | k :: _ => k == 34 || k == 18 || k == 13 || k == 1
/-- `b`: a word of `beg` was seen in this def, `l`: its names of type `List UInt8`, `p`: the word before -/
def bdT (b : Bool) (l : List (List UInt64)) (p a r : List UInt64) : Bool := a == [1] || !(lst a r && b) && !(beg p && fin r && l.contains a)
def bdB (b : Bool) (a : List UInt64) : Bool := if a = [1] then false else b || beg a
def bdL (l : List (List UInt64)) (a r : List UInt64) : List (List UInt64) := if a = [1] then [] else if lst a r then a :: l else l
def noBare : Nat → Bool → List (List UInt64) → List UInt64 → List UInt64 → Bool
  | 0, _, _, _, _ => false
  | f + 1, b, l, p, ts => match splitTok ts with
    | some (a, r) => bdT b l p a r && noBare f (bdB b a) (bdL l a r) a r
    | none => true

theorem beg_hd (a : List UInt64) : [9, 33, 34, 19, 13].contains (if a.length = 1 then a.headD 0 else 0) = beg a := by
  rcases a with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [beg, List.contains, List.elem]
  · cases h9 : x == 9 <;> cases h33 : x == 33 <;> cases h34 : x == 34 <;> cases h19 : x == 19 <;> cases h13 : x == 13 <;> simp
theorem bare_nil : ∀ (f : Nat) (p : UInt64) (w : List UInt64), BldSpec.bare [] f p w = false
  | 0, _, _ => rfl
  | f + 1, p, w => by unfold BldSpec.bare; split <;> simp [bare_nil f]

theorem bare_def : ∀ (f : Nat) (ts : List UInt64) (d : Nat) (w r : List UInt64), CtrSpec.upto 1 f ts d = some (w, r) → ∀ (n : Nat) (b : Bool) (l : List (List UInt64)) (p : List UInt64),
    noBare n b l p ts = true → ts.length < n →
    (∃ n' b' l' p', noBare n' b' l' p' r = true ∧ r.length < n') ∧
    (∀ x ∈ l, ∀ g p', [9, 33, 34, 19, 13].contains p' = beg p → BldSpec.bare x g p' w = false) ∧
    (b = true → ∀ g, BldSpec.inp g w = []) ∧
    (b = false → beg p = false → ∀ g g' p', [9, 33, 34, 19, 13].contains p' = beg p → BldSpec.bare (BldSpec.inp g w) g' p' w = false)
  | 0, _, _, _, _, h, _, _, _, _, _, _ => by simp [CtrSpec.upto] at h
  | f + 1, [], d, w, r, h, n, b, l, p, hn, hl => by
    simp only [CtrSpec.upto, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have bn : ∀ x g p', BldSpec.bare x g p' [] = false := by intro x g p'; cases g <;> simp [BldSpec.bare, splitTok]
    refine ⟨⟨n, b, l, p, hn, hl⟩, fun x _ g p' _ => bn _ _ _, fun _ g => ?_, fun _ _ g g' p' _ => bn _ _ _⟩
    cases g <;> simp [BldSpec.inp, splitTok]
  | f + 1, k :: t, d, w, r, h, n, b, l, p, hn, hl => by
    have h0 := h
    simp only [CtrSpec.upto, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, e, hs, h⟩ := h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have bn : ∀ x g p', BldSpec.bare x g p' [] = false := by intro x g p'; cases g <;> simp [BldSpec.bare, splitTok]
      refine ⟨⟨n, b, l, p, hn, hl⟩, fun x _ g p' _ => bn _ _ _, fun _ g => ?_, fun _ _ g g' p' _ => bn _ _ _⟩
      cases g <;> simp [BldSpec.inp, splitTok]
    rename_i h1
    have h1 : a ≠ [1] := fun e => h1 (.inl e)
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨w1, r1, hu, rfl, rfl⟩ := h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlt : e.length < (k :: t).length := by have := splitTok_len hs; have h2 := splitTok_app hs; rw [h2]; simp; omega
    unfold noBare at hn; rw [hs] at hn; simp only [Bool.and_eq_true] at hn
    obtain ⟨ht, hn⟩ := hn
    obtain ⟨i1, i2, i3, i4⟩ := bare_def f e _ w1 r1 hu n _ _ _ hn (by omega)
    have hs' := BldSpec.tok_loc hs w1
    have he : e = w1 ++ r1 := LstSpec.up_app _ _ _ _ _ _ hu
    have hr : r1 = [] ∨ r1.head? = some 1 := by
      by_cases c : r1 = []
      · exact .inl c
      · exact .inr (by simpa using BldSpec.upto_end hu c)
    have hfin : (w1 == [] || [34, 18, 13].contains (w1.headD 0)) = true → fin e = true := by
      intro hw
      rcases w1 with _ | ⟨y, w1⟩
      · rw [he]; rcases hr with rfl | hr
        · rfl
        · rcases r1 with _ | ⟨z, r1⟩ <;> simp_all [fin]
      · rw [he]; simp [List.contains, List.elem] at hw; simp [fin]
        cases h34 : y == 34 <;> cases h18 : y == 18 <;> cases h13 : y == 13 <;> simp_all
    have hlst : w1.take 3 = [8, 37, 38] → e.take 3 = [8, 37, 38] := by
      intro h; rw [he]
      rcases w1 with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, w1⟩⟩⟩ <;> simp_all
    unfold bdT at ht; rw [show (a == [1]) = false by simpa using h1, Bool.false_or] at ht; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at ht
    unfold bdB bdL at *; simp only [h1, ite_false] at *
    refine ⟨i1, ?_, ?_, ?_⟩
    · intro x hx g p' hp
      cases g with
      | zero => rfl
      | succ g =>
        unfold BldSpec.bare; rw [hs']; simp only [Bool.or_eq_false_iff]
        refine ⟨?_, i2 x (by split <;> simp [hx]) g _ (beg_hd a)⟩
        by_cases c : a = x
        · subst c
          rw [hp]
          cases hw : (w1 == [] || [34, 18, 13].contains (w1.headD 0))
          · simp
          · have hc : l.contains a = true := by simpa using hx
            rw [hfin hw, hc] at ht; simp at ht; simp [ht.2]
        · simp [c]
    · intro hb g
      cases g with
      | zero => rfl
      | succ g =>
        unfold BldSpec.inp; rw [hs']; simp only
        by_cases c : a.head? = some 14 ∧ w1.take 3 = [8, 37, 38]
        · have : lst a e = true := by simp [lst, c.1, hlst c.2]
          simp [this, hb] at ht
        · rw [ite_eq_right c]; split
          · rfl
          · exact i3 (by simp [hb]) g
    · intro hb hp g g' p' hp'
      cases g with
      | zero => exact bare_nil _ _ _
      | succ g =>
        cases g' with
        | zero => rfl
        | succ g' =>
          have first : ∀ x, BldSpec.bare x g' (if a.length = 1 then a.headD 0 else 0) w1 = false → BldSpec.bare x (g' + 1) p' (a ++ w1) = false := by
            intro x hx; unfold BldSpec.bare; rw [hs']; simp only [hp', hp, Bool.and_false, Bool.false_and, Bool.false_or]; exact hx
          apply first
          unfold BldSpec.inp; rw [hs']; simp only
          by_cases c : a.head? = some 14 ∧ w1.take 3 = [8, 37, 38]
          · rw [ite_eq_left c]
            have : lst a e = true := by simp [lst, c.1, hlst c.2]
            exact i2 a (by simp [this]) g' _ (beg_hd a)
          · rw [ite_eq_right c]; split
            · exact bare_nil _ _ _
            · cases hq : beg a
              · exact i4 (by simp [hb, hq]) hq g g' _ (beg_hd a)
              · rw [i3 (by simp [hq]) g]; exact bare_nil _ _ _

theorem anyBare_no : ∀ (f n : Nat) (b : Bool) (l : List (List UInt64)) (p ts : List UInt64), noBare n b l p ts = true → ts.length < n → BldSpec.anyBare f ts = false
  | 0, _, _, _, _, _, _, _ => rfl
  | f + 1, n, b, l, p, ts, h, hn => by
    unfold BldSpec.anyBare
    split
    · rfl
    by_cases c : ts.head? = some 1
    · rcases ts with _ | ⟨x, t⟩
      · cases c
      simp only [List.head?_cons, Option.some.injEq] at c; subst c
      simp only [List.head?_cons, ite_true, List.tail_cons, BEq.rfl, Bool.true_and]
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      unfold noBare at h
      rw [show splitTok (1 :: t) = some ([1], t) from rfl] at h; simp only [Bool.and_eq_true] at h
      split
      · rename_i d r hu
        obtain ⟨⟨n', b', l', p', h1, h2⟩, -, -, h4⟩ := bare_def _ _ _ _ _ hu n _ _ _ h.2 (by simpa using hn)
        rw [h4 rfl rfl _ _ _ rfl, anyBare_no f n' b' l' p' r h1 h2]; rfl
      · rfl
    · have c' : (ts.head? == some 1) = false := by simpa using c
      rw [ite_eq_right c]
      split
      · rename_i d r hu
        obtain ⟨⟨n', b', l', p', h1, h2⟩, -⟩ := bare_def _ _ _ _ _ hu n _ _ _ h hn
        rw [c', anyBare_no f n' b' l' p' r h1 h2]; rfl
      · rfl

/-! ## the scanner -/
/-- `a`: `noSwap`'s flag, `z`: where `FunSpec.chk` is, `p`: the token before (`noOp`), `s`, `t`: `noVal`'s stack and state, `m`, `n`: the `let`s and the `;` (`LexSpec.bal`), `b`, `l`: `noBare`'s -/
structure Q where
  a : Bool
  z : Nat
  p : List UInt64
  s : List Nat
  t : Nat
  m : Nat
  n : Nat
  b : Bool
  l : List (List UInt64)
  y : SmlSpec.St
/-- fuel for a look ahead -/
abbrev G : Nat := 16777217

/-- `noVal` at the token `x`: the new stack and state -/
def val (q : Q) (x : List UInt64) : Option (List Nat × Nat) :=
  let k := x.headD 0
  let c := q.s.headD 0
  if k = 6 then some ((if q.t = 2 then 8 else 7) :: q.s, if q.t = 2 then 2 else 1)
  else if k = 7 then (if (c == 7 || c == 8) = true then some (q.s.tail, 0) else none)
  else if k = 32 then some (1 :: q.s, 2)
  else if k = 33 then (if (c == 1 && (ValSpec.ban q.s.tail).headD 0 != 1) = true then some (ValSpec.ban q.s.tail, 1) else none)
  else if ValSpec.lvl k ≠ 0 then (if (decide (k < 77) && (c == 1 || c == 8)) = true then some (q.s, if 2 ≤ ValSpec.lvl k then 2 else 0) else none)
  else if k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102 then (if (c != 1 && c != 8) = true then some (q.s, 1) else none)
  else if k < 77 ∨ 83 < k then some (q.s, 0) else none

/-- the name of a def, if one starts `r`, is none of Lean's -/
def nmOk (r : List UInt64) : Bool := match NameSpec.dn r with | some w => NameSpec.short w | none => true
/-- the token `x` with the words `r` behind it needs no rewriting -/
def test (q : Q) (x r : List UInt64) : Bool :=
  x != MATCH && x != WITH && x != WILD
  && !(x == [2] && (match tk r with | some (n, r') => n.head? == some 14 && nilAt r' | none => false))
  && !(x == [18] && q.a && plus G r)
  && (if x = [32] then decide (scan G r 0 0 0 0 0 0 = 1) else !isNew x)
  && ((x != [54] && x != [55]) && (x != [11] || PipeSpec.cls q.p == 0 || PipeSpec.cls q.p == 3) && ((OpSpec.fn x).isNone || (two r).isNone))
  && !decide (q.z = 2 ∧ x.head? = some 14 ∧ x ≠ WILD ∧ (x ∈ FunSpec.ctors ∨ dup G r x = true))
  && !decide ((70 < x.headD 0 ∧ x.headD 0 < 74) ∨ (x = [8] ∧ FunSpec.hdK r = true))
  && !asc x r
  && !(x == DotSpec.OPTW || x == DotSpec.NONEW || x == DotSpec.SOMEW)
  && !(decide (99 < x.headD 0) || (x.head? == some 14 && (TypSpec.pieces x.tail).length != 1))
  && x != [4] && !(x == [88] || x == [89] || x == [122])
  && (val q x).isSome
  && (x != [1] || nmOk r)
  && SmlSpec.tst q.y x
  && !(x == [86] || x == [87] || x == BldSpec.T || x == BldSpec.B || x == BldSpec.C || x == BldSpec.D || x == BldSpec.M64 || x == BldSpec.M32 || (x == [30] && r.head? != some 31)) && bdT q.b q.l q.p x r
def next (q : Q) (x r : List UInt64) : Q :=
  { a := if x = [18] then false else q.a || x == [17]
    z := if x = [18] then 2 else if x = [2] then 1 else if x = [6] ∧ q.z = 1 then 2 else if x = [19] ∨ x = [9] then 0 else if q.z = 2 then 2 else 0
    p := x, s := ((val q x).getD ([], 0)).1, t := ((val q x).getD ([], 0)).2
    m := if x = [2] then q.m + 1 else q.m, n := if x = [13] then q.n + 1 else q.n, b := bdB q.b x, l := bdL q.l x r, y := SmlSpec.nxt q.y x }
/-- a def may end or start here -/
def rest (q : Q) : Bool := !q.a && q.z == 0 && q.s == [0] && q.m == q.n && !q.y.e
/-- from the state `q` up to the next `def` or the end -/
def go : Nat → Q → List UInt64 → Option (List UInt64)
  | 0, _, _ => none
  | f + 1, q, ts =>
    if ts.head? = some 1 ∨ ts = [] then (if rest q then some ts else none) else
    match tk ts with
    | none => none
    | some (x, r) => if test q x r then go f (next q x r) r else none
/-- the state behind the word `def` of a new start -/
def N : Q := ⟨false, 0, [1], [0], 0, 0, 0, false, [], SmlSpec.nxt SmlSpec.s0 [1]⟩
/-- one def, the words behind its `def` -/
def one (t : List UInt64) : Option (List UInt64) := if nmOk t = true then go G N t else none

/-! ## what it means -/
structure Sc (q : Q) (f : Nat) (ts : List UInt64) : Prop where
  ma : noMatch f ts = true
  ni : noNilLet f ts = true
  sw : noSwap f ts q.a = true
  wi : noWild f ts = true
  rw : noRw f ts = true
  op : OpSpec.noOp f ts q.p = true
  fu : FunSpec.chk f ts q.z 1 = 1
  ot : DotSpec.hasOpt f ts = false
  a1 : AscSpec.noAsc AscSpec.IDN f ts = true
  a2 : AscSpec.noAsc AscSpec.IDK f ts = true
  a3 : AscSpec.noAsc AscSpec.IDB f ts = true
  a4 : AscSpec.noAsc AscSpec.IDW f ts = true
  d8 : BldSpec.dot8 f ts = ts
  ty : TypSpec.noTy f ts = true
  bt : BytSpec.has f ts = false
  tx : StrSpec.has f ts = false
  va : ValSpec.noVal f ts q.s q.t = true
  ba : ∀ k g, ts.length < g → LexSpec.cnt g ts false (k + q.m) (k + q.n) = true
  na : NameSpec.okS f ts = true
  bh : BldSpec.has 0 f ts = false
  bb : noBare f q.b q.l q.p ts = true
  sm : SmlSpec.noSml f q.y ts = true

/-- all checks hold on `ts` from every state in which a def may start -/
def Good (ts : List UInt64) : Prop := ∀ q f, rest q = true → ts.length < f → Sc q f ts

theorem cnt_ident {a b : Nat} : ∀ (n : Nat) (l w r : List UInt64) (g : Nat), l.length ≤ n → identTok l = some (w, r) → l.length < g → (∀ g, r.length < g → LexSpec.cnt g r false a b = true) →
    LexSpec.cnt g l true a b = true
  | n, [], _, _, _, _, h, _, _ => by simp [identTok] at h
  | 0, _ :: _, _, _, _, h, _, _, _ => by simp at h
  | n + 1, x :: l, w, r, g, h1, h2, h3, h4 => by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [List.length_cons] at h1 h3
    unfold LexSpec.cnt
    by_cases h0 : x = 0
    · subst h0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h2
      rw [ite_eq_left rfl, h2.2]; exact h4 g (by rw [← h2.2]; omega)
    rw [ite_eq_right h0]
    rcases l with _ | ⟨b', l⟩
    · unfold identTok at h2; split at h2 <;> simp_all
    have : x = 1 := by unfold identTok at h2; split at h2 <;> simp_all
    subst this
    simp only [identTok, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h2
    obtain ⟨w', r', h5, -, rfl⟩ := h2
    simp only [List.length_cons] at h1 h3
    exact cnt_ident n l w' r' g (by omega) h5 (by omega) h4
theorem skip_ident : ∀ (n : Nat) (l w r : List UInt64), l.length ≤ n → identTok l = some (w, r) → NameSpec.skip l = r
  | n, [], _, _, _, h => by simp [identTok] at h
  | 0, _ :: _, _, _, h, _ => by simp at h
  | n + 1, x :: l, w, r, h1, h2 => by
    simp only [List.length_cons] at h1
    by_cases h0 : x = 0
    · subst h0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h2
      rw [← h2.2]; unfold NameSpec.skip; split <;> simp_all
    rcases l with _ | ⟨b', l⟩
    · unfold identTok at h2; split at h2 <;> simp_all
    have : x = 1 := by unfold identTok at h2; split at h2 <;> simp_all
    subst this
    simp only [identTok, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h2
    obtain ⟨w', r', h5, -, rfl⟩ := h2
    simp only [List.length_cons] at h1
    exact skip_ident n l w' r' (by omega) h5

theorem val_ok {q : Q} {f : Nat} {ts x r : List UInt64} {v : List Nat × Nat} (hs : splitTok ts = some (x, r)) (hv : val q x = some v) (h : ValSpec.noVal f r v.1 v.2 = true) : ValSpec.noVal (f + 1) ts q.s q.t = true := by
  unfold ValSpec.noVal; rw [hs]; unfold val at hv; simp only at hv ⊢
  have c : ∀ {p : Prop} [Decidable p] {a : List Nat × Nat}, (if p then some a else none) = some v → p ∧ a = v := by
    intro p _ a e; split at e
    · exact ⟨by assumption, Option.some.inj e⟩
    · cases e
  by_cases c1 : x.headD 0 = 6
  · rw [ite_eq_left c1] at hv ⊢; cases hv; exact h
  rw [ite_eq_right c1] at hv ⊢
  by_cases c2 : x.headD 0 = 7
  · rw [ite_eq_left c2] at hv ⊢; obtain ⟨a, rfl⟩ := c hv; rw [a]; exact h
  rw [ite_eq_right c2] at hv ⊢
  by_cases c3 : x.headD 0 = 32
  · rw [ite_eq_left c3] at hv ⊢; cases hv; exact h
  rw [ite_eq_right c3] at hv ⊢
  by_cases c4 : x.headD 0 = 33
  · rw [ite_eq_left c4] at hv ⊢; obtain ⟨a, rfl⟩ := c hv; rw [a]; exact h
  rw [ite_eq_right c4] at hv ⊢
  by_cases c5 : ValSpec.lvl (x.headD 0) ≠ 0
  · rw [ite_eq_left c5] at hv ⊢; obtain ⟨a, rfl⟩ := c hv; rw [a]; exact h
  rw [ite_eq_right c5] at hv ⊢
  by_cases c6 : x.headD 0 = 9 ∨ x.headD 0 = 19 ∨ x.headD 0 = 34 ∨ x.headD 0 = 13 ∨ x.headD 0 = 15 ∨ x.headD 0 = 102
  · rw [ite_eq_left c6] at hv ⊢; obtain ⟨a, rfl⟩ := c hv; rw [a]; exact h
  rw [ite_eq_right c6] at hv ⊢
  obtain ⟨a, rfl⟩ := c hv; rw [decide_eq_true a]; exact h

/-- a name without a dot does not end in `.toUInt8`, `.toUInt64` or `.toUInt32` -/
theorem nodot {ts x r : List UInt64} (hs : splitTok ts = some (x, r)) (h : (x.head? == some 14 && (TypSpec.pieces x.tail).length != 1) = false) (h14 : x.head? = some 14) :
    BldSpec.TOU8.isSuffixOf x ≠ true ∧ BldSpec.TOU64.isSuffixOf x ≠ true ∧ BldSpec.TOU32.isSuffixOf x ≠ true := by
  rw [h14] at h; simp only [BEq.rfl, Bool.true_and, bne_eq_false_iff_eq] at h
  obtain ⟨m, rfl⟩ : ∃ m : List UInt64, x = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by
    rcases ts with _ | ⟨k, l⟩
    · cases hs
    unfold splitTok at hs; simp only at hs
    by_cases k5 : k = 5
    · subst k5; simp only [ite_true] at hs
      split at hs <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
      rw [← hs.1] at h14; simp at h14
    rw [ite_eq_right k5] at hs
    by_cases k14 : k = 14
    · subst k14; simp only [ite_true, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hs
      obtain ⟨w, r', h5, rfl, rfl⟩ := hs
      obtain ⟨m, rfl, -⟩ := OpSpec.identTok_shape _ _ _ _ (Nat.le_refl _) h5
      exact ⟨m, rfl⟩
    rw [ite_eq_right k14, Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.1] at h14; simp at h14; exact absurd h14 k14
  have nd := TypSound.pieces_nodot m (by simpa using h)
  have no : ∀ P : List UInt64, (46 : UInt64) ∈ P → P.isSuffixOf (14 :: m.flatMap (fun c => [1, c]) ++ [0]) ≠ true := fun P hP e => by
    have := (List.isSuffixOf_iff_suffix.1 e).subset hP
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at this
    rcases this with e | ⟨c, hc, e | e⟩ | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact nd (e ▸ hc)
    · exact absurd e (by decide)
  exact ⟨no _ (by decide), no _ (by decide), no _ (by decide)⟩

/-- one token -/
theorem step {q : Q} {f : Nat} {ts x r : List UInt64} (hs : splitTok ts = some (x, r)) (ht : test q x r = true) (hf : ts.length < f + 1) (h : Sc (next q x r) f r) (hG : ts.length < G) : Sc q (f + 1) ts := by
  have hl := tok_lt hs
  rcases ts with _ | ⟨k, l⟩
  · cases hs
  unfold test at ht
  simp only [Bool.and_eq_true, tk_eq, scan_eq G (r.length + 1) r 0 0 0 0 0 0 (by omega) (by omega), plus_eq G f r (by omega) (by omega), dup_eq G f r x (by omega) (by omega), two_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩, t11⟩, t12⟩, t13⟩, t14⟩, t15⟩, t16⟩, t19⟩, t17⟩, t18⟩ := ht
  constructor
  · unfold noMatch; rw [hs]; simp only [t1, t2, h.ma, Bool.and_self]
  · unfold noNilLet; rw [hs]; simp only [h.ni, Bool.and_true]; exact t4
  · have := h.sw; unfold noSwap; rw [hs]; simp only [next] at this ⊢
    split
    · rename_i e; subst e; simp only [ite_true] at this; simpa [this] using t5
    · rename_i e; simpa [e] using this
  · unfold noWild; rw [hs]; simp only [t3, h.wi, Bool.and_self]
  · unfold noRw; rw [hs]; simp only [h.rw, Bool.and_true]; exact t6
  · have := h.op; unfold OpSpec.noOp; rw [hs]; simp only [next] at this ⊢; simp only [this, Bool.and_true]; simpa using t7
  · have := h.fu; unfold FunSpec.chk; rw [hs]; simp only [next] at this ⊢
    have h8 := of_decide_eq_false (by simpa only [Bool.not_eq_true'] using t8)
    have h9 : ¬ ((70 < x.headD 0 ∧ x.headD 0 < 74) ∨ (x = [8] ∧ FunSpec.hdK r = true)) := of_decide_eq_false (by simpa only [Bool.not_eq_true'] using t9)
    rw [ite_eq_right h8]; simp only [h9, ite_false]; exact this
  · unfold DotSpec.hasOpt; rw [hs]; simp only [h.ot, Bool.or_false]; simpa using t11
  · unfold AscSpec.noAsc; rw [hs]; simp only [h.a1, Bool.and_true]; rw [asc_eq (by simpa using t10)]; rfl
  · unfold AscSpec.noAsc; rw [hs]; simp only [h.a2, Bool.and_true]; rw [asc_eq (by simpa using t10)]; rfl
  · unfold AscSpec.noAsc; rw [hs]; simp only [h.a3, Bool.and_true]; rw [asc_eq (by simpa using t10)]; rfl
  · unfold AscSpec.noAsc; rw [hs]; simp only [h.a4, Bool.and_true]; rw [asc_eq (by simpa using t10)]; rfl
  · simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at t17
    have nd := nodot hs (by simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at t12; exact t12.2)
    unfold BldSpec.dot8; rw [hs]; simp only [h.d8]
    rw [ite_eq_right (fun c => (nd c.1).1 c.2.1), ite_eq_right (fun c => (nd c.1).2.1 c.2.1), ite_eq_right (fun c => (nd c.1).2.2 c.2.1), ite_eq_right t17.1.1.1.1.1.2, ite_eq_right t17.1.1.1.1.2, ite_eq_right t17.1.1.1.2, ite_eq_right t17.1.1.2, ite_eq_right t17.1.2]
    exact (splitTok_app hs).symm
  · unfold TypSpec.noTy; rw [hs]; simp only [h.ty, Bool.and_true]; exact t12
  · unfold BytSpec.has; rw [hs]; simp only [h.bt, Bool.or_false]; simpa using t13
  · unfold StrSpec.has; rw [hs]; simp only [h.tx, Bool.or_false]; simpa using t14
  · have hv := h.va; simp only [next] at hv
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 t15
    rw [e] at hv; exact val_ok hs e hv
  · intro c g hg
    have hb := h.ba c; simp only [next] at hb
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [List.length_cons] at hg
    have h88 : x ≠ [88] := by rintro rfl; simp at t14
    unfold splitTok at hs; simp only at hs; unfold LexSpec.cnt
    by_cases k5 : k = 5
    · subst k5; simp only [ite_true] at hs ⊢
      split at hs <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; simpa using hb g (by simp; omega)
    rw [ite_eq_right k5] at hs ⊢
    by_cases k14 : k = 14
    · subst k14; simp only [ite_true, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, true_or] at hs ⊢
      obtain ⟨w, r', h5, rfl, rfl⟩ := hs
      exact cnt_ident l.length l w r' g (Nat.le_refl _) h5 (by omega) (by simpa using hb)
    rw [ite_eq_right k14, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have k88 : k ≠ 88 := by rintro rfl; exact h88 rfl
    simp only [k14, k88, or_self, ite_false]
    have hb := hb g (by omega)
    by_cases k2 : k = 2
    · subst k2; simpa [Nat.add_assoc] using hb
    by_cases k13 : k = 13
    · subst k13; simpa [Nat.add_assoc] using hb
    simpa [k2, k13] using hb
  · have hn := h.na
    unfold splitTok at hs; simp only at hs; unfold NameSpec.okS
    by_cases k5 : k = 5
    · subst k5; simp only [ite_true] at hs ⊢
      split at hs <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact hn
    rw [ite_eq_right k5] at hs ⊢
    by_cases k14 : k = 14
    · subst k14; simp only [ite_true, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hs ⊢
      obtain ⟨w, r', h5, rfl, rfl⟩ := hs
      rw [skip_ident _ _ _ _ (Nat.le_refl _) h5]; exact hn
    rw [ite_eq_right k14, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rw [ite_eq_right k14]
    by_cases k1 : k = 1
    · subst k1
      simp only [ite_true]
      rcases hd : NameSpec.dn l with _ | w
      · exact hn
      · unfold nmOk at t16; rw [hd] at t16; simp at t16; simp [t16, hn]
    rw [ite_eq_right k1]; exact hn
  · unfold BldSpec.has; rw [ite_eq_right (by simp), hs]; simp only [h.bh, Bool.or_false]; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at t17 ⊢
    exact ⟨⟨⟨t17.1.1.1.1.1.1.1.1, t17.1.1.1.1.1.1.1.2⟩, t17.1.1.1.1.1.1.2⟩, t17.2⟩
  · unfold noBare; rw [hs]; simp only [t18, Bool.true_and]; exact h.bb
  · unfold SmlSpec.noSml; rw [hs]; simp only [t19, Bool.true_and]; exact h.sm

theorem good_nil : Good [] := by
  intro q f hq hf
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
  simp only [rest, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hq
  constructor <;> try rfl
  · unfold ValSpec.noVal; simp [splitTok, h3]
  · intro k g hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp [LexSpec.cnt, h4]

theorem go_ok : ∀ (n : Nat) (q : Q) (f : Nat) (ts r : List UInt64), go n q ts = some r → Good r → ts.length < f → ts.length < G → Sc q f ts
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, q, f, ts, r, h, hr, hf, hG => by
    unfold go at h
    split at h
    · split at h
      · cases h; exact hr q f (by assumption) hf
      · cases h
    rw [tk_eq] at h
    rcases hs : splitTok ts with _ | ⟨x, r'⟩ <;> rw [hs] at h <;> simp only [reduceCtorEq] at h
    split at h
    · have hl := tok_lt hs
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      exact step hs (by assumption) hf (go_ok n _ f r' r h hr (by omega) (by omega)) hG
    · cases h

/-- **one def in front of a good text** -/
theorem good_def {t r : List UInt64} (h : one t = some r) (hr : Good r) (hG : (1 :: t).length < G) : Good (1 :: t) := by
  intro q f hq hf
  simp only [rest, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hq
  unfold one at h
  split at h
  · rename_i hn
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_cons] at hf hG
    have g1 := go_ok _ N f t r h hr (by omega) (by omega)
    have v : val q [1] = some ([0], 0) := by unfold val; simp [h3]; decide
    have g2 : Sc (next q [1] t) f t := by
      have e : next q [1] t = ⟨false, 0, [1], [0], 0, q.m, q.m, false, [], SmlSpec.nxt SmlSpec.s0 [1]⟩ := by simp [next, v, h1, h2, h4, bdB, bdL, SmlSpec.nxt_def h5]
      rw [e]
      exact { g1 with ba := fun k g hg => by simpa [N, Nat.add_assoc] using g1.ba (k + q.m) g hg }
    refine step (x := [1]) rfl ?_ (by simpa using hf) g2 (by simpa using hG)
    unfold test; rw [v]
    have a : OpSpec.fn [1] = none := by decide
    have b : (TypSpec.pieces []).length = 1 := by decide
    have y : SmlSpec.tst q.y [1] = true := by unfold SmlSpec.tst; rw [h5, a]; simp [SmlSpec.isNm]
    simp only [hn, h1, h2, a, y]
    simp [asc, isNew, MATCH, WITH, WILD, DotSpec.OPTW, DotSpec.NONEW, DotSpec.SOMEW, BldSpec.T, BldSpec.B, BldSpec.C, BldSpec.D, BldSpec.M64, BldSpec.M32, BldSpec.nm, bdT, lst]
  · cases h
end Scan
