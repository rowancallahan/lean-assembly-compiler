/- Nano/Lexer/BldSound7: the building stage against `BldSpec`, seventh part: the clauses of an equation, and a whole def. -/
import Nano.Lexer.BldSound6
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

theorem drop_nil {i : UInt64} (hi : i.toNat ≤ t.length) (L : t.length < 16777216) : t.drop i.toNat = [] ↔ i = bsize t := by
  rw [List.drop_eq_nil_iff, ← UInt64.toNat_inj, bsize_toNat L]; omega

/-- **`t421` is `arms`** -/
theorem t421_eq (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) : ∀ (n f : Nat) (i : UInt64) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f → t421 n t s i o ≠ [] →
    ∃ w, form.arms cx f (t.drop i.toNat) = some w ∧ t421 n t s i o = o ++ w
  | 0, _, _, _, _, _, h => absurd rfl h
  | _, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, h1, h2, h => by
    simp only [t421] at h ⊢
    simp only [form.arms]
    by_cases k18 : bget t i = 18
    case neg => rw [ite_eq_right (bN k18), h0, ite_eq_right (show ¬ ((if (t402 16777216 t i 0 == 1) = true then (0 : UInt64) else 14) == 19) = true by split <;> decide)] at h; exact absurd rfl h
    rw [ite_eq_left (bT k18)] at h ⊢
    have T := t140_sound 19 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L h1 (by simp) (by simp)
    rw [show (0 : UInt64).toNat = 0 from rfl] at T
    generalize t140 16777216 t i 19 0 = c at *
    by_cases hs : t402 16777216 t i c = 1
    · rw [ite_eq_left (bT hs), ite_eq_right (by decide)] at h; exact absurd rfl h
    rw [ite_eq_right (bN hs)] at h ⊢
    by_cases k19 : bget t c = 19
    case neg => rw [ite_eq_right (bN k19)] at h; exact absurd rfl h
    rw [ite_eq_left (bT k19)] at h ⊢
    obtain ⟨c0, c1, c2, c3, c4⟩ := at_c L h0 (by decide) (by decide) k19
    obtain ⟨T1, T2, T3⟩ := T c0
    have H := t402_eq L (e := c) T2 16777216 ((t.drop i.toNat).length + 1) i (by omega) (by simp) h1
    rw [bF hs] at H
    rw [ite_eq_right (Classical.not_not.2 ((head_drop t i 18 (by decide)).2 k18)), T3, Option.bind_some]
    dsimp only
    rw [show (t.drop c.toNat).length = t.length - c.toNat from List.length_drop, ← H, ite_eq_right (by rintro (x | x); exact x c1; exact absurd x (by decide)), c4]
    have O : t26 (t280 111 (t26 (t6 16777216 t i c o) 15)) 19 = o ++ (slice t i.toNat c.toNat ++ [15] ++ BldSpec.O ++ [19]) := by
      rw [t6_eq _ t _ _ _ L T2 T1 (by omega), t280_nm]; simp [bpush, BldSpec.O]
    rw [O] at h ⊢
    have I := t415_good L h0 S 16777216 (8 * (t.length - c.toNat) + 16) 0 0 2 0 (c + 1) (o ++ (slice t i.toNat c.toNat ++ [15] ++ BldSpec.O ++ [19])) BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (by decide) (by decide) (by omega) (by simp [rk]; omega)
    generalize t415 16777216 t s 0 0 2 0 (c + 1) (o ++ (slice t i.toNat c.toNat ++ [15] ++ BldSpec.O ++ [19])) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases r0 : r = 0
    · rw [ite_eq_left (bT r0)] at h; exact absurd rfl h
    rw [ite_eq_right (bN r0)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 0) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    by_cases re : r = bsize t
    · rw [ite_eq_left (bT re), ite_eq_left ((drop_nil I3 L).2 re)]
      exact ⟨_, rfl, by rw [I2]; simp⟩
    · rw [ite_eq_right (bN re)] at h ⊢; rw [ite_eq_right (fun x => re ((drop_nil I3 L).1 x))]
      obtain ⟨w', J1, J2⟩ := t421_eq L h0 S n f r o1 I3 (by omega) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2, I2]; simp⟩

/-- the table of the building defs, with three words in front -/
def Tab (s : Buf) (ds : Defs) : Prop := 3 ≤ s.length ∧ s.drop 3 = ds.flatten ∧ ∀ d ∈ ds, Tk d ∧ d.head? = some 14

theorem set3 {s : Buf} (h : 3 ≤ s.length) (a b c : UInt64) :
    (bset (bset (bset s 0 a) 1 b) 2 c).length = s.length ∧ (bset (bset (bset s 0 a) 1 b) 2 c).drop 3 = s.drop 3 ∧ ∀ u : Buf, bget (bset (bset (bset s 0 a) 1 b) 2 c ++ u) 0 = a ∧ bget (bset (bset (bset s 0 a) 1 b) 2 c ++ u) 1 = b ∧ bget (bset (bset (bset s 0 a) 1 b) 2 c ++ u) 2 = c := by
  match s, h with
  | x :: y :: z :: l, _ => simp [bset, bget]

theorem tk_M : Tk M := ⟨by decide, fun r => by simp [M, splitTok, identTok]⟩

theorem slice_drop {i e k : Nat} : (slice t i e).drop k = slice t (i + k) e := by
  unfold slice; rw [List.drop_take, List.drop_drop]; congr 1; omega

/-- **`t422` is `form`** -/
theorem t422_eq (L : t.length < 16777216) (h0 : bget t 0 = 14) {r : UInt64} {n : W} {s0 : Buf} {ds : Defs} (hT : Tab s0 ds) (hr : r.toNat ≤ t.length) (hr1 : 2 ≤ r.toNat) (hn : slice t 0 r.toNat = n) (hN : Tk n) (hN14 : n.head? = some 14)
    (hs : s0.length + t.length < 16777216 + 2) (o : Buf) (h : (t422 t r s0 o).1 ≠ 0) :
    ∃ w b, form ds n (t.drop r.toNat) = some (w, b) ∧ (t422 t r s0 o).2.2 = o ++ w ∧ Tab (t422 t r s0 o).2.1 (if b then ds ++ [n] else ds) ∧ (t422 t r s0 o).2.1.length ≤ s0.length + r.toNat ∧ (b = false → (t422 t r s0 o).2.1.length = s0.length) ∧
      (b = true → r.toNat + 2 ≤ t.length) := by
  have lT : (t.drop r.toNat).length = t.length - r.toNat := List.length_drop
  unfold t422 at h ⊢
  unfold form
  dsimp only at h ⊢
  have E := t140_sound 9 (by decide) (by decide) 16777216 ((t.drop r.toNat).length + 1) t r 0 L hr (by simp) (by simp)
  have EP := t140_path L 9 16777216 r 0
  have C := t140_sound 8 (by decide) (by decide) 16777216 ((t.drop r.toNat).length + 1) t r 0 L hr (by simp) (by simp)
  have CP := t140_path L 8 16777216 r 0
  rw [show (0 : UInt64).toNat = 0 from rfl] at E C
  generalize t140 16777216 t r 9 0 = e at *
  generalize t140 16777216 t r 8 0 = c at *
  by_cases e0 : e = 0
  · rw [ite_eq_left (bT e0), ite_eq_left (by decide)] at h; exact absurd rfl h
  by_cases c0 : c = 0
  · rw [ite_eq_right (bN e0), ite_eq_left (bT c0), ite_eq_left (by decide)] at h; exact absurd rfl h
  obtain ⟨E1, E2, E3⟩ := E e0; have EP := EP e0
  obtain ⟨C1, C2, C3⟩ := C c0; have CP := CP c0
  rw [E3, Option.bind_some, C3, Option.bind_some]
  dsimp only
  rw [ite_eq_right (bN e0), ite_eq_right (bN c0)] at h ⊢
  -- the end of the type
  have B : ∀ b, (if (c == bsize t) = true then bsize t else t140 16777216 t c 18 0) = b → b ≠ 0 →
      c.toNat ≤ b.toNat ∧ b.toNat ≤ t.length ∧ Path t c b ∧ (if t.drop c.toNat = [] then some ([], []) else upto 18 ((t.drop c.toNat).length + 1) (t.drop c.toNat) 0) = some (slice t c.toNat b.toNat, t.drop b.toNat) := by
    intro b hb b0
    by_cases cl : c = bsize t
    · rw [ite_eq_left (bT cl), ← cl] at hb; subst hb
      have x := (drop_nil C2 L).2 cl
      exact ⟨Nat.le_refl _, C2, .nil c, by rw [ite_eq_left x, slice_nil, x]⟩
    · rw [ite_eq_right (bN cl)] at hb
      have T := t140_sound 18 (by decide) (by decide) 16777216 ((t.drop c.toNat).length + 1) t c 0 L C2 (by simp) (by simp)
      have TP := t140_path L 18 16777216 c 0
      rw [hb] at T TP; obtain ⟨T1, T2, T3⟩ := T b0
      exact ⟨T1, T2, TP b0, by rw [ite_eq_right (fun x => cl ((drop_nil C2 L).1 x))]; exact T3⟩
  generalize (if (c == bsize t) = true then bsize t else t140 16777216 t c 18 0) = b at *
  by_cases b0 : b = 0
  · rw [ite_eq_left (bT b0)] at h; exact absurd rfl h
  obtain ⟨B1, B2, B3, B4⟩ := B b rfl b0
  rw [ite_eq_right (bN b0)] at h ⊢
  rw [B4, Option.bind_some]
  dsimp only
  have eL : t.drop e.toNat = [] ↔ e = bsize t := drop_nil E2 L
  have bL : t.drop b.toNat = [] ↔ b = bsize t := drop_nil B2 L
  have lb := bsize_toNat L
  -- the input
  have PI : Path t r (if (e == bsize t) = true then c else e) := by split <;> assumption
  have IE : (if t.drop e.toNat = [] then slice t r.toNat c.toNat else slice t r.toNat e.toNat) = slice t r.toNat (if (e == bsize t) = true then c else e).toNat := by
    by_cases x : e = bsize t
    · rw [ite_eq_left (eL.2 x), ite_eq_left (bT x)]
    · rw [ite_eq_right (fun y => x (eL.1 y)), ite_eq_right (bN x)]
  have PIl : (if (e == bsize t) = true then c else e).toNat ≤ t.length := by split <;> assumption
  rw [IE, lT]
  have X := t417_eq L PI PIl 16777216 (t.length - r.toNat + 1) (by omega) (by omega) (by omega)
  generalize t417 16777216 t r (if (e == bsize t) = true then c else e) = x at *
  generalize inp (t.length - r.toNat + 1) (slice t r.toNat (if (e == bsize t) = true then c else e).toNat) = xw at *
  have X1 : Rng t x (if (x == 0) = true then 0 else t0 t x) xw := by
    rcases X with ⟨x1, x2⟩ | ⟨x1, x2, x3, x4, x5⟩
    · rw [ite_eq_left (bT x1), x1, x2]; exact rng_none
    · rw [ite_eq_right (bN x4)]; exact .inr ⟨x2, by omega, x5⟩
  generalize (if (x == 0) = true then 0 else t0 t x) = y at *
  have X2 : (xw = [] ∧ ¬ x < y) ∨ (x.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ xw = slice t x.toNat y.toNat) := by
    rcases X1 with ⟨x1, x2, x3⟩ | x1
    · exact .inl ⟨x3, by rw [x1, x2]; decide⟩
    · exact .inr x1
  have BR := t418_eq L X2 16777216 (t.length - r.toNat + 1) 0 r (by omega) (by omega) hr
  have HS := t402_eq L (e := bsize t) (by omega) 16777216 (t.length - r.toNat + 1) r (by omega) (by omega) hr
  rw [lb, Nat.sub_self] at HS
  -- the state
  obtain ⟨T1, T2, T3⟩ := hT
  obtain ⟨S1, S2, S3⟩ := set3 T1 (bsize s0) x y
  have ls0 : s0.length < 16777216 := by omega
  generalize bset (bset (bset s0 0 (bsize s0)) 1 x) 2 y = s at *
  have g0 : bget s 0 = bsize s0 ∧ bget s 1 = x ∧ bget s 2 = y := by have := S3 []; rwa [List.append_nil] at this
  have S : RepS t s ⟨ds, xw, []⟩ := ⟨by omega, by omega, by rw [S2]; exact T2, fun d hd => (T3 d hd).1, fun d hd => (T3 d hd).2, by rw [g0.2.1, g0.2.2]; exact X1, by rw [g0.1, bsize_toNat ls0]; omega,
    .inl ⟨rfl, by rw [g0.1, bsize_toNat ls0, List.drop_eq_nil_of_le (by omega)]⟩⟩
  have Ts : Tab s ds := ⟨by omega, by rw [S2]; exact T2, T3⟩
  -- the state with the def's own name
  have nl : n.length = r.toNat := by rw [← hn, slice_len (by omega) hr]; omega
  have s1 : t6 16777216 t 0 r s = s ++ n := by rw [t6_eq _ t _ _ _ L hr (by simp) (by simp; omega)]; rw [show (0 : UInt64).toNat = 0 from rfl, hn]
  have T' : Tab (s ++ n) (ds ++ [n]) := by
    refine ⟨by simp; omega, by rw [List.drop_append_of_le_length (by omega), S2, T2]; simp, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with x | x
    · exact T3 d x
    · rw [List.mem_singleton.1 x]; exact ⟨hN, hN14⟩
  have S' : r.toNat + 2 ≤ t.length → RepS t (s ++ n) ⟨ds ++ [n], xw, n⟩ := fun hh =>
    ⟨by rw [List.length_append]; omega, T'.1, T'.2.1, fun d hd => (T'.2.2 d hd).1, fun d hd => (T'.2.2 d hd).2, by rw [(S3 n).2.1, (S3 n).2.2]; exact X1, by rw [(S3 n).1, bsize_toNat ls0, List.length_append]; omega,
      .inr ⟨hN, [], by rw [(S3 n).1, bsize_toNat ls0, ← S1, List.drop_left]; simp⟩⟩
  -- nothing is built: a condition's mode
  have all : (t415 16777216 t s 2 0 0 0 r o).1 ≠ 0 → ∃ w b, (tr ⟨ds, xw, []⟩ (8 * (t.length - r.toNat) + 16) 2 0 [] [] (t.drop r.toNat)).map (fun (w, _) => (w, false)) = some (w, b) ∧ (t415 16777216 t s 2 0 0 0 r o).2 = o ++ w ∧
      Tab s (if b then ds ++ [n] else ds) ∧ s.length ≤ s0.length + r.toNat ∧ (b = false → s.length = s0.length) ∧ (b = true → r.toNat + 2 ≤ t.length) := by
    intro h
    obtain ⟨w, I1, I2, -⟩ := use (t415_good L h0 S 16777216 (8 * (t.length - r.toNat) + 16) 2 0 0 0 r o [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) hr (by simp [rk]; omega) h) (k := 2) rfl
    rw [I1]
    exact ⟨w, false, rfl, I2, Ts, by omega, fun _ => S1, fun c => absurd c (by decide)⟩
  have BS : ((if (t402 16777216 t r (bsize t) == 1) = true then 1 else t418 16777216 t x y 0 r) == 1) = (has 0 (t.length - r.toNat + 1) (t.drop r.toNat) || bare xw (t.length - r.toNat + 1) 0 (t.drop r.toNat)) := by
    rw [← HS, ← BR]; by_cases q : t402 16777216 t r (bsize t) = 1 <;> simp [q]
  rw [← BS]
  by_cases bs : ((if (t402 16777216 t r (bsize t) == 1) = true then 1 else t418 16777216 t x y 0 r) == 1) = true
  case neg =>
    rw [ite_eq_right bs, ite_eq_left (show ((1 : Nat) == 1) = true by decide)] at h ⊢
    rw [ite_eq_left (Bool.eq_false_iff.2 bs)]
    dsimp only at h ⊢
    by_cases w0 : (t415 16777216 t s 2 0 0 0 r o).1 = 0
    · rw [ite_eq_left (bT w0)] at h; exact absurd rfl h
    exact all w0
  rw [ite_eq_left bs] at h ⊢; rw [ite_eq_right (by rw [bs]; decide)]
  -- the name is `m`
  have MN : (t284 1 t 1 109 == 1) = true ↔ n = M := by
    have T := t284_eq L 1 1 109 (by simp; omega)
    have hd := head_bget t 0 (by simp; omega)
    rw [h0, show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at hd
    have P : M.isPrefixOf t = (M == n) := by
      have : t = n ++ t.drop r.toNat := by rw [← hn]; simp [slice]
      rw [this]; exact tk_pfx tk_M hN
    rw [T, show (1 : UInt64).toNat = 0 + 1 from rfl]
    have Q : M.isPrefixOf t = (chars 1 109).isPrefixOf (t.drop (0 + 1)) := by
      conv => lhs; rw [hd]
      rw [show M = 14 :: chars 1 109 by decide]; simp [List.isPrefixOf]
    rw [← Q, P, beq_iff_eq]; exact eq_comm
  -- all words read
  have fin : ∀ q : UInt64 × Buf, q.1.toNat ≤ t.length → (t.drop q.1.toNat = [] ↔ q.1 = bsize t) := fun q hq => drop_nil hq L
  by_cases nM : n = M
  · rw [ite_eq_left (MN.2 nM), ite_eq_right (show ¬ ((2 : Nat) == 1) = true by decide), ite_eq_left (show ((2 : Nat) == 2) = true by decide)] at h ⊢; rw [ite_eq_left nM]
    by_cases el : e = bsize t
    · rw [ite_eq_left (bT el)] at h; exact absurd rfl h
    rw [ite_eq_right (bN el)] at h ⊢; rw [ite_eq_right (fun q => el (eL.1 q))]
    have ll : e.toNat < t.length := Nat.lt_of_le_of_ne E2 (fun q => el (UInt64.toNat_inj.1 (by rw [lb]; exact q)))
    have e1 := add1 (p := e) (by omega)
    have O : t26 (t280 101 (t26 (t280 111 (t26 (t26 (t6 16777216 t r e o) 9) 2)) 9)) 13 = o ++ (slice t r.toNat e.toNat ++ [9, LET] ++ BldSpec.O ++ [9] ++ NIL ++ [13]) := by
      rw [t6_eq _ t _ _ _ L E2 E1 (by omega), t280_nm, t280_nm]; simp [bpush, BldSpec.O, NIL, LET]
    rw [O] at h ⊢
    have I := t415_good L h0 S 16777216 (8 * (t.length - r.toNat) + 16) 0 0 2 0 (e + 1) (o ++ (slice t r.toNat e.toNat ++ [9, LET] ++ BldSpec.O ++ [9] ++ NIL ++ [13])) BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (by decide) (by decide) (by omega) (by simp [rk]; omega)
    generalize t415 16777216 t s 0 0 2 0 (e + 1) (o ++ (slice t r.toNat e.toNat ++ [9, LET] ++ BldSpec.O ++ [9] ++ NIL ++ [13])) = q1 at *
    obtain ⟨q, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases ql : q = bsize t
    case neg => rw [ite_eq_right (bN ql)] at h; exact absurd rfl h
    have q0 : q ≠ 0 := by rintro rfl; have := congrArg UInt64.toNat ql; rw [lb] at this; simp at this; omega
    obtain ⟨w, I1, I2, I3, -⟩ := use (I q0) (k := 0) rfl
    dsimp only at I1 I2 I3
    rw [tail_drop L ll, I1, Option.bind_some]
    dsimp only
    rw [ite_eq_left ((drop_nil I3 L).2 ql)]
    exact ⟨_, false, rfl, by rw [I2]; simp, Ts, by omega, fun _ => S1, fun c => absurd c (by decide)⟩
  rw [ite_eq_right (fun q => nM (MN.1 q))] at h ⊢; rw [ite_eq_right nM]
  have CE : ((if e < bsize t then (if (b == bsize t) = true then 1 else if e < b then 1 else 0) else 0 : Nat) == 1) = true ↔ (t.drop e.toNat ≠ [] ∧ (t.drop b.toNat = [] ∨ (t.drop b.toNat).length < (t.drop e.toNat).length)) := by
    rw [ne_eq, eL, bL, List.length_drop, List.length_drop]
    by_cases q1 : e = bsize t
    · subst q1; rw [ite_eq_right (fun c => by have := UInt64.lt_iff_toNat_lt.1 c; omega)]; simp
    have ll : e.toNat < t.length := Nat.lt_of_le_of_ne E2 (fun q => q1 (UInt64.toNat_inj.1 (by rw [lb]; exact q)))
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega))]
    by_cases q2 : b = bsize t
    · rw [ite_eq_left (bT q2)]; exact ⟨fun _ => ⟨q1, .inl q2⟩, fun _ => rfl⟩
    rw [ite_eq_right (bN q2)]
    have lb' : b.toNat < t.length := Nat.lt_of_le_of_ne B2 (fun q => q2 (UInt64.toNat_inj.1 (by rw [lb]; exact q)))
    by_cases q3 : e < b
    · rw [ite_eq_left q3]; have := UInt64.lt_iff_toNat_lt.1 q3; exact ⟨fun _ => ⟨q1, .inr (by omega)⟩, fun _ => rfl⟩
    · rw [ite_eq_right q3]; have := (not_congr UInt64.lt_iff_toNat_lt).1 q3
      exact ⟨fun c => absurd c (by decide), by rintro ⟨-, c | c⟩; exact absurd c q2; omega⟩
  have gl : (slice t r.toNat c.toNat).length = c.toNat - r.toNat := slice_len C1 C2
  by_cases c3 : t.drop e.toNat ≠ [] ∧ (t.drop b.toNat = [] ∨ (t.drop b.toNat).length < (t.drop e.toNat).length)
  · -- `def f .. : List UInt8 := ..`
    rw [ite_eq_left (CE.2 c3)] at h ⊢; rw [ite_eq_left c3]
    have ll : e.toNat < t.length := Nat.lt_of_le_of_ne E2 (fun q => c3.1 (eL.2 (UInt64.toNat_inj.1 (by rw [lb]; exact q))))
    have e1 := add1 (p := e) (by omega)
    rw [gl, slice_drop, slice_drop, show r.toNat + (c.toNat - r.toNat + 1) = c.toNat + 1 by omega, show r.toNat + (c.toNat - r.toNat) = c.toNat by omega]
    by_cases T0 : c < e ∧ t420 t (c + 1) e = 1
    case neg =>
      have hm : (if c < e then (if (t420 t (c + 1) e == 1) = true then 3 else 1) else 1 : Nat) = 1 := by
        by_cases q : c < e
        · rw [ite_eq_left q, ite_eq_right (bN (fun x => T0 ⟨q, x⟩))]
        · rw [ite_eq_right q]
      rw [hm, ite_eq_left (show ((1 : Nat) == 1) = true by decide)] at h ⊢
      have hL : isL (slice t (c.toNat + 1) e.toNat) = false := by
        by_cases q : c < e
        · have q' := UInt64.lt_iff_toNat_lt.1 q
          have c1 := add1 (p := c) (by omega)
          rw [← c1, ← t420_eq L (by omega) E2]; exact bF (fun x => T0 ⟨q, x⟩)
        · have q' := (not_congr UInt64.lt_iff_toNat_lt).1 q
          unfold slice; rw [show e.toNat - (c.toNat + 1) = 0 by omega]; rfl
      rw [ite_eq_left hL]
      dsimp only at h ⊢
      by_cases w0 : (t415 16777216 t s 2 0 0 0 r o).1 = 0
      · rw [ite_eq_left (bT w0)] at h; exact absurd rfl h
      exact all w0
    obtain ⟨ce, T0⟩ := T0
    have ce' := UInt64.lt_iff_toNat_lt.1 ce
    have c1 := add1 (p := c) (by omega)
    rw [ite_eq_left ce, ite_eq_left (bT T0), ite_eq_right (show ¬ ((3 : Nat) == 1) = true by decide), ite_eq_right (show ¬ ((3 : Nat) == 2) = true by decide), ite_eq_left (show ((3 : Nat) == 3) = true by decide)] at h ⊢
    have IL := t420_eq L (a := c + 1) (b := e) (by omega) E2
    rw [T0, c1] at IL
    have big : c.toNat + 2 ≤ e.toNat := by
      apply Classical.byContradiction; intro q
      unfold slice at IL; rw [show e.toNat - (c.toNat + 1) = 0 by omega, List.take_zero] at IL; exact absurd IL (by decide)
    rw [ite_eq_right (show ¬ isL (slice t (c.toNat + 1) e.toNat) = false by rw [← IL]; decide)]
    have O : t26 (t6 16777216 t c e (t26 (t26 (t26 (t280 111 (t26 (t6 16777216 t r c o) 6)) 8) 4) 7)) 9 = o ++ (slice t r.toNat c.toNat ++ bnd BldSpec.O [4] ++ slice t c.toNat e.toNat ++ [9]) := by
      rw [t6_eq _ t _ _ _ L E2 (by omega) (by omega), t6_eq _ t _ _ _ L C2 C1 (by omega), t280_nm]; simp [bpush, bnd, BldSpec.O]
    rw [O, s1] at h ⊢
    have I := t415_good L h0 (S' (by omega)) 16777216 (8 * (t.length - r.toNat) + 16) 0 0 2 0 (e + 1) (o ++ (slice t r.toNat c.toNat ++ bnd BldSpec.O [4] ++ slice t c.toNat e.toNat ++ [9])) BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (by decide) (by decide) (by omega) (by simp [rk]; omega)
    generalize t415 16777216 t (s ++ n) 0 0 2 0 (e + 1) (o ++ (slice t r.toNat c.toNat ++ bnd BldSpec.O [4] ++ slice t c.toNat e.toNat ++ [9])) = q1 at *
    obtain ⟨q, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases ql : q = bsize t
    case neg => rw [ite_eq_right (bN ql)] at h; exact absurd rfl h
    have q0 : q ≠ 0 := by rintro rfl; have := congrArg UInt64.toNat ql; rw [lb] at this; simp at this; omega
    obtain ⟨w, I1, I2, I3, -⟩ := use (I q0) (k := 0) rfl
    dsimp only at I1 I2 I3
    rw [tail_drop L ll, I1, Option.bind_some]
    dsimp only
    rw [ite_eq_left ((drop_nil I3 L).2 ql)]
    exact ⟨_, true, rfl, by rw [I2]; simp, T', by rw [List.length_append]; omega, fun c => absurd c (by decide), fun _ => by omega⟩
  -- an equation
  rw [ite_eq_right (fun q => c3 (CE.1 q))] at h ⊢; rw [ite_eq_right c3]
  obtain ⟨A1, A2, A3⟩ := t419_eq L B2 16777216 ((slice t c.toNat b.toNat).length + 1) c b (by omega) B3 (by omega) (by rw [slice_len B1 B2]; omega) (Nat.le_refl _)
  rw [slice_nil] at A1
  rw [A1]
  have ca : c.toNat ≤ (t419 16777216 t c b b).toNat := by rcases A3 with q | q; rw [q]; exact B1; omega
  have IL := t420_eq L A2 B2
  generalize t419 16777216 t c b b = a at *
  by_cases T0 : t420 t a b = 1
  case neg =>
    rw [ite_eq_right (bN T0), ite_eq_left (show ((1 : Nat) == 1) = true by decide)] at h ⊢
    rw [ite_eq_left (by rw [← IL]; exact bF T0)]
    dsimp only at h ⊢
    by_cases w0 : (t415 16777216 t s 2 0 0 0 r o).1 = 0
    · rw [ite_eq_left (bT w0)] at h; exact absurd rfl h
    exact all w0
  rw [ite_eq_left (bT T0), ite_eq_right (show ¬ ((4 : Nat) == 1) = true by decide), ite_eq_right (show ¬ ((4 : Nat) == 2) = true by decide), ite_eq_right (show ¬ ((4 : Nat) == 3) = true by decide)] at h ⊢
  rw [T0] at IL
  have ab : a.toNat < b.toNat := by
    apply Classical.byContradiction; intro q
    rw [show b.toNat = a.toNat by omega, slice_nil] at IL; exact absurd IL (by decide)
  have big : c.toNat < a.toNat := by
    rcases A3 with q | q
    · rw [q] at ab; omega
    · exact q
  rw [ite_eq_right (show ¬ isL (slice t a.toNat b.toNat) = false by rw [← IL]; decide)]
  have TK : (slice t c.toNat b.toNat).take ((slice t c.toNat b.toNat).length - (slice t a.toNat b.toNat).length) = slice t c.toNat a.toNat := by
    rw [slice_len B1 B2, slice_len A2 B2]; unfold slice; rw [List.take_take]; congr 1; omega
  have O : t6 16777216 t a b (t26 (t26 (t6 16777216 t r a o) 4) 17) = o ++ (slice t r.toNat c.toNat ++ slice t c.toNat a.toNat ++ [4, 17] ++ slice t a.toNat b.toNat) := by
    rw [t6_eq _ t _ _ _ L B2 A2 (by omega), t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), slice_app (t := t) (i := r.toNat) (j := c.toNat) (k := a.toNat) C1 ca]; simp [bpush]
  rw [TK]
  rw [O, s1] at h ⊢
  dsimp only at h ⊢
  have R0 : t421 16777216 t (s ++ n) b (o ++ (slice t r.toNat c.toNat ++ slice t c.toNat a.toNat ++ [4, 17] ++ slice t a.toNat b.toNat)) ≠ [] := by
    intro q; rw [q] at h; exact absurd rfl h
  obtain ⟨w, J1, J2⟩ := t421_eq L h0 (S' (by omega)) 16777216 (8 * (t.length - r.toNat) + 16) b _ B2 (by omega) R0
  rw [J1]
  exact ⟨_, true, rfl, by rw [J2]; simp, T', by rw [List.length_append]; omega, fun c => absurd c (by decide), fun _ => by omega⟩

end BldSpec
