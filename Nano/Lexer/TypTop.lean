/- Nano/Lexer/TypTop: the declarations (`t253`) against `TypSpec.top`. -/
import Nano.Lexer.TypNew
import Nano.Lexer.NameSound
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### sizes, whatever the text is -/
theorem t235_len {j c : UInt64} : ∀ (n : Nat) (i : UInt64) (u : Buf), (t235 n t i j c u).length ≤ u.length + 2 * n
  | 0, _, _ => by simp [t235]
  | n + 1, i, u => by
    simp only [t235]; split
    · have := t235_len (j := j) (c := c) n (t0 t i) (t26 (t26 u (i + 1)) c); simp [bpush] at this ⊢; omega
    · omega
theorem t236_len {h : UInt64} : ∀ (n : Nat) (i : UInt64) (u o : Buf), (t236 n t h i u o).2.1.length ≤ u.length + (2 * 16777216) * n
  | 0, _, _, _ => by simp [t236]
  | n + 1, i, u, o => by
    have k : ∀ i j c, (t235 16777216 t i j c u).length ≤ u.length + 2 * 16777216 := fun i j c => t235_len _ _ _
    simp only [t236]
    have IH := fun i u' o => t236_len (h := h) n i u' o
    generalize 16777216 = F at k IH ⊢
    generalize t234 F t (i + 1) = j
    generalize t232 t u h (j + 1) = rc
    have k := k (i + 1) j rc.2
    rw [Nat.mul_add, Nat.mul_one]
    have := IH (rc.1 + 1) (t235 F t (i + 1) j rc.2 u) (t26 (t233 t u (j + 1) rc.1 rc.2 (t6 F t i (j + 1) o)) 7)
    generalize 2 * F * n = x at this ⊢
    repeat' split
    all_goals first | exact Nat.le_add_right _ _ | exact Nat.le_trans this (by omega)
theorem t237_len {h : UInt64} : ∀ (n : Nat) (i : UInt64) (u o : Buf), (t237 n t h i u o).2.1.length ≤ u.length + 2 * n
  | 0, _, _, _ => by simp [t237]
  | n + 1, i, u, o => by
    simp only [t237]
    split
    · simp only; omega
    · split
      · refine Nat.le_trans (t237_len n _ _ _) ?_
        simp [bpush]; omega
      · simp [bpush]; omega
theorem t241_zero (h0 : bget t 0 = 0) {B : Nat} (hB : B ≤ 2 ^ 62) (h z a b v : UInt64) (u o : Buf) (hu : u.length + 134217762 < B) : BadB B (t241 t h 0 z a b v u o).1 := by
  obtain ⟨F, hF⟩ : ∃ F : Nat, F = 16777216 := ⟨_, rfl⟩
  unfold t241
  rw [← hF]
  dsimp only
  generalize hy : t159 F t (0 + 1) a b u = y
  have l1 : y.2.2.length ≤ u.length + 2 * F := by rw [← hy]; exact t159_len _ _ _ _
  obtain ⟨e, a1, u0⟩ := y
  dsimp only at l1 ⊢
  simp only [h0, show ((0 : UInt64) == 18) = false from rfl, Bool.false_eq_true, ite_false]
  refine t239_zero hB _ _ _ _ _ _ _ ?_
  generalize hp : t238 F t _ (a1 + 2) b u0 = p
  have : p.2.length ≤ u0.length + 2 * F := by rw [← hp]; exact t238_len _ _ _ _
  split <;> simp [bpush] <;> omega
theorem bad_get {B : Nat} (h : BadB B u) (hB : B ≤ 2 ^ 62 := by omega) : bget u (bsize u - 1) = 0 := by
  obtain ⟨⟨v, rfl⟩, h⟩ := h
  have e : (bsize (v ++ [(0 : UInt64)])).toNat = v.length + 1 := by rw [size_nat (by omega)]; simp
  rw [BufL.bget_eq_getD, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e]; simp
theorem last_get {v : W} {j : UInt64} (hu : u = v ++ [j]) (h : u.length < 2 ^ 62) : bget u (bsize u - 1) = j := by
  subst hu
  have e : (bsize (v ++ [j])).toNat = v.length + 1 := by rw [size_nat (by omega)]; simp
  rw [BufL.bget_eq_getD, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e]; simp
/-- the parts of `t253`: the name is new; a structure; a fuel loop; a def -/
def newC (t u : Buf) (h i : UInt64) : UInt64 :=
  if bget t (i + 1) == 14 then if t0 t (i + 1) == 0 then 0 else if 16777216 < bsize u then 0
        else if t202 16777216 t u (i + 2) h == 0 then t201 16777216 t (i + 2) else 0 else 0
/-- where the text goes on after the fields end at `r` (0: reject) -/
def strR (t u : Buf) (i j r a b : UInt64) : UInt64 :=
  if bget t j == 106 then if j4 t (i + 2) == 1 then 0 else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if a == b then 0 else if b == a + 2 then (if bget u (a + 1) == 37 then 0 else r) else r else 0
def strC (F : Nat) (t u : Buf) (h i j : UInt64) : UInt64 × Buf :=
  let (r, u1) := t246 F t h (j + 1) (bsize u) u
  (strR t u1 i j r (bsize u) (bsize u1), t252 t h (i + 2) (bsize u) (bsize u1) 0 bnew u1)
/-- where the text goes on after the constructors end at `r` (0: reject); `m`: 2 more than twice their number -/
def enR (t : Buf) (i j r m : UInt64) : UInt64 :=
  if (if bget t j == 106 then k1 else if bget t j == 116 then 1 else if bget t j == 118 then 1 else 0) == 1 then if j4 t (i + 2) == 1 then 0 else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if m == 2 then 0 else if 512 < m then 0 else r else 0
def enC (F : Nat) (t u : Buf) (h i j : UInt64) : UInt64 × Buf :=
  let (r, y) := t310 F t h (j + 1) (t26 (t26 u (i + 2)) 10) (t26 (t26 bnew 0) 0)
  let (u1, z) := y
  (enR t i j r (bsize z), if bsize u1 == bsize u + 2 then t321 h (i + 2) (if bget t j == 106 then 3 else 4) z u1 else t252 t h (i + 2) (bsize u) (bsize u1) 1 z u1)
/-- the new type, its row the last one of `p.2`, with what belongs to it, and the declarations after it -/
def nxt (n : Nat) (t : Buf) (p : UInt64 × Buf) (o : Buf) : Buf :=
  t253 n t bnew (bsize (t389 t (bsize p.2 - 13) p.1 p.2 o).1 - 13) p.1 (t389 t (bsize p.2 - 13) p.1 p.2 o).1 (t389 t (bsize p.2 - 13) p.1 p.2 o).2
/-- the clauses of a fuel loop after its head `p`; `a`: where the rows of its head start -/
def fuelE (t : Buf) (h i a : UInt64) (p : UInt64 × Buf × Buf) : Buf × Buf × UInt64 :=
  let b := bsize p.2.1 - 2
  let v := bget p.2.1 (b + 1)
  let q := t241 t h p.1 0 a b v p.2.1 p.2.2
  let z := t241 t (bsize q.1) (bget q.1 (bsize q.1 - 1)) 1 a b v (t26 (t26 (t205 q.1 h (i + 2) 1 v) a) b) q.2
  (z.1, z.2, bsize q.1)
def fuelC (F : Nat) (t u : Buf) (h i j : UInt64) (o : Buf) : Buf × Buf × UInt64 :=
  fuelE t h i (bsize u) (t237 F t h (j + 1) u (t6 F t i (j + 1) o))
def defC (F : Nat) (t u : Buf) (h i j : UInt64) (o : Buf) : Buf × Buf × UInt64 × UInt64 :=
  let a := bsize u
          let (r, z) := t236 F t h j u (t6 F t i j o);
          let (u1, o1) := z;
          let b := bsize u1;
          let (s, v) := t232 t u1 h (r + 1);
          let o3 := t26 (t233 t u1 (r + 1) s v (t26 o1 8)) 9;
          let (u2, o2) := t239 F t h a b v (if bget t r == 8 then (if bget t s == 9 then s + 1 else 0) else 0) u1 o3;
          let d := bsize u2;
          let r2 := bget u2 (d - 1);
          (t26 (t26 (t205 u2 h (i + 2) 1 v) a) b, o2, d, r2)
/-- `fuelC` as `t253` writes it -/
def fuelL (F : Nat) (t u : Buf) (h i j : UInt64) (o : Buf) : Buf × Buf × UInt64 :=
  let a := bsize u
  let (r, z) := t237 F t h (j + 1) u (t6 F t i (j + 1) o);
          let (u1, o1) := z;
          let b := bsize u1 - 2;
          let v := bget u1 (b + 1);
          let (u2, o2) := t241 t h r 0 a b v u1 o1;
          let d := bsize u2;
          let r2 := bget u2 (d - 1);
          let (u3, o3) := t241 t d r2 1 a b v (t26 (t26 (t205 u2 h (i + 2) 1 v) a) b) o2;
          (u3, o3, d)
theorem fuelL_eq (F : Nat) (t u : Buf) (h i j : UInt64) (o : Buf) : fuelL F t u h i j o = fuelC F t u h i j o := by
  unfold fuelL fuelC
  generalize t237 F t h (j + 1) u (t6 F t i (j + 1) o) = p
  obtain ⟨r, u1, o1⟩ := p
  generalize hQ : t241 t h r 0 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) u1 o1 = Q
  have : fuelE t h i (bsize u) (r, u1, o1) = (let z := t241 t (bsize Q.1) (bget Q.1 (bsize Q.1 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 Q.1 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) Q.2; (z.1, z.2, bsize Q.1)) := by subst hQ; rfl
  refine Eq.trans ?_ this.symm
  show (match t241 t h r 0 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) u1 o1 with
    | (u2, o2) => match t241 t (bsize u2) (bget u2 (bsize u2 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 u2 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) o2 with
      | (u3, o3) => (u3, o3, bsize u2)) = _
  clear this
  generalize t241 t h r 0 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) u1 o1 = Q' at hQ ⊢
  subst hQ
  obtain ⟨u2, o2⟩ := Q'
  show (match t241 t (bsize u2) (bget u2 (bsize u2 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 u2 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) o2 with | (u3, o3) => (u3, o3, bsize u2)) = ((t241 t (bsize u2) (bget u2 (bsize u2 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 u2 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) o2).1, (t241 t (bsize u2) (bget u2 (bsize u2 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 u2 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) o2).2, bsize u2)
  generalize t241 t (bsize u2) (bget u2 (bsize u2 - 1)) 1 (bsize u) (bsize u1 - 2) (bget u1 (bsize u1 - 2 + 1)) (t26 (t26 (t205 u2 h (i + 2) 1 (bget u1 (bsize u1 - 2 + 1))) (bsize u)) (bsize u1 - 2)) o2 = Z
  obtain ⟨u3, o3⟩ := Z
  exact Eq.refl (u3, o3, bsize u2)
theorem t261_eq (t u : Buf) (h i j : UInt64) (o : Buf) : t261 t h i j u o = fuelL 16777216 t u h i j o := rfl
theorem t262_eq (t u : Buf) (h i j : UInt64) (o : Buf) : t262 t h i j u o = defC 16777216 t u h i j o := rfl
/-- a structure at `i`, as `t253` writes it -/
def strL (n F : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : Buf :=
    let j := t0 t (i + 1);
    let a := bsize u;
        let (r, u1) := t246 F t h (j + 1) a u;
        let b := bsize u1;
        let e := if b == a + 2 then (if bget u1 (a + 1) == 37 then 0 else r) else r;
        let k := if bget t j == 106 then if j4 t (i + 2) == 1 then 0
          else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if a == b then 0 else e else 0;
        let u2 := t252 t h (i + 2) a b 0 bnew u1;
        let (u3, o3) := t389 t (bsize u2 - 13) k u2 o;
        t253 n t bnew (bsize u3 - 13) k u3 o3
theorem strL_eq (n F : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : strL n F t h i u o = nxt n t (strC F t u h i (t0 t (i + 1))) o := by
  dsimp only [strL, strC, nxt, strR]
/-- a type with constructors at `i`, as `t253` writes it -/
def enL (n F : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : Buf :=
    let j := t0 t (i + 1);
    let a := bsize u;
        let (r, y) := t310 F t h (j + 1) (t26 (t26 u (i + 2)) 10) (t26 (t26 bnew 0) 0);
        let (u1, z) := y;
        let b := bsize u1;
        let w := bget t j;
        let k := if (if w == 106 then k1 else if w == 116 then 1 else if w == 118 then 1 else 0) == 1 then if j4 t (i + 2) == 1 then 0
          else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if bsize z == 2 then 0 else if 512 < bsize z then 0 else r else 0;
        let u2 := if b == a + 2 then t321 h (i + 2) (if w == 106 then 3 else 4) z u1 else t252 t h (i + 2) a b 1 z u1;
        let (u3, o3) := t389 t (bsize u2 - 13) k u2 o;
        t253 n t bnew (bsize u3 - 13) k u3 o3
theorem enL_eq (n F : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : enL n F t h i u o = nxt n t (enC F t u h i (t0 t (i + 1))) o := by
  dsimp only [enL, enC, nxt, enR]
theorem t253_eqL (n : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : t253 (n + 1) t bnew h i u o =
    if i == 0 then bnew
    else if i < bsize t then
      if newC t u h i == 0 then bnew
      else if bget t i == 105 then strL n 16777216 t h i u o
      else if bget t i == 107 then enL n 16777216 t h i u o
      else if bget t i == 1 then
        if (if bget t (t0 t (i + 1)) == 8 then bget t (t232 t u h (t0 t (i + 1) + 1)).1 else 0) == 17 then
          t253 n t bnew (t261 t h i (t0 t (i + 1)) u o).2.2 (bget (t261 t h i (t0 t (i + 1)) u o).1 (bsize (t261 t h i (t0 t (i + 1)) u o).1 - 1)) (t261 t h i (t0 t (i + 1)) u o).1 (t261 t h i (t0 t (i + 1)) u o).2.1
        else t253 n t bnew (t262 t h i (t0 t (i + 1)) u o).2.2.1 (t262 t h i (t0 t (i + 1)) u o).2.2.2 (t262 t h i (t0 t (i + 1)) u o).1 (t262 t h i (t0 t (i + 1)) u o).2.1
      else bnew
    else o := rfl
theorem t253_eq (n : Nat) (t : Buf) (h i : UInt64) (u o : Buf) : t253 (n + 1) t bnew h i u o =
    if i == 0 then bnew
    else if i < bsize t then
      if newC t u h i == 0 then bnew
      else if bget t i == 105 then nxt n t (strC 16777216 t u h i (t0 t (i + 1))) o
      else if bget t i == 107 then nxt n t (enC 16777216 t u h i (t0 t (i + 1))) o
      else if bget t i == 1 then
        if (if bget t (t0 t (i + 1)) == 8 then bget t (t232 t u h (t0 t (i + 1) + 1)).1 else 0) == 17 then
          t253 n t bnew (fuelC 16777216 t u h i (t0 t (i + 1)) o).2.2 (bget (fuelC 16777216 t u h i (t0 t (i + 1)) o).1 (bsize (fuelC 16777216 t u h i (t0 t (i + 1)) o).1 - 1)) (fuelC 16777216 t u h i (t0 t (i + 1)) o).1 (fuelC 16777216 t u h i (t0 t (i + 1)) o).2.1
        else t253 n t bnew (defC 16777216 t u h i (t0 t (i + 1)) o).2.2.1 (defC 16777216 t u h i (t0 t (i + 1)) o).2.2.2 (defC 16777216 t u h i (t0 t (i + 1)) o).1 (defC 16777216 t u h i (t0 t (i + 1)) o).2.1
      else bnew
    else o := by
  simp only [← fuelL_eq, ← t261_eq, ← t262_eq, ← strL_eq, ← enL_eq]
  exact t253_eqL n t h i u o
theorem t253_zero (n : Nat) (h : UInt64) (u o : Buf) : t253 n t bnew h 0 u o = [] := by
  cases n with
  | zero => rfl
  | succ n => rw [t253_eq]; exact ite_eq_left rfl

/-! ### names that Lean has -/
theorem nm_ident {l m r : W} (h : identTok l = some (m, r)) : NameSpec.nm l = NameSpec.nm m := by
  induction l using identTok.induct generalizing m r with
  | case1 => simp [identTok] at h; rw [← h.1]; rw [NameSpec.nm_ne (by decide), NameSpec.nm_ne (by decide)]
  | case2 b l ih =>
    rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4
      rw [NameSpec.nm_cons, NameSpec.nm_cons, ih h3]
  | case3 l h1 h2 => unfold identTok at h; split at h <;> simp_all
theorem root_ok (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < 2 ^ 25) {m r : W} (h : identTok (t.drop i.toNat) = some (m, r)) (h4 : j4 t i ≠ 1) (h9 : j9 (j1 16777216 t i 0) ≠ 1) :
    NameSpec.rootNames.contains (NameSpec.nm m) = false := by
  rw [← Bool.not_eq_true]; intro hc
  have hm : NameSpec.nm m ∈ NameSpec.rootNames := by simpa using hc
  rw [← nm_ident h] at hm
  rcases NameSpec.j9_root hm with hb | hj
  · exact h4 (NameSpec.j4_ok t i hi hb)
  · apply h9; rw [NameSpec.j1_ok t L 16777216 i 0 hi (by omega)]; exact hj

/-! ### the heads of declarations -/
theorem bget_app0 {w : W} (h : 0 < u.length) : bget (u ++ w) 0 = bget u 0 := by
  rw [BufL.bget_eq_getD, BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
theorem Rows.nil_inv {α} {R : α → UInt64 → UInt64 → Prop} {a b : UInt64} (H : Rows R u a b []) : a = b := by cases H; rfl
/-- the last of some rows -/
theorem Rows.last {cs : List Nat} {a b : UInt64} (hu : u.length < 33554432) (H : Rows (ParR P) u a b cs) (h0 : cs ≠ []) :
    Rows (ParR P) u a (b - 2) cs.dropLast ∧ TyR P (cs.getLast?.getD 0) (bget u (b - 2 + 1)) := by
  have LL := H.lt hu
  have l0 := List.length_pos_iff.2 h0
  have bl := LL.2 h0
  have e : (b - 2).toNat = a.toNat + 2 * (cs.length - 1) := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
  constructor
  · have := H.take (by omega) (cs.length - 1) (by omega) (b - 2) e
    rwa [← List.dropLast_eq_take] at this
  · have g : cs[cs.length - 1]? = some (cs.getLast h0) := by rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast h0]
    obtain ⟨x, p, h1, h2, h3⟩ := H.at hu g (b - 2) e
    have := h1.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at this
    rw [this, List.getLast?_eq_some_getLast h0]; exact h2
theorem Rows.codes {bs : List (W × Nat)} {a b : UInt64} (H : Rows (BindR t P) u a b bs) : Rows (ParR P) u a b (bs.map (·.2)) := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons h1 h2.2.2 ih
theorem clause_zero {step : Bool} {cs : List Nat} {res : Nat} {ts : W} (h : ts.headD 0 ≠ 18) : clause ss ds step cs res ts = none := by
  unfold clause; split
  · simp at h
  · rfl

/-- the name of the declaration at `i` is new -/
theorem newC_ok (ht : Txt t) {h i : UInt64} (hl : i.toNat < t.length) (h62 : u.length < 2 ^ 62) (inv : u.length ≤ 16777216 → World t ss P u ∧ Scope t ss P ds u h [] ∧ h.toNat < 33554432)
    (hz : newC t u h i ≠ 0) : u.length ≤ 16777216 ∧ (World t ss P u ∧ Scope t ss P ds u h [] ∧ h.toNat < 33554432) ∧ ∃ m, t0 t (i + 1) ≠ 0 ∧ i.toNat + 2 < (t0 t (i + 1)).toNat ∧
      (t0 t (i + 1)).toNat ≤ t.length ∧ (i + 2).toNat = i.toNat + 2 ∧ name (t.drop (i + 1).toNat) = some (14 :: m, t.drop (t0 t (i + 1)).toNat) ∧ slice t (i + 1).toNat (t0 t (i + 1)).toNat = 14 :: m ∧
      identTok (t.drop (i + 2).toNat) = some (m, t.drop (t0 t (i + 1)).toNat) ∧ Nm t (i + 2) (14 :: m) ∧ codeOf ss (14 :: m) = none ∧ ds.find? (fun d => d.name == 14 :: m) = none ∧
      okVar ss (14 :: m) = true ∧ (ds.any fun d => d.name == 14 :: m) = false := by
  have L := ht.1
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  have ip : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  simp only [newC, beq_iff_eq] at hz
  by_cases h14 : bget t (i + 1) = 14
  rotate_left
  · rw [ite_eq_right h14] at hz; exact absurd rfl hz
  rw [ite_eq_left h14] at hz
  rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
  · rw [ite_eq_left h0] at hz; exact absurd rfl hz
  rw [ip] at g3 hm
  rw [ite_eq_right h0] at hz
  by_cases big : 16777216 < bsize u
  · rw [ite_eq_left big] at hz; exact absurd rfl hz
  rw [ite_eq_right big] at hz
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  have small : u.length ≤ 16777216 := by rw [UInt64.lt_iff_toNat_lt, su] at big; simp at big; omega
  obtain ⟨Wd, Sc, hh⟩ := inv small
  by_cases t2 : t202 16777216 t u (i + 2) h = 0
  rotate_left
  · rw [ite_eq_right t2] at hz; exact absurd rfl hz
  rw [ite_eq_left t2] at hz
  have pc : (pieces m).length = 1 := by
    have T3 := t201_ok L 16777216 (i + 2) m _ (by omega) hm
    rcases Classical.em ((pieces m).length = 1) with h | h
    · exact h
    · rw [ite_eq_right h] at T3; exact absurd T3 hz
  have po := pieces_one hm pc
  have SO := scope_ok L (by omega) (i := i + 2) (by omega) hm po Sc hh
  simp only [List.lookup_nil] at SO
  have hc : codeOf ss (14 :: m) = none := by
    cases e : codeOf ss (14 :: m) with
    | none => rfl
    | some c => rw [e] at SO; obtain ⟨_, _, _, h, _⟩ := SO; exact absurd t2 h
  rw [hc] at SO; simp only at SO
  have hd : ds.find? (fun d => d.name == 14 :: m) = none := by
    cases e : ds.find? (fun d => d.name == 14 :: m) with
    | none => rfl
    | some c => rw [e] at SO; exact absurd t2 SO.1
  have an : (ds.any fun d => d.name == 14 :: m) = false := by
    rw [← Bool.not_eq_true, List.any_eq_true]; rintro ⟨d, h1, h2⟩; exact absurd h2 (List.find?_eq_none.1 hd d h1)
  exact ⟨small, ⟨Wd, Sc, hh⟩, m, h0, by omega, g2, by omega, hn, hsl, hm, ⟨m, _, rfl, hm, po⟩, hc, hd, by simp [okVar, hc, pc], an⟩

/-- a def's row -/
theorem def_row (Wd : World t ss P u) {h x v a b : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) (h20 : 60 ≤ u.length) (hu : u.length < 33554432) {n : W} (N : Nm t x n) (hc : codeOf ss n = none)
    (hd : ds.find? (fun d => d.name == n) = none) {ps : List Nat} {res : Nat} (T : TyR P res v) (R : Rows (ParR P) u a b ps) :
    World t ss P (u ++ [h, x, 1, v, a, b]) ∧ Scope t ss P (ds ++ [⟨n, ps, res⟩]) (u ++ [h, x, 1, v, a, b]) (bsize u) [] := by
  have A : At (u ++ [h, x, 1, v, a, b]) (bsize u).toNat [h, x, 1, v, a, b] := at_last (size_nat (by omega))
  exact ⟨Wd.app _, (Sc.app _).newG (by rw [size_nat (by omega)]; exact Sc.le (by omega)) N (At.left (b := [a, b]) A) fun g G K => ⟨G.newD (d := ⟨n, ps, res⟩) hc hd ⟨h, x, v, a, b, A, T, R.app _⟩, K.newD (y := 1) (At.left (b := [v, a, b]) A) (by decide)⟩⟩

/-- the head and the body of a def that is no fuel loop: its parameters, its type, its words, the rest -/
def headDef (ss : List S) (ds : List D) (r : W) : Option (List (W × Nat) × Nat × W × W) :=
  (binders ss (r.length + 1) r).bind fun (bs, w, r1) => match r1 with
    | 8 :: r2 => (ty ss r2).bind fun (c, w', r3) => match r3 with
      | 9 :: r4 => (body ss ds bs c r4).map fun (o, r5) => (bs, c, w ++ [8] ++ w' ++ [9] ++ o, r5)
      | _ => none
    | _ => none
theorem defC_ok {F : Nat} (hF : F = 16777216) (ht : Txt t) {h i j : UInt64} (Wd : World t ss P u) (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) (h20 : 60 ≤ u.length) (small : u.length ≤ 16777216) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ t.length)
    {n : W} (N : Nm t (i + 2) n) (hc : codeOf ss n = none) (hd : ds.find? (fun d => d.name == n) = none) (o : W) :
    (defC F t u h i j o).2.2.2 = 0 ∨ ∃ bs c w, headDef ss ds (t.drop j.toNat) = some (bs, c, w, t.drop (defC F t u h i j o).2.2.2.toNat) ∧ (defC F t u h i j o).2.1 = o ++ slice t i.toNat j.toNat ++ w ∧
      j.toNat < (defC F t u h i j o).2.2.2.toNat ∧ (defC F t u h i j o).2.2.2.toNat ≤ t.length ∧ 60 ≤ (defC F t u h i j o).1.length ∧ (defC F t u h i j o).1.length < 33554432 ∧
      World t ss P (defC F t u h i j o).1 ∧ Scope t ss P (ds ++ [⟨n, bs.map (·.2), c⟩]) (defC F t u h i j o).1 (defC F t u h i j o).2.2.1 [] ∧ (defC F t u h i j o).2.2.1.toNat < 33554432 ∧ bget (defC F t u h i j o).1 0 = bget u 0 := by
  have L := ht.1
  have T6 := t236_ok (ds := ds) ht F h j u (o ++ slice t i.toNat j.toNat) ((t.drop j.toNat).length + 1) Wd Sc hh (by omega) (by simp) hj (by omega)
  have T6l : (t236 F t h j u (o ++ slice t i.toNat j.toNat)).2.1.length < 2 ^ 58 := by
    have := t236_len (t := t) (h := h) F j u (o ++ slice t i.toNat j.toNat); omega
  have cp := copy_ok ht hij hj o
  rw [← hF] at cp
  unfold defC
  rw [cp]
  generalize t236 F t h j u (o ++ slice t i.toNat j.toNat) = p at *
  obtain ⟨r, u1, o1⟩ := p
  simp only at T6 T6l ⊢
  have bad : ∀ (b : UInt64) v o3, (bget (t239 F t h (bsize u) b v 0 u1 o3).1 (bsize (t239 F t h (bsize u) b v 0 u1 o3).1 - 1)) = 0 := fun b v o3 => bad_get (t239_zero (B := 2 ^ 60) (by omega) _ _ _ _ _ _ _ (by omega))
  rcases T6 with rfl | ⟨bs, w, w', d1, d2, d3, d4, d5, d6, d7⟩
  · simp only [ht.zero, show ((0 : UInt64) == 8) = false from rfl, Bool.false_eq_true, ite_false]; exact .inl (bad _ _ _)
  subst d2 d3
  by_cases h8 : bget t r = 8
  rotate_left
  · simp only [beq_iff_eq, h8, ite_false]; exact .inl (bad _ _ _)
  obtain ⟨y1, y2, y3⟩ := word_at h8 (by decide) L
  have T := t232_ok (ds := ds) ht (u := u ++ w') (by simp; omega) (Wd.app w') (i := r + 1) (Sc.app w') hh (by omega)
  generalize t232 t (u ++ w') h (r + 1) = q at *
  obtain ⟨s, v⟩ := q
  simp only [beq_iff_eq, h8, ite_true] at T ⊢
  by_cases h9 : bget t s = 9
  rotate_left
  · simp only [h9, ite_false]; exact .inl (bad _ _ _)
  cases et : ty ss (t.drop (r + 1).toNat) with
  | none => rw [et] at T; simp only [TyAt] at T; rw [T, ht.zero] at h9; exact absurd h9 (by decide)
  | some q =>
    obtain ⟨c, wt, r3⟩ := q
    rw [et] at T; simp only [TyAt] at T
    obtain ⟨T1, T2, T3, rfl, T5, T6⟩ := T
    obtain ⟨z1, z2, z3⟩ := word_at h9 (by decide) L
    simp only [h9, ite_true]
    rw [t233_ok ht (by simp; omega) (Wd.app w') T1 (by omega) T3 T5 T6]
    have ln : bs.length < 16777216 := by have := d4.lt (by simp; omega); rw [size_nat (by omega), size_nat (by simp; omega)] at this; simp at this; omega
    have B := t239_ok (ds := ds) ht T1 (i := s + 1) (b := bsize (u ++ w')) (by omega) F bs (u ++ w') (t26 (t26 (o ++ slice t i.toNat j.toNat ++ w) 8 ++ wt) 9) h (bsize u) [] (Wd.app w') d4 (Sc.app w') hh
      (by simp; omega) (by omega) (by omega) (by simp; omega)
    generalize t239 F t h (bsize u) (bsize (u ++ w')) v (s + 1) (u ++ w') (t26 (t26 (o ++ slice t i.toNat j.toNat ++ w) 8 ++ wt) 9) = p at *
    obtain ⟨u2, o2⟩ := p
    rcases B with B | ⟨w2, ext, v2, k, a1, a2, a3, a4, a5, a6, a7⟩
    · exact .inl (bad_get B)
    simp only at a1 a2 a3 a4 a5 ⊢
    have lk := last_get a4 (by omega)
    have hb : t26 (t26 (t205 u2 h (i + 2) 1 v) (bsize u)) (bsize (u ++ w')) = u2 ++ [h, i + 2, 1, v, bsize u, bsize (u ++ w')] := by simp [t205_eq, bpush]
    have l2 : 60 ≤ u2.length := by rw [a3]; simp; omega
    have DR := def_row (ds := ds) (u := u2) (by rw [a3]; exact (Wd.app w').app ext) (by rw [a3]; exact (Sc.app w').app ext) hh l2 (by omega) N hc hd (ps := bs.map (·.2)) T1 (by rw [a3]; exact d4.codes.app ext)
    rw [lk, hb]
    refine .inr ⟨bs, c, w ++ [8] ++ wt ++ [9] ++ w2, ?_, by rw [a2]; simp [bpush], by omega, a7, by simp; omega, by simp; omega, DR.1, DR.2, by rw [size_nat (by omega)]; omega, by rw [a3, List.append_assoc, List.append_assoc]; exact bget_app0 (by omega)⟩
    simp only [List.append_nil] at a1
    simp only [headDef, d1, Option.bind_some, y3, et, z3, body, a1, Option.map_some]

theorem row_len (u : Buf) (h x k c a b : UInt64) : (t26 (t26 (t205 u h x k c) a) b).length = u.length + 6 := by simp [t205_eq, bpush]
/-- the head and the clauses of a fuel loop: the types of its states, its type, its words, the rest -/
def headFuel (ss : List S) (ds : List D) (n : W) (r : W) : Option (List Nat × Nat × W × W) :=
  (arrows ss (r.length + 1) r).bind fun (cs, w, r2) => (clause ss ds false cs.dropLast (cs.getLast?.getD 0) r2).bind fun (z, r3) =>
    (clause ss (ds ++ [⟨n, cs.dropLast, cs.getLast?.getD 0⟩]) true cs.dropLast (cs.getLast?.getD 0) r3).map fun (s, r4) => (cs.dropLast, cs.getLast?.getD 0, w ++ z ++ s, r4)
theorem fuelC_ok {F : Nat} (hF : F = 16777216) (ht : Txt t) {h i j : UInt64} (Wd : World t ss P u) (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) (h20 : 60 ≤ u.length) (small : u.length ≤ 16777216)
    (hij : i.toNat + 2 < j.toNat) (hi : i ≠ 0) (hj : (j + 1).toNat ≤ t.length) (hj3 : (j + 1).toNat = j.toNat + 1)
    {n : W} (N : Nm t (i + 2) n) (hc : codeOf ss n = none) (hd : ds.find? (fun d => d.name == n) = none) (o : W) :
    bget (fuelC F t u h i j o).1 (bsize (fuelC F t u h i j o).1 - 1) = 0 ∨ ∃ ps c w, headFuel ss ds n (t.drop (j + 1).toNat) = some (ps, c, w, t.drop (bget (fuelC F t u h i j o).1 (bsize (fuelC F t u h i j o).1 - 1)).toNat) ∧
      (fuelC F t u h i j o).2.1 = o ++ slice t i.toNat (j + 1).toNat ++ w ∧
      j.toNat < (bget (fuelC F t u h i j o).1 (bsize (fuelC F t u h i j o).1 - 1)).toNat ∧ (bget (fuelC F t u h i j o).1 (bsize (fuelC F t u h i j o).1 - 1)).toNat ≤ t.length ∧ 60 ≤ (fuelC F t u h i j o).1.length ∧
      (fuelC F t u h i j o).1.length < 33554432 ∧ World t ss P (fuelC F t u h i j o).1 ∧ Scope t ss P (ds ++ [⟨n, ps, c⟩]) (fuelC F t u h i j o).1 (fuelC F t u h i j o).2.2 [] ∧ (fuelC F t u h i j o).2.2.toNat < 33554432 ∧ bget (fuelC F t u h i j o).1 0 = bget u 0 := by
  have L := ht.1
  have i0 : 0 < i.toNat := Nat.pos_of_ne_zero fun h => hi (UInt64.toNat_inj.1 (by simpa using h))
  have T6 := t237_ok (ds := ds) ht F h (j + 1) u (o ++ slice t i.toNat (j + 1).toNat) ((t.drop (j + 1).toNat).length + 1) Wd Sc hh (by omega) (by simp) hj (by omega)
  have T6l : (t237 F t h (j + 1) u (o ++ slice t i.toNat (j + 1).toNat)).2.1.length < 2 ^ 57 := by
    have := t237_len (t := t) (h := h) F (j + 1) u (o ++ slice t i.toNat (j + 1).toNat); simp at this ⊢; omega
  have cp := copy_ok ht (i := i) (j := j + 1) (by omega) hj o
  rw [← hF] at cp
  unfold fuelC
  rw [cp]
  generalize t237 F t h (j + 1) u (o ++ slice t i.toNat (j + 1).toNat) = p at *
  obtain ⟨r, u1, o1⟩ := p
  simp only at T6 T6l
  -- the second clause, whatever the first one gives
  generalize hb : bsize u1 - 2 = b at *
  generalize hv : bget u1 (b + 1) = v at *
  have E : ∀ Q, t241 t h r 0 (bsize u) b v u1 o1 = Q → ∀ Z, t241 t (bsize Q.1) (bget Q.1 (bsize Q.1 - 1)) 1 (bsize u) b v (t26 (t26 (t205 Q.1 h (i + 2) 1 v) (bsize u)) b) Q.2 = Z →
      fuelE t h i (bsize u) (r, u1, o1) = (Z.1, Z.2, bsize Q.1) := by
    rintro Q rfl Z rfl; subst hb hv; rfl
  rcases T6 with rfl | ⟨cs, w, w', d1, d2, d3, d4, d5, d6, d7, d8⟩
  · left
    have B := t241_zero ht.zero (B := 2 ^ 58) (by omega) h 0 (bsize u) b v u1 o1 (by omega)
    generalize t241 t h 0 0 (bsize u) b v u1 o1 = Q at *
    have E := E Q rfl _ rfl
    rw [E, bad_get B]
    exact bad_get (t241_zero ht.zero (B := 2 ^ 60) (by omega) _ _ _ _ _ _ _ (by have := B.2; rw [row_len]; omega))
  subst d2
  subst d3
  have LL := d4.lt (by simp; omega)
  obtain ⟨La, Lb⟩ := d4.last (by simp; omega) d5
  rw [hb] at La Lb; rw [hv] at Lb
  have r0 : j.toNat + 1 < r.toNat := by omega
  have l1 : (u ++ w').length = u.length + w'.length := List.length_append
  have Wd1 : World t ss P (u ++ w') := Wd.app _
  have Sc1 : Scope t ss P ds (u ++ w') h [] := Sc.app _
  have la : (bsize u).toNat = u.length := size_nat (by omega)
  have C1 := t241_ok ht (ds := ds) Wd1 Sc1 hh La Lb false d7 (by omega) (by omega) (by omega) (o ++ slice t i.toNat (j + 1).toNat ++ w)
  simp only [Bool.false_eq_true, ite_false] at C1
  generalize t241 t h r 0 (bsize u) b v (u ++ w') (o ++ slice t i.toNat (j + 1).toNat ++ w) = p at *
  obtain ⟨u2, o2⟩ := p
  have E := E (u2, o2) rfl
  simp only at E
  rcases C1 with B | ⟨w2, ext, v2, k, a1, a2, a3, a4, a5, a6, a7⟩
  · left
    simp only at B
    rw [bad_get B] at E
    rw [E _ rfl]
    exact bad_get (t241_zero ht.zero (B := 2 ^ 60) (by omega) _ _ _ _ _ _ _ (by have := B.2; rw [row_len]; omega))
  simp only at a1 a2 a3 a4 a5
  have lk := last_get a4 (by omega)
  have hb2 : t26 (t26 (t205 u2 h (i + 2) 1 v) (bsize u)) b = u2 ++ [h, i + 2, 1, v, bsize u, b] := by simp [t205_eq, bpush]
  have lx : u2.length = (u ++ w').length + ext.length := by rw [a3, List.length_append]
  have l2 : 60 ≤ u2.length := by omega
  have DR := def_row (ds := ds) (u := u2) (by rw [a3]; exact Wd1.app ext) (by rw [a3]; exact Sc1.app ext) hh l2 (by omega) N hc hd (ps := cs.dropLast) Lb (by rw [a3]; exact La.app ext)
  rw [lk, hb2] at E
  have i10 : (r + 10).toNat = r.toNat + 10 := by rw [toU (by simp; omega)]; rfl
  have sd : (bsize u2).toNat < 33554432 := by rw [size_nat (by omega)]; omega
  have C2 := t241_ok ht DR.1 DR.2 sd (a := bsize u) (b := b) (v := v) (by rw [a3]; exact (La.app ext).app _) Lb true a7 (by simp) (by simp; omega) (by simp; omega) o2
  simp only [ite_true] at C2
  generalize t241 t (bsize u2) k 1 (bsize u) b v (u2 ++ [h, i + 2, 1, v, bsize u, b]) o2 = p at *
  rw [E p rfl]
  clear E
  obtain ⟨u3, o3⟩ := p
  rcases C2 with B | ⟨w3, ext3, v3, k3, c1, c2, c3, c4, c5, c6, c7⟩
  · exact .inl (bad_get B)
  simp only at c1 c2 c3 c4 c5 ⊢
  have k10 : (k + 10).toNat = k.toNat + 10 := by rw [toU (by simp; omega)]; rfl
  rw [last_get c4 (by omega)]
  refine .inr ⟨cs.dropLast, cs.getLast?.getD 0, w ++ w2 ++ w3, ?_, by rw [c2, a2]; simp, by omega, c7, by rw [c3]; simp; omega, by omega, by rw [c3]; exact DR.1.app _, by rw [c3]; exact DR.2.app _, sd, by rw [c3, a3, List.append_assoc, List.append_assoc, List.append_assoc]; exact bget_app0 (by omega)⟩
  simp only [headFuel, d1, Option.bind_some, a1, c1, Option.map_some]

/-- the tables `u` with the new type `s`, its row the last one, unless they are too long -/
def NewT (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (s : S) (u : Buf) : Prop := 60 ≤ u.length ∧ u.length < 2 ^ 62 ∧
  (u.length ≤ 16777216 → World t (ss ++ [s]) (P ++ [bsize u - 13]) u ∧ Scope t (ss ++ [s]) (P ++ [bsize u - 13]) ds u (bsize u - 13) [])
/-- a structure: its fields; the tables with it -/
theorem strC_ok {F : Nat} (hF : F = 16777216) (ht : Txt t) {h i j : UInt64} (Wd : World t ss P u) (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) (h20 : 60 ≤ u.length) (small : u.length ≤ 16777216)
    (hj : j.toNat ≤ t.length) (hi2 : (i + 2).toNat < 2 ^ 25) (i0 : i + 2 ≠ 0) {m r0 : W} (N : Nm t (i + 2) (14 :: m)) (hm : identTok (t.drop (i + 2).toNat) = some (m, r0)) (hd : ds.find? (fun d => d.name == 14 :: m) = none) (fl : ss = [] → bget u 0 = 0) :
    (strC F t u h i j).1 = 0 ∨ ∃ fs r1, t.drop j.toNat = WHE :: r1 ∧ NameSpec.rootNames.contains (NameSpec.nm m) = false ∧ decls ss (r1.length + 1) r1 = some (fs, t.drop (strC F t u h i j).1.toNat) ∧ (fs ≠ [] ∧ fs.map (·.2) ≠ [3]) ∧
      j.toNat < (strC F t u h i j).1.toNat ∧ (strC F t u h i j).1.toNat ≤ t.length ∧ NewT t ss P ds (mkS ss (14 :: m) fs) (strC F t u h i j).2 := by
  have L := ht.1
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  cases hp : t246 F t h (j + 1) (bsize u) u with
  | mk r u1 =>
  have E : strC F t u h i j = (strR t u1 i j r (bsize u) (bsize u1), t252 t h (i + 2) (bsize u) (bsize u1) 0 bnew u1) := by unfold strC; rw [hp]
  rw [E]
  show strR t u1 i j r (bsize u) (bsize u1) = 0 ∨ _
  by_cases r0' : strR t u1 i j r (bsize u) (bsize u1) = 0
  · exact .inl r0'
  right
  have r1' := r0'
  simp only [strR, beq_iff_eq] at r1'
  by_cases h88 : bget t j = 106
  rotate_left
  · rw [ite_eq_right h88] at r1'; exact absurd rfl r1'
  obtain ⟨y1, y2, y3⟩ := word_at h88 (by decide) L
  rw [ite_eq_left h88] at r1'
  by_cases j4e : j4 t (i + 2) = 1
  · rw [ite_eq_left j4e] at r1'; exact absurd rfl r1'
  rw [ite_eq_right j4e] at r1'
  by_cases j9e : j9 (j1 16777216 t (i + 2) 0) = 1
  · rw [ite_eq_left j9e] at r1'; exact absurd rfl r1'
  rw [ite_eq_right j9e] at r1'
  by_cases ab : bsize u = bsize u1
  · rw [ite_eq_left ab] at r1'; exact absurd rfl r1'
  rw [ite_eq_right ab] at r1'
  have lone : ¬ (bsize u1 = bsize u + 2 ∧ bget u1 (bsize u + 1) = 37) := fun h => by
    rw [ite_eq_left h.1, ite_eq_left h.2] at r1'; exact absurd rfl r1'
  have Er : strR t u1 i j r (bsize u) (bsize u1) = r := by
    simp only [strR, beq_iff_eq]; rw [ite_eq_left h88, ite_eq_right j4e, ite_eq_right j9e, ite_eq_right ab]
    by_cases x : bsize u1 = bsize u + 2
    · rw [ite_eq_left x, ite_eq_right (fun y => lone ⟨x, y⟩)]
    · rw [ite_eq_right x]
  rw [Er] at r0'
  replace r1' := r0'
  have T6 := t246_ok (ds := ds) (a := bsize u) ht hh (by omega) F (j + 1) u ((t.drop (j + 1).toNat).length + 1) [] Wd Sc (by omega) (by simp) (by omega) .nil (by omega)
  rw [hp] at T6
  rcases T6 with T6 | ⟨fs, w', d1, d2, d3, d4, d5, d6, -⟩
  · exact absurd T6 r1'
  simp only at d1 d2 d3 d4 d5 d6
  subst d2
  have fs0 : fs ≠ [] := by rintro rfl; exact ab d3.nil_inv
  simp only [List.nil_append] at d3
  have fs3 : fs.map (·.2) ≠ [3] := fun e => by
    have H := d3
    obtain ⟨q, rfl⟩ : ∃ q, fs = [q] := by
      match fs, e with
      | [q], _ => exact ⟨q, rfl⟩
      | [], e => cases e
      | _ :: _ :: _, e => simp at e
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [List.map_cons, List.map_nil] at H
    generalize hb : bsize (u ++ w') = b at H
    cases H with
    | cons g1 g2 g3 =>
      cases g3
      have T := g2.2.2.1
      simp only [mkF, e] at T
      have p37 := (T.eq_iff (Wd.app w') (.inl (.inr (.inr (.inl ⟨rfl, rfl⟩))))).2 rfl
      have := g1.rd (by simp only [List.length_append]; omega) 1 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at this
      exact lone ⟨hb, by rw [this, p37]⟩
  have lu : (u ++ w').length = u.length + w'.length := List.length_append
  obtain ⟨e1, e2, -, e3⟩ := t252_ok (ds := ds) (op := false) (cs := []) (ar := []) (z := bnew) (k := 0) ht (Wd.app w') (h := h) (x := i + 2) (a := bsize u) (n := 14 :: m) (fs := fs) (Sc.app w') i0 N hd (by omega) (by omega) d3 (by omega) fs0 (by omega)
    rfl (by simp [bnew]) rfl (by simp) (fun h => absurd rfl h) (fun h => by cases h) (fun h => by cases h) (fun h => by rw [bget_app0 (by omega), fl h]; rfl)
  rw [Er]
  exact ⟨fs, t.drop (j + 1).toNat, y3, root_ok L hi2 hm j4e j9e, d1, ⟨fs0, fs3⟩, by simp only; omega, d4, by simp only; omega, e1, e3⟩

/-- the type of the constructors `cs` -/
def ctrS (ss : List S) (n : W) (cs : List (W × List (W × Nat))) (q : Bool) : S := if cs.all (·.2.isEmpty) then mkE n (cs.map (·.1)) q else mkM ss n cs
theorem all_nil {α β : Type} : ∀ {cs : List (α × List β)}, cs.all (·.2.isEmpty) = true ↔ cs.flatMap (·.2) = []
  | [] => by simp
  | c :: cs => by simp only [List.all_cons, Bool.and_eq_true, List.flatMap_cons, List.append_eq_nil_iff, all_nil (cs := cs), List.isEmpty_iff]
theorem sum_lens {α β : Type} (cs : List (α × List β)) : (cs.map (·.2.length)).sum = (cs.flatMap (·.2)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
/-- a type with constructors: the constructors; the tables with it -/
theorem enC_ok {F : Nat} (hF : F = 16777216) (ht : Txt t) {h i j : UInt64} (Wd : World t ss P u) (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) (h20 : 60 ≤ u.length) (small : u.length ≤ 16777216)
    (hj : j.toNat ≤ t.length) (hi2 : (i + 2).toNat < 2 ^ 25) (i0 : i + 2 ≠ 0) {m r0 : W} (hml : m.length + 2 ≤ j.toNat) (N : Nm t (i + 2) (14 :: m)) (hm : identTok (t.drop (i + 2).toNat) = some (m, r0)) (hd : ds.find? (fun d => d.name == 14 :: m) = none) (fl : ss = [] → bget u 0 = 0) :
    (enC F t u h i j).1 = 0 ∨ ∃ cs r1, (bget t j = WHE ∨ bget t j = 116 ∨ bget t j = 118) ∧ t.drop j.toNat = bget t j :: r1 ∧ NameSpec.rootNames.contains (NameSpec.nm m) = false ∧ ctrF ss (r1.length + 1) r1 = some (cs, t.drop (enC F t u h i j).1.toNat) ∧
      cs ≠ [] ∧ cs.length ≤ 255 ∧ ctrsOk (cs.map (·.1)) = true ∧ j.toNat < (enC F t u h i j).1.toNat ∧ (enC F t u h i j).1.toNat ≤ t.length ∧ NewT t ss P ds (ctrS ss (14 :: m) cs (bget t j != WHE)) (enC F t u h i j).2 := by
  have L := ht.1
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  -- the row of the first field, the constructor's number
  have ut : (t26 (t26 u (i + 2)) 10 : Buf) = u ++ [i + 2, 10] := by simp [bpush]
  have s2 : bsize (u ++ [i + 2, 10]) = bsize u + 2 := by
    apply UInt64.toNat_inj.1; rw [size_nat (by simp; omega), toU (by simp; omega), su]; simp
  have l2 : (u ++ [i + 2, 10]).length = u.length + 2 := by simp
  have Rt : Rows (FldR t ss P) (u ++ [i + 2, 10]) (bsize u) (bsize u + 2) [mkF ss (14 :: m, 1)] :=
    .cons (by rw [su]; exact at_end _ _) ⟨i0, N, .inl (.inl ⟨rfl, rfl⟩), rfl⟩ .nil
  cases hp : t310 F t h (j + 1) (u ++ [i + 2, 10]) (t26 (t26 bnew 0) 0) with
  | mk r y =>
  obtain ⟨u1, z⟩ := y
  have E : enC F t u h i j = (enR t i j r (bsize z), if bsize u1 == bsize u + 2 then t321 h (i + 2) (if bget t j == 106 then 3 else 4) z u1 else t252 t h (i + 2) (bsize u) (bsize u1) 1 z u1) := by unfold enC; rw [ut, hp]
  rw [E]
  show enR t i j r (bsize z) = 0 ∨ _
  by_cases r0' : enR t i j r (bsize z) = 0
  · exact .inl r0'
  right
  have r1' := r0'
  simp only [enR, beq_iff_eq] at r1'
  by_cases h88 : (if bget t j = 106 then k1 else if bget t j = 116 then 1 else if bget t j = 118 then 1 else 0) = 1
  rotate_left
  · rw [ite_eq_right h88] at r1'; exact absurd rfl r1'
  have hw : bget t j = WHE ∨ bget t j = 116 ∨ bget t j = 118 := by
    by_cases a : bget t j = 106
    · exact .inl a
    by_cases b : bget t j = 116
    · exact .inr (.inl b)
    by_cases c : bget t j = 118
    · exact .inr (.inr c)
    · rw [ite_eq_right a, ite_eq_right b, ite_eq_right c] at h88; exact absurd h88 (by decide)
  obtain ⟨y1, y2, y3⟩ := word_at (t := t) (i := j) rfl (by rcases hw with h | h | h <;> rw [h] <;> decide) L
  rw [ite_eq_left h88] at r1'
  by_cases j4e : j4 t (i + 2) = 1
  · rw [ite_eq_left j4e] at r1'; exact absurd rfl r1'
  rw [ite_eq_right j4e] at r1'
  by_cases j9e : j9 (j1 16777216 t (i + 2) 0) = 1
  · rw [ite_eq_left j9e] at r1'; exact absurd rfl r1'
  rw [ite_eq_right j9e] at r1'
  by_cases ab : bsize z = 2
  · rw [ite_eq_left ab] at r1'; exact absurd rfl r1'
  rw [ite_eq_right ab] at r1'
  by_cases big : 512 < bsize z
  · rw [ite_eq_left big] at r1'; exact absurd rfl r1'
  rw [ite_eq_right big] at r1'
  have Er : enR t i j r (bsize z) = r := by
    simp only [enR, beq_iff_eq]; rw [ite_eq_left h88, ite_eq_right j4e, ite_eq_right j9e, ite_eq_right ab, ite_eq_right big]
  have T6 := t310_ok (ds := ds) ht hh F (j + 1) (u ++ [i + 2, 10]) (t26 (t26 bnew 0) 0) ((t.drop (j + 1).toNat).length + 1) [] (Wd.app _) (Sc.app _) (by omega) (by simp) (by omega) .nil (by omega) (by simp [bpush, bnew]; omega)
  rw [hp] at T6
  rcases T6 with T6 | ⟨cs, w', zw, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, -⟩
  · exact absurd T6 r1'
  simp only at d1 d2 d3 d4 d5 d6 d7 d8 d9
  subst d2 d3
  have z2 : (t26 (t26 bnew 0) 0 ++ zw : Buf).length = 2 + 2 * cs.length := by simp [bpush, bnew, d4]; omega
  have cs0 : cs ≠ [] := by
    rintro rfl
    have : zw = [] := List.eq_nil_of_length_eq_zero (by simpa using d4)
    subst this; exact ab rfl
  have lj : (j + 1).toNat < 16777217 := by omega
  have cost0 := cost_ge ((cs.flatMap (·.2)).map (mkF ss))
  rw [List.length_map] at cost0
  have lu : (u ++ [i + 2, 10] ++ w').length = u.length + 2 + w'.length := by rw [List.length_append, l2]
  have c62 : cs.length ≤ 255 := by
    rw [UInt64.lt_iff_toNat_lt, size_nat (by omega), z2] at big
    simp only [UInt64.reduceToNat] at big; omega
  rw [List.nil_append, l2] at d7
  rw [Er]
  refine ⟨cs, t.drop (j + 1).toNat, hw, y3, root_ok L hi2 hm j4e j9e, d1, cs0, c62, d10, by simp only; omega, d8, ?_⟩
  have s3 : (bsize (u ++ [i + 2, 10] ++ w')).toNat = u.length + 2 + w'.length := by rw [size_nat (by omega), lu]
  have f0 : bget (u ++ [i + 2, 10] ++ w') 0 = bget u 0 := by rw [List.append_assoc]; exact bget_app0 (by omega)
  have ne0 : cs.map (·.1) ≠ [] := by simpa using cs0
  by_cases em : cs.flatMap (·.2) = []
  · -- an enum
    have w0 : w' = [] := List.eq_nil_of_length_eq_zero (by rw [d5, em]; rfl)
    subst w0
    have e0 : bsize (u ++ [i + 2, 10] ++ []) = bsize u + 2 := by rw [List.append_nil, s2]
    simp only [e0, beq_self_eq_true, ite_true, ctrS, all_nil.2 em]
    rw [cends_zero _ _ _ (by rw [sum_lens, em]; rfl)] at d7
    obtain ⟨e1, -, e3⟩ := t321_ok (ds := ds) (P := P) (Wd.app ([i + 2, 10] ++ [])) (h := h) (x := i + 2) (n := 14 :: m) (cs := cs.map (·.1)) (z := t26 (t26 bnew 0) 0 ++ zw) (k := if bget t j == 106 then 3 else 4) (q := bget t j != WHE) (Sc.app _) i0 N hd
      (by simp; omega) (by simp; omega) ne0 (by simpa using c62) (by by_cases a : bget t j = 106 <;> simp [a, WHE]) (by omega) (by simpa using d7) (fun h => by rw [bget_app0 (by omega), fl h])
    rw [← List.append_assoc] at e1 e3
    exact ⟨by rw [e1]; omega, by rw [e1]; omega, fun _ => e3⟩
  · -- a sum
    have w0 : 0 < (cs.flatMap (·.2)).length := List.length_pos_iff.2 em
    have ne : ¬ bsize (u ++ [i + 2, 10] ++ w') = bsize u + 2 := fun e => by
      have := congrArg UInt64.toNat e; rw [s3, ← s2, size_nat (by omega), l2] at this; omega
    have em' : ¬ cs.all (·.2.isEmpty) = true := fun h => em (all_nil.1 h)
    simp only [beq_iff_eq, ne, ite_false, ctrS, em']
    rw [s2] at d6
    have R := (Rt.app w').append d6
    rw [show [mkF ss (14 :: m, 1)] ++ (cs.flatMap (·.2)).map (mkF ss) = (((14 :: m, 1) : W × Nat) :: cs.flatMap (·.2)).map (mkF ss) from rfl] at R
    obtain ⟨e1, e2, -, e3⟩ := t252_ok (ds := ds) (op := false) (cs := cs.map (·.1)) (ar := cs.map (·.2.length)) (z := t26 (t26 bnew 0) 0 ++ zw) (k := 1) ht ((Wd.app [i + 2, 10]).app w') (h := h) (x := i + 2) (a := bsize u) (n := 14 :: m) ((Sc.app _).app w') i0 N hd (by omega) (by omega) R (by omega) (by simp)
      (by rw [List.map_cons]
          have : cost [mkF ss (14 :: m, 1)] = m.length + 3 := by simp [cost, mkF]
          have e := cost_app [mkF ss (14 :: m, 1)] ((cs.flatMap (·.2)).map (mkF ss))
          rw [List.singleton_append] at e; omega)
      (by simp [knd, mkT, mkS, ne0]) (by omega) (by rw [ite_eq_right ne0, su]; exact ⟨by omega, d7⟩) (by simpa using c62) (fun _ => by rw [sum_lens]; rfl) (fun h => by cases h) (fun h => by cases h) (fun h => by rw [f0, fl h]; rfl)
    exact ⟨by omega, e1, e3⟩

/-- the test for a loop: `: T →` after the name -/
theorem isLp_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h j : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) :
    ((if bget t j == 8 then bget t (t232 t u h (j + 1)).1 else 0) == 17) = isLp ss (t.drop j.toNat) := by
  by_cases k1 : bget t j = 8
  rotate_left
  · have := fun r => word_no (r := r) k1
    simp only [show (bget t j == 8) = false by simpa using k1, Bool.false_eq_true, ite_false]
    unfold isLp; split
    · rename_i e; exact absurd e (this _)
    · rfl
  obtain ⟨a1, a2, a3⟩ := word_at k1 (by decide) ht.1
  simp only [k1, beq_self_eq_true, ite_true, a3, isLp]
  have T := t232_ok ht hu Wd (i := j + 1) Sc hh (by omega)
  cases e : ty ss (t.drop (j + 1).toNat) with
  | none => rw [e] at T; simp only [TyAt] at T; rw [T, ht.zero]; rfl
  | some q =>
    obtain ⟨c, w, r⟩ := q
    rw [e] at T; simp only [TyAt] at T
    obtain ⟨-, -, -, T4, -⟩ := T
    subst T4
    simp only [Option.any_some]
    generalize (t232 t u h (j + 1)).1 = g
    by_cases k2 : bget t g = 17
    · obtain ⟨-, -, b3⟩ := word_at k2 (by decide) ht.1
      rw [k2, b3]; rfl
    · rw [show (bget t g == 17) = false by simpa using k2]
      cases h : t.drop g.toNat with
      | nil => rfl
      | cons x r =>
        have : x ≠ 17 := by rintro rfl; exact word_no k2 h
        simpa using this

/-! ### the rules at a declaration -/
theorem top_ind {F : Nat} {ts r r1 n : W} {cs : List (W × List (W × Nat))} {r2 : W} (hn : name ts = some (n, r)) (ok : okVar ss n = true) (an : (ds.any fun d => d.name == n) = false) {w : UInt64} (hw : w = WHE ∨ w = 116 ∨ w = 118) (e : r = w :: r1)
    (hr : NameSpec.rootNames.contains (NameSpec.nm n.tail) = false) (hd : ctrF ss (r1.length + 1) r1 = some (cs, r2)) (h0 : cs ≠ []) (h62 : cs.length ≤ 255) (hk : ctrsOk (cs.map (·.1)) = true) :
    top (F + 1) ss ds (107 :: ts) = (top F (addT ss (ctrS ss n cs (w != WHE))) ds r2).map (defT ss (ctrS ss n cs (w != WHE)) r2 ++ ·) := by
  subst e
  have hw' : ¬ (w ≠ WHE ∧ w ≠ 116 ∧ w ≠ 118) := fun ⟨a, b, c⟩ => by rcases hw with h | h | h; exact a h; exact b h; exact c h
  simp only [top, hn, Option.bind_some, ok, an, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, STR, IND, show ¬ ((107 : UInt64) = 105) by decide, ite_true, hr, hw', hd, h0, hk,
    show ¬ 255 < cs.length by omega, Bool.true_eq_false, or_self]
  rfl
theorem top_str {F : Nat} {ts r r1 n : W} {fs : List (W × Nat)} {r2 : W} (hn : name ts = some (n, r)) (ok : okVar ss n = true) (an : (ds.any fun d => d.name == n) = false) (e : r = WHE :: r1)
    (hr : NameSpec.rootNames.contains (NameSpec.nm n.tail) = false) (hd : decls ss (r1.length + 1) r1 = some (fs, r2)) (h0 : fs ≠ [] ∧ fs.map (·.2) ≠ [3]) :
    top (F + 1) ss ds (105 :: ts) = (top F (addT ss (mkS ss n fs)) ds r2).map (defT ss (mkS ss n fs) r2 ++ ·) := by
  subst e
  simp only [top, hn, Option.bind_some, ok, an, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, STR, ite_true, hr, ne_eq, not_true_eq_false, hd, h0.1, h0.2, or_self]
theorem top_fuel {F : Nat} {ts r1 n : W} (hn : name ts = some (n, 8 :: r1)) (ok : okVar ss n = true) (an : (ds.any fun d => d.name == n) = false) (hl : isLp ss (8 :: r1) = true) :
    top (F + 1) ss ds (1 :: ts) = (headFuel ss ds n r1).bind fun (ps, c, w, r4) => (top F ss (ds ++ [⟨n, ps, c⟩]) r4).map fun o => [1] ++ n ++ [8] ++ w ++ o := by
  simp only [top, hn, Option.bind_some, ok, an, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, STR, IND, show ¬ ((1 : UInt64) = 105) by decide, show ¬ ((1 : UInt64) = 107) by decide, ite_true, headFuel, hl, List.tail_cons]
  cases arrows ss (r1.length + 1) r1 with
  | none => rfl
  | some q =>
    obtain ⟨cs, w, r2⟩ := q
    simp only [Option.bind_some]
    cases clause ss ds false cs.dropLast (cs.getLast?.getD 0) r2 with
    | none => rfl
    | some q =>
      obtain ⟨z, r3⟩ := q
      simp only [Option.bind_some]
      cases clause ss (ds ++ [⟨n, cs.dropLast, cs.getLast?.getD 0⟩]) true cs.dropLast (cs.getLast?.getD 0) r3 with
      | none => rfl
      | some q => obtain ⟨s, r4⟩ := q; simp only [Option.bind_some, Option.map_some, List.append_assoc]
theorem top_def {F : Nat} {ts r n : W} (hn : name ts = some (n, r)) (ok : okVar ss n = true) (an : (ds.any fun d => d.name == n) = false) (hr : isLp ss r = false) :
    top (F + 1) ss ds (1 :: ts) = (headDef ss ds r).bind fun (bs, c, w, r4) => (top F ss (ds ++ [⟨n, bs.map (·.2), c⟩]) r4).map fun o => [1] ++ n ++ w ++ o := by
  have E : top (F + 1) ss ds (1 :: ts) = (binders ss (r.length + 1) r).bind fun (bs, w, r1) => match r1 with
        | 8 :: r2 => (ty ss r2).bind fun (c, w', r3) => match r3 with
          | 9 :: r4 => (body ss ds bs c r4).bind fun (o, r5) =>
            (top F ss (ds ++ [⟨n, bs.map (·.2), c⟩]) r5).map fun o' => [1] ++ n ++ w ++ [8] ++ w' ++ [9] ++ o ++ o'
          | _ => none
        | _ => none := by
    simp only [top, hn, Option.bind_some, ok, an, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, STR, IND, show ¬ ((1 : UInt64) = 105) by decide, show ¬ ((1 : UInt64) = 107) by decide, ite_true, hr]
    rfl
  rw [E, headDef]
  cases binders ss (r.length + 1) r with
  | none => rfl
  | some q =>
    obtain ⟨bs, w, r1⟩ := q
    simp only [Option.bind_some]
    split
    · rename_i r2
      cases ty ss r2 with
      | none => rfl
      | some q =>
        obtain ⟨c, w', r3⟩ := q
        simp only [Option.bind_some]
        split
        · rename_i r4
          cases body ss ds bs c r4 with
          | none => rfl
          | some q => obtain ⟨o, r5⟩ := q; simp only [Option.bind_some, Option.map_some, List.append_assoc]
        · rfl
    · rfl

end TypSound
