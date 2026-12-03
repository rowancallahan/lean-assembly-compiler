import Depfree.ExprPred
import Depfree.ExprArenaPf

/-! DEPFREE M2, slice 4 proofs: the tabulations `z26`–`z30` are partial refinements of con-leche's
`Expr.bvarBound`, `Expr.fvarRange`, `Expr.hasLevelParam`, `Expr.allLevelParamsDefined` and `Expr.wscopedB`
(via `wscopedB_eq`), node by node, through `tab_good`. -/

namespace Depfree
open ConLeche

def H40 : Nat := 1099511627776

section Rd
variable {s : Buf} {p : UInt64} {k : Nat}

theorem rdo (o : Buf) (i : UInt64) : bget o i = o.getD i.toNat 0 := rfl

/-- a helper node's words, through the node's third word, at `p = 3k` -/
theorem rdhp (hp : p.toNat = 3 * k) (hs : s.length < 2 ^ 64) (hk : 3 * k < s.length) (hlt : w s (3 * k + 2) < k) :
    (bget s (3 * bget s (p + 2) + 1)).toNat = w s (3 * w s (3 * k + 2) + 1) ∧
      (bget s (3 * bget s (p + 2) + 2)).toNat = w s (3 * w s (3 * k + 2) + 2) := by
  have e2 : (bget s (p + 2)).toNat = w s (3 * k + 2) := rdi (i := 2) hp (by omega)
  have h3 : (3 * bget s (p + 2)).toNat = 3 * w s (3 * k + 2) := by
    rw [UInt64.toNat_mul, e2]; simp; omega
  exact ⟨rdi (i := 1) h3 (by omega), rdi (i := 2) h3 (by omega)⟩

end Rd

set_option hygiene false in
/-- unfold a tag test at `p = 3k` -/
macro "tg " h:term : tactic =>
  `(tactic| (rw [tagEq hp $h (by decide)]; simp (config := {decide := true}) only [↓reduceIte]))

/-! ## `z26`: `bvarBound` -/

theorem m26_toNat (a b : UInt64) : (m26 a b).toNat = max a.toNat b.toNat := by
  simp only [m26]; split <;> rename_i h <;> simp [UInt64.lt_iff_toNat_lt] at h <;> omega

theorem mx_ok {a b : UInt64} {A B : Nat} (ha : a.toNat < H40 → a.toNat = A) (hb : b.toNat < H40 → b.toNat = B) :
    (m26 a b).toNat < H40 → (m26 a b).toNat = max A B := by
  rw [m26_toNat]; intro h
  rw [ha (by omega), hb (by omega)]

theorem dc_ok {b : UInt64} {B : Nat} (hb : b.toNat < H40 → b.toNat = B) :
    (d26 b).toNat < H40 → (d26 b).toNat = B - 1 := by
  simp only [d26]
  by_cases h0 : b = 0
  · subst h0; simp at hb ⊢; have := hb (by decide); omega
  · have h0' : (b == 0) = false := by simpa using h0
    have hn : b.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h; intro _
      have h' : b.toNat < H40 := by simpa [UInt64.lt_iff_toNat_lt, H40] using h
      rw [tn_sub (by simp; omega), hb h']; simp
    · intro h; exact absurd h (by simpa [UInt64.lt_iff_toNat_lt, H40] using ‹¬ b < 1099511627776›)

theorem z26_eq (s : Buf) : ∀ n o p, z26 n s o p = tab s (c26 s) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z26, tab, ih]

def P26 (nms : List Name) (lits : List Literal) (s : Buf) (k : Nat) (v : UInt64) : Prop :=
  ∀ e, ExAt nms lits s k e → v.toNat < H40 → v.toNat = e.bvarBound

theorem step26 {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) :
    ∀ o p, Good (P26 nms lits s) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P26 nms lits s o.length (c26 s o p) := by
  intro o p g hp hlt e he
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  simp only [c26]
  cases he with
  | bvar h0 =>
    tg h0; simp only [Expr.bvarBound]; split
    · rename_i h; intro _
      have h' : (bget s (p + 1)).toNat < 1099511627775 := by simpa [UInt64.lt_iff_toNat_lt] using h
      rw [tn_add (by simp; omega), e1]; simp
    · intro h; exact absurd h (by simp [H40])
  | fvar h0 => tg h0; simp [Expr.bvarBound]
  | sort h0 => tg h0; simp [Expr.bvarBound]
  | const h0 => tg h0; simp [Expr.bvarBound]
  | lit h0 => tg h0; simp [Expr.bvarBound]
  | app h0 h1 h2 d1 d2 =>
    tg h0; simp only [rdo o, e1, e2, Expr.bvarBound]; exact mx_ok (g _ h1 _ d1) (g _ h2 _ d2)
  | lam h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, Expr.bvarBound]; exact mx_ok (g _ h1 _ d1) (dc_ok (g _ (by omega) _ d2))
  | forallE h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, Expr.bvarBound]; exact mx_ok (g _ h1 _ d1) (dc_ok (g _ (by omega) _ d2))
  | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, eh.2, Expr.bvarBound]
    exact mx_ok (mx_ok (g _ h1 _ d1) (g _ (by omega) _ d2)) (dc_ok (g _ (by omega) _ d3))
  | proj h0 h1 h2 h3 h4 d1 => tg h0; simp only [rdo o, e1, Expr.bvarBound]; exact g _ h1 _ d1

/-- `nk`'s tabulated `bvarBound`, extended from any correct table `o`, is correct wherever it is `< 2^40` -/
theorem z26_good {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n : Nat)
    {o : Buf} {p : UInt64} (g : Good (P26 nms lits s) o) (hp : p.toNat = 3 * o.length) :
    Good (P26 nms lits s) (z26 n s o p) := by
  rw [z26_eq]; exact tab_good hs (step26 hs) n o p g hp

theorem z26_sound {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n k : Nat)
    {e : Expr} (hk : k < (z26 n s bnew 0).length) (he : ExAt nms lits s k e)
    (hv : (bget (z26 n s bnew 0) (UInt64.ofNat k)).toNat < H40) :
    (bget (z26 n s bnew 0) (UInt64.ofNat k)).toNat = e.bvarBound := by
  rw [z26_eq] at hk hv ⊢; exact tab_sound hs (step26 hs) n k hk e he hv

/-! ## `z27`: `fvarRange` -/

theorem z27_eq (s : Buf) : ∀ n o p, z27 n s o p = tab s (c27 s) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z27, tab, ih]

def P27 (nms : List Name) (lits : List Literal) (s : Buf) (k : Nat) (v : UInt64) : Prop :=
  ∀ e, ExAt nms lits s k e → v.toNat < H40 → v.toNat = e.fvarRange

theorem step27 {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) :
    ∀ o p, Good (P27 nms lits s) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P27 nms lits s o.length (c27 s o p) := by
  intro o p g hp hlt e he
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  simp only [c27]
  cases he with
  | fvar h0 =>
    tg h0; simp only [Expr.fvarRange]; split
    · rename_i h; intro _
      have h' : (bget s (p + 1)).toNat < 1099511627775 := by simpa [UInt64.lt_iff_toNat_lt] using h
      rw [tn_add (by simp; omega), e1]; simp
    · intro h; exact absurd h (by simp [H40])
  | bvar h0 => tg h0; simp [Expr.fvarRange]
  | sort h0 => tg h0; simp [Expr.fvarRange]
  | const h0 => tg h0; simp [Expr.fvarRange]
  | lit h0 => tg h0; simp [Expr.fvarRange]
  | app h0 h1 h2 d1 d2 =>
    tg h0; simp only [rdo o, e1, e2, Expr.fvarRange]; exact mx_ok (g _ h1 _ d1) (g _ h2 _ d2)
  | lam h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, Expr.fvarRange]; exact mx_ok (g _ h1 _ d1) (g _ (by omega) _ d2)
  | forallE h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, Expr.fvarRange]; exact mx_ok (g _ h1 _ d1) (g _ (by omega) _ d2)
  | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, eh.2, Expr.fvarRange]
    exact mx_ok (mx_ok (g _ h1 _ d1) (g _ (by omega) _ d2)) (g _ (by omega) _ d3)
  | proj h0 h1 h2 h3 h4 d1 => tg h0; simp only [rdo o, e1, Expr.fvarRange]; exact g _ h1 _ d1

theorem z27_good {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n : Nat)
    {o : Buf} {p : UInt64} (g : Good (P27 nms lits s) o) (hp : p.toNat = 3 * o.length) :
    Good (P27 nms lits s) (z27 n s o p) := by
  rw [z27_eq]; exact tab_good hs (step27 hs) n o p g hp

theorem z27_len {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n : Nat) {o : Buf} {p : UInt64}
    (hp : p.toNat = 3 * o.length) : (z27 n s o p).length ≤ max o.length s.length := by
  rw [z27_eq]; exact tab_len hs n o p hp

/-! ## `z28`: `hasLevelParam` (and `Level.hasParam`, level lists, PropWhen) -/

theorem z28_eq (s : Buf) : ∀ n o p, z28 n s o p = tab s (c28 s) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z28, tab, ih]

def P28 (nms : List Name) (lits : List Literal) (s : Buf) (k : Nat) (v : UInt64) : Prop :=
  (∀ l, LvAt nms s k l → v = enc l.hasParam) ∧ (∀ us, LsAt nms s k us → v = enc (us.any Level.hasParam)) ∧
  (∀ ns, NlAt nms s k ns → v = enc (!ns.isEmpty)) ∧ (∀ pw, PwAt nms s k pw → v = enc pw.hasParams) ∧
  (∀ e, ExAt nms lits s k e → v = enc e.hasLevelParam)

theorem o28_enc (a b : Bool) : o28 (enc a) (enc b) = enc (a || b) := by cases a <;> cases b <;> decide

theorem step28 {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) :
    ∀ o p, Good (P28 nms lits s) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P28 nms lits s o.length (c28 s o p) := by
  intro o p g hp hlt
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  have nl : ∀ ns, NlAt nms s o.length ns → c28 s o p = enc (!ns.isEmpty) := by
    intro ns h; simp only [c28]
    cases h with
    | nil h0 => tg h0
    | cons h0 => tg h0; rfl
  refine ⟨?_, ?_, nl, ?_, ?_⟩
  · intro l h; simp only [c28]
    cases h with
    | zero h0 => tg h0
    | succ h0 h1 d1 => tg h0; simp only [rdo o, e1]; rw [(g _ h1).1 _ d1]; rfl
    | max h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]; rw [(g _ h1).1 _ d1, (g _ h2).1 _ d2, o28_enc]; rfl
    | imax h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]; rw [(g _ h1).1 _ d1, (g _ h2).1 _ d2, o28_enc]; rfl
    | param h0 => tg h0; rfl
  · intro us h; simp only [c28]
    cases h with
    | nil h0 => tg h0
    | cons h0 h1 d1 h2 d2 =>
      tg h0; simp only [rdo o, e1, e2]; rw [(g _ h1).1 _ d1, (g _ h2).2.1 _ d2, o28_enc]; rfl
  · intro pw h
    rcases h with ⟨h0, rfl⟩ | ⟨ns, h, rfl⟩
    · simp only [c28]; tg h0
    · rw [nl ns h]; simp
  · intro e h; simp only [c28]
    cases h with
    | bvar h0 => tg h0; rfl
    | fvar h0 h2 d2 => tg h0; simp only [rdo o, e2]; rw [(g _ h2).2.2.2.2 _ d2]; rfl
    | sort h0 h1 d1 => tg h0; simp only [rdo o, e1]; rw [(g _ h1).1 _ d1]; rfl
    | const h0 h1 h2 d2 => tg h0; simp only [rdo o, e2]; rw [(g _ h2).2.1 _ d2]; rfl
    | lit h0 => tg h0; rfl
    | app h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]
      rw [(g _ h1).2.2.2.2 _ d1, (g _ h2).2.2.2.2 _ d2, o28_enc]; rfl
    | lam h0 h1 h2 h3 h4 h5 d1 d2 dp =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      rw [(g _ h1).2.2.2.2 _ d1, (g _ (by omega)).2.2.2.2 _ d2, (g _ (by omega)).2.2.2.1 _ dp, o28_enc, o28_enc]; rfl
    | forallE h0 h1 h2 h3 h4 h5 d1 d2 dp =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      rw [(g _ h1).2.2.2.2 _ d1, (g _ (by omega)).2.2.2.2 _ d2, (g _ (by omega)).2.2.2.1 _ dp, o28_enc, o28_enc]; rfl
    | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      rw [(g _ h1).2.2.2.2 _ d1, (g _ (by omega)).2.2.2.2 _ d2, (g _ (by omega)).2.2.2.2 _ d3, o28_enc, o28_enc]; rfl
    | proj h0 h1 h2 h3 h4 d1 => tg h0; simp only [rdo o, e1]; rw [(g _ h1).2.2.2.2 _ d1]; rfl

theorem z28_good {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n : Nat)
    {o : Buf} {p : UInt64} (g : Good (P28 nms lits s) o) (hp : p.toNat = 3 * o.length) :
    Good (P28 nms lits s) (z28 n s o p) := by
  rw [z28_eq]; exact tab_good hs (step28 hs) n o p g hp

/-! ## `z29`: `allLevelParamsDefined` (and levels, level lists, PropWhen) -/

theorem y2_cases (q : Buf) (x : UInt64) : ∀ m (i : UInt64), y2 m q x i = 0 ∨ y2 m q x i = 1 ∨ y2 m q x i = 2 := by
  intro m; induction m with
  | zero => intro i; simp [y2]
  | succ m ih =>
    intro i; simp only [y2]
    split
    · split
      · simp
      · exact ih _
    · simp

theorem y2_enc {nms : List Name} {q : Buf} {params : List Name} (hq : PRel nms q params) {x : UInt64} {n : Name}
    (hn : nms[x.toNat]? = some n) : y2 4294967296 q x 0 = 2 ∨ y2 4294967296 q x 0 = enc (params.contains n) := by
  have ok := y2_ok hq.len (x := x) 4294967296 0
  rcases y2_cases q x 4294967296 0 with h | h | h
  · right; rw [h]
    have : params.contains n = false := by
      cases hc : params.contains n with
      | false => rfl
      | true =>
        obtain ⟨j, hj, hnj⟩ := (hq.mem n).mp hc
        have := hq.inj _ _ _ hnj hn
        exact absurd (UInt64.toNat_inj.mp this) (ok.2 h j (by simp) hj)
    rw [this]; rfl
  · right; rw [h]
    obtain ⟨j, hj, hqj⟩ := ok.1 h
    have : params.contains n = true := (hq.mem n).mpr ⟨j, hj, by rw [hqj]; exact hn⟩
    rw [this]; rfl
  · left; exact h

theorem a29_ok {c d : UInt64} {x y : Bool} (hc : c = 2 ∨ c = enc x) (hd : d = 2 ∨ d = enc y) :
    a29 c d = 2 ∨ a29 c d = enc (x && y) := and2 hc hd

theorem z29_eq (s q : Buf) : ∀ n o p, z29 n s q o p = tab s (c29 s q) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z29, tab, ih]

def P29 (nms : List Name) (lits : List Literal) (s : Buf) (params : List Name) (k : Nat) (v : UInt64) : Prop :=
  (∀ l, LvAt nms s k l → v = 2 ∨ v = enc (l.allParamsDefined params)) ∧
  (∀ us, LsAt nms s k us → v = 2 ∨ v = enc (us.all (Level.allParamsDefined params))) ∧
  (∀ ns, NlAt nms s k ns → v = 2 ∨ v = enc (ns.all params.contains)) ∧
  (∀ pw, PwAt nms s k pw → v = 2 ∨ v = enc (pw.paramsDefined params)) ∧
  (∀ e, ExAt nms lits s k e → v = 2 ∨ v = enc (e.allLevelParamsDefined params))

theorem step29 {nms : List Name} {lits : List Literal} {s q : Buf} {params : List Name}
    (hs : s.length + 3 < 2 ^ 64) (hq : PRel nms q params) :
    ∀ o p, Good (P29 nms lits s params) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P29 nms lits s params o.length (c29 s q o p) := by
  intro o p g hp hlt
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  have nl : ∀ ns, NlAt nms s o.length ns → c29 s q o p = 2 ∨ c29 s q o p = enc (ns.all params.contains) := by
    intro ns h; simp only [c29]
    cases h with
    | nil h0 => tg h0; simp [enc]
    | cons h0 h1 h2 d2 =>
      tg h0; simp only [rdo o, e2]; rw [← e1] at h1
      simpa using a29_ok (y2_enc hq h1) ((g _ h2).2.2.1 _ d2)
  refine ⟨?_, ?_, nl, ?_, ?_⟩
  · intro l h; simp only [c29]
    cases h with
    | zero h0 => tg h0; simp [enc, Level.allParamsDefined]
    | succ h0 h1 d1 => tg h0; simp only [rdo o, e1]; simpa [Level.allParamsDefined] using (g _ h1).1 _ d1
    | max h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]
      simpa [Level.allParamsDefined] using a29_ok ((g _ h1).1 _ d1) ((g _ h2).1 _ d2)
    | imax h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]
      simpa [Level.allParamsDefined] using a29_ok ((g _ h1).1 _ d1) ((g _ h2).1 _ d2)
    | param h0 h1 => tg h0; rw [← e1] at h1; simpa [Level.allParamsDefined] using y2_enc hq h1
  · intro us h; simp only [c29]
    cases h with
    | nil h0 => tg h0; simp [enc]
    | cons h0 h1 d1 h2 d2 =>
      tg h0; simp only [rdo o, e1, e2]; simpa using a29_ok ((g _ h1).1 _ d1) ((g _ h2).2.1 _ d2)
  · intro pw h
    rcases h with ⟨h0, rfl⟩ | ⟨ns, h, rfl⟩
    · simp only [c29]; tg h0; simp [enc]
    · simpa using nl ns h
  · intro e h; simp only [c29]
    cases h with
    | bvar h0 => tg h0; simp [enc, Expr.allLevelParamsDefined]
    | fvar h0 h2 d2 =>
      tg h0; simp only [rdo o, e2]; simpa [Expr.allLevelParamsDefined] using (g _ h2).2.2.2.2 _ d2
    | sort h0 h1 d1 =>
      tg h0; simp only [rdo o, e1]; simpa [Expr.allLevelParamsDefined] using (g _ h1).1 _ d1
    | const h0 h1 h2 d2 =>
      tg h0; simp only [rdo o, e2]; simpa [Expr.allLevelParamsDefined] using (g _ h2).2.1 _ d2
    | lit h0 => tg h0; simp [enc, Expr.allLevelParamsDefined]
    | app h0 h1 h2 d1 d2 =>
      tg h0; simp only [rdo o, e1, e2]
      simpa [Expr.allLevelParamsDefined] using a29_ok ((g _ h1).2.2.2.2 _ d1) ((g _ h2).2.2.2.2 _ d2)
    | lam h0 h1 h2 h3 h4 h5 d1 d2 dp =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      simpa [Expr.allLevelParamsDefined] using
        a29_ok (a29_ok ((g _ h1).2.2.2.2 _ d1) ((g _ (by omega)).2.2.2.2 _ d2)) ((g _ (by omega)).2.2.2.1 _ dp)
    | forallE h0 h1 h2 h3 h4 h5 d1 d2 dp =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      simpa [Expr.allLevelParamsDefined] using
        a29_ok (a29_ok ((g _ h1).2.2.2.2 _ d1) ((g _ (by omega)).2.2.2.2 _ d2)) ((g _ (by omega)).2.2.2.1 _ dp)
    | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 =>
      tg h0; have eh := rdhp hp (by omega) (by omega) h2
      simp only [rdo o, e1, eh.1, eh.2]
      simpa [Expr.allLevelParamsDefined] using
        a29_ok (a29_ok ((g _ h1).2.2.2.2 _ d1) ((g _ (by omega)).2.2.2.2 _ d2)) ((g _ (by omega)).2.2.2.2 _ d3)
    | proj h0 h1 h2 h3 h4 d1 =>
      tg h0; simp only [rdo o, e1]; simpa [Expr.allLevelParamsDefined] using (g _ h1).2.2.2.2 _ d1

theorem z29_good {nms : List Name} {lits : List Literal} {s q : Buf} {params : List Name}
    (hs : s.length + 3 < 2 ^ 64) (hq : PRel nms q params) (n : Nat) {o : Buf} {p : UInt64}
    (g : Good (P29 nms lits s params) o) (hp : p.toNat = 3 * o.length) :
    Good (P29 nms lits s params) (z29 n s q o p) := by
  rw [z29_eq]; exact tab_good hs (step29 hs hq) n o p g hp

/-! ## `z30`: `wsI`, hence `wscopedB` -/

theorem z30_eq (s r : Buf) : ∀ n o p, z30 n s r o p = tab s (c30 s r) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z30, tab, ih]

def P30 (nms : List Name) (lits : List Literal) (s : Buf) (k : Nat) (v : UInt64) : Prop :=
  ∀ e, ExAt nms lits s k e → v = 2 ∨ v = enc (wsI e)

theorem step30 {nms : List Name} {lits : List Literal} {s r : Buf} (hs : s.length + 3 < 2 ^ 64)
    (gr : Good (P27 nms lits s) r) (hr : s.length ≤ 3 * r.length) :
    ∀ o p, Good (P30 nms lits s) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P30 nms lits s o.length (c30 s r o p) := by
  intro o p g hp hlt e he
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  simp only [c30]
  cases he with
  | @fvar _ ty h0 h2 d2 =>
    tg h0; simp only [rdo r, rdo o, e2]
    have hrv := gr _ (by omega) ty d2
    split
    · rename_i h
      have h' : (r.getD (w s (3 * o.length + 2)) 0).toNat < H40 := by simpa [UInt64.lt_iff_toNat_lt, H40] using h
      have hf := hrv h'
      split
      · rename_i h3
        have h3' : w s (3 * o.length + 1) < ty.fvarRange := by
          rw [← hf, ← e1]; simpa [UInt64.lt_iff_toNat_lt] using h3
        right; simp only [wsI]; rw [show decide (ty.fvarRange ≤ w s (3 * o.length + 1)) = false by simp; omega]; rfl
      · rename_i h3
        have h3' : ty.fvarRange ≤ w s (3 * o.length + 1) := by
          rw [← hf, ← e1]; simpa [UInt64.lt_iff_toNat_lt] using h3
        simp only [wsI, h3', decide_true, Bool.true_and]; exact g _ h2 _ d2
    · left; rfl
  | bvar h0 => tg h0; simp [enc, wsI]
  | sort h0 => tg h0; simp [enc, wsI]
  | const h0 => tg h0; simp [enc, wsI]
  | lit h0 => tg h0; simp [enc, wsI]
  | app h0 h1 h2 d1 d2 =>
    tg h0; simp only [rdo o, e1, e2]; simpa [wsI] using a29_ok (g _ h1 _ d1) (g _ h2 _ d2)
  | lam h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1]; simpa [wsI] using a29_ok (g _ h1 _ d1) (g _ (by omega) _ d2)
  | forallE h0 h1 h2 h3 h4 h5 d1 d2 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1]; simpa [wsI] using a29_ok (g _ h1 _ d1) (g _ (by omega) _ d2)
  | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 =>
    tg h0; have eh := rdhp hp (by omega) (by omega) h2
    simp only [rdo o, e1, eh.1, eh.2]
    simpa [wsI] using a29_ok (a29_ok (g _ h1 _ d1) (g _ (by omega) _ d2)) (g _ (by omega) _ d3)
  | proj h0 h1 h2 h3 h4 d1 => tg h0; simp only [rdo o, e1]; simpa [wsI] using g _ h1 _ d1

theorem z30_good {nms : List Name} {lits : List Literal} {s r : Buf} (hs : s.length + 3 < 2 ^ 64)
    (gr : Good (P27 nms lits s) r) (hr : s.length ≤ 3 * r.length) (n : Nat) {o : Buf} {p : UInt64}
    (g : Good (P30 nms lits s) o) (hp : p.toNat = 3 * o.length) :
    Good (P30 nms lits s) (z30 n s r o p) := by
  rw [z30_eq]; exact tab_good hs (step30 hs gr hr) n o p g hp

/-- reading `wscopedB d e` off the two tables -/
theorem ws_ok {rv wv : UInt64} {e : Expr} (hr : rv.toNat < H40 → rv.toNat = e.fvarRange)
    (hw : wv = 2 ∨ wv = enc (wsI e)) (h1 : rv.toNat < H40) (h2 : wv ≠ 2) (d : Nat) :
    e.wscopedB d = (decide (rv.toNat ≤ d) && wv == 1) := by
  rw [wscopedB_eq, hr h1]
  rcases hw with rfl | rfl
  · exact absurd rfl h2
  · cases wsI e <;> simp [enc]

end Depfree
