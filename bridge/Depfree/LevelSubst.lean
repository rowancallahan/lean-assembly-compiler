import Depfree.LevelArena

/-! DEPFREE M1: `Level.subst` on the arena.

`nk` builds the result in a second arena `d` (which already holds the nodes of the substituted levels `vs`).
`o[k]` is the `d`-node of `subst ks vs (node k)`, or `U = 2^64-1` when undetermined (the name search ran out of
fuel); `U` propagates to parents. `u` counts the nodes of `d`. -/

set_option linter.unusedVariables false

-- nk:begin
def y3 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, q, x, i => 18446744073709551615
  | n + 1, q, x, i => if i < bsize q then (if bget q i == x then i else y3 n q x (i + 1)) else bsize q

def z3 : Nat → Buf → Buf → Buf → Buf → Buf → UInt64 → UInt64 → Buf × Buf
  | 0, s, k, v, o, d, u, p => (o, d)
  | n + 1, s, k, v, o, d, u, p =>
    if p < bsize s then
      let t := bget s p;
      let c := bget o (bget s (p + 1));
      let h := bget o (bget s (p + 2));
      if t == 4 then
        (let j := y3 4294967296 k (bget s (p + 1)) 0;
          if j == 18446744073709551615 then z3 n s k v (bpush o j) d u (p + 3) else
          if j < bsize k then z3 n s k v (bpush o (bget v j)) d u (p + 3) else
          z3 n s k v (bpush o u) (bpush (bpush (bpush d 4) (bget s (p + 1))) 0) (u + 1) (p + 3))
      else if t == 0 then z3 n s k v (bpush o u) (bpush (bpush (bpush d 0) 0) 0) (u + 1) (p + 3)
      else if c == 18446744073709551615 then z3 n s k v (bpush o c) d u (p + 3)
      else if t == 1 then z3 n s k v (bpush o u) (bpush (bpush (bpush d 1) c) 0) (u + 1) (p + 3)
      else if h == 18446744073709551615 then z3 n s k v (bpush o h) d u (p + 3)
      else z3 n s k v (bpush o u) (bpush (bpush (bpush d t) c) h) (u + 1) (p + 3)
    else (o, d)
-- nk:end

namespace Depfree
open ConLeche

def U : UInt64 := 18446744073709551615

/-- node `k` encodes `l` and is entirely inside the arena -/
def LvIn (nms : List Name) (a : Buf) (k : Nat) (l : Level) : Prop := LvAt nms a k l ∧ 3 * k + 3 ≤ a.length

theorem getD_append_lt {a b : Buf} {i : Nat} (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem w_append {a b : Buf} {i : Nat} (h : i < a.length) : w (a ++ b) i = w a i := by
  simp only [w, getD_append_lt h]

theorem LvAt.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {l : Level} (h : LvAt nms a k l) :
    3 * k + 3 ≤ a.length → LvAt nms (a ++ b) k l := by
  induction h with
  | @zero k h0 => intro hk; exact .zero (by rw [w_append (by omega)]; exact h0)
  | @succ k l h0 hc _ ih =>
    intro hk
    have e1 := w_append (b := b) (show 3 * k + 1 < a.length by omega)
    exact .succ (by rw [w_append (by omega)]; exact h0) (by rw [e1]; exact hc) (by rw [e1]; exact ih (by omega))
  | @max k l r h0 hc1 hc2 _ _ ih1 ih2 =>
    intro hk
    have e1 := w_append (b := b) (show 3 * k + 1 < a.length by omega)
    have e2 := w_append (b := b) (show 3 * k + 2 < a.length by omega)
    exact .max (by rw [w_append (by omega)]; exact h0) (by rw [e1]; exact hc1) (by rw [e2]; exact hc2)
      (by rw [e1]; exact ih1 (by omega)) (by rw [e2]; exact ih2 (by omega))
  | @imax k l r h0 hc1 hc2 _ _ ih1 ih2 =>
    intro hk
    have e1 := w_append (b := b) (show 3 * k + 1 < a.length by omega)
    have e2 := w_append (b := b) (show 3 * k + 2 < a.length by omega)
    exact .imax (by rw [w_append (by omega)]; exact h0) (by rw [e1]; exact hc1) (by rw [e2]; exact hc2)
      (by rw [e1]; exact ih1 (by omega)) (by rw [e2]; exact ih2 (by omega))
  | @param k n h0 hn =>
    intro hk
    exact .param (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact hn)

theorem LvIn.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {l : Level} (h : LvIn nms a k l) :
    LvIn nms (a ++ b) k l :=
  ⟨h.1.mono b h.2, by have := h.2; simp; omega⟩

/-- the loop body of `z3` as a state step -/
def F3 (s kb vb : Buf) (st : Buf × Buf × UInt64) (p : UInt64) : Buf × Buf × UInt64 :=
  let o := st.1; let d := st.2.1; let u := st.2.2
  let t := bget s p
  let c := bget o (bget s (p + 1))
  let h := bget o (bget s (p + 2))
  if t == 4 then
    (let j := y3 4294967296 kb (bget s (p + 1)) 0
      if j == 18446744073709551615 then (bpush o j, d, u) else
      if j < bsize kb then (bpush o (bget vb j), d, u) else
      (bpush o u, bpush (bpush (bpush d 4) (bget s (p + 1))) 0, u + 1))
  else if t == 0 then (bpush o u, bpush (bpush (bpush d 0) 0) 0, u + 1)
  else if c == 18446744073709551615 then (bpush o c, d, u)
  else if t == 1 then (bpush o u, bpush (bpush (bpush d 1) c) 0, u + 1)
  else if h == 18446744073709551615 then (bpush o h, d, u)
  else (bpush o u, bpush (bpush (bpush d t) c) h, u + 1)

theorem z3_eq (s kb vb : Buf) : ∀ n o d u p,
    z3 n s kb vb o d u p = ((tabS s (F3 s kb vb) n (o, d, u) p).1, (tabS s (F3 s kb vb) n (o, d, u) p).2.1) := by
  intro n; induction n with
  | zero => intro o d u p; rfl
  | succ n ih =>
    intro o d u p
    simp only [z3, tabS, F3]
    split
    · repeat' split
      all_goals rw [ih]
    · rfl

/-- the search: `U` (out of fuel), the first match at or after `i`, or `bsize q` (none) -/
theorem y3_ok {q : Buf} (hq : q.length + 1 < 2 ^ 64) {x : UInt64} :
    ∀ n (i : UInt64), i.toNat ≤ q.length →
      y3 n q x i = U ∨
      ((y3 n q x i).toNat < q.length ∧ q.getD (y3 n q x i).toNat 0 = x ∧ i.toNat ≤ (y3 n q x i).toNat ∧
        ∀ m, i.toNat ≤ m → m < (y3 n q x i).toNat → q.getD m 0 ≠ x) ∨
      ((y3 n q x i).toNat = q.length ∧ ∀ m, i.toNat ≤ m → m < q.length → q.getD m 0 ≠ x) := by
  intro n; induction n with
  | zero => intro i _; left; rfl
  | succ n ih =>
    intro i hi
    have hlt : i < bsize q ↔ i.toNat < q.length := by
      simp [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt (by omega : q.length < 2 ^ 64)]
    simp only [y3]
    by_cases h : i < bsize q
    · have hi' := hlt.mp h
      simp only [h, ↓reduceIte]
      by_cases he : bget q i = x
      · simp only [he, beq_self_eq_true, ↓reduceIte]
        right; left; exact ⟨hi', he, Nat.le_refl _, fun m h1 h2 => absurd h2 (by omega)⟩
      · have hne : (bget q i == x) = false := by simpa using he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
        rcases ih (i + 1) (by omega) with h1 | ⟨a1, a2, a3, a4⟩ | ⟨b1, b2⟩
        · left; exact h1
        · right; left
          refine ⟨a1, a2, by omega, fun m hm1 hm2 => ?_⟩
          rcases Nat.lt_or_eq_of_le hm1 with hm1 | hm1
          · exact a4 m (by omega) hm2
          · subst hm1; exact he
        · right; right
          refine ⟨b1, fun m hm1 hm2 => ?_⟩
          rcases Nat.lt_or_eq_of_le hm1 with hm1 | hm1
          · exact b2 m (by omega) hm2
          · subst hm1; exact he
    · have hi' := mt hlt.mpr h
      simp only [h, ↓reduceIte]
      right; right
      refine ⟨?_, fun m h1 h2 => absurd h2 (by omega)⟩
      simp [bsize, Nat.mod_eq_of_lt (by omega : q.length < 2 ^ 64)]

/-! ### con-leche's `subst.go` as a first-match lookup -/

theorem go_found {n : Name} {v : Level} : ∀ {ks : List Name} {vs : List Level} {j : Nat},
    ks[j]? = some n → vs[j]? = some v → (∀ m : Nat, m < j → ks[m]? ≠ some n) → Level.subst.go ks vs n = v
  | [], _, j, hk, _, _ => by simp at hk
  | k :: ks, [], j, _, hv, _ => by simp at hv
  | k :: ks, v' :: vs, 0, hk, hv, _ => by
    simp at hk hv; simp [Level.subst.go, hk, hv]
  | k :: ks, v' :: vs, j + 1, hk, hv, hb => by
    have h0 : k ≠ n := by have := hb 0 (by omega); simpa using this
    simp only [Level.subst.go, h0, ↓reduceIte]
    exact go_found (by simpa using hk) (by simpa using hv) (fun m hm => by simpa using hb (m + 1) (by omega))

theorem go_none {n : Name} : ∀ {ks : List Name} {vs : List Level},
    (∀ m : Nat, ks[m]? ≠ some n) → Level.subst.go ks vs n = .param n
  | [], vs, _ => by cases vs <;> simp [Level.subst.go]
  | k :: ks, [], _ => by simp [Level.subst.go]
  | k :: ks, v' :: vs, hb => by
    have h0 : k ≠ n := by have := hb 0; simpa using this
    simp only [Level.subst.go, h0, ↓reduceIte]
    exact go_none (fun m => by simpa using hb (m + 1))

/-! ### relations and the loop invariant -/

/-- the name ids `kb` intern `ks` -/
def KRel (nms : List Name) (kb : Buf) (ks : List Name) : Prop :=
  kb.length = ks.length ∧ ∀ m, m < kb.length → nms[(kb.getD m 0).toNat]? = ks[m]?

/-- the `d`-nodes `vb` encode `vs` -/
def VRel (nms : List Name) (d vb : Buf) (vs : List Level) : Prop :=
  vb.length = vs.length ∧ ∀ m v, vs[m]? = some v → LvIn nms d (vb.getD m 0).toNat v

def Inj (nms : List Name) : Prop := ∀ (i j : Nat) (n : Name), nms[i]? = some n → nms[j]? = some n → i = j

def I3 (nms : List Name) (s vb : Buf) (ks : List Name) (vs : List Level) (D : Nat) (k : Nat)
    (st : Buf × Buf × UInt64) : Prop :=
  st.1.length = k ∧ 3 * k ≤ s.length + 3 ∧ st.2.1.length = 3 * st.2.2.toNat ∧ st.2.1.length ≤ D + 3 * k ∧
  VRel nms st.2.1 vb vs ∧
  ∀ j l, j < k → LvAt nms s j l → st.1.getD j 0 = U ∨ LvIn nms st.2.1 (st.1.getD j 0).toNat (l.subst ks vs)

theorem bpush3 (d : Buf) (x y z : UInt64) : bpush (bpush (bpush d x) y) z = d ++ [x, y, z] := by simp [bpush]

theorem w_new {d : Buf} {u : Nat} (hd : d.length = 3 * u) (x y z : UInt64) :
    w (d ++ [x, y, z]) (3 * u) = x.toNat ∧ w (d ++ [x, y, z]) (3 * u + 1) = y.toNat ∧
      w (d ++ [x, y, z]) (3 * u + 2) = z.toNat := by
  simp [w, List.getD_eq_getElem?_getD, hd]

theorem LvIn.lt {nms : List Name} {d : Buf} {u : Nat} (hd : d.length = 3 * u) {c : Nat} {l : Level}
    (h : LvIn nms d c l) : c < u := by have := h.2; omega

/-- one step of `z3`: the shape of the new state -/
theorem F3_shape (s kb vb o d : Buf) (u p : UInt64) : ∃ e d' u',
    F3 s kb vb (o, d, u) p = (o ++ [e], d', u') ∧
      ((d' = d ∧ u' = u) ∨ (∃ x y z, d' = d ++ [x, y, z] ∧ u' = u + 1)) := by
  simp only [F3, bpush3]
  repeat' split
  all_goals first
    | exact ⟨_, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨_, _, _, rfl, Or.inr ⟨_, _, _, rfl, rfl⟩⟩

/-! ### `F3` at each tag -/

section
variable {s kb vb o d : Buf} {u p : UInt64}

theorem F3_t0 (h : bget s p = 0) : F3 s kb vb (o, d, u) p = (o ++ [u], d ++ [0, 0, 0], u + 1) := by
  simp [F3, h, bpush]

theorem F3_t1 (h : bget s p = 1) : F3 s kb vb (o, d, u) p =
    if bget o (bget s (p + 1)) = U then (o ++ [bget o (bget s (p + 1))], d, u)
    else (o ++ [u], d ++ [1, bget o (bget s (p + 1)), 0], u + 1) := by
  simp [F3, h, bpush, U]; split <;> simp_all

theorem F3_t23 {t : UInt64} (h : bget s p = t) (ht : t = 2 ∨ t = 3) : F3 s kb vb (o, d, u) p =
    if bget o (bget s (p + 1)) = U then (o ++ [bget o (bget s (p + 1))], d, u)
    else if bget o (bget s (p + 2)) = U then (o ++ [bget o (bget s (p + 2))], d, u)
    else (o ++ [u], d ++ [t, bget o (bget s (p + 1)), bget o (bget s (p + 2))], u + 1) := by
  rcases ht with rfl | rfl <;> simp [F3, h, bpush, U] <;> split <;> simp_all <;> split <;> simp_all

theorem F3_t4 (h : bget s p = 4) : F3 s kb vb (o, d, u) p =
    if y3 4294967296 kb (bget s (p + 1)) 0 = U then (o ++ [y3 4294967296 kb (bget s (p + 1)) 0], d, u)
    else if y3 4294967296 kb (bget s (p + 1)) 0 < bsize kb then
      (o ++ [bget vb (y3 4294967296 kb (bget s (p + 1)) 0)], d, u)
    else (o ++ [u], d ++ [4, bget s (p + 1), 0], u + 1) := by
  simp [F3, h, bpush, U]; split <;> simp_all <;> split <;> simp_all

end

theorem entry {o : Buf} {k : Nat} (ho : o.length = k) (e : UInt64) : (o ++ [e]).getD k 0 = e := by
  subst ho; exact getD_push_eq

/-! ### the new entry -/

theorem bget_toNat {o : Buf} {x : UInt64} : bget o x = o.getD x.toNat 0 := rfl

theorem not_U_of_lt {c : UInt64} {u : Nat} (h : c.toNat < u) (hu : u < 2 ^ 64) : c ≠ U := by
  intro he; subst he; simp [U] at h; omega

theorem iteT {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem iteF {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

theorem new3 {nms : List Name} {s kb vb o d : Buf} {u p : UInt64} {ks : List Name} {vs : List Level} {D k : Nat}
    (hI : I3 nms s vb ks vs D k (o, d, u)) (hp : p.toNat = 3 * k) (hlt : p.toNat < s.length)
    (HB : D + s.length + 6 < 2 ^ 64) (hK : KRel nms kb ks) (hkl : kb.length + 1 < 2 ^ 64) (hinj : Inj nms)
    (hlen : ks.length = vs.length) {l : Level} (hl : LvAt nms s k l) :
    (F3 s kb vb (o, d, u) p).1.getD k 0 = U ∨
      LvIn nms (F3 s kb vb (o, d, u) p).2.1 ((F3 s kb vb (o, d, u) p).1.getD k 0).toNat (l.subst ks vs) := by
  simp only [I3] at hI
  obtain ⟨ho, hk3, hd, hD, hv, hg⟩ := hI
  have hu : u.toNat + 1 < 2 ^ 64 := by omega
  have hu1 : (u + 1).toNat = u.toNat + 1 := by simp [UInt64.toNat_add, Nat.mod_eq_of_lt hu]
  have e1 : (bget s (p + 1)).toNat = w s (3 * k + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * k + 2) := rdi (i := 2) hp (by omega)
  have c1 : bget o (bget s (p + 1)) = o.getD (w s (3 * k + 1)) 0 := by rw [bget_toNat, e1]
  have c2 : bget o (bget s (p + 2)) = o.getD (w s (3 * k + 2)) 0 := by rw [bget_toNat, e2]
  -- a fresh node `u` in `d ++ [t, x, y]`
  have fresh : ∀ t x y : UInt64, 3 * u.toNat + 3 ≤ (d ++ [t, x, y]).length := by intro t x y; simp; omega
  cases hl with
  | zero h0 =>
    rw [F3_t0 (tagEq hp h0 (by decide))]; right
    simp only [entry ho, Level.subst]
    obtain ⟨w0, -, -⟩ := w_new hd 0 0 0
    exact ⟨.zero (by rw [w0]; rfl), fresh 0 0 0⟩
  | @succ _ l0 h0 hc d1 =>
    rw [F3_t1 (tagEq hp h0 (by decide))]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · left; rw [iteT hcU]; simp only [entry ho, hcU]
    · right; rw [iteF hcU]; simp only [entry ho, Level.subst]
      rcases hg _ _ hc d1 with hU | hin
      · exact absurd (by rw [c1, hU]) hcU
      rw [← c1] at hin
      obtain ⟨w0, w1, -⟩ := w_new hd 1 (bget o (bget s (p + 1))) 0
      exact ⟨.succ (by rw [w0]; rfl) (by rw [w1]; exact hin.lt hd) (by rw [w1]; exact (hin.mono _).1), fresh _ _ _⟩
  | @max _ l1 l2 h0 hc1 hc2 d1 d2 =>
    rw [F3_t23 (tagEq hp h0 (by decide)) (Or.inl rfl)]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · left; rw [iteT hcU]; simp only [entry ho, hcU]
    rw [iteF hcU]
    by_cases hhU : bget o (bget s (p + 2)) = U
    · left; rw [iteT hhU]; simp only [entry ho, hhU]
    right; rw [iteF hhU]; simp only [entry ho, Level.subst]
    rcases hg _ _ hc1 d1 with hU | hin1
    · exact absurd (by rw [c1, hU]) hcU
    rcases hg _ _ hc2 d2 with hU | hin2
    · exact absurd (by rw [c2, hU]) hhU
    rw [← c1] at hin1; rw [← c2] at hin2
    obtain ⟨w0, w1, w2⟩ := w_new hd (UInt64.ofNat 2) (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
    exact ⟨.max (by rw [w0]; rfl) (by rw [w1]; exact hin1.lt hd) (by rw [w2]; exact hin2.lt hd)
      (by rw [w1]; exact (hin1.mono _).1) (by rw [w2]; exact (hin2.mono _).1), fresh _ _ _⟩
  | @imax _ l1 l2 h0 hc1 hc2 d1 d2 =>
    rw [F3_t23 (tagEq hp h0 (by decide)) (Or.inr rfl)]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · left; rw [iteT hcU]; simp only [entry ho, hcU]
    rw [iteF hcU]
    by_cases hhU : bget o (bget s (p + 2)) = U
    · left; rw [iteT hhU]; simp only [entry ho, hhU]
    right; rw [iteF hhU]; simp only [entry ho, Level.subst]
    rcases hg _ _ hc1 d1 with hU | hin1
    · exact absurd (by rw [c1, hU]) hcU
    rcases hg _ _ hc2 d2 with hU | hin2
    · exact absurd (by rw [c2, hU]) hhU
    rw [← c1] at hin1; rw [← c2] at hin2
    obtain ⟨w0, w1, w2⟩ := w_new hd (UInt64.ofNat 3) (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
    exact ⟨.imax (by rw [w0]; rfl) (by rw [w1]; exact hin1.lt hd) (by rw [w2]; exact hin2.lt hd)
      (by rw [w1]; exact (hin1.mono _).1) (by rw [w2]; exact (hin2.mono _).1), fresh _ _ _⟩
  | @param _ n h0 hn =>
    rw [F3_t4 (tagEq hp h0 (by decide))]
    rw [← e1] at hn
    have hkb : kb.length < 2 ^ 64 := by omega
    have hbs : (bsize kb).toNat = kb.length := by simp [bsize, Nat.mod_eq_of_lt hkb]
    -- interned ids match exactly when the names do
    have idx : ∀ m, m < kb.length → (kb.getD m 0 = bget s (p + 1) ↔ ks[m]? = some n) := by
      intro m hm
      constructor
      · intro he; rw [← hK.2 m hm, he]; exact hn
      · intro he
        have h1 := hK.2 m hm; rw [he] at h1
        exact UInt64.toNat_inj.mp (hinj _ _ _ h1 hn)
    generalize hj : y3 4294967296 kb (bget s (p + 1)) 0 = j
    have ok := y3_ok hkl (x := bget s (p + 1)) 4294967296 0 (by simp)
    rw [hj] at ok
    by_cases hjU : j = U
    · left; rw [iteT hjU]; simp only [entry ho, hjU]
    rw [iteF hjU]
    rcases ok with h1 | ⟨a1, a2, -, a4⟩ | ⟨b1, b2⟩
    · exact absurd h1 hjU
    · have hjl : j < bsize kb := by simp [UInt64.lt_iff_toNat_lt, hbs, a1]
      right; rw [iteT hjl]; simp only [entry ho, Level.subst]
      have hks : ks[j.toNat]? = some n := (idx _ a1).mp a2
      obtain ⟨v, hvs⟩ : ∃ v, vs[j.toNat]? = some v := by
        have : j.toNat < vs.length := by rw [← hlen, ← hK.1]; exact a1
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [go_found hks hvs (fun m hm he => a4 m (by simp) hm ((idx m (by omega)).mpr he))]
      exact hv.2 _ _ hvs
    · have hjl : ¬ j < bsize kb := by simp [UInt64.lt_iff_toNat_lt, hbs, b1]
      right; rw [iteF hjl]; simp only [entry ho, Level.subst]
      rw [go_none (fun m he => by
        have hm : m < kb.length := by
          rw [hK.1]; exact (List.getElem?_eq_some_iff.mp he).1
        exact b2 m (by simp) hm ((idx m hm).mpr he))]
      obtain ⟨w0, w1, -⟩ := w_new hd 4 (bget s (p + 1)) 0
      exact ⟨.param (by rw [w0]; rfl) (by rw [w1]; exact hn), fresh _ _ _⟩

/-! ### the loop -/

theorem step3 {nms : List Name} {s kb vb : Buf} {ks : List Name} {vs : List Level} {D : Nat}
    (HB : D + s.length + 6 < 2 ^ 64) (hK : KRel nms kb ks) (hkl : kb.length + 1 < 2 ^ 64) (hinj : Inj nms)
    (hlen : ks.length = vs.length) :
    ∀ k st p, I3 nms s vb ks vs D k st → p.toNat = 3 * k → p.toNat < s.length →
      I3 nms s vb ks vs D (k + 1) (F3 s kb vb st p) := by
  intro k st p hI hp hlt
  obtain ⟨o, d, u⟩ := st
  have new := fun l (hl : LvAt nms s k l) => new3 hI hp hlt HB hK hkl hinj hlen hl
  simp only [I3] at hI
  obtain ⟨ho, hk3, hd, hD, hv, hg⟩ := hI
  obtain ⟨e, d', u', hF, hsh⟩ := F3_shape s kb vb o d u p
  rw [hF] at new ⊢
  have hu : u.toNat + 1 < 2 ^ 64 := by omega
  -- everything in `d` stays valid in `d'`
  have mono : ∀ c l, LvIn nms d c l → LvIn nms d' c l := by
    intro c l h
    rcases hsh with ⟨rfl, -⟩ | ⟨x, y, z, rfl, -⟩
    · exact h
    · exact h.mono _
  have hd' : d'.length = 3 * u'.toNat ∧ d'.length ≤ D + 3 * (k + 1) := by
    rcases hsh with ⟨rfl, rfl⟩ | ⟨x, y, z, rfl, rfl⟩
    · omega
    · simp [UInt64.toNat_add, Nat.mod_eq_of_lt hu]; omega
  simp only [I3]
  refine ⟨by simp [ho], by omega, hd'.1, hd'.2, ⟨hv.1, fun m v h => mono _ _ (hv.2 m v h)⟩, ?_⟩
  intro j l hj hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [getD_append_lt (by omega)]
    rcases hg j l hj hl with h | h
    · exact Or.inl h
    · exact Or.inr (mono _ _ h)
  · exact new l hl

/-- **`nk`'s `subst` is sound**: every entry `z3` reports is undetermined (`U`) or a `d`-node encoding
`Level.subst ks vs l`, for every level `l` the source node encodes. Hypotheses: the parameter ids `kb` intern
`ks` (interning injective), the preloaded `d`-nodes `vb` encode `vs`, `ks` and `vs` have equal length, and
everything fits in 64-bit indices. -/
theorem z3_sound {nms : List Name} {s kb vb d0 : Buf} {u0 : UInt64} {ks : List Name} {vs : List Level}
    (hs : s.length + 3 < 2 ^ 64) (HB : d0.length + s.length + 6 < 2 ^ 64) (hd0 : d0.length = 3 * u0.toNat)
    (hK : KRel nms kb ks) (hkl : kb.length + 1 < 2 ^ 64) (hinj : Inj nms) (hlen : ks.length = vs.length)
    (hv : VRel nms d0 vb vs) (n j : Nat) {l : Level}
    (hj : j < (z3 n s kb vb bnew d0 u0 0).1.length) (hl : LvAt nms s j l) :
    bget (z3 n s kb vb bnew d0 u0 0).1 (UInt64.ofNat j) = U ∨
      LvIn nms (z3 n s kb vb bnew d0 u0 0).2 (bget (z3 n s kb vb bnew d0 u0 0).1 (UInt64.ofNat j)).toNat
        (l.subst ks vs) := by
  rw [z3_eq] at hj ⊢
  have init : I3 nms s vb ks vs d0.length 0 (bnew, d0, u0) := by
    simp only [I3]; refine ⟨rfl, by omega, hd0, by omega, hv, fun j l h => absurd h (by omega)⟩
  obtain ⟨k', hI⟩ := tabS_inv hs (step3 HB hK hkl hinj hlen) n (bnew, d0, u0) 0 0 init (by simp)
  generalize tabS s (F3 s kb vb) n (bnew, d0, u0) 0 = r at hI hj ⊢
  obtain ⟨o, d, u⟩ := r
  simp only [I3] at hI
  obtain ⟨ho, hk3, -, -, -, hg⟩ := hI
  simp only at hj ⊢
  have hj64 : j < 2 ^ 64 := by omega
  simp only [bget, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  exact hg j l (by omega) hl

end Depfree
