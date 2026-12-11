/- Nano/Parser/NumPLw: the `lw` machine (`u28` = `NumSpec.lw`) and `u31` / `u32` / `u17` / `u16` / `u33` (shapeOk).
(one file for the former NumP2 … NumP4; each part keeps its header, marked [name].) -/
import Nano.Parser.NumPBase

/- [NumP2] the `lw` machine `u28` computes `NumSpec.lw` (node by node, continuation style: `GL Q σ` says
every run from σ ends in an output satisfying Q; error outputs satisfy every Q considered). -/
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- the body of `u28` after the checks (k, a, a2: the top task) -/
def L28 (n : Nat) (x d b : Buf) (bt : UInt64) (v : Buf) (vt : UInt64) (t : Buf) (tt c k a a2 : UInt64) :
    Buf × (Buf × (UInt64 × (UInt64 × (UInt64 × Buf)))) :=
  let u := tt - 1;
  if k == 0 then
    (let (v1, z) := u29 x d b bt v vt t u c;
     let (vt1, z1) := z;
     let (t1, z2) := z1;
     let (tt1, z3) := z2;
     let (c1, ok) := z3;
     if ok == 1 then u28 n x d b bt v1 vt1 t1 tt1 c1 else (b, (v1, (vt1, (c1, (0, t1))))))
  else if k == 1 then u28 n x d b bt (u20 v a (if a < vt then bget v a else 0)) (a + 1) t u c
  else if k == 2 then u28 n x d b bt (bset v a (bget v a &&& bget v (a + 1))) (a + 1) t u c
  else if k == 3 then u28 n x d b bt (bset v a (vt - a - 1)) vt t u c
  else if k == 4 then
    (let l := bget v a;
     let m := a + 1 + l;
     let e := vt - m;
     let q := (if l < e then l else e);
     let (v1, ok) := u24 16777216 v a m 0 q;
     if ok == 1 then u28 n x d b bt v1 (a + q) t u c else (b, (v1, (vt, (c, (0, t))))))
  else if k == 5 then
    (let (b1, z) := u26 b bt v a2 vt a;
     let (bt1, ok) := z;
     if ok == 1 then u28 n x d b1 bt1 v a2 t u c else (b1, (v, (vt, (c, (0, t))))))
  else if k == 6 then u28 n x d b a v vt t u c
  else if k == 7 then
    (if a == 0 then u28 n x d b bt v vt t u c
     else u28 n x d b bt v vt (u27 (bset t (3 * tt - 2) (a - 1)) tt 0 0 0) (tt + 1) c)
  else (b, (v, (vt, (c, (0, t)))))

theorem u28_eq (n : Nat) (x d b : Buf) (bt : UInt64) (v : Buf) (vt : UInt64) (t : Buf) (tt c : UInt64)
    (h0 : (tt == 0) = false) (h1 : (u35 v t b == 0) = false) :
    u28 (n + 1) x d b bt v vt t tt c =
      L28 n x d b bt v vt t tt c (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) := by
  simp only [u28, h0, h1, Bool.false_eq_true, ite_false]; rfl

abbrev LO := Buf × (Buf × (UInt64 × (UInt64 × (UInt64 × Buf))))
/-- Q holds for every error output -/
def QE (Q : LO → Prop) : Prop := ∀ r : LO, r.2.2.2.2.1 ≠ 1 → Q r

def GL (x d : Buf) (Q : LO → Prop) (b : Buf) (bt : UInt64) (v : Buf) (vt : UInt64) (t : Buf) (tt c : UInt64) : Prop :=
  ∀ n, Q (u28 n x d b bt v vt t tt c)

/-- the machine invariant: the chain, the value stack and the task stack are the prefixes of their buffers -/
structure LI (b : Buf) (bs : List (Nat × List Bool)) (v : Buf) (vs : List UInt64) (t : Buf) (ts : List T3) : Prop where
  pb : encB bs <+: b
  lb : b.length < 2 ^ 42
  pv : vs <+: v
  lv : v.length < 2 ^ 42
  pt : encT ts <+: t
  lt : t.length < 2 ^ 42
  sb : ∀ r ∈ bs, r.1 < 2 ^ 32

/-- the continuation: every state with these stacks and this cursor is good -/
def LP (x d : Buf) (Q : LO → Prop) (bs : List (Nat × List Bool)) (vs : List UInt64) (ts : List T3) (c : Nat) : Prop :=
  ∀ b v t, LI b bs v vs t ts → GL x d Q b (u (encB bs).length) v (u vs.length) t (u ts.length) (u c)

theorem u35_eq {v t b : Buf} (hv : v.length < 2 ^ 42) (ht : t.length < 2 ^ 42) (hb : b.length < 2 ^ 42) :
    (u35 v t b == 0) = !(decide (v.length < 2 ^ 40) && decide (t.length < 2 ^ 40) && decide (b.length < 2 ^ 40)) := by
  unfold u35
  have e : (1099511627776 : UInt64) = u (2 ^ 40) := rfl
  simp only [bsize_u, e, ult (show v.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega),
    ult (show t.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega),
    ult (show b.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega)]
  by_cases h1 : v.length < 2 ^ 40 <;> by_cases h2 : t.length < 2 ^ 40 <;> by_cases h3 : b.length < 2 ^ 40 <;> simp [h1, h2, h3]

/-- one step from a state with a top task: the sizes are checked, then `L28` -/
theorem gl_top {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b : Buf} {bs : List (Nat × List Bool)} {v : Buf}
    {vs : List UInt64} {t : Buf} {ts : List T3} {k a a2 : UInt64} {c : UInt64}
    (hI : LI b bs v vs t (ts ++ [(k, a, a2)]))
    (H : v.length < 2 ^ 40 → t.length < 2 ^ 40 → b.length < 2 ^ 40 →
      ∀ n, Q (L28 n x d b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) c k a a2)) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) c := by
  intro n
  have htl := hI.pt.length_le
  simp only [encT_len, List.length_append, List.length_singleton] at htl
  have lt := hI.lt
  cases n with
  | zero => exact hQ _ (by simp [u28])
  | succ n =>
    have h0 : (u (ts.length + 1) == 0) = false := by rw [u0, ueq (by omega) (by omega)]; simp
    have h35 := u35_eq hI.lv hI.lt hI.lb
    by_cases hs : v.length < 2 ^ 40 ∧ t.length < 2 ^ 40 ∧ b.length < 2 ^ 40
    · have h1 : (u35 v t b == 0) = false := by rw [h35]; simp [hs.1, hs.2.1, hs.2.2]
      rw [u28_eq n x d b _ v _ t _ c h0 h1]
      obtain ⟨r1, r2, r3⟩ := top_rd hI.pt (by omega)
      rw [r1, r2, r3]; exact H hs.1 hs.2.1 hs.2.2 n
    · have h1 : (u35 v t b == 0) = true := by
        rw [h35]; by_cases h1 : v.length < 2 ^ 40 <;> by_cases h2 : t.length < 2 ^ 40 <;> simp_all
      apply hQ; simp [u28, h0, h1]

theorem LI.lvs {b bs v vs t ts} (h : LI b bs v vs t ts) : vs.length < 2 ^ 42 := by
  have := h.pv.length_le; have := h.lv; omega
theorem LI.lts {b bs v vs t ts} (h : LI b bs v vs t ts) : ts.length < 2 ^ 41 := by
  have := h.pt.length_le; have := h.lt; rw [encT_len] at *; omega
theorem LI.lbs {b bs v vs t ts} (h : LI b bs v vs t ts) : (encB bs).length < 2 ^ 42 := by
  have := h.pb.length_le; have := h.lb; omega

/-- the task stack after popping: still a prefix -/
theorem LI.pop {b bs v vs t ts r} (h : LI b bs v vs t (ts ++ [r])) : encT ts <+: t :=
  (by rw [encT_snoc]; exact List.prefix_append _ _ : encT ts <+: encT (ts ++ [r])).trans h.pt

theorem prefix_of_app {W R v : Buf} (h : W ++ R <+: v) : W <+: v := (List.prefix_append W R).trans h

/-- FIRST s: the region from s becomes its first word -/
theorem l_first {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v W R t ts a2 c}
    (hI : LI b bs v (W ++ R) t (ts ++ [(1, u W.length, a2)]))
    (hP : LP x d Q bs (W ++ [R.getD 0 0]) ts c) :
    GL x d Q b (u (encB bs).length) v (u (W ++ R).length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hl := hI.lvs
  simp only [List.length_append] at hl
  have hw : (if u W.length < u (W ++ R).length then bget v (u W.length) else 0) = R.getD 0 0 := by
    simp only [List.length_append, ult (show W.length < 2 ^ 64 by omega) (show W.length + R.length < 2 ^ 64 by omega)]
    by_cases hR : R = []
    · subst hR; simp
    · have : 0 < R.length := List.length_pos_iff.2 hR
      rw [ite_eq_left (by omega), bget_pre hI.pv (by simp; omega) (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  simp only [L28, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 1) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  rw [hw]
  have hp := u20_push (prefix_of_app hI.pv) (by have := hI.lv; omega) (R.getD 0 0)
  have e1 : u W.length + 1 = u (W ++ [R.getD 0 0]).length := by simp [u1, uadd]
  have hts := hI.lts; simp at hts
  have hvp := hI.pv.length_le; simp at hvp
  have e2 : u (ts.length + 1) - 1 = u ts.length := by rw [u1, usub (by omega) (by omega)]; rfl
  rw [e1, e2]
  exact hP _ _ _ ⟨hI.pb, hI.lb, hp.1, by have := hI.lv; omega, hI.pop, hI.lt, hI.sb⟩ n

theorem pop_e (ts : List T3) (h : ts.length + 1 < 2 ^ 64) : u (ts.length + 1) - 1 = u ts.length := by
  rw [u1, usub (by omega) h]; rfl

theorem prefix_of_getD {L b : Buf} (hl : L.length ≤ b.length) (h : ∀ i, i < L.length → b.getD i 0 = L.getD i 0) :
    L <+: b := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  have := h i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (show i < b.length by omega),
    Option.getD_some] at this
  simp [this]

theorem set_prefix {W R b : Buf} {z : UInt64} (h : W ++ z :: R <+: b) (y : UInt64) :
    W ++ y :: R <+: b.set W.length y := by
  obtain ⟨r, rfl⟩ := h
  rw [List.append_assoc, List.cons_append, set_mid]
  exact ⟨r, by simp⟩

/-- AND s -/
theorem l_and {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v W t ts a2 c} {p q : UInt64}
    (hI : LI b bs v (W ++ [p, q]) t (ts ++ [(2, u W.length, a2)]))
    (hP : LP x d Q bs (W ++ [p &&& q]) ts c) :
    GL x d Q b (u (encB bs).length) v (u (W ++ [p, q]).length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hvp := hI.pv.length_le; simp at hvp
  have hts := hI.lts; simp at hts
  simp only [L28, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl,
    show ((2 : UInt64) == 2) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  have r1 : bget v (u W.length) = p := by
    rw [bget_pre hI.pv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have r2 : bget v (u W.length + 1) = q := by
    rw [u1, uadd, bget_pre hI.pv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [r1, r2, bset_u v (by omega), pop_e ts (by omega)]
  have e1 : u W.length + 1 = u (W ++ [p &&& q]).length := by simp [u1, uadd]
  rw [e1]
  refine hP _ _ _ ⟨hI.pb, hI.lb, ?_, by simp; omega, hI.pop, hI.lt, hI.sb⟩ n
  have := set_prefix (W := W) (R := [q]) (z := p) (by simpa using hI.pv) (p &&& q)
  exact (List.prefix_append _ [q]).trans (by simpa using this)

/-- LEN s: the word at s := the size of the region above it -/
theorem l_len {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v W R t ts a2 c} {z : UInt64}
    (hI : LI b bs v (W ++ z :: R) t (ts ++ [(3, u W.length, a2)]))
    (hP : LP x d Q bs (W ++ u R.length :: R) ts c) :
    GL x d Q b (u (encB bs).length) v (u (W ++ z :: R).length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hvp := hI.pv.length_le; simp at hvp
  have hts := hI.lts; simp at hts
  simp only [L28, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl,
    show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  have e : u (W ++ z :: R).length - u W.length - 1 = u R.length := by
    simp only [List.length_append, List.length_cons]
    rw [usub (by omega) (by omega), u1, usub (by omega) (by omega)]; congr 1; omega
  rw [e, bset_u v (by omega), pop_e ts (by omega)]
  have e2 : (W ++ z :: R).length = (W ++ u R.length :: R).length := by simp
  rw [e2]
  exact hP _ _ _ ⟨hI.pb, hI.lb, set_prefix hI.pv _, by simp; omega, hI.pop, hI.lt, hI.sb⟩ n

theorem getD_app_lt {L R : Buf} {i : Nat} (h : i < L.length) : (L ++ R).getD i 0 = L.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_ge {L R : Buf} {i : Nat} (h : L.length ≤ i) : (L ++ R).getD i 0 = R.getD (i - L.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- ZIP s: the regions [s+1, m) and [m, top) (the word at s is the first one's size) become their zip -/
theorem l_zip {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v W A B t ts a2 c}
    (hI : LI b bs v (W ++ u A.length :: (A ++ B)) t (ts ++ [(4, u W.length, a2)]))
    (hP : LP x d Q bs (W ++ List.zipWith (· &&& ·) A B) ts c) :
    GL x d Q b (u (encB bs).length) v (u (W ++ u A.length :: (A ++ B)).length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hvp := hI.pv.length_le; simp at hvp
  have hts := hI.lts; simp at hts
  simp only [L28, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 1) = false from rfl,
    show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl,
    show ((4 : UInt64) == 4) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  have r1 : bget v (u W.length) = u A.length := by
    rw [bget_pre hI.pv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have em : u W.length + 1 + u A.length = u (W.length + 1 + A.length) := by rw [u1, uadd, uadd]
  have ee : u (W ++ u A.length :: (A ++ B)).length - u (W.length + 1 + A.length) = u B.length := by
    simp only [List.length_append, List.length_cons]; rw [usub (by omega) (by omega)]; congr 1; omega
  have eq : (if u A.length < u B.length then u A.length else u B.length) = u (min A.length B.length) := by
    simp only [ult (show A.length < 2 ^ 64 by omega) (show B.length < 2 ^ 64 by omega)]; split <;> (congr 1; omega)
  rw [r1, em, ee, eq, u0]
  have hz := u24_ok v W.length (W.length + 1 + A.length) (min A.length B.length) (by omega) (by omega) (by omega)
    16777216 0 v rfl (by omega) (by intro q; rw [ite_eq_right (by omega)])
  generalize u24 16777216 v _ _ _ _ = R at hz ⊢
  obtain ⟨v1, ok⟩ := R
  simp only at hz ⊢
  by_cases hok : ok = 1
  · subst hok
    obtain ⟨hl1, hg⟩ := hz rfl
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    rw [pop_e ts (by omega), uadd]
    have e3 : W.length + min A.length B.length = (W ++ List.zipWith (· &&& ·) A B).length := by simp
    rw [e3]
    refine hP _ _ _ ⟨hI.pb, hI.lb, ?_, by omega, hI.pop, hI.lt, hI.sb⟩ n
    apply prefix_of_getD (by simp; omega)
    intro i hi
    simp only [List.length_append, List.length_zipWith] at hi
    rw [hg i]
    by_cases hiW : i < W.length
    · rw [ite_eq_right (by omega), prefix_getD hI.pv (by simp; omega), getD_app_lt hiW, getD_app_lt hiW]
    · rw [ite_eq_left (by omega), getD_app_ge (by omega), prefix_getD hI.pv (by simp; omega),
        prefix_getD hI.pv (by simp; omega), getD_app_ge (by omega), getD_app_ge (by omega)]
      simp only [show i + 1 - W.length = (i - W.length) + 1 by omega,
        show W.length + 1 + A.length + (i - W.length) - W.length = (A.length + (i - W.length)) + 1 by omega,
        List.getD_cons_succ]
      rw [getD_app_lt (by omega), getD_app_ge (by omega), show A.length + (i - W.length) - A.length = i - W.length by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
      rw [List.getElem?_eq_getElem (show i - W.length < A.length by omega),
        List.getElem?_eq_getElem (show i - W.length < B.length by omega)]
      rfl
  · simp only [show (ok == 1) = false by simpa using hok, Bool.false_eq_true, ite_false]
    exact hQ _ (show u 0 ≠ 1 by decide)

theorem encB_prefix {bs0 bs : List (Nat × List Bool)} (h : bs0 <+: bs) : encB bs0 <+: encB bs := by
  obtain ⟨r, rfl⟩ := h; simp [encB]

/-- BIND slot s0: the region from s0 is pushed as a binding of the slot -/
theorem l_bind {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v W t ts c} {lb : List Bool} {sl : Nat}
    (hsl : sl < 2 ^ 32)
    (hI : LI b bs v (W ++ lb.map w2) t (ts ++ [(5, u sl, u W.length)]))
    (hP : LP x d Q (bs ++ [(sl, lb)]) W ts c) :
    GL x d Q b (u (encB bs).length) v (u (W ++ lb.map w2).length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hvp := hI.pv.length_le; simp at hvp
  have hts := hI.lts; simp at hts
  have hbp := hI.pb.length_le
  simp only [L28, show (u 5 == 0) = false from rfl, show (u 5 == 1) = false from rfl,
    show (u 5 == 2) = false from rfl, show (u 5 == 3) = false from rfl, show (u 5 == 4) = false from rfl,
    show (u 5 == 5) = true from rfl, Bool.false_eq_true, ite_false, ite_true,
    show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl,
    show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl,
    show ((5 : UInt64) == 5) = true from rfl]
  have e1 : (W ++ lb.map w2).length = W.length + (lb.map w2).length := by simp
  rw [e1]
  have hL : (lb.map w2).length = lb.length := by simp
  have hWL : W.length + lb.length ≤ v.length := by have := hI.pv.length_le; simp at this; omega
  have hb26 := u26_ok (L := lb.map w2) hI.pv hI.pb (by omega) (by omega) (by omega) (u sl)
  generalize u26 b _ v _ _ _ = R at hb26 ⊢
  obtain ⟨b1, bt1, ok⟩ := R
  simp only at hb26 ⊢
  by_cases hok : ok = 1
  · subst hok
    obtain ⟨p1, p2, p3⟩ := hb26 rfl
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    rw [pop_e ts (by omega)]
    have e2 : bt1 = u (encB (bs ++ [(sl, lb)])).length := by
      rw [p2, encB_snoc, List.length_append, encR_len]; simp only [List.length_map]; exact congrArg u (by omega)
    rw [e2]
    have hbp2 := hI.pb.length_le
    refine hP _ _ _ ⟨?_, by omega, prefix_of_app hI.pv, by omega, hI.pop, hI.lt, ?_⟩ n
    · rw [encB_snoc]; simpa [encR] using p1
    · intro r hr; rcases List.mem_append.1 hr with hr | hr
      · exact hI.sb r hr
      · simp at hr; subst hr; exact hsl
  · simp only [show (ok == 1) = false by simpa using hok, Bool.false_eq_true, ite_false]
    exact hQ _ (show u 0 ≠ 1 by decide)

/-- UNBIND bt: back to an outer chain -/
theorem l_unbind {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs bs0 v vs t ts a2 c}
    (h0 : bs0 <+: bs) (hI : LI b bs v vs t (ts ++ [(6, u (encB bs0).length, a2)]))
    (hP : LP x d Q bs0 vs ts c) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hts := hI.lts; simp at hts
  simp only [L28, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 1) = false from rfl,
    show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl,
    show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  rw [pop_e ts (by omega)]
  exact hP _ _ _ ⟨(encB_prefix h0).trans hI.pb, hI.lb, hI.pv, hI.lv, hI.pop, hI.lt,
    fun r hr => hI.sb r (h0.subset hr)⟩ n

/-- SEQ m: NODE for the next m nodes -/
theorem l_seq0 {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v vs t ts a2 c}
    (hI : LI b bs v vs t (ts ++ [(7, u 0, a2)])) (hP : LP x d Q bs vs ts c) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hts := hI.lts; simp at hts
  simp only [L28, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl,
    show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl,
    show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl,
    show ((7 : UInt64) == 7) = true from rfl, Bool.false_eq_true, ite_false, ite_true, show (u 0 == 0) = true from rfl]
  rw [pop_e ts (by omega)]
  exact hP _ _ _ ⟨hI.pb, hI.lb, hI.pv, hI.lv, hI.pop, hI.lt, hI.sb⟩ n

theorem l_seq1 {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v vs t ts a2 c} {m : Nat} (hm : m < 2 ^ 32)
    (hI : LI b bs v vs t (ts ++ [(7, u (m + 1), a2)]))
    (hP : LP x d Q bs vs (ts ++ [(7, u m, a2), (0, 0, 0)]) c) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c) := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hts := hI.lts; simp at hts
  have hm0 : (u (m + 1) == 0) = false := by rw [u0, ueq (by omega) (by omega)]; simp
  simp only [L28, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl,
    show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl,
    show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl,
    show ((7 : UInt64) == 7) = true from rfl, Bool.false_eq_true, ite_false, ite_true, hm0]
  obtain ⟨q1, q2⟩ := bset_top hI.pt (by have := hI.lt; omega) (u (m + 1) - 1)
  have em : u (m + 1) - 1 = u m := by rw [u1, usub (by omega) (by omega)]; rfl
  rw [em] at q1 q2 ⊢
  have hp := u27_ok (ts := ts ++ [(7, u m, a2)]) q1 (by have := hI.lt; omega) (by simp; omega) 0 0 0
  simp only [List.length_append, List.length_singleton] at hp
  have e2 : u (ts.length + 1) + 1 = u (ts ++ [(7, u m, a2), (0, 0, 0)]).length := by simp [u1, uadd]
  rw [e2]
  refine hP _ _ _ ⟨hI.pb, hI.lb, hI.pv, hI.lv, by simpa using hp.1, ?_, hI.sb⟩ n
  have h2 := hp.2; rw [q2] at h2; have h3 := hI.pt.length_le; simp [encT_len] at h3; omega

/- [NumP3] the NODE task of the `lw` machine; `lw_ok`: the machine computes `NumSpec.lw`. -/
/-- the fixed context: the input and the def table (word 2i+1: def i's result width) -/
structure LC (x d : Buf) (ws : List Nat) : Prop where
  xl : x.length < 2 ^ 23
  dl : d.length = 2 * ws.length
  wl : ws.length < 2 ^ 30
  dw : ∀ i, i < ws.length → d.getD (2 * i + 1) 0 = u (ws.getD i 1)
  wb : ∀ i, i < ws.length → ws.getD i 1 < 2 ^ 32

theorem l_node {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {b bs v vs t ts c} {v1 : Buf} {vt1 : UInt64} {t1 : Buf}
    {tt1 c1 ok : UInt64}
    (hI : LI b bs v vs t (ts ++ [(0, 0, 0)]))
    (h29 : v.length < 2 ^ 40 → t.length < 2 ^ 40 → b.length < 2 ^ 40 →
      u29 x d b (u (encB bs).length) v (u vs.length) t (u ts.length) c = (v1, (vt1, (t1, (tt1, (c1, ok))))))
    (hg : v.length < 2 ^ 40 → t.length < 2 ^ 40 → b.length < 2 ^ 40 → ok = 1 → GL x d Q b (u (encB bs).length) v1 vt1 t1 tt1 c1) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) c := by
  apply gl_top hQ hI
  intro hv ht hb n
  have hts := hI.lts; simp at hts
  simp only [L28, show ((0 : UInt64) == 0) = true from rfl, ite_true]
  rw [pop_e ts (by omega), h29 hv ht hb]
  simp only
  by_cases hok : ok = 1
  · subst hok; simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]; exact hg hv ht hb rfl n
  · simp only [show (ok == 1) = false by simpa using hok, Bool.false_eq_true, ite_false]
    exact hQ _ (show u 0 ≠ 1 by decide)

/-- reading a header word of the node at c -/
theorem rdh {x : Buf} {e : Nd} {rest : Buf} {c : Nat} (h : x.drop c = e.ser ++ rest) (hl : x.length < 2 ^ 62) {k : Nat}
    (hk : k < (hdr e).length) : bget x (u (c + k)) = (hdr e).getD k 0 := by
  rw [ser_hdr, List.append_assoc] at h
  have := drop_len h (by omega)
  rw [rd h hk (by omega)]

theorem LI.push {b bs v vs t ts} (h : LI b bs v vs t ts) (ht : t.length < 2 ^ 41) (k a c : UInt64) :
    LI b bs v vs (u27 t (u ts.length) k a c) (ts ++ [(k, a, c)]) ∧ (u27 t (u ts.length) k a c).length ≤ t.length + 3 := by
  have h3 := h.pt.length_le; rw [encT_len] at h3
  have := u27_ok h.pt (by omega) (by omega) k a c
  exact ⟨⟨h.pb, h.lb, h.pv, h.lv, this.1, by omega, h.sb⟩, by omega⟩

theorem w2_getD0 (l : List Bool) : (l.map w2).getD 0 0 = w2 (l.getD 0 false) := by cases l <;> rfl
theorem w2_and (p q : Bool) : w2 p &&& w2 q = w2 (p && q) := by cases p <;> cases q <;> rfl

/-- the NODE lemma at fuel f -/
def LN (x d : Buf) (np : Nat) (ws : List Nat) (f : Nat) : Prop :=
  ∀ (e : Nd) (Q : LO → Prop) (bs : List (Nat × List Bool)) (vs : List UInt64) (ts : List T3) (c : Nat) (rest b v t : Buf),
    e.ser.length ≤ f → NB np e → QE Q → x.drop c = e.ser ++ rest → 0 < c →
    LI b bs v vs t (ts ++ [(0, 0, 0)]) →
    LP x d Q bs (vs ++ (NumSpec.lw f ws (envOf bs) e).map w2) ts (c + e.ser.length) →
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c)

theorem LP.cast {x d Q bs vs vs' ts c c'} (h : LP x d Q bs vs ts c) (h1 : vs' = vs) (h2 : c' = c) :
    LP x d Q bs vs' ts c' := by subst h1 h2; exact h

theorem GL.cast {x d Q b bt v vt vt' t tt tt' c} (h : GL x d Q b bt v vt t tt c) (h1 : vt' = vt) (h2 : tt' = tt) :
    GL x d Q b bt v vt' t tt' c := by subst h1 h2; exact h

theorem lw_seq {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) (f : Nat) (ih : LN x d np ws f) :
    ∀ (cs : List Nd) (Q : LO → Prop) (bs : List (Nat × List Bool)) (vs : List UInt64) (ts : List T3) (c : Nat)
      (rest b v t : Buf) (a2 : UInt64),
    (∀ c ∈ cs, c.ser.length ≤ f ∧ NB np c) → cs.length < 2 ^ 32 → QE Q → x.drop c = serL cs ++ rest → 0 < c →
    LI b bs v vs t (ts ++ [(7, u cs.length, a2)]) →
    LP x d Q bs (vs ++ (cs.flatMap (NumSpec.lw f ws (envOf bs))).map w2) ts (c + (serL cs).length) →
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c)
  | [], Q, bs, vs, ts, c, rest, b, v, t, a2, _, _, hQ, _, _, hI, hP => l_seq0 hQ hI (hP.cast (by simp) (by simp [serL]))
  | e :: cs, Q, bs, vs, ts, c, rest, b, v, t, a2, hcs, hl, hQ, hx, hc, hI, hP => by
    apply l_seq1 hQ (m := cs.length) (by simp at hl; omega) hI
    intro b1 v1 t1 hI1
    have hx1 : x.drop c = e.ser ++ (serL cs ++ rest) := by rw [hx]; simp [serL]
    have := ih e Q bs vs (ts ++ [(7, u cs.length, a2)]) c (serL cs ++ rest) b1 v1 t1 (hcs e (by simp)).1
      (hcs e (by simp)).2 hQ hx1 hc (by simpa using hI1) (by
        intro b2 v2 t2 hI2
        have hx2 : x.drop (c + e.ser.length) = serL cs ++ rest := drop_shift (by rw [hx1])
        have := lw_seq hC f ih cs Q bs (vs ++ (NumSpec.lw f ws (envOf bs) e).map w2) ts (c + e.ser.length) rest b2 v2 t2 a2
          (fun c hc => hcs c (by simp [hc])) (by simp at hl; omega) hQ hx2 (by omega) hI2
          (hP.cast (by simp) (by simp [serL]; omega))
        exact this.cast rfl (by simp))
    exact this.cast rfl (by simp)

theorem GL.cast2 {x d Q b bt bt' v vt vt' t tt tt' c c'} (h : GL x d Q b bt v vt t tt c) (h0 : bt' = bt) (h1 : vt' = vt)
    (h2 : tt' = tt) (h3 : c' = c) : GL x d Q b bt' v vt' t tt' c' := by subst h0 h1 h2 h3; exact h

theorem LI.vpush {b bs v vs t ts} (h : LI b bs v vs t ts) (hv : v.length < 2 ^ 41) (w : UInt64) :
    LI b bs (u20 v (u vs.length) w) (vs ++ [w]) t ts := by
  have h1 := u20_push h.pv (by omega) w
  have h2 := h.pv.length_le
  exact ⟨h.pb, h.lb, h1.1, by have := h1.2; omega, h.pt, h.lt, h.sb⟩

theorem LI.popT {b bs v vs t ts r} (h : LI b bs v vs t (ts ++ [r])) : LI b bs v vs t ts :=
  ⟨h.pb, h.lb, h.pv, h.lv, h.pop, h.lt, h.sb⟩

theorem wd_eq {x d : Buf} {ws : List Nat} (hC : LC x d ws) {id : Nat} (hid : id < 2 ^ 32) :
    (if 2 * u id < bsize d then bget d (2 * u id + 1) else 1) = u (ws.getD id 1) := by
  have hw := hC.wl
  have e1 : (2 : UInt64) * u id = u (2 * id) := by rw [u2, u_mul]
  rw [e1, bsize_u, hC.dl]
  simp only [ult (show 2 * id < 2 ^ 64 by omega) (show 2 * ws.length < 2 ^ 64 by omega)]
  by_cases h : id < ws.length
  · rw [ite_eq_left (by omega), u1, uadd, bget_u d (by omega), hC.dw id h]
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ws.length ≤ id by omega)]; rfl

theorem LI.pushw {b bs v vs t ts} (h : LI b bs v vs t ts) {n : UInt64} (hn : n = u ts.length) (ht : t.length < 2 ^ 41)
    (k a c : UInt64) :
    LI b bs v vs (u27 t n k a c) (ts ++ [(k, a, c)]) ∧ (u27 t n k a c).length ≤ t.length + 3 := by
  subst hn; exact h.push ht k a c

theorem LI.push4 {b bs v vs t ts} (h : LI b bs v vs t ts) (ht : t.length < 2 ^ 40) (r1 r2 r3 r4 : T3) :
    LI b bs v vs (u27 (u27 (u27 (u27 t (u ts.length) r1.1 r1.2.1 r1.2.2) (u ts.length + 1) r2.1 r2.2.1 r2.2.2)
      (u ts.length + 2) r3.1 r3.2.1 r3.2.2) (u ts.length + 3) r4.1 r4.2.1 r4.2.2) (ts ++ [r1, r2, r3, r4]) := by
  have hts := h.lts
  obtain ⟨h1, l1⟩ := h.pushw rfl (by omega) r1.1 r1.2.1 r1.2.2
  obtain ⟨h2, l2⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, uadd]) (by omega) r2.1 r2.2.1 r2.2.2
  obtain ⟨h3, l3⟩ := h2.pushw (n := u ts.length + 2) (by simp [u2, uadd]) (by omega) r3.1 r3.2.1 r3.2.2
  obtain ⟨h4, l4⟩ := h3.pushw (n := u ts.length + 3) (by simp [u3, uadd]) (by omega) r4.1 r4.2.1 r4.2.2
  simpa using h4

theorem LI.push5 {b bs v vs t ts} (h : LI b bs v vs t ts) (ht : t.length < 2 ^ 40) (r1 r2 r3 r4 r5 : T3) :
    LI b bs v vs (u27 (u27 (u27 (u27 (u27 t (u ts.length) r1.1 r1.2.1 r1.2.2) (u ts.length + 1) r2.1 r2.2.1 r2.2.2)
      (u ts.length + 2) r3.1 r3.2.1 r3.2.2) (u ts.length + 3) r4.1 r4.2.1 r4.2.2) (u ts.length + 4) r5.1 r5.2.1 r5.2.2)
      (ts ++ [r1, r2, r3, r4, r5]) := by
  have hts := h.lts
  obtain ⟨h1, l1⟩ := h.pushw rfl (by omega) r1.1 r1.2.1 r1.2.2
  obtain ⟨h2, l2⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, uadd]) (by omega) r2.1 r2.2.1 r2.2.2
  obtain ⟨h3, l3⟩ := h2.pushw (n := u ts.length + 2) (by simp [u2, uadd]) (by omega) r3.1 r3.2.1 r3.2.2
  obtain ⟨h4, l4⟩ := h3.pushw (n := u ts.length + 3) (by simp [u3, uadd]) (by omega) r4.1 r4.2.1 r4.2.2
  obtain ⟨h5, l5⟩ := h4.pushw (n := u ts.length + 4) (by simp [show (4 : UInt64) = u 4 from rfl, uadd]) (by omega) r5.1 r5.2.1 r5.2.2
  simpa using h5

theorem LI.castT {b bs v vs t ts ts'} (h : LI b bs v vs t ts) (e : ts = ts') : LI b bs v vs t ts' := e ▸ h
theorem LI.castV {b bs v vs vs' t ts} (h : LI b bs v vs t ts) (e : vs = vs') : LI b bs v vs' t ts := e ▸ h

theorem zip_w2 : ∀ l1 l2 : List Bool,
    (List.zipWith (· && ·) l1 l2).map w2 = List.zipWith (· &&& ·) (l1.map w2) (l2.map w2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: l1, q :: l2 => by simp [List.zipWith_cons_cons, zip_w2 l1 l2, w2_and]

/-- nodes whose lw is [false] and that are skipped -/
theorem l_skip0 {x d : Buf} {Q : LO → Prop} (hQ : QE Q) {np : Nat} {e : Nd} {b bs v vs t ts rest} {c : Nat}
    (hxl : x.length < 2 ^ 23) (hI : LI b bs v vs t (ts ++ [(0, 0, 0)])) (hx : x.drop c = e.ser ++ rest) (hnb : NB np e)
    (h29 : v.length < 2 ^ 40 → t.length < 2 ^ 40 → b.length < 2 ^ 40 →
      u29 x d b (u (encB bs).length) v (u vs.length) t (u ts.length) (u c) =
        (u20 v (u vs.length) 0, (u vs.length + 1, (t, (u ts.length, (u15 x (u c), if u15 x (u c) == 0 then 0 else 1))))))
    (hP : LP x d Q bs (vs ++ [0]) ts (c + e.ser.length)) :
    GL x d Q b (u (encB bs).length) v (u vs.length) t (u (ts.length + 1)) (u c) := by
  apply l_node hQ hI h29
  intro hv ht hb hok
  have hvs := hI.pv.length_le
  rcases u15_ok (by omega) hx hnb with h0 | ⟨h1, -⟩
  · rw [h0] at hok; simp at hok
  · rw [h1]
    exact (hP _ _ _ (hI.vpush (by omega) 0).popT).cast2 rfl (by simp [u1, uadd]) rfl rfl

theorem lw_node_succ {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) (f : Nat) (ih : LN x d np ws f) :
    LN x d np ws (f + 1) := by
  intro e Q bs vs ts c rest b v t hf hnb hQ hx hc hI hP
  have hxl := hC.xl
  have hcl := drop_len hx (ser_pos e)
  have hts := hI.lts; simp at hts
  have hvs := hI.pv.length_le
  have hlv := hI.lv
  have hlt := hI.lt
  have hlb := hI.lb
  have tag : ∀ k, k < (hdr e).length → bget x (u c + u k) = (hdr e).getD k 0 := fun k hk => by
    rw [uadd]; exact rdh hx (by omega) hk
  have tag0 : bget x (u c) = (hdr e).getD 0 0 := by
    have := tag 0 (by have := hdr_pos e; omega); rwa [show u c + u 0 = u c from by simp [show u 0 = 0 from rfl]] at this
  cases e with
  | const k =>
    simp only [hdr, List.getD_cons_zero] at tag0
    apply l_node hQ hI (v1 := u20 v (u vs.length) 1) (vt1 := u vs.length + 1) (t1 := t) (tt1 := u ts.length)
      (c1 := u c + 2) (ok := 1) (fun _ _ _ => by simp only [u29, tag0]; rfl)
    intro hv ht hb _
    have hP' := hP.cast (vs' := vs ++ [1]) (c' := c + 2) (by simp [NumSpec.lw, w2]) (by simp [Nd.ser])
    exact (hP' _ _ _ (hI.vpush (by omega) 1).popT).cast2 rfl (by simp [u1, uadd]) rfl (by simp [u2, uadd])
  | loc s w =>
    simp only [hdr, List.getD_cons_zero] at tag0
    have t1 := tag 1 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u1] at t1
    have t2 := tag 2 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u2] at t2
    obtain ⟨hs, hw⟩ := hnb
    have hu := u22_ok hI.pb (by have := hI.lb; omega) (fun r hr => by have := hI.sb r hr; omega) 16777216 w vs v s hI.pv
      (by have := hI.lv; omega) (by omega) (by omega)
    generalize hR : u22 16777216 b (u (encB bs).length) v (u vs.length) (u s) (u w) = R at hu
    obtain ⟨v1, vt1, ok⟩ := R
    apply l_node hQ hI (v1 := v1) (vt1 := vt1) (t1 := t) (tt1 := u ts.length) (c1 := u c + 3) (ok := ok)
      (fun _ _ _ => by simp only [u29, tag0, t1, t2, hR]; rfl)
    intro hv ht hb hok
    obtain ⟨p1, p2, p3⟩ := hu hok
    simp only at p1 p2 p3
    have hP' := hP.cast (vs' := vs ++ (List.range w).map (fun i => w2 ((envOf bs).getD (s + i) false))) (c' := c + 3)
      (by simp [NumSpec.lw]) (by simp [Nd.ser])
    exact (hP' _ _ _ ⟨hI.pb, hI.lb, p1, by have := hI.lv; omega, hI.pop, hI.lt, hI.sb⟩).cast2 rfl
      (by rw [p2]; simp) rfl (by simp [u3, uadd])
  | bin op a b2 =>
    simp only [hdr, List.getD_cons_zero] at tag0
    have t1 := tag 1 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u1] at t1
    have hnb0 := hnb
    obtain ⟨hop, hna, hnb2⟩ := hnb
    have hf' : a.ser.length ≤ f ∧ b2.ser.length ≤ f := by simp [Nd.ser] at hf; omega
    by_cases hsh : op = 6 ∨ op = 7
    · have h34 : u34 x (u c) = 1 := by unfold u34; rw [tag0, t1]; rcases hsh with rfl | rfl <;> rfl
      apply l_skip0 hQ hxl hI hx hnb0 (fun _ _ _ => by simp only [u29, tag0, h34]; rfl)
      exact hP.cast (by rcases hsh with rfl | rfl <;> simp [NumSpec.lw, NumSpec.isShift, w2]) rfl
    · have h34 : u34 x (u c) = 0 := by
        unfold u34; rw [tag0, t1, show (6 : UInt64) = u 6 from rfl, show (7 : UInt64) = u 7 from rfl]
        simp only [show (3 : UInt64) == 3 from rfl, ite_true, u_ne (show op < 2 ^ 64 by omega) (show 6 < 2 ^ 64 by omega) (by omega),
          u_ne (show op < 2 ^ 64 by omega) (show 7 < 2 ^ 64 by omega) (by omega)]
        rfl
      have hx2 : x.drop (c + 2) = a.ser ++ (b2.ser ++ rest) := by
        have h0 : x.drop c = [3, u op] ++ (a.ser ++ (b2.ser ++ rest)) := by rw [hx]; simp [Nd.ser, toU]
        simpa using drop_shift h0
      have hx3 : x.drop (c + 2 + a.ser.length) = b2.ser ++ rest := drop_shift hx2
      apply l_node hQ hI (ok := 1) (fun _ _ _ => by simp only [u29, tag0, h34]; rfl)
      intro hv ht hb _
      have hI5 := hI.popT.push5 ht (2, u vs.length, 0) (1, u vs.length + 1, 0) (0, 0, 0) (1, u vs.length, 0) (0, 0, 0)
      refine (ih a Q bs vs (ts ++ [(2, u vs.length, 0), (1, u vs.length + 1, 0), (0, 0, 0), (1, u vs.length, 0)]) (c + 2)
        (b2.ser ++ rest) b v _ hf'.1 hna hQ hx2 (by omega) (hI5.castT (by simp)) ?_).cast2 rfl rfl (by simp [show (5 : UInt64) = u 5 from rfl, uadd]) (by simp [u2, uadd])
      intro b1 v1 t1 hI1
      refine (l_first hQ (W := vs) (ts := ts ++ [(2, u vs.length, 0), (1, u vs.length + 1, 0), (0, 0, 0)]) (a2 := 0)
        (hI1.castT (by simp)) ?_).cast2 rfl rfl (by simp) rfl
      intro b3 v3 t3 hI3
      refine (ih b2 Q bs _ (ts ++ [(2, u vs.length, 0), (1, u vs.length + 1, 0)]) (c + 2 + a.ser.length)
        rest b3 v3 t3 hf'.2 hnb2 hQ hx3 (by omega) (hI3.castT (by simp)) ?_).cast2 rfl rfl (by simp) rfl
      intro b4 v4 t4 hI4
      have e1 : u vs.length + 1 = u (vs ++ [(List.map w2 (NumSpec.lw f ws (envOf bs) a)).getD 0 0]).length := by
        simp [u1, uadd]
      refine (l_first hQ (W := vs ++ [(List.map w2 (NumSpec.lw f ws (envOf bs) a)).getD 0 0]) (ts := ts ++ [(2, u vs.length, 0)])
        (a2 := 0) (hI4.castT (by simp [e1])) ?_).cast2 rfl rfl (by simp) rfl
      intro b5 v5 t5 hI5
      refine (l_and hQ (W := vs) (ts := ts) (a2 := 0) (p := (List.map w2 (NumSpec.lw f ws (envOf bs) a)).getD 0 0)
        (q := (List.map w2 (NumSpec.lw f ws (envOf bs) b2)).getD 0 0) (hI5.castV (by simp)) ?_).cast2 rfl (by simp) (by simp) rfl
      refine hP.cast ?_ (by simp only [Nd.ser, List.length_cons, List.length_append]; omega)
      have hs : NumSpec.isShift op = false := by simp [NumSpec.isShift]; omega
      simp only [NumSpec.lw, hs, Bool.not_false, Bool.true_and, List.map_cons, List.map_nil]
      rw [w2_getD0, w2_getD0, w2_and]
  | ite cc a1 b1 t1 e1 =>
    simp only [hdr, List.getD_cons_zero] at tag0
    simp only [NB] at hnb
    obtain ⟨-, hna, hnb1, hnt, hne⟩ := hnb
    have hf' : t1.ser.length ≤ f ∧ e1.ser.length ≤ f := by simp [Nd.ser] at hf; omega
    have hx2 : x.drop (c + 2) = a1.ser ++ (b1.ser ++ (t1.ser ++ (e1.ser ++ rest))) := by
      have h0 : x.drop c = [4, u cc] ++ (a1.ser ++ (b1.ser ++ (t1.ser ++ (e1.ser ++ rest)))) := by rw [hx]; simp [Nd.ser, toU]
      simpa using drop_shift h0
    have hx3 := drop_shift hx2
    have hx4 := drop_shift hx3
    have hx5 := drop_shift hx4
    have hcl' : c + 2 + a1.ser.length + b1.ser.length + t1.ser.length + e1.ser.length ≤ x.length := by
      have := drop_len hx5 (ser_pos e1); omega
    apply l_node hQ hI (v1 := u20 v (u vs.length) 0) (vt1 := u vs.length + 1) (tt1 := u ts.length + 4)
      (c1 := u15 x (u15 x (u c + 2))) (ok := if u15 x (u15 x (u c + 2)) == 0 then 0 else 1)
      (fun _ _ _ => by simp only [u29, tag0]; rfl)
    intro hv ht hb hok
    rw [u2, uadd] at hok
    have hp : u15 x (u15 x (u c + 2)) = u (c + 2 + a1.ser.length + b1.ser.length) := by
      rw [u2, uadd]
      rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
      · rw [h0, show u15 x 0 = 0 from rfl] at hok; simp at hok
      · rw [h1]
        rcases u15_ok (by omega) hx3 hnb1 with h0 | ⟨h1, -⟩
        · rw [h1, h0] at hok; simp at hok
        · rw [h1]
    rw [hp]
    have hI4 := (hI.vpush (by omega) 0).popT.push4 ht (4, u vs.length, 0) (0, 0, 0) (3, u vs.length, 0) (0, 0, 0)
    refine (ih t1 Q bs (vs ++ [0]) (ts ++ [(4, u vs.length, 0), (0, 0, 0), (3, u vs.length, 0)])
      (c + 2 + a1.ser.length + b1.ser.length) (e1.ser ++ rest) b _ _ hf'.1 hnt hQ hx4 (by omega) (hI4.castT (by simp))
      ?_).cast2 rfl (by simp [u1, uadd]) (by simp [show (4 : UInt64) = u 4 from rfl, uadd]) rfl
    intro b2 v2 t2 hI2
    refine (l_len hQ (W := vs) (z := 0) (R := (NumSpec.lw f ws (envOf bs) t1).map w2)
      (ts := ts ++ [(4, u vs.length, 0), (0, 0, 0)]) (a2 := 0)
      (hI2.castT (by simp) |>.castV (by simp)) ?_).cast2 rfl (by simp) (by simp) rfl
    intro b3 v3 t3 hI3
    refine (ih e1 Q bs _ (ts ++ [(4, u vs.length, 0)]) (c + 2 + a1.ser.length + b1.ser.length + t1.ser.length) rest
      b3 v3 t3 hf'.2 hne hQ hx5 (by omega) (hI3.castT (by simp)) ?_).cast2 rfl rfl (by simp) rfl
    intro b4 v4 t4 hI4
    refine (l_zip hQ (W := vs) (A := (NumSpec.lw f ws (envOf bs) t1).map w2) (B := (NumSpec.lw f ws (envOf bs) e1).map w2)
      (ts := ts) (a2 := 0) (hI4.castV (by simp)) ?_).cast2 rfl (by simp) (by simp) rfl
    refine hP.cast ?_ (by simp only [Nd.ser, List.length_cons, List.length_append]; omega)
    simp only [NumSpec.lw, zip_w2]
  | letE sl w v1 b1 =>
    simp only [hdr, List.getD_cons_zero] at tag0
    have t1 := tag 1 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u1] at t1
    simp only [NB] at hnb
    obtain ⟨hsl, -, hnv, hnb1⟩ := hnb
    have hf' : v1.ser.length ≤ f ∧ b1.ser.length ≤ f := by simp [Nd.ser] at hf; omega
    have hx2 : x.drop (c + 3) = v1.ser ++ (b1.ser ++ rest) := by
      have h0 : x.drop c = [5, u sl, u w] ++ (v1.ser ++ (b1.ser ++ rest)) := by rw [hx]; simp [Nd.ser, toU]
      simpa using drop_shift h0
    have hx3 := drop_shift hx2
    apply l_node hQ hI (v1 := v) (vt1 := u vs.length) (tt1 := u ts.length + 4) (c1 := u c + 3) (ok := 1)
      (fun _ _ _ => by simp only [u29, tag0, t1]; rfl)
    intro hv ht hb _
    have hI4 := hI.popT.push4 ht (6, u (encB bs).length, 0) (0, 0, 0) (5, u sl, u vs.length) (0, 0, 0)
    refine (ih v1 Q bs vs (ts ++ [(6, u (encB bs).length, 0), (0, 0, 0), (5, u sl, u vs.length)]) (c + 3)
      (b1.ser ++ rest) b v _ hf'.1 hnv hQ hx2 (by omega) (hI4.castT (by simp)) ?_).cast2 rfl rfl
      (by simp [show (4 : UInt64) = u 4 from rfl, uadd]) (by simp [u3, uadd])
    intro b2 v2 t2 hI2
    refine (l_bind hQ (W := vs) (ts := ts ++ [(6, u (encB bs).length, 0), (0, 0, 0)]) hsl
      (hI2.castT (by simp)) ?_).cast2 rfl rfl (by simp) rfl
    intro b3 v3 t3 hI3
    refine (ih b1 Q _ vs (ts ++ [(6, u (encB bs).length, 0)]) (c + 3 + v1.ser.length) rest b3 v3 t3 hf'.2 hnb1 hQ hx3
      (by omega) (hI3.castT (by simp)) ?_).cast2 rfl rfl (by simp) rfl
    intro b4 v4 t4 hI4
    refine (l_unbind hQ (bs0 := bs) (ts := ts) (a2 := 0) (List.prefix_append _ _) hI4 ?_).cast2 rfl rfl (by simp) rfl
    refine hP.cast ?_ (by simp only [Nd.ser, List.length_cons, List.length_append]; omega)
    simp only [NumSpec.lw, envOf_snoc]
  | pair cs =>
    simp only [hdr, List.getD_cons_zero] at tag0
    have t1 := tag 1 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u1] at t1
    simp only [NB] at hnb
    obtain ⟨hcl2, hncs⟩ := hnb
    rw [nbl_iff] at hncs
    have hx2 : x.drop (c + 2) = serL cs ++ rest := by
      have h0 : x.drop c = [6, u cs.length] ++ (serL cs ++ rest) := by rw [hx]; simp [Nd.ser, toU]
      simpa using drop_shift h0
    apply l_node hQ hI (v1 := v) (vt1 := u vs.length) (tt1 := u ts.length + 1) (c1 := u c + 2) (ok := 1)
      (fun _ _ _ => by simp only [u29, tag0, t1]; rfl)
    intro hv ht hb _
    obtain ⟨hI1, -⟩ := hI.popT.push (by omega) 7 (u cs.length) 0
    refine (lw_seq hC f ih cs Q bs vs ts (c + 2) rest b v _ 0 (fun c' hc' => ⟨?_, hncs c' hc'⟩) hcl2 hQ hx2 (by omega) hI1
      ?_).cast2 rfl rfl (by simp [u1, uadd]) (by simp [u2, uadd])
    · have := mem_serL_len hc'; simp [Nd.ser] at hf; omega
    · refine hP.cast ?_ (by simp only [Nd.ser, List.length_cons]; omega)
      simp [NumSpec.lw]
  | call id as =>
    simp only [hdr, List.getD_cons_zero] at tag0
    have t1 := tag 1 (by simp [hdr]); simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, ← u1] at t1
    have hnb0 := hnb
    simp only [NB] at hnb
    obtain ⟨hid, -, -⟩ := hnb
    have hwd := wd_eq hC hid
    have hwb : ws.getD id 1 < 2 ^ 32 := by
      by_cases h : id < ws.length
      · exact hC.wb id h
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ws.length ≤ id by omega)]
    have hu := u23_ok 16777216 (ws.getD id 1) vs v hI.pv (by omega) (by omega)
    generalize hR : u23 16777216 v (u vs.length) (u (ws.getD id 1)) = R at hu
    obtain ⟨v1, vt1, ok⟩ := R
    apply l_node hQ hI (v1 := v1) (vt1 := vt1) (tt1 := u ts.length) (c1 := u15 x (u c))
      (ok := if u15 x (u c) == 0 then 0 else ok) (fun _ _ _ => by simp only [u29, tag0, t1, hwd, hR]; rfl)
    intro hv ht hb hok
    rcases u15_ok (by omega) hx hnb0 with h0 | ⟨h1, -⟩
    · rw [h0] at hok; simp at hok
    · rw [h1] at hok ⊢
      have hok' : ok = 1 := by
        have : (u (c + (Nd.call id as).ser.length) == 0) = false := by
          rw [u0, ueq (by omega) (by omega)]; simp; omega
        simpa [this] using hok
      obtain ⟨p1, p2, p3⟩ := hu hok'
      simp only at p1 p2 p3
      refine (hP _ _ _ ⟨hI.pb, hI.lb, ?_, by omega, hI.pop, hI.lt, hI.sb⟩).cast2 rfl
        (by rw [p2]; simp [NumSpec.lw, List.getD_eq_getElem?_getD]) rfl rfl
      simpa [NumSpec.lw, List.map_replicate, w2] using p1
  | prim pn as =>
    simp only [hdr, List.getD_cons_zero] at tag0
    apply l_skip0 hQ hxl hI hx hnb (fun _ _ _ => by simp only [u29, tag0]; rfl)
    exact hP.cast (by simp [NumSpec.lw, w2]) rfl
  | loop z st =>
    simp only [hdr, List.getD_cons_zero] at tag0
    apply l_skip0 hQ hxl hI hx hnb (fun _ _ _ => by simp only [u29, tag0]; rfl)
    exact hP.cast (by simp [NumSpec.lw, w2]) rfl
  | cont e1 =>
    simp only [hdr, List.getD_cons_zero] at tag0
    apply l_skip0 hQ hxl hI hx hnb (fun _ _ _ => by simp only [u29, tag0]; rfl)
    exact hP.cast (by simp [NumSpec.lw, w2]) rfl

theorem lw_all {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) : ∀ f, LN x d np ws f
  | 0 => fun e _ _ _ _ _ _ _ _ _ hf => by have := ser_pos e; omega
  | f + 1 => lw_node_succ hC f (lw_all hC f)

end NumP

/- [NumP4] `u31` / `u32` (lw and isL of a node), `u17` (spineLet), `u16` (leaves), `u33` (shapeOk). -/
namespace NumP

/-- reduce matches on constructors only -/
macro "iota_only4" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only $(loc)?)
open C ParSpec OwnP
open Templates (NB NBL)

/-- what a run of the lw machine from a node returns -/
def LR (bs : List (Nat × List Bool)) (L : List UInt64) (c' : Nat) (r : LO) : Prop :=
  r.2.2.2.2.1 = 1 → encB bs <+: r.1 ∧ r.1.length < 2 ^ 42 ∧ L <+: r.2.1 ∧ r.2.1.length < 2 ^ 42 ∧ r.2.2.1 = u L.length ∧
    r.2.2.2.1 = u c' ∧ r.2.2.2.2.2.length < 2 ^ 42

theorem u20_len (b : Buf) (j v : UInt64) : (u20 b j v).length ≤ b.length + 1 := by
  unfold u20; split <;> simp [bset, bpush]

theorem u63_eq {p w : Buf} (hp : p.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    u63 p w = if p.length < 2 ^ 39 ∧ w.length < 2 ^ 39 then 1 else 0 := by
  unfold u63
  have e : (549755813888 : UInt64) = u (2 ^ 39) := rfl
  simp only [bsize_u, e, ult (show p.length < 2 ^ 64 by omega) (show 2 ^ 39 < 2 ^ 64 by omega),
    ult (show w.length < 2 ^ 64 by omega) (show 2 ^ 39 < 2 ^ 64 by omega)]
  by_cases h1 : p.length < 2 ^ 39 <;> by_cases h2 : w.length < 2 ^ 39 <;> simp [h1, h2]

theorem u63_one {p w : Buf} (hp : p.length < 2 ^ 62) (hw : w.length < 2 ^ 62) (h : (u63 p w == 1) = true) :
    p.length < 2 ^ 39 ∧ w.length < 2 ^ 39 := by
  rw [u63_eq hp hw] at h
  by_cases hs : p.length < 2 ^ 39 ∧ w.length < 2 ^ 39
  · exact hs
  · rw [ite_eq_right hs] at h; exact absurd h (by decide)

/-- `u31`: lw of the node at c -/
theorem u31_ok {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) {f : Nat} {e : Nd} {rest : Buf} {c : Nat}
    {bs : List (Nat × List Bool)} {b : Buf} (hf : e.ser.length ≤ f) (hnb : NB np e) (hx : x.drop c = e.ser ++ rest)
    (hc : 0 < c) (hb : encB bs <+: b) (hbl : b.length < 2 ^ 42) (hs : ∀ r ∈ bs, r.1 < 2 ^ 32) {v w : Buf}
    (hv : v.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    LR bs ((NumSpec.lw f ws (envOf bs) e).map w2) (c + e.ser.length) (u31 x d b (u (encB bs).length) v w (u c)) := by
  unfold u31
  by_cases h63 : (u63 v w == 1) = true
  · rw [ite_eq_left h63]
    obtain ⟨hv', hw'⟩ := u63_one hv hw h63
    have hQ : QE (LR bs ((NumSpec.lw f ws (envOf bs) e).map w2) (c + e.ser.length)) := fun r h h1 => absurd h1 h
    have hu := u27_ok (ts := []) (t := w) (by simp [encT]) (by omega) (by simp) 0 0 0
    have h0 : LI b bs v [] (u27 w 0 0 0 0) ([] ++ [(0, 0, 0)]) :=
      ⟨hb, hbl, List.nil_prefix, by omega, hu.1, by have h2 : (u27 w 0 0 0 0).length ≤ max w.length 3 := hu.2; omega, hs⟩
    have := lw_all hC f e _ bs [] [] c rest b v (u27 w 0 0 0 0) hf hnb hQ hx hc h0 (by
      intro b1 v1 t1 hI n
      cases n with
      | zero => exact hQ _ (by simp [u28])
      | succ n =>
        simp only [List.nil_append, List.length_nil, show u 0 = 0 from rfl, u28, show ((0 : UInt64) == 0) = true from rfl,
          ite_true]
        intro _
        exact ⟨hI.pb, hI.lb, by simpa using hI.pv, hI.lv, by simp, rfl, hI.lt⟩)
    exact this 16777216
  · rw [ite_eq_right h63]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)

/-- `u32`: isL of the node at c (1 / 0; 2 error) -/
theorem u32_ok {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) {f : Nat} {e : Nd} {rest : Buf} {c : Nat}
    {bs : List (Nat × List Bool)} {b : Buf} (hf : e.ser.length ≤ f) (hnb : NB np e) (hx : x.drop c = e.ser ++ rest)
    (hc : 0 < c) (hb : encB bs <+: b) (hbl : b.length < 2 ^ 42) (hs : ∀ r ∈ bs, r.1 < 2 ^ 32) {v w : Buf}
    (hv : v.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    (u32 x d b (u (encB bs).length) v w (u c)).2.1 ≠ 2 →
      (u32 x d b (u (encB bs).length) v w (u c)).2.1 = w2 (NumSpec.isL f ws (envOf bs) e) ∧
      encB bs <+: (u32 x d b (u (encB bs).length) v w (u c)).1 ∧ (u32 x d b (u (encB bs).length) v w (u c)).1.length < 2 ^ 42 ∧
      (u32 x d b (u (encB bs).length) v w (u c)).2.2.1.length < 2 ^ 42 ∧
      (u32 x d b (u (encB bs).length) v w (u c)).2.2.2.length < 2 ^ 42 := by
  have h := u31_ok hC hf hnb hx hc hb hbl hs hv hw
  unfold u32
  generalize u31 x d b _ _ _ _ = R at h ⊢
  obtain ⟨b1, v1, vt, e', ok, w1⟩ := R
  simp only [LR] at h ⊢
  by_cases hok : ok = 1
  · subst hok
    obtain ⟨p1, p2, p3, p3', p4, -, p5⟩ := h rfl
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    intro _
    refine ⟨?_, p1, p2, p3', p5⟩
    subst p4
    unfold NumSpec.isL
    generalize NumSpec.lw f ws (envOf bs) e = L at p3 ⊢
    have hl : L.length < 2 ^ 42 := by have := p3.length_le; simp at this; omega
    rcases L with _ | ⟨a, _ | ⟨a', L⟩⟩
    · simp [show (u 0 == 1) = false from rfl, w2]
    · have : bget v1 0 = w2 a := by
        rw [show (0 : UInt64) = u 0 from rfl, bget_pre p3 (by simp) (by omega)]; rfl
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, show (u (0 + 1) == 1) = true from rfl, ite_true, this]
      cases a <;> rfl
    · have : (u (L.length + 1 + 1) == 1) = false := by rw [u1, ueq (by simp at hl; omega) (by omega)]; simp
      simp only [List.map_cons, List.length_cons, List.length_map, this]
      simp [w2]
  · simp only [show (ok == 1) = false by simpa using hok, Bool.false_eq_true, ite_false]
    intro h2; exact absurd rfl h2

/-- the node is a shift -/
def shN : Nd → Bool
  | .bin op _ _ => NumSpec.isShift op
  | _ => false

theorem tag_rd {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62) :
    bget x (u q) = (hdr e).getD 0 0 := by
  have := rdh hx hl (k := 0) (by have := hdr_pos e; omega); simpa using this

theorem tag1_rd {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62)
    (h : 1 < (hdr e).length) : bget x (u q + 1) = (hdr e).getD 1 0 := by
  rw [u1, uadd]; exact rdh hx hl h

theorem u34_ok {x : Buf} {np : Nat} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62)
    (hnb : NB np e) : u34 x (u q) = w2 (shN e) := by
  unfold u34
  rw [tag_rd hx hl]
  cases e with
  | bin op a b =>
    rw [tag1_rd hx hl (by simp [hdr])]
    simp only [hdr, List.getD_cons_zero, List.getD_cons_succ, show ((3 : UInt64) == 3) = true from rfl, ite_true, shN,
      NumSpec.isShift]
    obtain ⟨hop, -, -⟩ := hnb
    rw [show (6 : UInt64) = u 6 from rfl, show (7 : UInt64) = u 7 from rfl, ueq (by omega) (by omega),
      ueq (by omega) (by omega)]
    by_cases h6 : op = 6
    · subst h6; rfl
    · by_cases h7 : op = 7
      · subst h7; rfl
      · simp [h6, h7, w2]
  | _ => simp [hdr, shN, w2]

/-! ### `u86` / `u87`: a shift below a node (`NumSpec.reach`) -/
theorem u86_succ (n : Nat) (x : Buf) (i k : UInt64) : u86 (n + 1) x i k =
    if k == 0 then 0
    else
      let t := bget x i;
      if t == 1 then u86 n x (i + 2) (k - 1)
      else if t == 2 then u86 n x (i + 3) (k - 1)
      else if t == 3 then (if u34 x i == 1 then 1 else u86 n x (i + 2) (k + 1))
      else if t == 4 then u86 n x (i + 2) (k + 3)
      else if t == 5 then u86 n x (i + 3) (k + 1)
      else if t == 6 then u86 n x (i + 2) (k - 1 + bget x (i + 1))
      else if t == 8 then u86 n x (i + 3) (k - 1 + bget x (i + 2))
      else if t == 9 then u86 n x (i + 2) (k - 1 + g33 (bget x (i + 1)))
      else if t == 10 then u86 n x (i + 1) (k + 1)
      else if t == 11 then u86 n x (i + 1) k
      else 2 := rfl

theorem reach_kids (f : Nat) (e : Nd) : NumSpec.reach (f + 1) e = (shN e || (kids e).any (NumSpec.reach f)) := by
  cases e <;> rfl

theorem any_congr' {l : List Nd} {p q : Nd → Bool} (h : ∀ c ∈ l, p c = q c) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (by simp), ih (fun c hc => h c (by simp [hc]))]

theorem reach_fuel : ∀ (f g : Nat) (e : Nd), e.ser.length ≤ f → e.ser.length ≤ g → NumSpec.reach f e = NumSpec.reach g e
  | 0, _, e, hf, _ => absurd hf (by have := ser_pos e; omega)
  | _ + 1, 0, e, _, hg => absurd hg (by have := ser_pos e; omega)
  | f + 1, g + 1, e, hf, hg => by
    rw [reach_kids, reach_kids]
    congr 1
    exact any_congr' fun c hc => reach_fuel f g c (by have := kid_len hc; omega) (by have := kid_len hc; omega)

/-- one non-shift node: skip its header, its children join the pending nodes -/
theorem u86_node {np : Nat} {x : Buf} {e : Nd} {r : Buf} {i k : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e)
    (hl : x.length < 2 ^ 62) (hk : k + 1 + (kids e).length < 2 ^ 64) (hs : shN e = false) (n : Nat) :
    u86 (n + 1) x (u i) (u (k + 1)) = u86 n x (u (i + (hdr e).length)) (u (k + (kids e).length)) := by
  have hil := drop_len hx (ser_pos e)
  have hk0 : (u (k + 1) == u 0) = false := u_ne (by omega) (by omega) (by omega)
  have h34 : u34 x (u i) = 0 := by rw [u34_ok hx hl hnb, hs]; rfl
  rw [u86_succ, show (0 : UInt64) = u 0 from rfl, hk0]
  simp only [Bool.false_eq_true, ite_false]
  rw [h34]
  rw [ser_hdr e, List.append_assoc] at hx
  have hil2 : i + (hdr e).length ≤ x.length := by
    have := drop_len hx (hdr_pos e); omega
  have r0 := rd hx (k := 0) (by have := hdr_pos e; omega) (by have := hdr_pos e; omega)
  rw [Nat.add_zero] at r0
  rw [r0]
  have hsub : u (k + 1) - 1 = u k := by rw [show (1 : UInt64) = u 1 from rfl, u_sub (by omega) (by omega)]; rfl
  have hsub' : u (k + 1) - u 1 = u k := hsub
  have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
  cases e with
  | const v => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | loc s w => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | bin op a b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | ite c a b t el => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | letE s w v b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | pair cs =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1]; simp only [lit, u_add, hsub']
  | call id as =>
    have r2 := rd hx (k := 2) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r2
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 2, r2]; simp only [lit, u_add, hsub']
  | prim pn as =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    obtain ⟨hp, hpa, -⟩ := hnb
    have hg : g33 (u pn) = u as.length := by
      rw [hpa]; simp only [toU]; unfold u; simp
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1, hg]; simp only [lit, u_add, hsub']
  | loop z s => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | cont e => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']

/-- a shift node -/
theorem u86_shift {np : Nat} {x : Buf} {e : Nd} {r : Buf} {i k : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e)
    (hl : x.length < 2 ^ 62) (hk : k + 1 < 2 ^ 64) (hs : shN e = true) (n : Nat) :
    u86 (n + 1) x (u i) (u (k + 1)) = 1 := by
  have hk0 : (u (k + 1) == u 0) = false := u_ne (by omega) (by omega) (by omega)
  have h34 : u34 x (u i) = 1 := by rw [u34_ok hx hl hnb, hs]; rfl
  rw [u86_succ, show (0 : UInt64) = u 0 from rfl, hk0]
  simp only [Bool.false_eq_true, ite_false]
  rw [h34, tag_rd hx hl]
  cases e with
  | bin op a b => simp [hdr]
  | _ => simp [shN] at hs

theorem u86_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 62) {F : Nat} : ∀ (n : Nat) (es : List Nd) (r : Buf) (i : Nat),
    x.drop i = serL es ++ r → (∀ e ∈ es, NB np e) → (∀ e ∈ es, e.ser.length ≤ F) → (serL es).length < n →
    u86 n x (u i) (u es.length) = w2 (es.any (NumSpec.reach F))
  | 0, _, _, _, _, _, _, hn => absurd hn (by omega)
  | n + 1, [], r, i, _, _, _, _ => by rw [u86_succ]; simp [show u 0 = 0 from rfl, w2]
  | n + 1, e :: es, r, i, hx, hnb, hF, hn => by
    have hx' : x.drop i = e.ser ++ (serL es ++ r) := by rw [hx]; simp [serL]
    have hil := drop_len hx (by simp [serL]; have := ser_pos e; omega)
    have h1 := len_le_serL (kids e ++ es)
    rw [serL_append] at h1
    have h2 := ser_len_kids e
    have hp := ser_pos e
    simp only [serL, List.length_append] at hil h1 hn
    have heF := hF e (by simp)
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    cases hs : shN e
    · have hk : es.length + 1 + (kids e).length < 2 ^ 64 := by omega
      rw [List.length_cons, u86_node hx' (hnb e (by simp)) hl hk hs n]
      have hx2 : x.drop (i + (hdr e).length) = serL (kids e ++ es) ++ r := by
        rw [serL_append, List.append_assoc]; apply drop_shift; rw [hx', ser_hdr e]; simp
      have ih := u86_ok (F := F' + 1) hl n (kids e ++ es) r _ hx2 (by
        intro c hc; rcases List.mem_append.1 hc with hc | hc
        · exact nb_kids (hnb e (by simp)) c hc
        · exact hnb c (by simp [hc])) (by
        intro c hc; rcases List.mem_append.1 hc with hc | hc
        · have := kid_len hc; omega
        · exact hF c (by simp [hc])) (by rw [serL_append, List.length_append]; omega)
      rw [List.length_append, Nat.add_comm (kids e).length] at ih
      rw [ih, List.any_cons, reach_kids, hs, Bool.false_or, List.any_append]
      congr 2
      exact any_congr' fun c hc => (reach_fuel F' (F' + 1) c (by have := kid_len hc; omega) (by have := kid_len hc; omega)).symm
    · rw [List.length_cons, u86_shift hx' (hnb e (by simp)) hl (by omega) hs n]
      simp [reach_kids, hs, w2]

theorem u87_ok {np : Nat} {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {f q : Nat} {r : Buf}
    (hx : x.drop q = e.ser ++ r) (hf : e.ser.length ≤ f) (hnb : NB np e) :
    u87 x (u q) = w2 (NumSpec.reach f e) := by
  unfold u87
  have hcl := drop_len hx (ser_pos e)
  have := u86_ok (np := np) (x := x) (F := f) (by omega) 16777216 [e] r q (by simpa [serL] using hx) (by simpa using hnb)
    (by simpa using hf) (by simp [serL]; omega)
  simpa [show u 1 = 1 from rfl] using this


/-- a node on a work stack: its position, fuel, bounds -/
def SP (x : Buf) (np : Nat) (p : Nd × Nat × Nat) : Prop :=
  (∃ r, x.drop p.2.2 = p.1.ser ++ r) ∧ p.1.ser.length ≤ p.2.1 ∧ NB np p.1 ∧ 0 < p.2.2

/-- `u14`'s result word (the old value form) -/
def U14 : Nat → Buf → Buf → UInt64 → UInt64
  | 0, x, w, t => 2
  | n + 1, x, w, t =>
    if t == 0 then 0
    else
      let q := bget w (t - 1);
      let g := bget x q;
      if g == 5 then 1
      else if g == 4 then
        (let b := u15 x (u15 x (q + 2));
         let e := u15 x b;
         if e == 0 then 2 else U14 n x (u20 (u20 w (t - 1) e) t b) (t + 1))
      else U14 n x w (t - 1)

theorem u14_snd (x : Buf) : ∀ (n : Nat) (w : Buf) (t : UInt64), (u14 n x w t).2 = U14 n x w t
  | 0, w, t => rfl
  | n + 1, w, t => by
    unfold u14 U14
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · exact u14_snd x n _ _
        · exact u14_snd x n _ _

theorem u14_len (x : Buf) : ∀ (n : Nat) (w : Buf) (t : UInt64), (u14 n x w t).1.length ≤ w.length + 2 * n
  | 0, w, t => by simp [u14]
  | n + 1, w, t => by
    unfold u14
    dsimp only
    split
    · simp
    · split
      · simp
      · split
        · split
          · simp
          · have h1 := u14_len x n (u20 (u20 w (t - 1) (u15 x (u15 x (u15 x (bget w (t - 1) + 2))))) t
              (u15 x (u15 x (bget w (t - 1) + 2)))) (t + 1)
            have h2 := u20_len (u20 w (t - 1) (u15 x (u15 x (u15 x (bget w (t - 1) + 2))))) t (u15 x (u15 x (bget w (t - 1) + 2)))
            have h3 := u20_len w (t - 1) (u15 x (u15 x (u15 x (bget w (t - 1) + 2))))
            omega
        · have := u14_len x n w (t - 1); omega

theorem U14_succ (n : Nat) (x w : Buf) (t : UInt64) : U14 (n + 1) x w t =
    if t == 0 then 0
    else
      let q := bget w (t - 1);
      let g := bget x q;
      if g == 5 then 1
      else if g == 4 then
        (let b := u15 x (u15 x (q + 2));
         let e := u15 x b;
         if e == 0 then 2 else U14 n x (u20 (u20 w (t - 1) e) t b) (t + 1))
      else U14 n x w (t - 1) := rfl

theorem upred (n : Nat) (h : n + 1 < 2 ^ 64) : u (n + 1) - 1 = u n := by rw [u1, usub (by omega) h]; rfl

theorem pop_rd {ps : List (Nd × Nat × Nat)} {p : Nd × Nat × Nat} {w : Buf}
    (h : (ps ++ [p]).map (fun p => u p.2.2) <+: w) (hl : w.length < 2 ^ 62) :
    bget w (u (ps ++ [p]).length - 1) = u p.2.2 := by
  have hl2 := h.length_le; simp at hl2
  rw [List.length_append, List.length_singleton, upred _ (by omega), bget_pre h (by simp) (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- `U14`: spineLet of the nodes on the work stack (any) -/
theorem U14_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (ps : List (Nd × Nat × Nat)) (w : Buf),
    ps.map (fun p => u p.2.2) <+: w → w.length + n < 2 ^ 40 → (∀ p ∈ ps, SP x np p) →
    U14 n x w (u ps.length) = 2 ∨ U14 n x w (u ps.length) = w2 (ps.any fun p => NumSpec.spineLet p.2.1 p.1)
  | 0, _, _, _, _, _ => Or.inl rfl
  | n + 1, ps, w, hw, hwl, hps => by
    rcases List.eq_nil_or_concat ps with h0 | ⟨ps0, p, h0⟩
    · subst h0; right; rw [U14_succ]; rfl
    · rw [List.concat_eq_append] at h0; subst h0
      have hl2 := hw.length_le; simp at hl2
      obtain ⟨⟨r, hx⟩, hf, hnb, hc⟩ := hps p (by simp)
      have hps0 : ∀ q ∈ ps0, SP x np q := fun q hq => hps q (by simp [hq])
      have hcl := drop_len hx (ser_pos _)
      have ht0 : (u (ps0 ++ [p]).length == 0) = false := by rw [u0, ueq (by simp; omega) (by omega)]; simp
      rw [U14_succ, ht0]
      simp only [Bool.false_eq_true, ite_false]
      rw [pop_rd hw (by omega), tag_rd hx (by omega)]
      obtain ⟨e, f, q⟩ := p
      simp only at hx hf hnb hc hcl ⊢
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := ser_pos e; omega⟩
      have hpop : ((hdr e).getD 0 0 == 5) = false → ((hdr e).getD 0 0 == 4) = false → NumSpec.spineLet (f' + 1) e = false →
          (if (hdr e).getD 0 0 == 5 then 1
           else if (hdr e).getD 0 0 == 4 then
             (let b := u15 x (u15 x (u q + 2));
              let e2 := u15 x b;
              if e2 == 0 then 2 else U14 n x (u20 (u20 w (u (ps0 ++ [(e, f' + 1, q)]).length - 1) e2) (u (ps0 ++ [(e, f' + 1, q)]).length) b)
                (u (ps0 ++ [(e, f' + 1, q)]).length + 1))
           else U14 n x w (u (ps0 ++ [(e, f' + 1, q)]).length - 1)) = 2 ∨
          (if (hdr e).getD 0 0 == 5 then 1
           else if (hdr e).getD 0 0 == 4 then
             (let b := u15 x (u15 x (u q + 2));
              let e2 := u15 x b;
              if e2 == 0 then 2 else U14 n x (u20 (u20 w (u (ps0 ++ [(e, f' + 1, q)]).length - 1) e2) (u (ps0 ++ [(e, f' + 1, q)]).length) b)
                (u (ps0 ++ [(e, f' + 1, q)]).length + 1))
           else U14 n x w (u (ps0 ++ [(e, f' + 1, q)]).length - 1)) =
            w2 ((ps0 ++ [(e, f' + 1, q)]).any fun p => NumSpec.spineLet p.2.1 p.1) := by
        intro h5 h4 hsl
        simp only [h5, h4, Bool.false_eq_true, ite_false]
        rw [List.length_append, List.length_singleton, upred _ (by omega)]
        have := U14_ok hxl n ps0 w ((by simp : ps0.map (fun p => u p.2.2) <+: (ps0 ++ [(e, f' + 1, q)]).map (fun p => u p.2.2)).trans hw)
          (by omega) hps0
        simpa [List.any_append, hsl] using this
      cases e with
      | letE s w0 v b => right; simp [hdr, NumSpec.spineLet, w2]
      | ite cc a b t el =>
        simp only [NB] at hnb
        obtain ⟨-, hna, hnb1, hnt, hne⟩ := hnb
        have hx2 : x.drop (q + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r))) := by
          have h0 : x.drop q = [4, u cc] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r)))) := by rw [hx]; simp [Nd.ser, toU]
          simpa using drop_shift h0
        have hx3 := drop_shift hx2
        have hx4 := drop_shift hx3
        have hx5 := drop_shift hx4
        have hcl' : q + 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length ≤ x.length := by
          have := drop_len hx5 (ser_pos el); omega
        simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 5) = false from rfl,
          show ((4 : UInt64) == 4) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
        rw [u2, uadd]
        rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
        · left; rw [h0]; rfl
        rw [h1]
        rcases u15_ok (by omega) hx3 hnb1 with h0 | ⟨h1, -⟩
        · left; rw [h0]; rfl
        rw [h1]
        rcases u15_ok (by omega) hx4 hnt with h0 | ⟨h1, -⟩
        · left; rw [h0]; rfl
        rw [h1]
        have hne0 : (u (q + 2 + a.ser.length + b.ser.length + t.ser.length) == 0) = false := by
          rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
        simp only [hne0, Bool.false_eq_true, ite_false]
        have hl0 : ps0.length + 1 < 2 ^ 62 := by omega
        rw [List.length_append, List.length_singleton, upred _ (by omega)]
        have hp0 : ps0.map (fun p => u p.2.2) <+: w :=
          (by simp : ps0.map (fun p => u p.2.2) <+: (ps0 ++ [(Nd.ite cc a b t el, f' + 1, q)]).map (fun p => u p.2.2)).trans hw
        obtain ⟨p1, l1⟩ := u20_push hp0 (by omega) (u (q + 2 + a.ser.length + b.ser.length + t.ser.length))
        simp only [List.length_map] at p1 l1
        have e1 : u ps0.length + 1 = u ((ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length)]).map
            (fun p => u p.2.2)).length := by simp [u1, uadd]
        rw [show u (ps0.length + 1) = u ps0.length + 1 by rw [u1, uadd], e1]
        obtain ⟨p2, l2⟩ := u20_push (vs := (ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length)]).map
            (fun p => u p.2.2)) (by simpa using p1) (by omega) (u (q + 2 + a.ser.length + b.ser.length))
        have e2 : ((ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length)]).map (fun p => u p.2.2)).length + 1 =
          (ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length), (t, f', q + 2 + a.ser.length + b.ser.length)]).length := by simp
        have := U14_ok hxl n (ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length), (t, f', q + 2 + a.ser.length + b.ser.length)]) _
          (by simpa using p2) (by simp at l2 l1; omega) (by
            intro p hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            have hf' : t.ser.length ≤ f' ∧ el.ser.length ≤ f' := by simp [Nd.ser] at hf; omega
            rcases hp with hp | rfl | rfl
            · exact hps0 p hp
            · exact ⟨⟨r, hx5⟩, hf'.2, hne, by simp only; omega⟩
            · exact ⟨⟨_, hx4⟩, hf'.1, hnt, by simp only; omega⟩)
        rw [show u ((ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length)]).map (fun p => u p.2.2)).length + 1 =
          u (ps0 ++ [(el, f', q + 2 + a.ser.length + b.ser.length + t.ser.length), (t, f', q + 2 + a.ser.length + b.ser.length)]).length by
            simp [u1, uadd]]
        simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · right; rw [h]; simp [List.any_append, NumSpec.spineLet, Bool.or_comm, Bool.or_left_comm]
      | const _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | loc _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | bin _ _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | pair _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | call _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | prim _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | loop _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])
      | cont _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.spineLet])

theorem u17_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) {e : Nd} {f q : Nat} {r : Buf}
    (hx : x.drop q = e.ser ++ r) (hf : e.ser.length ≤ f) (hnb : NB np e) (hq : 0 < q) {w : Buf} (hw : w.length < 2 ^ 62) :
    (u17 x w (u q)).1.length < 2 ^ 62 ∧ ((u17 x w (u q)).2 = 2 ∨ (u17 x w (u q)).2 = w2 (NumSpec.spineLet f e)) := by
  unfold u17
  have e39 : (549755813888 : UInt64) = u (2 ^ 39) := rfl
  simp only [bsize_u, e39, ult (show w.length < 2 ^ 64 by omega) (show 2 ^ 39 < 2 ^ 64 by omega)]
  by_cases hs : w.length < 2 ^ 39
  · rw [ite_eq_left hs]
    have hp := u20_push (vs := []) (v := w) List.nil_prefix (by omega) (u q)
    have h1 : [u q] <+: u20 w 0 (u q) := by have := hp.1; simp only [List.nil_append, List.length_nil] at this; exact this
    have hl : (u20 w 0 (u q)).length ≤ w.length + 1 := u20_len _ _ _
    refine ⟨by have := u14_len x 16777216 (u20 w 0 (u q)) 1; omega, ?_⟩
    rw [u14_snd]
    have := U14_ok hxl 16777216 [(e, f, q)] (u20 w 0 (u q)) (by simpa using h1) (by omega)
      (by intro p hp; simp at hp; subst hp; exact ⟨⟨r, hx⟩, hf, hnb, hq⟩)
    rw [show (1 : UInt64) = u ([(e, f, q)] : List (Nd × Nat × Nat)).length from rfl]; simpa using this
  · simp only [hs, ite_false]; refine ⟨hw, ?_⟩; simp

theorem kne {a b : UInt64} (h : (a == b) = false) : ¬ (a == b) = true := by simp [h]
theorem keq {a b : UInt64} (h : (a == b) = true) : (a == b) = true := h

theorem u15_zero' (x : Buf) : u15 x 0 = 0 := by
  unfold u15; rw [ite_eq_left (by decide)]

/-- `u71`'s result word -/
def U71 : Nat → Buf → Buf → UInt64 → UInt64
  | 0, x, w, t => 2
  | n + 1, x, w, t =>
    if t == 0 then 0
    else
      let q := bget w (t - 1);
      let g := bget x q;
      if g == 3 then
        (if u34 x q == 1 then 1
         else
           (let e := u15 x (q + 2);
            if e == 0 then 2 else U71 n x (u20 (u20 w (t - 1) e) t (q + 2)) (t + 1)))
      else if g == 4 then
        (let p := u15 x (u15 x (q + 2));
         if p == 0 then 2 else U71 n x (u20 w (t - 1) p) t)
      else if g == 5 then
        (let p := u15 x (q + 3);
         if p == 0 then 2 else U71 n x (u20 w (t - 1) p) t)
      else U71 n x w (t - 1)

theorem u71_snd (x : Buf) : ∀ (n : Nat) (w : Buf) (t : UInt64), (u71 n x w t).2 = U71 n x w t
  | 0, w, t => rfl
  | n + 1, w, t => by
    unfold u71 U71
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · split
          · rfl
          · exact u71_snd x n _ _
      · split
        · split
          · rfl
          · exact u71_snd x n _ _
        · split
          · split
            · rfl
            · exact u71_snd x n _ _
          · exact u71_snd x n _ _

theorem u71_len (x : Buf) : ∀ (n : Nat) (w : Buf) (t : UInt64), (u71 n x w t).1.length ≤ w.length + 2 * n
  | 0, w, t => by simp [u71]
  | n + 1, w, t => by
    unfold u71
    dsimp only
    split
    · simp
    · split
      · split
        · simp
        · split
          · simp
          · have h1 := u71_len x n (u20 (u20 w (t - 1) (u15 x (bget w (t - 1) + 2))) t (bget w (t - 1) + 2)) (t + 1)
            have h2 := u20_len (u20 w (t - 1) (u15 x (bget w (t - 1) + 2))) t (bget w (t - 1) + 2)
            have h3 := u20_len w (t - 1) (u15 x (bget w (t - 1) + 2))
            omega
      · split
        · split
          · simp
          · have h1 := u71_len x n (u20 w (t - 1) (u15 x (u15 x (bget w (t - 1) + 2)))) t
            have h2 := u20_len w (t - 1) (u15 x (u15 x (bget w (t - 1) + 2)))
            omega
        · split
          · split
            · simp
            · have h1 := u71_len x n (u20 w (t - 1) (u15 x (bget w (t - 1) + 3))) t
              have h2 := u20_len w (t - 1) (u15 x (bget w (t - 1) + 3))
              omega
          · have := u71_len x n w (t - 1); omega

theorem U71_succ (n : Nat) (x w : Buf) (t : UInt64) : U71 (n + 1) x w t =
    if t == 0 then 0
    else
      let q := bget w (t - 1);
      let g := bget x q;
      if g == 3 then
        (if u34 x q == 1 then 1
         else
           (let e := u15 x (q + 2);
            if e == 0 then 2 else U71 n x (u20 (u20 w (t - 1) e) t (q + 2)) (t + 1)))
      else if g == 4 then
        (let p := u15 x (u15 x (q + 2));
         if p == 0 then 2 else U71 n x (u20 w (t - 1) p) t)
      else if g == 5 then
        (let p := u15 x (q + 3);
         if p == 0 then 2 else U71 n x (u20 w (t - 1) p) t)
      else U71 n x w (t - 1) := rfl

/-- `U71`: post of the nodes on the work stack (any) -/
theorem U71_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (ps : List (Nd × Nat × Nat)) (w : Buf),
    ps.map (fun p => u p.2.2) <+: w → w.length + n < 2 ^ 40 → (∀ p ∈ ps, SP x np p) →
    U71 n x w (u ps.length) = 2 ∨ U71 n x w (u ps.length) = w2 (ps.any fun p => NumSpec.post p.2.1 p.1)
  | 0, _, _, _, _, _ => Or.inl rfl
  | n + 1, ps, w, hw, hwl, hps => by
    rcases List.eq_nil_or_concat ps with h0 | ⟨ps0, p, h0⟩
    · subst h0; right; rw [U71_succ]; rfl
    · rw [List.concat_eq_append] at h0; subst h0
      have hl2 := hw.length_le; simp at hl2
      obtain ⟨⟨r, hx⟩, hf, hnb, hc⟩ := hps p (by simp)
      have hps0 : ∀ q ∈ ps0, SP x np q := fun q hq => hps q (by simp [hq])
      have hcl := drop_len hx (ser_pos _)
      have ht0 : (u (ps0 ++ [p]).length == 0) = false := by rw [u0, ueq (by simp; omega) (by omega)]; simp
      have hp0 : ps0.map (fun p => u p.2.2) <+: w :=
        (by simp : ps0.map (fun p => u p.2.2) <+: (ps0 ++ [p]).map (fun p => u p.2.2)).trans hw
      rw [U71_succ, ht0]
      simp only [Bool.false_eq_true, ite_false]
      rw [pop_rd hw (by omega), tag_rd hx (by omega)]
      rw [List.length_append, List.length_singleton, upred _ (by omega)]
      obtain ⟨e, f, q⟩ := p
      simp only at hx hf hnb hc hcl ⊢
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := ser_pos e; omega⟩
      -- the top replaced by one node (an if's then-branch, a let's body)
      have hrep : ∀ (c : Nd) (pc : Nat) (rc : Buf), x.drop pc = c.ser ++ rc → c.ser.length ≤ f' → NB np c → 0 < pc →
          NumSpec.post (f' + 1) e = NumSpec.post f' c →
          U71 n x (u20 w (u ps0.length) (u pc)) (u (ps0.length + 1)) = 2 ∨
          U71 n x (u20 w (u ps0.length) (u pc)) (u (ps0.length + 1)) =
            w2 ((ps0 ++ [(e, f' + 1, q)]).any fun p => NumSpec.post p.2.1 p.1) := by
        intro c pc rc hxc hfc hnc hpc he
        obtain ⟨p1, l1⟩ := u20_push hp0 (by omega) (u pc)
        simp only [List.length_map] at p1 l1
        have e1 : u (ps0.length + 1) = u (ps0 ++ [(c, f', pc)]).length := by simp
        rw [e1]
        have := U71_ok hxl n (ps0 ++ [(c, f', pc)]) _ (by simpa using p1) (by omega) (by
          intro p hp
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with hp | rfl
          · exact hps0 p hp
          · exact ⟨⟨rc, hxc⟩, hfc, hnc, hpc⟩)
        rcases this with h | h
        · exact Or.inl h
        · right; rw [h]; simp [List.any_append, he]
      have hpop : ((hdr e).getD 0 0 == 3) = false → ((hdr e).getD 0 0 == 4) = false → ((hdr e).getD 0 0 == 5) = false →
          NumSpec.post (f' + 1) e = false →
          (if (hdr e).getD 0 0 == 3 then
            (if u34 x (u q) == 1 then 1
             else
               (let e2 := u15 x (u q + 2);
                if e2 == 0 then 2 else U71 n x (u20 (u20 w (u ps0.length) e2) (u (ps0.length + 1)) (u q + 2))
                  (u (ps0.length + 1) + 1)))
          else if (hdr e).getD 0 0 == 4 then
            (let p := u15 x (u15 x (u q + 2));
             if p == 0 then 2 else U71 n x (u20 w (u ps0.length) p) (u (ps0.length + 1)))
          else if (hdr e).getD 0 0 == 5 then
            (let p := u15 x (u q + 3);
             if p == 0 then 2 else U71 n x (u20 w (u ps0.length) p) (u (ps0.length + 1)))
          else U71 n x w (u ps0.length)) = 2 ∨
          (if (hdr e).getD 0 0 == 3 then
            (if u34 x (u q) == 1 then 1
             else
               (let e2 := u15 x (u q + 2);
                if e2 == 0 then 2 else U71 n x (u20 (u20 w (u ps0.length) e2) (u (ps0.length + 1)) (u q + 2))
                  (u (ps0.length + 1) + 1)))
          else if (hdr e).getD 0 0 == 4 then
            (let p := u15 x (u15 x (u q + 2));
             if p == 0 then 2 else U71 n x (u20 w (u ps0.length) p) (u (ps0.length + 1)))
          else if (hdr e).getD 0 0 == 5 then
            (let p := u15 x (u q + 3);
             if p == 0 then 2 else U71 n x (u20 w (u ps0.length) p) (u (ps0.length + 1)))
          else U71 n x w (u ps0.length)) = w2 ((ps0 ++ [(e, f' + 1, q)]).any fun p => NumSpec.post p.2.1 p.1) := by
        intro h3 h4 h5 hpo
        simp only [h3, h4, h5, Bool.false_eq_true, ite_false]
        have := U71_ok hxl n ps0 w hp0 (by omega) hps0
        simpa [List.any_append, hpo] using this
      cases e with
      | bin op a b =>
        simp only [hdr, List.getD_cons_zero, show ((3 : UInt64) == 3) = true from rfl, ite_true]
        rw [u34_ok hx (by omega) hnb]
        by_cases hsh : NumSpec.isShift op
        · right; simp only [shN, hsh, w2, ite_true, show ((1 : UInt64) == 1) = true from rfl]
          simp [List.any_append, NumSpec.post, hsh]
        · simp only [shN, hsh, w2, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
          simp only [NB] at hnb
          obtain ⟨-, hna, hnb1⟩ := hnb
          have hx2 : x.drop (q + 2) = a.ser ++ (b.ser ++ r) := by
            have h0 : x.drop q = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
            simpa using drop_shift h0
          have hx3 := drop_shift hx2
          have hf' : a.ser.length ≤ f' ∧ b.ser.length ≤ f' := by simp [Nd.ser] at hf; omega
          have hsl : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
          rw [show u q + 2 = u (q + 2) by rw [u2, uadd]]
          rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
          · left; rw [h0]; rfl
          rw [h1]
          have hne0 : (u (q + 2 + a.ser.length) == 0) = false := by
            rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
          simp only [hne0, Bool.false_eq_true, ite_false]
          obtain ⟨p1, l1⟩ := u20_push hp0 (by omega) (u (q + 2 + a.ser.length))
          simp only [List.length_map] at p1 l1
          obtain ⟨p2, l2⟩ := u20_push (vs := (ps0 ++ [(b, f', q + 2 + a.ser.length)]).map (fun p => u p.2.2))
            (by simpa using p1) (by omega) (u (q + 2))
          simp only [List.length_map, List.length_append, List.length_singleton] at p2 l2
          have e2 : u (ps0.length + 1) + 1 = u (ps0 ++ [(b, f', q + 2 + a.ser.length), (a, f', q + 2)]).length := by
            simp [u1, uadd]
          have e1 : u ps0.length + 1 = u (ps0.length + 1) := by rw [u1, uadd]
          rw [e2]
          have ih := U71_ok hxl n (ps0 ++ [(b, f', q + 2 + a.ser.length), (a, f', q + 2)]) _ (by simpa [e1] using p2)
            (by omega) (by
            intro p hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp with hp | rfl | rfl
            · exact hps0 p hp
            · exact ⟨⟨r, hx3⟩, hf'.2, hnb1, by simp only; omega⟩
            · exact ⟨⟨_, hx2⟩, hf'.1, hna, by simp only; omega⟩)
          rcases ih with h | h
          · exact Or.inl h
          · right; rw [h]; congr 1
            simp only [List.any_append, List.any_cons, List.any_nil, NumSpec.post, hsh]
            generalize List.any ps0 (fun p => NumSpec.post p.2.1 p.1) = A
            generalize NumSpec.post f' a = B
            generalize NumSpec.post f' b = C
            cases A <;> cases B <;> cases C <;> rfl
      | ite cc a b t el =>
        simp only [NB] at hnb
        obtain ⟨-, hna, hnb1, hnt, hne⟩ := hnb
        have hx2 : x.drop (q + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r))) := by
          have h0 : x.drop q = [4, u cc] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r)))) := by rw [hx]; simp [Nd.ser, toU]
          simpa using drop_shift h0
        have hx3 := drop_shift hx2
        have hx4 := drop_shift hx3
        have hf' : t.ser.length ≤ f' := by simp [Nd.ser] at hf; omega
        have hsl : (Nd.ite cc a b t el).ser.length = 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length := by
          simp [Nd.ser]; omega
        simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 3) = false from rfl,
          show ((4 : UInt64) == 4) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
        rw [show u q + 2 = u (q + 2) by rw [u2, uadd]]
        rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
        · left; rw [h0, u15_zero']; rfl
        rw [h1]
        rcases u15_ok (by omega) hx3 hnb1 with h0 | ⟨h1', -⟩
        · left; rw [h0]; rfl
        rw [h1']
        have hne0 : (u (q + 2 + a.ser.length + b.ser.length) == 0) = false := by
          rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
        simp only [hne0, Bool.false_eq_true, ite_false]
        exact hrep t _ _ hx4 hf' hnt (by omega) (by simp [NumSpec.post])
      | letE s w0 v bd =>
        simp only [NB] at hnb
        obtain ⟨-, -, hnv, hnbd⟩ := hnb
        have hx2 : x.drop (q + 3) = v.ser ++ (bd.ser ++ r) := by
          have h0 : x.drop q = [5, u s, u w0] ++ (v.ser ++ (bd.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
          simpa using drop_shift h0
        have hx3 := drop_shift hx2
        have hf' : bd.ser.length ≤ f' := by simp [Nd.ser] at hf; omega
        have hsl : (Nd.letE s w0 v bd).ser.length = 3 + v.ser.length + bd.ser.length := by simp [Nd.ser]; omega
        simp only [hdr, List.getD_cons_zero, show ((5 : UInt64) == 3) = false from rfl,
          show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, Bool.false_eq_true,
          ite_false, ite_true]
        rw [show u q + 3 = u (q + 3) by rw [u3, uadd]]
        rcases u15_ok (by omega) hx2 hnv with h0 | ⟨h1, -⟩
        · left; rw [h0]; rfl
        rw [h1]
        have hne0 : (u (q + 3 + v.ser.length) == 0) = false := by
          rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
        simp only [hne0, Bool.false_eq_true, ite_false]
        exact hrep bd _ _ hx3 hf' hnbd (by omega) (by simp [NumSpec.post])
      | const _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | loc _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | pair _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | call _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | prim _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | loop _ _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])
      | cont _ => exact hpop (by simp [hdr]) (by simp [hdr]) (by simp [hdr]) (by simp [NumSpec.post])

theorem u72_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) {e : Nd} {f q : Nat} {r : Buf}
    (hx : x.drop q = e.ser ++ r) (hf : e.ser.length ≤ f) (hnb : NB np e) (hq : 0 < q) {w : Buf} (hw : w.length < 2 ^ 62) :
    (u72 x w (u q)).1.length < 2 ^ 62 ∧ ((u72 x w (u q)).2 = 2 ∨ (u72 x w (u q)).2 = w2 (NumSpec.post f e)) := by
  unfold u72
  have e39 : (549755813888 : UInt64) = u (2 ^ 39) := rfl
  simp only [bsize_u, e39, ult (show w.length < 2 ^ 64 by omega) (show 2 ^ 39 < 2 ^ 64 by omega)]
  by_cases hs : w.length < 2 ^ 39
  · rw [ite_eq_left hs]
    have hp := u20_push (vs := []) (v := w) List.nil_prefix (by omega) (u q)
    have h1 : [u q] <+: u20 w 0 (u q) := by have := hp.1; simp only [List.nil_append, List.length_nil] at this; exact this
    have hl : (u20 w 0 (u q)).length ≤ w.length + 1 := u20_len _ _ _
    refine ⟨by have := u71_len x 16777216 (u20 w 0 (u q)) 1; omega, ?_⟩
    rw [u71_snd]
    have := U71_ok hxl 16777216 [(e, f, q)] (u20 w 0 (u q)) (by simpa using h1) (by omega)
      (by intro p hp; simp at hp; subst hp; exact ⟨⟨r, hx⟩, hf, hnb, hq⟩)
    rw [show (1 : UInt64) = u ([(e, f, q)] : List (Nd × Nat × Nat)).length from rfl]; simpa using this
  · simp only [hs, ite_false]; refine ⟨hw, ?_⟩; simp

theorem w2_ne2 (p : Bool) : (w2 p == 2) = false := by cases p <;> rfl
theorem w2_or' (p q : Bool) : w2 p ||| w2 q = w2 (p || q) := by cases p <;> cases q <;> rfl

/-- `u70`: mixIte of the node at c (1 / 0; 2 error) -/
theorem u70_ok {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) {f : Nat} {e : Nd} {rest : Buf} {c : Nat}
    {bs : List (Nat × List Bool)} {b : Buf} (hf : e.ser.length ≤ f) (hnb : NB np e) (hx : x.drop c = e.ser ++ rest)
    (hc : 0 < c) (hb : encB bs <+: b) (hbl : b.length < 2 ^ 42) (hs : ∀ r ∈ bs, r.1 < 2 ^ 32) {v w : Buf}
    (hv : v.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    (u70 x d b (u (encB bs).length) v w (u c)).2.1 ≠ 2 →
      (u70 x d b (u (encB bs).length) v w (u c)).2.1 = w2 (NumSpec.mixIte f ws (envOf bs) e) ∧
      encB bs <+: (u70 x d b (u (encB bs).length) v w (u c)).1 ∧ (u70 x d b (u (encB bs).length) v w (u c)).1.length < 2 ^ 42 ∧
      (u70 x d b (u (encB bs).length) v w (u c)).2.2.1.length < 2 ^ 62 ∧
      (u70 x d b (u (encB bs).length) v w (u c)).2.2.2.length < 2 ^ 62 := by
  have hxl := hC.xl
  unfold u70
  rw [tag_rd hx (by omega)]
  have hcl := drop_len hx (ser_pos e)
  cases e with
  | ite cc a bb t el =>
    simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 4) = true from rfl, ite_true]
    simp only [NB] at hnb
    obtain ⟨-, hna, hnb1, hnt, hne⟩ := hnb
    have hx2 : x.drop (c + 2) = a.ser ++ (bb.ser ++ (t.ser ++ (el.ser ++ rest))) := by
      have h0 : x.drop c = [4, u cc] ++ (a.ser ++ (bb.ser ++ (t.ser ++ (el.ser ++ rest)))) := by rw [hx]; simp [Nd.ser, toU]
      simpa using drop_shift h0
    have hx3 := drop_shift hx2
    have hx4 := drop_shift hx3
    have hx5 := drop_shift hx4
    have hsl : (Nd.ite cc a bb t el).ser.length = 2 + a.ser.length + bb.ser.length + t.ser.length + el.ser.length := by
      simp [Nd.ser]; omega
    have hft : t.ser.length ≤ f ∧ el.ser.length ≤ f := by omega
    rw [show u c + 2 = u (c + 2) by rw [u2, uadd]]
    rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
    · rw [h0, u15_zero', u15_zero']
      generalize u32 _ _ _ _ _ _ _ = U1; obtain ⟨b1, lt, v1, w1⟩ := U1; try iota_only4
      generalize u32 _ _ _ _ _ _ _ = U2; obtain ⟨b2, le, v2, w2'⟩ := U2; try iota_only4
      generalize u17 _ _ _ = V1; obtain ⟨w3, st⟩ := V1; try iota_only4
      generalize u17 _ _ _ = V2; obtain ⟨w4, se⟩ := V2; try iota_only4
      generalize u72 _ _ _ = V3; obtain ⟨w5, pe⟩ := V3; try iota_only4
      rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [h1]
    rcases u15_ok (by omega) hx3 hnb1 with h0 | ⟨h1', -⟩
    · rw [h0, u15_zero']
      generalize u32 _ _ _ _ _ _ _ = U1; obtain ⟨b1, lt, v1, w1⟩ := U1; try iota_only4
      generalize u32 _ _ _ _ _ _ _ = U2; obtain ⟨b2, le, v2, w2'⟩ := U2; try iota_only4
      generalize u17 _ _ _ = V1; obtain ⟨w3, st⟩ := V1; try iota_only4
      generalize u17 _ _ _ = V2; obtain ⟨w4, se⟩ := V2; try iota_only4
      generalize u72 _ _ _ = V3; obtain ⟨w5, pe⟩ := V3; try iota_only4
      rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [h1']
    rcases u15_ok (by omega) hx4 hnt with h0 | ⟨h1'', -⟩
    · rw [h0]
      generalize u32 _ _ _ _ _ _ _ = U1; obtain ⟨b1, lt, v1, w1⟩ := U1; try iota_only4
      generalize u32 _ _ _ _ _ _ _ = U2; obtain ⟨b2, le, v2, w2'⟩ := U2; try iota_only4
      generalize u17 _ _ _ = V1; obtain ⟨w3, st⟩ := V1; try iota_only4
      generalize u17 _ _ _ = V2; obtain ⟨w4, se⟩ := V2; try iota_only4
      generalize u72 _ _ _ = V3; obtain ⟨w5, pe⟩ := V3; try iota_only4
      rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [h1'']
    have hne0 : (u (c + 2 + a.ser.length + bb.ser.length + t.ser.length) == 0) = false := by
      rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
    have hU1 := u32_ok hC hft.1 hnt hx4 (by omega) hb hbl hs hv hw
    generalize u32 x d b (u (encB bs).length) v w (u (c + 2 + a.ser.length + bb.ser.length)) = U1 at hU1 ⊢
    obtain ⟨b1, lt, v1, w1⟩ := U1
    try iota_only4
    simp only at hU1
    by_cases hlt : lt = 2
    · subst hlt
      generalize u32 _ _ _ _ _ _ _ = U2
      obtain ⟨b2, le, v2, w2'⟩ := U2
      try iota_only4
      generalize u17 _ _ _ = V1; obtain ⟨w3, st⟩ := V1; try iota_only4
      generalize u17 _ _ _ = V2; obtain ⟨w4, se⟩ := V2; try iota_only4
      generalize u72 _ _ _ = V3; obtain ⟨w5, pe⟩ := V3; try iota_only4
      rw [ite_eq_right (kne hne0), ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    obtain ⟨elt, hb1, hbl1, hv1, hw1⟩ := hU1 hlt
    have hU2 := u32_ok hC hft.2 hne hx5 (by omega) hb1 hbl1 hs (v := v1) (w := w1) (by omega) (by omega)
    generalize u32 x d b1 (u (encB bs).length) v1 w1 (u (c + 2 + a.ser.length + bb.ser.length + t.ser.length)) = U2
      at hU2 ⊢
    obtain ⟨b2, le, v2, w2'⟩ := U2
    try iota_only4
    simp only at hU2
    by_cases hle : le = 2
    · subst hle
      generalize u17 _ _ _ = V1; obtain ⟨w3, st⟩ := V1; try iota_only4
      generalize u17 _ _ _ = V2; obtain ⟨w4, se⟩ := V2; try iota_only4
      generalize u72 _ _ _ = V3; obtain ⟨w5, pe⟩ := V3; try iota_only4
      rw [ite_eq_right (kne hne0), ite_eq_right (kne (by rw [elt]; exact w2_ne2 _)), ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    obtain ⟨ele, hb2, hbl2, hv2, hw2⟩ := hU2 hle
    have q1 := u17_ok hxl hx4 hft.1 hnt (by omega) (w := w2') (by omega)
    generalize u17 x w2' (u (c + 2 + a.ser.length + bb.ser.length)) = V1 at q1 ⊢
    obtain ⟨w3, st⟩ := V1
    try iota_only4
    obtain ⟨hw3, q1⟩ := q1
    simp only at hw3 q1
    have q2 := u17_ok hxl hx5 hft.2 hne (by omega) (w := w3) hw3
    generalize u17 x w3 (u (c + 2 + a.ser.length + bb.ser.length + t.ser.length)) = V2 at q2 ⊢
    obtain ⟨w4, se⟩ := V2
    try iota_only4
    obtain ⟨hw4, q2⟩ := q2
    simp only at hw4 q2
    have q3 := u72_ok hxl hx5 hft.2 hne (by omega) (w := w4) hw4
    generalize u72 x w4 (u (c + 2 + a.ser.length + bb.ser.length + t.ser.length)) = V3 at q3 ⊢
    obtain ⟨w5, pe⟩ := V3
    try iota_only4
    obtain ⟨hw5, q3⟩ := q3
    simp only at hw5 q3
    rw [ite_eq_right (kne hne0), ite_eq_right (kne (by rw [elt]; exact w2_ne2 _)), ite_eq_right (kne (by rw [ele]; exact w2_ne2 _))]
    rcases q1 with q1 | q1
    · subst q1; rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [ite_eq_right (kne (by rw [q1]; exact w2_ne2 _))]
    rcases q2 with q2 | q2
    · subst q2; rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [ite_eq_right (kne (by rw [q2]; exact w2_ne2 _))]
    rcases q3 with q3 | q3
    · subst q3; rw [ite_eq_left (keq rfl)]; intro h; exact absurd rfl h
    rw [ite_eq_right (kne (by rw [q3]; exact w2_ne2 _))]
    intro _
    refine ⟨?_, hb2, hbl2, by dsimp only; omega, by dsimp only; omega⟩
    dsimp only
    rw [elt, ele, q1, q2, q3, w2_or', w2_and, w2_and, w2_or']
    rfl
  | const _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | loc _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | bin _ _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | letE _ _ _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | pair _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | call _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | prim _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | loop _ _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩
  | cont _ => intro _; exact ⟨rfl, hb, hbl, hv, hw⟩

/-- the leaves with their positions -/
def lvP : Nat → Nd → Nat → List (Nd × Nat)
  | f + 1, .bin op a b, pos =>
    if NumSpec.isShift op then [(.bin op a b, pos)] else lvP f a (pos + 2) ++ lvP f b (pos + 2 + a.ser.length)
  | _, e, pos => [(e, pos)]

theorem lvP_fst : ∀ (f : Nat) (e : Nd) (pos : Nat), (lvP f e pos).map Prod.fst = NumSpec.leaves f e
  | 0, e, pos => by cases e <;> simp [lvP, NumSpec.leaves]
  | f + 1, e, pos => by
    cases e with
    | bin op a b =>
      simp only [lvP, NumSpec.leaves]
      split
      · simp
      · simp [lvP_fst f a, lvP_fst f b]
    | _ => simp [lvP, NumSpec.leaves]

theorem u13_succ (n : Nat) (x p : Buf) (pt : UInt64) (w : Buf) (t : UInt64) : u13 (n + 1) x p pt w t =
    if t == 0 then (p, (pt, (w, 1)))
    else
      let q := bget w (t - 1);
      if bget x q == 3 then
        (if u34 x q == 1 then u13 n x (u20 p pt q) (pt + 1) w (t - 1)
         else
           (let e := u15 x (q + 2);
            if e == 0 then (p, (pt, (w, 0)))
            else u13 n x p pt (u20 (u20 w (t - 1) e) t (q + 2)) (t + 1)))
      else u13 n x (u20 p pt q) (pt + 1) w (t - 1) := rfl

theorem u13_len (x : Buf) : ∀ (n : Nat) (p : Buf) (pt : UInt64) (w : Buf) (t : UInt64),
    (u13 n x p pt w t).1.length ≤ p.length + n ∧ (u13 n x p pt w t).2.2.1.length ≤ w.length + 2 * n
  | 0, p, pt, w, t => by simp [u13]
  | n + 1, p, pt, w, t => by
    rw [u13_succ]; dsimp only
    split
    · simp
    · split
      · split
        · have := u13_len x n (u20 p pt (bget w (t - 1))) (pt + 1) w (t - 1); have := u20_len p pt (bget w (t - 1)); omega
        · split
          · simp
          · have := u13_len x n p pt (u20 (u20 w (t - 1) (u15 x (bget w (t - 1) + 2))) t (bget w (t - 1) + 2)) (t + 1)
            have := u20_len (u20 w (t - 1) (u15 x (bget w (t - 1) + 2))) t (bget w (t - 1) + 2)
            have := u20_len w (t - 1) (u15 x (bget w (t - 1) + 2)); omega
      · have := u13_len x n (u20 p pt (bget w (t - 1))) (pt + 1) w (t - 1); have := u20_len p pt (bget w (t - 1)); omega

/-- the leaves of the stack's nodes, top first -/
def lvS (ps : List (Nd × Nat × Nat)) : List (Nd × Nat) := ps.reverse.flatMap fun p => lvP p.2.1 p.1 p.2.2

/-- `u13`: the leaves of the nodes on the work stack, written to p after its prefix P -/
theorem u13_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (ps : List (Nd × Nat × Nat)) (P p w : Buf),
    P <+: p → p.length + n < 2 ^ 40 →
    ps.map (fun p => u p.2.2) <+: w → w.length + n < 2 ^ 40 → (∀ p ∈ ps, SP x np p) →
    (u13 n x p (u P.length) w (u ps.length)).2.2.2 = 1 →
      P ++ (lvS ps).map (fun q => u q.2) <+: (u13 n x p (u P.length) w (u ps.length)).1 ∧
      (u13 n x p (u P.length) w (u ps.length)).2.1 = u (P ++ (lvS ps).map (fun q => u q.2)).length
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [u13] at h
  | n + 1, ps, P, p, w, hP, hpl, hw, hwl, hps, h => by
    rcases List.eq_nil_or_concat ps with h0 | ⟨ps0, p', h0⟩
    · subst h0; simp [u13_succ, lvS, show u 0 = 0 from rfl, hP]
    · rw [List.concat_eq_append] at h0; subst h0
      have hl2 := hw.length_le; simp at hl2
      have hPl := hP.length_le
      obtain ⟨⟨r, hx⟩, hf, hnb, hc⟩ := hps p' (by simp)
      have hps0 : ∀ q ∈ ps0, SP x np q := fun q hq => hps q (by simp [hq])
      have hcl := drop_len hx (ser_pos _)
      have ht0 : (u (ps0 ++ [p']).length == 0) = false := by rw [u0, ueq (by simp; omega) (by omega)]; simp
      have hp0 : ps0.map (fun p => u p.2.2) <+: w :=
        (by simp : ps0.map (fun p => u p.2.2) <+: (ps0 ++ [p']).map (fun p => u p.2.2)).trans hw
      rw [u13_succ, ht0] at h ⊢
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [pop_rd hw (by omega), tag_rd hx (by omega), u34_ok hx (by omega) hnb] at h ⊢
      rw [List.length_append, List.length_singleton, upred _ (by omega)] at h ⊢
      obtain ⟨e, f, q⟩ := p'
      simp only at hx hf hnb hc hcl h ⊢
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := ser_pos e; omega⟩
      have hleaf : lvP (f' + 1) e q = [(e, q)] →
          (u13 n x (u20 p (u P.length) (u q)) (u P.length + 1) w (u ps0.length)).2.2.2 = 1 →
          P ++ (lvS (ps0 ++ [(e, f' + 1, q)])).map (fun q => u q.2) <+:
            (u13 n x (u20 p (u P.length) (u q)) (u P.length + 1) w (u ps0.length)).1 ∧
          (u13 n x (u20 p (u P.length) (u q)) (u P.length + 1) w (u ps0.length)).2.1 =
            u (P ++ (lvS (ps0 ++ [(e, f' + 1, q)])).map (fun q => u q.2)).length := by
        intro hl h1
        obtain ⟨q1, q2⟩ := u20_push hP (by omega) (u q)
        have e1 : u P.length + 1 = u (P ++ [u q]).length := by simp [u1, uadd]
        rw [e1] at h1 ⊢
        have ih := u13_ok hxl n ps0 (P ++ [u q]) _ w q1 (by omega) hp0 (by omega) hps0 h1
        have e2 : P ++ (lvS (ps0 ++ [(e, f' + 1, q)])).map (fun q => u q.2) = P ++ [u q] ++ (lvS ps0).map (fun q => u q.2) := by
          simp [lvS, hl]
        rw [e2]; exact ih
      cases e with
      | bin op a b =>
        simp only [hdr, List.getD_cons_zero, show ((3 : UInt64) == 3) = true from rfl, ite_true] at h ⊢
        by_cases hsh : NumSpec.isShift op
        · simp only [shN, hsh, w2, ite_true, show ((1 : UInt64) == 1) = true from rfl] at h ⊢
          exact hleaf (by simp [lvP, hsh]) h
        · simp only [shN, hsh, w2, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false] at h ⊢
          simp only [NB] at hnb
          obtain ⟨-, hna, hnb1⟩ := hnb
          have hx2 : x.drop (q + 2) = a.ser ++ (b.ser ++ r) := by
            have h0 : x.drop q = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
            simpa using drop_shift h0
          have hx3 := drop_shift hx2
          have hf' : a.ser.length ≤ f' ∧ b.ser.length ≤ f' := by simp [Nd.ser] at hf; omega
          have hsl : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
          rw [u2, uadd] at h ⊢
          rcases u15_ok (by omega) hx2 hna with h0 | ⟨h1, -⟩
          · rw [h0] at h; simp at h
          rw [h1] at h ⊢
          have hne0 : (u (q + 2 + a.ser.length) == 0) = false := by
            rw [u0, ueq (by omega) (by omega)]; exact decide_eq_false (by omega)
          simp only [hne0, Bool.false_eq_true, ite_false] at h ⊢
          obtain ⟨p1, l1⟩ := u20_push hp0 (by omega) (u (q + 2 + a.ser.length))
          simp only [List.length_map] at p1 l1
          obtain ⟨p2, l2⟩ := u20_push (vs := (ps0 ++ [(b, f', q + 2 + a.ser.length)]).map (fun p => u p.2.2))
            (by simpa using p1) (by omega) (u (q + 2))
          simp only [List.length_map, List.length_append, List.length_singleton] at p2 l2
          have ih := u13_ok hxl n (ps0 ++ [(b, f', q + 2 + a.ser.length), (a, f', q + 2)]) P p _ hP (by omega)
            (by simpa using p2) (by omega) (by
            intro p hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp with hp | rfl | rfl
            · exact hps0 p hp
            · exact ⟨⟨r, hx3⟩, hf'.2, hnb1, by simp only; omega⟩
            · exact ⟨⟨_, hx2⟩, hf'.1, hna, by simp only; omega⟩)
          have e2 : u (ps0.length + 1) + 1 = u (ps0 ++ [(b, f', q + 2 + a.ser.length), (a, f', q + 2)]).length := by
            simp [u1, uadd]
          rw [e2] at h ⊢
          have e3 : lvS (ps0 ++ [(Nd.bin op a b, f' + 1, q)]) =
              lvS (ps0 ++ [(b, f', q + 2 + a.ser.length), (a, f', q + 2)]) := by
            simp [lvS, lvP, hsh]
          rw [e3]
          exact ih h
      | const _ =>
        simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | loc _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | ite _ _ _ _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | letE _ _ _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | pair _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | call _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | prim _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | loop _ _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h
      | cont _ => simp only [hdr, List.getD_cons_zero] at h ⊢; exact hleaf (by simp [lvP]) h

theorem u16_ok {x : Buf} {np : Nat} (hxl : x.length < 2 ^ 23) {e : Nd} {f q : Nat} {r : Buf} {P p w : Buf}
    (hx : x.drop q = e.ser ++ r) (hf : e.ser.length ≤ f) (hnb : NB np e) (hq : 0 < q) (hP : P <+: p)
    (hp : p.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    (u16 x p (u P.length) w (u q)).2.2.2 = 1 →
      P ++ (lvP f e q).map (fun q => u q.2) <+: (u16 x p (u P.length) w (u q)).1 ∧
      (u16 x p (u P.length) w (u q)).2.1 = u (P ++ (lvP f e q).map (fun q => u q.2)).length := by
  unfold u16
  by_cases h63 : (u63 p w == 1) = true
  · rw [ite_eq_left h63]
    obtain ⟨hp', hw'⟩ := u63_one hp hw h63
    have hp1 := u20_push (vs := []) (v := w) List.nil_prefix (by omega) (u q)
    have h1 : [u q] <+: u20 w 0 (u q) := by
      have := hp1.1; simp only [List.nil_append, List.length_nil] at this; exact this
    have hl : (u20 w 0 (u q)).length ≤ w.length + 1 := u20_len _ _ _
    have := u13_ok hxl 16777216 [(e, f, q)] P p (u20 w 0 (u q)) hP (by omega) (by simpa using h1) (by omega)
      (by intro z hz; simp at hz; subst hz; exact ⟨⟨r, hx⟩, hf, hnb, hq⟩)
    rw [show (1 : UInt64) = u ([(e, f, q)] : List (Nd × Nat × Nat)).length from rfl]
    intro h; have := this h; simpa [lvS] using this
  · rw [ite_eq_right h63]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)

theorem u16_len (x p : Buf) (pt : UInt64) (w : Buf) (i : UInt64) (hp : p.length < 2 ^ 62) (hw : w.length < 2 ^ 62) :
    (u16 x p pt w i).1.length < 2 ^ 62 ∧ (u16 x p pt w i).2.2.1.length < 2 ^ 62 := by
  unfold u16
  by_cases h63 : (u63 p w == 1) = true
  · rw [ite_eq_left h63]
    obtain ⟨hp', hw'⟩ := u63_one hp hw h63
    have := u13_len x 16777216 p pt (u20 w 0 i) 1; have := u20_len w 0 i; omega
  · rw [ite_eq_right h63]; exact ⟨hp, hw⟩

/-- the shape rules, left to right (l: an earlier operand is literal-only) -/
def shR (f : Nat) (ws : List Nat) (env : List Bool) : Bool → List Nd → Bool
  | _, [] => true
  | l, e :: es => !NumSpec.spineLet f e && !NumSpec.mixIte f ws env e && !(NumSpec.reach f e && l) &&
      shR f ws env (l || NumSpec.isL f ws env e) es

theorem shR_shapeOk (f : Nat) (ws : List Nat) (env : List Bool) :
    ∀ (ls : List Nd) (l : Bool), shR f ws env l ls = true →
      (!ls.any (NumSpec.spineLet f)) = true ∧ (!ls.any (NumSpec.mixIte f ws env)) = true ∧
      ∀ j, j < ls.length → NumSpec.reach f (ls.getD j (.const 0)) = true → (l || (ls.take j).any (NumSpec.isL f ws env)) = false
  | [], _, _ => by simp
  | e :: es, l, h => by
    simp only [shR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨h1, h1m⟩, h2⟩, h3⟩ := h
    have ih := shR_shapeOk f ws env es _ h3
    refine ⟨by simp only [List.any_cons, h1, Bool.false_or]; exact ih.1,
      by simp only [List.any_cons, h1m, Bool.false_or]; exact ih.2.1, ?_⟩
    intro j hj hs
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at hs
      simp only [hs, Bool.true_and] at h2
      simp [h2]
    | succ j =>
      have := ih.2.2 j (by simpa using hj) (by simpa using hs)
      simp only [Bool.or_eq_false_iff] at this
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff]
      exact ⟨this.1.1, this.1.2, this.2⟩

theorem shapeOk_of {f : Nat} {ws : List Nat} {env : List Bool} {ls : List Nd} (h : shR f ws env false ls = true) :
    NumSpec.shapeOk f ws env ls = true := by
  obtain ⟨h1, h1m, h2⟩ := shR_shapeOk f ws env ls false h
  unfold NumSpec.shapeOk
  simp only [h1, h1m, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro j hj
  simp only [List.mem_range] at hj
  have := h2 j hj
  generalize ls.getD j (Nd.const 0) = y at this ⊢
  cases hs : NumSpec.reach f y
  · simp
  · have := this hs; simp at this ⊢; exact this

theorem u33_succ (n : Nat) (x d b : Buf) (bt : UInt64) (p : Buf) (j e l : UInt64) (v w : Buf) :
    u33 (n + 1) x d b bt p j e l v w =
    if j < e then
      (let q := bget p j;
       let (w1, h) := u17 x w q;
       if h == 0 then
         (let (b0, z0) := u70 x d b bt v w1 q;
          let (mx, z9) := z0;
          let (v0, w0) := z9;
          if mx == 0 then
            (let (b1, z) := u32 x d b0 bt v0 w0 q;
             let (r, z1) := z;
             let (v1, w3) := z1;
             if r == 2 then (b1, (0, (v1, w3)))
             else if u87 x q == 1 then (if l == 1 then (b1, (0, (v1, w3))) else u33 n x d b1 bt p (j + 1) e (l ||| r) v1 w3)
             else u33 n x d b1 bt p (j + 1) e (l ||| r) v1 w3)
          else (b0, (0, (v0, w0))))
       else (b, (0, (v, w1))))
    else (b, (1, (v, w))) := rfl

theorem w2_or (p q : Bool) : w2 p ||| w2 q = w2 (p || q) := by cases p <;> cases q <;> rfl

/-- what `u33` returns -/
def U33Q (bs : List (Nat × List Bool)) (f : Nat) (ws : List Nat) (l : Bool) (ls : List (Nd × Nat))
    (R : Buf × (UInt64 × (Buf × Buf))) : Prop :=
  R.2.1 = 1 → shR f ws (envOf bs) l (ls.map Prod.fst) = true ∧ encB bs <+: R.1 ∧ R.1.length < 2 ^ 42 ∧
    R.2.2.1.length < 2 ^ 62 ∧ R.2.2.2.length < 2 ^ 62

/-- `u33`: shapeOk of the leaves (positions p[j .. e)) -/
theorem u33_ok {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) {f : Nat} {bs : List (Nat × List Bool)}
    (hs : ∀ r ∈ bs, r.1 < 2 ^ 32) {p : Buf} (hpl : p.length < 2 ^ 62) :
    ∀ (n : Nat) (ls : List (Nd × Nat)) (W : Buf) (l : Bool) (b v w : Buf),
    (∀ q ∈ ls, (∃ r, x.drop q.2 = q.1.ser ++ r) ∧ q.1.ser.length ≤ f ∧ NB np q.1 ∧ 0 < q.2) →
    encB bs <+: b → b.length < 2 ^ 42 → W.length + ls.length < 2 ^ 40 → W ++ ls.map (fun q => u q.2) <+: p →
    v.length < 2 ^ 62 → w.length < 2 ^ 62 →
    U33Q bs f ws l ls (u33 n x d b (u (encB bs).length) p (u W.length) (u (W.length + ls.length)) (w2 l) v w)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by intro h; simp [u33] at h
  | n + 1, [], W, l, b, v, w, _, hb, hbl, _, _, hv, hw => by
    have : (u W.length < u (W.length + 0)) = False := by rw [ult (by omega) (by omega)]; simp
    simp [U33Q, u33_succ, this, shR, hb, hbl, hv, hw]
  | n + 1, (e, q) :: ls, W, l, b, v, w, hls, hb, hbl, hWl, hWp, hv, hw => by
    unfold U33Q
    have hxl := hC.xl
    obtain ⟨⟨r, hx⟩, hf, hnb, hq⟩ := hls (e, q) (by simp)
    simp only at hx hf hnb hq
    simp only [List.length_cons] at hWl
    have hcl := drop_len hx (ser_pos e)
    have hc1 : (u W.length < u (W.length + ((e, q) :: ls).length)) = True := by
      rw [ult (by omega) (by simp; omega)]; simp
    have hrd : bget p (u W.length) = u q := by
      rw [bget_pre hWp (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    rw [u33_succ]
    simp only [hc1, ite_true, hrd]
    obtain ⟨hw1, h17⟩ := u17_ok hxl hx hf hnb hq hw
    generalize u17 x w (u q) = U at hw1 h17
    obtain ⟨w1, hh⟩ := U
    simp only at hw1 h17 ⊢
    rcases h17 with h2 | hsl
    · subst h2; intro h; simp at h
    subst hsl
    cases hsp : NumSpec.spineLet f e
    · simp only [show w2 false = 0 from rfl, show ((0 : UInt64) == 0) = true from rfl, ite_true]
      have hM := u70_ok hC hf hnb hx hq hb hbl hs hv hw1
      generalize u70 x d b _ _ _ _ = M at hM ⊢
      obtain ⟨b0, mx, v0, w0⟩ := M
      simp only at hM ⊢
      by_cases hm2 : mx = 2
      · subst hm2; simp
      obtain ⟨hm, hb0, hbl0, hv0, hw0⟩ := hM hm2
      subst hm
      cases hmx : NumSpec.mixIte f ws (envOf bs) e
      rotate_left
      · simp [show w2 true = 1 from rfl]
      simp only [show w2 false = 0 from rfl, show ((0 : UInt64) == 0) = true from rfl, ite_true]
      clear hb hbl hv hw1
      have hb := hb0; have hbl := hbl0
      have hL := u32_ok hC hf hnb hx hq hb hbl hs hv0 hw0
      generalize u32 x d b0 _ _ _ _ = R at hL ⊢
      obtain ⟨b1, rr, v1, w3⟩ := R
      simp only at hL ⊢
      by_cases hr2 : rr = 2
      · subst hr2; simp
      obtain ⟨hr, hb1, hbl1, hv1, hw3⟩ := hL hr2
      subst hr
      have hr2' : (w2 (NumSpec.isL f ws (envOf bs) e) == 2) = false := by
        cases NumSpec.isL f ws (envOf bs) e <;> rfl
      simp only [hr2', Bool.false_eq_true, ite_false]
      rw [u87_ok hxl hx hf hnb]
      have hW : u W.length + 1 = u (W ++ [u q]).length := by simp [u1, uadd]
      have hE : u (W.length + ((e, q) :: ls).length) = u ((W ++ [u q]).length + ls.length) := by
        simp; congr 1; omega
      have hP : W ++ ((e, q) :: ls).map (fun q => u q.2) = (W ++ [u q]) ++ ls.map (fun q => u q.2) := by simp
      rw [hW, hE, w2_or]
      have hrec := u33_ok hC hs hpl n ls (W ++ [u q]) (l || NumSpec.isL f ws (envOf bs) e) b1 v1 w3
        (fun q hq => hls q (by simp [hq])) hb1 hbl1 (by simp; omega) (by rw [← hP]; exact hWp) (by omega) (by omega)
      cases hsh : NumSpec.reach f e
      · simp only [show w2 false = 0 from rfl, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
        intro h
        obtain ⟨r1, r2, r3, r4, r5⟩ := hrec h
        refine ⟨?_, r2, r3, r4, r5⟩
        simp [shR, hsp, hsh, hmx, r1]
      · simp only [show w2 true = 1 from rfl, show ((1 : UInt64) == 1) = true from rfl, ite_true]
        cases l
        · simp only [show w2 false = 0 from rfl, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
          intro h
          obtain ⟨r1, r2, r3, r4, r5⟩ := hrec h
          refine ⟨?_, r2, r3, r4, r5⟩
          simp [shR, hsp, hsh, hmx]; simpa using r1
        · simp [show w2 true = 1 from rfl]
    · simp [show w2 true = 1 from rfl]

end NumP
