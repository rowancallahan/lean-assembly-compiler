import Depfree.LevelSS

/-! DEPFREE M1, `imax` arms part 3: `y12` = con-leche's full `Level.leqCore` (all arms, `imax` included) as an
explicit-stack machine over a GROWING arena.

State: arena `s` with `na` nodes (it grows: `byCases` and the distribution rules build new levels), stack `k`, top
`z`, mode `m` (0 task, 1 return), task `(l, r, e, f)` (`e` = diff + 2^63), return value `v`.
Frames: 7 words at `z - 1`: kind (0 AND, 1 OR, 2 BYCASES), `l2`, `r2`, `e2`, `f2`, `p` (BYCASES' param id),
parent `z`.
Arms in con-leche's order (`leqCore`, `rest`, `imaxRules`, `byCases`); a fuel cut, a size guard or an internal `U`
gives `U`. `s13 a na x` = `simplify x` placed into the arena (as `s11`, without the substitution). -/

set_option linter.unusedVariables false

-- nk:begin
def s13 (a : Buf) (na x : UInt64) : Buf × UInt64 × UInt64 :=
  if bsize a < 1099511627776 then
    (let (a1, x1) := e14 a na x;
      if x1 == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 4294967296 a1 bnew bnew 0 0;
      if x1 < bsize q then
        (let y := bget q x1;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 4294967296 a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)

def y12 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, s, na, k, z, m, l, r, e, f, v => 18446744073709551615
  | n + 1, s, na, k, z, m, l, r, e, f, v =>
    if m == 0 then
      (if f == 0 then 18446744073709551615 else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then y12 n s na k z 1 l r e f 1 else
      if w == 1 then y12 n s na k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            y12 n s na k z 1 l r e f t)
        else if b == 0 then y12 n s na k z 1 l r e f 0
        else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then y12 n s na k z 2 l r e g v
        else 18446744073709551615)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); y12 n s na k z 1 l r e f t)
        else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then y12 n s na k z 2 l r e g v
        else 18446744073709551615)
      else if a == 1 then y12 n s na k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) 0) z)
          (bsize k + 1) 0 (bget s (3 * l + 1)) r e g v
      else if a == 3 then
        (if b == 3 then
          (if e < 9223372036854775808 then y12 n s na k z 2 l r e g v else
            let c1 := y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1));
            let c2 := y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2));
            if c1 == 18446744073709551615 then 18446744073709551615 else
            if c2 == 18446744073709551615 then 18446744073709551615 else
            if c1 == 1 then (if c2 == 1 then y12 n s na k z 1 l r e f 1 else y12 n s na k z 2 l r e g v)
            else y12 n s na k z 2 l r e g v)
        else y12 n s na k z 2 l r e g v)
      else 18446744073709551615)
    else if m == 2 then
      (let a := bget s (3 * l);
      let b := bget s (3 * r);
      let x := bget s (3 * l + 2);
      let y := bget s (3 * r + 2);
      let p := (if a == 3 then (if bget s (3 * x) == 4 then bget s (3 * x + 1) else 18446744073709551615)
        else 18446744073709551615);
      let h := (if p == 18446744073709551615 then
          (if b == 3 then (if bget s (3 * y) == 4 then bget s (3 * y + 1) else 18446744073709551615)
          else 18446744073709551615)
        else p);
      if h == 18446744073709551615 then
        (if bsize s < 1099511627776 then
        (if a == 3 then
          (if bget s (3 * x) == 3 then
            y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * l + 1)))
              (bget s (3 * x + 2))) 3) (bget s (3 * x + 1))) (bget s (3 * x + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 (na + 2) r e f v
          else if bget s (3 * x) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * l + 1))) (bget s (3 * x + 1))) 3) (bget s (3 * l + 1))) (bget s (3 * x + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 x0 r e f v)
          else if b == 3 then
            (if bget s (3 * y) == 3 then
              y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
                (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
                k z 0 l (na + 2) e f v
            else if bget s (3 * y) == 2 then
              (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                  (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                  (na + 1)) (na + 3) (na + 2);
                let (n1, x0) := q1;
                if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 l x0 e f v)
            else 18446744073709551615)
          else 18446744073709551615)
        else if b == 3 then
          (if bget s (3 * y) == 3 then
            y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
              (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 l (na + 2) e f v
          else if bget s (3 * y) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 l x0 e f v)
          else 18446744073709551615)
        else 18446744073709551615)
      else 18446744073709551615)
      else
        (let (s1, q1) := s11 s na l h 0;
          let (n1, x0) := q1;
          if x0 == 18446744073709551615 then 18446744073709551615 else
          let (s2, q2) := s11 s1 n1 r h 0;
          let (n2, y0) := q2;
          if y0 == 18446744073709551615 then 18446744073709551615 else
          y12 n s2 n2 (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 2) l) r) e) f) h) z) (bsize k + 1)
            0 x0 y0 e f v))
    else
      (if v == 18446744073709551615 then 18446744073709551615 else
      if z == 0 then v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then y12 n s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else y12 n s na k (bget k (z + 5)) 1 l r e f 0)
      else if c == 1 then
        (if v == 1 then y12 n s na k (bget k (z + 5)) 1 l r e f 1
        else y12 n s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v)
      else
        (if v == 1 then
          (let (s1, q1) := s11 s na (bget k z) (bget k (z + 4)) 1;
            let (n1, x0) := q1;
            if x0 == 18446744073709551615 then 18446744073709551615 else
            let (s2, q2) := s11 s1 n1 (bget k (z + 1)) (bget k (z + 4)) 1;
            let (n2, y0) := q2;
            if y0 == 18446744073709551615 then 18446744073709551615 else
            y12 n s2 n2 k (bget k (z + 5)) 0 x0 y0 (bget k (z + 2)) (bget k (z + 3)) v)
        else y12 n s na k (bget k (z + 5)) 1 l r e f 0))
-- nk:end

namespace Depfree
open ConLeche

/-- `s13` with its loop fuels abstracted -/
def s13F (n : Nat) (a : Buf) (na x : UInt64) : Buf × UInt64 × UInt64 :=
  if bsize a < 1099511627776 then
    (let (a1, x1) := e14 a na x;
      if x1 == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 n a1 bnew bnew 0 0;
      if x1 < bsize q then
        (let y := bget q x1;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 n a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)

theorem s13_F (a : Buf) (na x : UInt64) : s13 a na x = s13F 4294967296 a na x := rfl

/-- **`s13` is `simplify` into the growing arena** (as `s11_ok`, without the substitution) -/
theorem s13_sound {nms : List Name} {a : Buf} {na x : UInt64} {l : Level} (ha : a.length = 3 * na.toNat)
    (ha64 : a.length < 2 ^ 64) (hx : LvIn nms a x.toNat l) {b : Buf} {nb y : UInt64} (n : Nat) (hn : n = 4294967296)
    (h : s13F n a na x = (b, nb, y)) (hU : y ≠ U) :
    (∃ t, b = a ++ t) ∧ b.length = 3 * nb.toNat ∧ b.length < 2 ^ 41 ∧ LvIn nms b y.toNat (Level.simplify l) := by
  simp only [s13F] at h
  by_cases g1 : bsize a < 1099511627776
  case neg => rw [iteF g1] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g1] at h
  have ha40 : a.length < 1099511627776 := bsize_lt ha64 g1
  rcases he : e14 a na x with ⟨a1, x1⟩
  rw [he] at h
  simp only at h
  by_cases g0 : (x1 == 18446744073709551615) = true
  case pos => rw [iteT g0] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g0] at h
  obtain ⟨hx1, ha1⟩ := e14_ok ha (by omega) hx 4294967296 rfl (e14_F a na x ▸ he)
    (fun e => by subst e; exact g0 rfl)
  obtain ⟨⟨un, hgu, hun⟩, h6⟩ := z6_all (nms := nms) (s := a1) (by omega) n
  rcases hz6 : z6 n a1 bnew bnew 0 0 with ⟨q, g⟩
  rw [hz6] at h hgu h6
  simp only at h hgu h6
  by_cases g4 : x1 < bsize q
  case neg => rw [iteF g4] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g4] at h
  by_cases g5 : (bget q x1 == 18446744073709551615) = true
  case pos => rw [iteT g5] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g5] at h
  have hg : LvIn nms g (bget q x1).toNat (Level.simplify l) := by
    have := h6 x1.toNat _ (lt_bsize' g4) hx1.1
    simp only [UInt64.ofNat_toNat] at this
    rcases this with e | e
    · exact absurd (by simp [e, U]) g5
    · exact e
  by_cases g6 : bsize g < 1099511627776
  case neg => rw [iteF g6] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g6] at h
  have hg40 : g.length < 1099511627776 := bsize_lt (by omega) g6
  obtain ⟨m, hm, hmn, -⟩ := c10_eq g na (by omega) n a 0 0 na (by simp) (by subst hn; omega)
  rw [hm] at h
  simp only at h
  by_cases g7 : (bsize (a ++ cp g na 0 m) == bsize a + bsize g) = true
  case neg => rw [iteF g7] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g7] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hb, hnb, hy⟩ := h
  subst hb hnb hy
  have hl : (a ++ cp g na 0 m).length = a.length + 3 * m := by rw [List.length_append, cp_len]
  have hlen : (a ++ cp g na 0 m).length = a.length + g.length := by
    have e := congrArg UInt64.toNat (beq_iff_eq.mp g7)
    have h64 : (a ++ cp g na 0 m).length < 2 ^ 64 := by rw [hl]; subst hn; omega
    have b1 : (bsize (a ++ cp g na 0 m)).toNat = a.length + 3 * m := by rw [bsize_toNat h64, hl]
    have b2 : (bsize a).toNat = a.length := bsize_toNat ha64
    have b3 : (bsize g).toNat = g.length := bsize_toNat (show g.length < 2 ^ 64 by omega)
    have hh : a.length + g.length < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, b1, b2, b3, Nat.mod_eq_of_lt hh] at e
    omega
  have hm3 : 3 * m = g.length := by rw [List.length_append, cp_len] at hlen; omega
  have hy3 := hg.2
  refine ⟨⟨_, rfl⟩, ?_, by omega, ?_⟩
  · rw [hlen]; simp [UInt64.toNat_add]; omega
  · have e : (na + bget q x1).toNat = na.toNat + (bget q x1).toNat := by
      simp [UInt64.toNat_add]; omega
    rw [e]
    exact ⟨LvAt.copy a ha (by omega) hg.1 (by omega), by rw [hlen]; omega⟩

theorem s13_ok {nms : List Name} {a : Buf} {na x : UInt64} {l : Level} (ha : a.length = 3 * na.toNat)
    (ha64 : a.length < 2 ^ 64) (hx : LvIn nms a x.toNat l) {b : Buf} {nb y : UInt64}
    (h : s13 a na x = (b, nb, y)) (hU : y ≠ U) :
    (∃ t, b = a ++ t) ∧ b.length = 3 * nb.toNat ∧ b.length < 2 ^ 41 ∧ LvIn nms b y.toNat (Level.simplify l) :=
  s13_sound ha ha64 hx 4294967296 rfl (s13_F a na x ▸ h) hU

end Depfree
