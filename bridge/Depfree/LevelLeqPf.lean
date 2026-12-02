import Depfree.LevelLeqFull
import Depfree.LevelLeqSem
import Depfree.LevelEq

/-! DEPFREE M1, imax part 3, proof: `y12` (the full `leqCore`, over a growing arena) refines con-leche's
`Level.leqCore` (partial refinement: `U` covers fuel cuts, size guards and internal failures).

Same pattern as `y8_sound` (LevelLeq.lean): `S12`/`G12`/`y12_succ` (one loop iteration), the semantic machine
`Sem12`/`K12`/`Ans12` (LevelLeqSem.lean) with exact answer preservation per step, the relation `R12` over the
CURRENT arena (which only grows: `LvIn.mono`, `StkA.monoS`), and `y12_run` by induction on the loop fuel.
`y9`, `s11`, `s13` are used only through `y9_sound`, `s11_ok`, `s13_ok`.

Elaboration notes: `y12`'s equation lemmas do not generate in reasonable time (even `#check @y12.eq_1` hangs), so
`y12_unf` unfolds one iteration by `rfl` against the verbatim body `BV12` (the kernel accepts this quickly only
when the `match`es are kept verbatim; a projection form times out). `G12` is pushed through the `Prod` matches by
`G12_m1`/`G12_m2`. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St12 := Buf × UInt64 × Buf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def C12 (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) : UInt64 ⊕ St12 := .inr (s, na, k, z, m, l, r, e, f, v)

/-- `y12`'s loop body, verbatim (for `y12_unf`) -/
def BV12 (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) : UInt64 :=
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

theorem y12_unf (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) :
    y12 (n + 1) s na k z m l r e f v = BV12 n s na k z m l r e f v := rfl

/-- one iteration of `y12`: a final value, or the next state -/
def S12 (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) : UInt64 ⊕ St12 :=
    if m == 0 then
      (if f == 0 then .inl U else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then C12 s na k z 1 l r e f 1 else
      if w == 1 then C12 s na k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            C12 s na k z 1 l r e f t)
        else if b == 0 then C12 s na k z 1 l r e f 0
        else if b == 1 then C12 s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          C12 s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then C12 s na k z 2 l r e g v
        else .inl U)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); C12 s na k z 1 l r e f t)
        else if b == 1 then C12 s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          C12 s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then C12 s na k z 2 l r e g v
        else .inl U)
      else if a == 1 then C12 s na k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then C12 s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        C12 s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) 0) z)
          (bsize k + 1) 0 (bget s (3 * l + 1)) r e g v
      else if a == 3 then
        (if b == 3 then
          (if e < 9223372036854775808 then C12 s na k z 2 l r e g v else
            let c1 := y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1));
            let c2 := y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2));
            if c1 == 18446744073709551615 then .inl U else
            if c2 == 18446744073709551615 then .inl U else
            if c1 == 1 then (if c2 == 1 then C12 s na k z 1 l r e f 1 else C12 s na k z 2 l r e g v)
            else C12 s na k z 2 l r e g v)
        else C12 s na k z 2 l r e g v)
      else .inl U)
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
            C12 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * l + 1)))
              (bget s (3 * x + 2))) 3) (bget s (3 * x + 1))) (bget s (3 * x + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 (na + 2) r e f v
          else if bget s (3 * x) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * l + 1))) (bget s (3 * x + 1))) 3) (bget s (3 * l + 1))) (bget s (3 * x + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then .inl U else C12 s1 n1 k z 0 x0 r e f v)
          else if b == 3 then
            (if bget s (3 * y) == 3 then
              C12 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
                (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
                k z 0 l (na + 2) e f v
            else if bget s (3 * y) == 2 then
              (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                  (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                  (na + 1)) (na + 3) (na + 2);
                let (n1, x0) := q1;
                if x0 == 18446744073709551615 then .inl U else C12 s1 n1 k z 0 l x0 e f v)
            else .inl U)
          else .inl U)
        else if b == 3 then
          (if bget s (3 * y) == 3 then
            C12 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
              (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 l (na + 2) e f v
          else if bget s (3 * y) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then .inl U else C12 s1 n1 k z 0 l x0 e f v)
          else .inl U)
        else .inl U)
      else .inl U)
      else
        (let (s1, q1) := s11 s na l h 0;
          let (n1, x0) := q1;
          if x0 == 18446744073709551615 then .inl U else
          let (s2, q2) := s11 s1 n1 r h 0;
          let (n2, y0) := q2;
          if y0 == 18446744073709551615 then .inl U else
          C12 s2 n2 (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 2) l) r) e) f) h) z) (bsize k + 1)
            0 x0 y0 e f v))
    else
      (if v == 18446744073709551615 then .inl U else
      if z == 0 then .inl v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then C12 s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else C12 s na k (bget k (z + 5)) 1 l r e f 0)
      else if c == 1 then
        (if v == 1 then C12 s na k (bget k (z + 5)) 1 l r e f 1
        else C12 s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v)
      else
        (if v == 1 then
          (let (s1, q1) := s11 s na (bget k z) (bget k (z + 4)) 1;
            let (n1, x0) := q1;
            if x0 == 18446744073709551615 then .inl U else
            let (s2, q2) := s11 s1 n1 (bget k (z + 1)) (bget k (z + 4)) 1;
            let (n2, y0) := q2;
            if y0 == 18446744073709551615 then .inl U else
            C12 s2 n2 k (bget k (z + 5)) 0 x0 y0 (bget k (z + 2)) (bget k (z + 3)) v)
        else C12 s na k (bget k (z + 5)) 1 l r e f 0))

def G12 (n : Nat) : UInt64 ⊕ St12 → UInt64 :=
  Sum.elim id (fun q => y12 n q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
    q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2)

theorem G12_m1 (n : Nat) (T : Buf × UInt64 × UInt64) (F : Buf → UInt64 × UInt64 → UInt64 ⊕ St12) :
    G12 n (match T with | (a, b) => F a b) = match T with | (a, b) => G12 n (F a b) := by
  cases T; rfl

theorem G12_m2 (n : Nat) (T : UInt64 × UInt64) (F : UInt64 → UInt64 → UInt64 ⊕ St12) :
    G12 n (match T with | (a, b) => F a b) = match T with | (a, b) => G12 n (F a b) := by
  cases T; rfl

theorem y12_succ (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) :
    y12 (n + 1) s na k z m l r e f v = G12 n (S12 s na k z m l r e f v) := by
  rw [y12_unf]
  delta BV12 S12
  simp (config := {etaStruct := .none}) only [C12, apply_ite (G12 n), G12_m1, G12_m2]
  simp (config := {etaStruct := .none}) only [G12, Sum.elim_inl, Sum.elim_inr, id, U]


/-! ## The stack, the relation, one step -/

/-- the frame list at word `z - 1` of `k` encodes `st` (7-word frames; `z = 0`: empty), over the arena `s` -/
inductive StkA (nms : List Name) (s k : Buf) : Nat → List Fr12 → Prop
  | nil : StkA nms s k 0 []
  | cons {z z' : Nat} {fr : Fr12} {st : List Fr12} : 1 ≤ z → z + 6 ≤ k.length →
      w k (z - 1) = fr.kind → fr.kind ≤ 2 → LvIn nms s (w k z) fr.l → LvIn nms s (w k (z + 1)) fr.r →
      Dec (k.getD (z + 2) 0) fr.d → w k (z + 3) = fr.f → fr.d.natAbs + fr.f < 2 ^ 62 →
      (fr.kind = 2 → nms[w k (z + 4)]? = some fr.p) →
      w k (z + 5) = z' → z' < z → StkA nms s k z' st → StkA nms s k z (fr :: st)

theorem StkA.le {nms : List Name} {s k : Buf} {z : Nat} {st : List Fr12} (h : StkA nms s k z st) : z ≤ k.length := by
  cases h <;> omega

theorem StkA.mono {nms : List Name} {s k : Buf} (b : Buf) {z : Nat} {st : List Fr12} (h : StkA nms s k z st) :
    StkA nms s (k ++ b) z st := by
  induction h with
  | nil => exact .nil
  | @cons z z' fr st h1 h6 hc hc2 hl hr hd hf hB hp hz hlt _ ih =>
    refine .cons h1 (by simp; omega) ?_ hc2 ?_ ?_ ?_ ?_ hB ?_ ?_ hlt ih
    · rw [w_append (by omega)]; exact hc
    · rw [w_append (by omega)]; exact hl
    · rw [w_append (by omega)]; exact hr
    · rw [getD_append_lt (by omega)]; exact hd
    · rw [w_append (by omega)]; exact hf
    · rw [w_append (by omega)]; exact hp
    · rw [w_append (by omega)]; exact hz

theorem StkA.monoS {nms : List Name} {s k : Buf} (t : Buf) {z : Nat} {st : List Fr12} (h : StkA nms s k z st) :
    StkA nms (s ++ t) k z st := by
  induction h with
  | nil => exact .nil
  | @cons z z' fr st h1 h6 hc hc2 hl hr hd hf hB hp hz hlt _ ih =>
    exact .cons h1 h6 hc hc2 (hl.mono t) (hr.mono t) hd hf hB hp hz hlt ih

theorem push7 (k : Buf) (a b c d e f g : UInt64) :
    bpush (bpush (bpush (bpush (bpush (bpush (bpush k a) b) c) d) e) f) g = k ++ [a, b, c, d, e, f, g] := by
  simp [bpush]

theorem StkA.push {nms : List Name} {s k : Buf} {z : UInt64} {st : List Fr12} (h : StkA nms s k z.toNat st)
    (hk : k.length + 7 < 2 ^ 64) {c l2 r2 e2 f2 p2 : UInt64} {fr : Fr12}
    (hc : c.toNat = fr.kind) (hc2 : fr.kind ≤ 2) (hl : LvIn nms s l2.toNat fr.l) (hr : LvIn nms s r2.toNat fr.r)
    (hd : Dec e2 fr.d) (hf : f2.toNat = fr.f) (hB : fr.d.natAbs + fr.f < 2 ^ 62)
    (hp : fr.kind = 2 → nms[p2.toNat]? = some fr.p) :
    StkA nms s (bpush (bpush (bpush (bpush (bpush (bpush (bpush k c) l2) r2) e2) f2) p2) z) (bsize k + 1).toNat
      (fr :: st) := by
  have hz := h.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  rw [push7, e1]
  have g : ∀ i, (k ++ [c, l2, r2, e2, f2, p2, z]).getD (k.length + i) 0 = [c, l2, r2, e2, f2, p2, z].getD i 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g0 : (k ++ [c, l2, r2, e2, f2, p2, z]).getD k.length 0 = c := by simp
  refine .cons (by omega) (by simp) ?_ hc2 ?_ ?_ ?_ ?_ hB ?_ ?_ (by omega) (h.mono _)
  · simp only [w, Nat.add_one_sub_one, g0]; exact hc
  · simp only [w, g 1]; exact hl
  · simp only [w, Nat.add_assoc, g]; exact hr
  · simp only [Nat.add_assoc, g]; exact hd
  · simp only [w, Nat.add_assoc, g]; exact hf
  · simp only [w, Nat.add_assoc, g]; exact hp
  · simp only [w, Nat.add_assoc, g]; rfl

/-- the task / return part of the relation, over the arena `s` -/
def RM (nms : List Name) (s k : Buf) (z m l r e f v : UInt64) : Sem12 → Prop
  | .eval lv rv d fn st => m = 0 ∧ LvIn nms s l.toNat lv ∧ LvIn nms s r.toNat rv ∧
      Dec e d ∧ f.toNat = fn ∧ d.natAbs + fn < 2 ^ 62 ∧ StkA nms s k z.toNat st
  | .imx lv rv d fn st => m = 2 ∧ LvIn nms s l.toNat lv ∧ LvIn nms s r.toNat rv ∧
      Dec e d ∧ f.toNat = fn ∧ d.natAbs + fn < 2 ^ 62 ∧ StkA nms s k z.toNat st
  | .ret b st => m = 1 ∧ v = enc b ∧ StkA nms s k z.toNat st

def R12 (nms : List Name) : St12 → Sem12 → Prop
  | (s, na, k, z, m, l, r, e, f, v), σ => s.length = 3 * na.toNat ∧ s.length < 2 ^ 41 ∧ RM nms s k z m l r e f v σ

/-- what one step must achieve -/
def Step12 (nms : List Name) (k : Buf) (σ : Sem12) : UInt64 ⊕ St12 → Prop
  | .inl x => x ≠ U → Ans12 σ = some (x == 1)
  | .inr q => ∃ σ', R12 nms q σ' ∧ Ans12 σ' = Ans12 σ ∧ q.2.2.1.length ≤ k.length + 7

theorem T_U12 {nms : List Name} {k : Buf} {σ : Sem12} : Step12 nms k σ (.inl U) := fun h => absurd rfl h

theorem T_U12' {nms : List Name} {k : Buf} {σ : Sem12} : Step12 nms k σ (.inl 18446744073709551615) :=
  fun h => absurd rfl h

/-- two `s11` calls (both sides of `byCases`), then a continuation -/
theorem two_s11 {nms : List Name} {s : Buf} {na lx ly p c : UInt64} {lv rv : Level} {pn : Name} {k : Buf}
    {σ : Sem12} (hI : Inj nms) (hp : nms[p.toNat]? = some pn) (hc : c = 0 ∨ c = 1)
    (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41)
    (hx : LvIn nms s lx.toNat lv) (hy : LvIn nms s ly.toNat rv)
    (Fc : Buf → UInt64 → UInt64 → UInt64 → UInt64 ⊕ St12)
    (hF : ∀ t s2 n2 x0 y0, s2 = s ++ t → s2.length = 3 * n2.toNat → s2.length < 2 ^ 41 →
      LvIn nms s2 x0.toNat (ssv pn (vOf c pn) lv) → LvIn nms s2 y0.toNat (ssv pn (vOf c pn) rv) →
      Step12 nms k σ (Fc s2 n2 x0 y0)) :
    Step12 nms k σ (match s11 s na lx p c with
      | (s1, q1) => match q1 with
        | (n1, x0) => if x0 == 18446744073709551615 then .inl U else
          match s11 s1 n1 ly p c with
          | (s2, q2) => match q2 with
            | (n2, y0) => if y0 == 18446744073709551615 then .inl U else Fc s2 n2 x0 y0) := by
  rcases h1 : s11 s na lx p c with ⟨s1, n1, x0⟩
  by_cases u1 : (x0 == 18446744073709551615) = true
  · simp only [u1, ↓reduceIte]; exact T_U12
  simp only [u1, Bool.false_eq_true, ↓reduceIte]
  have x0U : x0 ≠ U := fun e => u1 (by simp [e, U])
  obtain ⟨⟨t1, rfl⟩, hl1, h41, hx0⟩ := s11_ok hI hp hc ha (by omega) hx h1 x0U
  rcases h2 : s11 (s ++ t1) n1 ly p c with ⟨s2, n2, y0⟩
  by_cases u2 : (y0 == 18446744073709551615) = true
  · simp only [u2, ↓reduceIte]; exact T_U12
  simp only [u2, Bool.false_eq_true, ↓reduceIte]
  have y0U : y0 ≠ U := fun e => u2 (by simp [e, U])
  obtain ⟨⟨t2, rfl⟩, hl2, h41', hy0⟩ := s11_ok hI hp hc hl1 (by omega) (hy.mono t1) h2 y0U
  exact hF (t1 ++ t2) _ n2 x0 y0 (by simp) hl2 h41' (hx0.mono t2) hy0

/-- return mode -/
theorem step_ret12 {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {b : Bool}
    {st : List Fr12} (hI : Inj nms) (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41)
    (hk : k.length + 7 < 2 ^ 64) (hv : v = enc b) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.ret b st) (S12 s na k z 1 l r e f v) := by
  generalize hzn : z.toNat = zn at hz
  have hvU : (v == 18446744073709551615) = false := by subst hv; cases b <;> decide
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    simp (config := {etaStruct := .none}) only [S12, Step12, hvU, b10, Bool.false_eq_true, ↓reduceIte,
      show ((1 : UInt64) == 2) = false by decide, show ((0 : UInt64) == 0) = true by decide]
    simp [Ans12, K12, hv, enc_beq]
  | @cons zn z' fr st' h1 h6 hc hc2 hl hr hd hf hB hp hzp hlt hst =>
    have hz0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hzn; omega
    have rk : ∀ i : Nat, i ≤ 5 → bget k (z + UInt64.ofNat i) = k.getD (zn + i) 0 := fun i hi => by
      rw [bget_zi i (by omega) (by omega), hzn]
    have r0 : bget k z = k.getD zn 0 := by simpa using rk 0 (by omega)
    have r1 := rk 1 (by omega); have r2 := rk 2 (by omega); have r3 := rk 3 (by omega)
    have r4 := rk 4 (by omega); have r5 := rk 5 (by omega)
    simp only [UInt64.reduceOfNat] at r1 r2 r3 r4 r5
    have rc : (bget k (z - 1)).toNat = fr.kind := by
      rw [bget_zm1 (by omega), hzn]; exact hc
    have rp : (bget k (z + 5)).toNat = z' := by rw [r5]; exact hzp
    have rf : (bget k (z + 3)).toNat = fr.f := by rw [r3]; exact hf
    have rl : LvIn nms s (bget k z).toNat fr.l := by rw [r0]; exact hl
    have rr : LvIn nms s (bget k (z + 1)).toNat fr.r := by rw [r1]; exact hr
    have rd : Dec (bget k (z + 2)) fr.d := by rw [r2]; exact hd
    have ev : ∀ v', Ans12 (.ret b (fr :: st')) = K12 st' (Level.leqCore fr.f fr.l fr.r fr.d) →
        Step12 nms k (.ret b (fr :: st')) (.inr (s, na, k, bget k (z + 5), 0, bget k z, bget k (z + 1),
          bget k (z + 2), bget k (z + 3), v')) := fun v' hA =>
      ⟨.eval fr.l fr.r fr.d fr.f st', ⟨ha, ha41, rfl, rl, rr, rd, rf, hB, by rw [rp]; exact hst⟩, hA.symm, by simp⟩
    have rt : ∀ c : Bool, Ans12 (.ret b (fr :: st')) = K12 st' (some c) →
        Step12 nms k (.ret b (fr :: st')) (.inr (s, na, k, bget k (z + 5), 1, l, r, e, f, enc c)) := fun c hA =>
      ⟨.ret c st', ⟨ha, ha41, rfl, rfl, by rw [rp]; exact hst⟩, hA.symm, by simp⟩
    have hk0 : ∀ j : Nat, j ≤ 2 → (bget k (z - 1) == UInt64.ofNat j) = decide (fr.kind = j) := by
      intro j hj
      by_cases h : fr.kind = j
      · simp only [h, decide_true, beq_iff_eq]
        apply UInt64.toNat_inj.mp; rw [rc, h]; simp; omega
      · simp only [h, decide_false, beq_eq_false_iff_ne]
        intro e; apply h; rw [← rc, e]; simp; omega
    have k0 := hk0 0 (by omega); have k1 := hk0 1 (by omega)
    simp only [UInt64.reduceOfNat] at k0 k1
    have v1 : (v == 1) = b := by subst hv; exact enc_beq b
    simp (config := {etaStruct := .none}) only [S12, C12, hz0, hvU, k0, k1, v1, b10,
      show ((1 : UInt64) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : fr.kind = 0 ∨ fr.kind = 1 ∨ fr.kind = 2) with hk | hk | hk <;> cases b <;>
      simp (config := {etaStruct := .none}) only [hk, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide]
    · exact rt false (by simp [Ans12, K12, hk])
    · exact ev _ (by simp [Ans12, K12, hk])
    · exact ev _ (by simp [Ans12, K12, hk])
    · exact rt true (by simp [Ans12, K12, hk])
    · exact rt false (by simp [Ans12, K12, hk])
    · have rpp : nms[(bget k (z + 4)).toNat]? = some fr.p := by rw [r4]; exact hp hk
      refine two_s11 hI rpp (.inr rfl) ha ha41 rl rr
        (fun s2 n2 x0 y0 => .inr (s2, n2, k, bget k (z + 5), 0, x0, y0, bget k (z + 2), bget k (z + 3), v)) ?_
      intro t s2 n2 x0 y0 hs2 hl2 h41 hx0 hy0
      refine ⟨.eval _ _ fr.d fr.f st', ⟨hl2, h41, rfl, hx0, hy0, rd, rf, hB, ?_⟩, ?_, by simp⟩
      · rw [rp, hs2]; exact hst.monoS t
      · simp [Ans12, K12, hk, vOf]


section TE
variable {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {lv rv : Level} {d : Int}
  {n : Nat} {st : List Fr12}

theorem T_ret12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (b : Bool) {c : UInt64} (hc : c = enc b)
    (hz : StkA nms s k z.toNat st) (h : Level.leqCore (n + 1) lv rv d = some b) :
    Step12 nms k (.eval lv rv d (n + 1) st) (.inr (s, na, k, z, 1, l, r, e, f, c)) :=
  ⟨.ret b st, ⟨ha, ha41, rfl, hc, hz⟩, by simp [Ans12, h], by simp⟩

theorem T_ev12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {l' r' e' f' : UInt64} {lv' rv' : Level}
    {d' : Int} (hl : LvIn nms s l'.toNat lv') (hr : LvIn nms s r'.toNat rv') (he : Dec e' d') (hf : f'.toNat = n)
    (hB : d'.natAbs + n < 2 ^ 62) (hz : StkA nms s k z.toNat st)
    (h : Level.leqCore (n + 1) lv rv d = Level.leqCore n lv' rv' d') :
    Step12 nms k (.eval lv rv d (n + 1) st) (.inr (s, na, k, z, 0, l', r', e', f', v)) :=
  ⟨.eval lv' rv' d' n st, ⟨ha, ha41, rfl, hl, hr, he, hf, hB, hz⟩, by simp [Ans12, h], by simp⟩

theorem T_imx12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {g : UInt64}
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62) (hz : StkA nms s k z.toNat st)
    (h : Level.leqCore (n + 1) lv rv d = Level.imaxRules n lv rv d) :
    Step12 nms k (.eval lv rv d (n + 1) st) (.inr (s, na, k, z, 2, l, r, e, g, v)) :=
  ⟨.imx lv rv d n st, ⟨ha, ha41, rfl, hl, hr, he, hg, hB, hz⟩, by simp [Ans12, h], by simp⟩

theorem T_push12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {c l' r' l2 r2 g : UInt64}
    {lv' rv' : Level} (fr : Fr12) (hk : k.length + 7 < 2 ^ 64) (hz : StkA nms s k z.toNat st)
    (hc : c.toNat = fr.kind) (hc2 : fr.kind ≤ 1) (hl2 : LvIn nms s l2.toNat fr.l) (hr2 : LvIn nms s r2.toNat fr.r)
    (hfd : fr.d = d) (hff : fr.f = n)
    (hl : LvIn nms s l'.toNat lv') (hr : LvIn nms s r'.toNat rv') (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62)
    (h : K12 (fr :: st) (Level.leqCore n lv' rv' d) = K12 st (Level.leqCore (n + 1) lv rv d)) :
    Step12 nms k (.eval lv rv d (n + 1) st)
      (.inr (s, na, bpush (bpush (bpush (bpush (bpush (bpush (bpush k c) l2) r2) e) g) 0) z, bsize k + 1, 0,
        l', r', e, g, v)) := by
  subst hfd hff
  refine ⟨.eval lv' rv' fr.d fr.f (fr :: st), ⟨ha, ha41, rfl, hl, hr, he, hg, hB, ?_⟩, h, by simp [bpush]⟩
  exact hz.push hk hc (by omega) hl2 hr2 he hg hB (fun h2 => by omega)

theorem T_pp12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {a x : Name} {c : UInt64} (hI : Inj nms)
    (hz : StkA nms s k z.toNat st)
    (hl : LvIn nms s l.toNat (.param a)) (hr : LvIn nms s r.toNat (.param x))
    (hc : c = if (bget s (3 * l + 1) == bget s (3 * r + 1)) = true then (if d < 0 then 0 else 1) else 0) :
    Step12 nms k (.eval (.param a) (.param x) d (n + 1) st) (.inr (s, na, k, z, 1, l, r, e, f, c)) := by
  rw [rd_param hl hr (by omega) hI] at hc
  refine T_ret12 ha ha41 (decide (a = x) && decide (0 ≤ d)) ?_ hz (by simp [Level.leqCore, Level.rest])
  subst hc; by_cases h1 : a = x <;> by_cases h2 : d < 0 <;> simp [h1, h2, enc] <;> omega

/-- the `imax`/`imax` shortcut (`d ≥ 0`): two `y9` equality checks -/
theorem T_ii12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (hI : Inj nms) {a b x y : Level}
    (hl : LvIn nms s l.toNat (.imax a b)) (hr : LvIn nms s r.toNat (.imax x y)) (he : Dec e d) (hd : ¬ d < 0)
    (hg : (f - 1).toNat = n) (hB : d.natAbs + n < 2 ^ 62) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.eval (.imax a b) (.imax x y) d (n + 1) st)
      (if (y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1)) == 18446744073709551615) = true then
        .inl U
      else if (y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2)) == 18446744073709551615) = true then
        .inl U
      else if (y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1)) == 1) = true then
        (if (y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2)) == 1) = true then
          .inr (s, na, k, z, 1, l, r, e, f, 1)
        else .inr (s, na, k, z, 2, l, r, e, f - 1, v))
      else .inr (s, na, k, z, 2, l, r, e, f - 1, v)) := by
  have hs : s.length + 3 < 2 ^ 64 := by omega
  have hk0 : (bnew : Buf).length + 3 * 4294967296 < 2 ^ 64 := by simp [bnew]
  by_cases u1 : (y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1)) == 18446744073709551615) = true
  · simp only [u1, ↓reduceIte]; exact T_U12
  simp only [u1, Bool.false_eq_true, ↓reduceIte]
  by_cases u2 : (y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2)) == 18446744073709551615) = true
  · simp only [u2, ↓reduceIte]; exact T_U12
  simp only [u2, Bool.false_eq_true, ↓reduceIte]
  have e1 := y9_sound 4294967296 hs hk0 hI (rd_imax hl (by omega)).1 (rd_imax hr (by omega)).1
    (fun h => u1 (by simp [h, U]))
  have e2 := y9_sound 4294967296 hs hk0 hI (rd_imax hl (by omega)).2 (rd_imax hr (by omega)).2
    (fun h => u2 (by simp [h, U]))
  rw [e1, e2]
  have hI2 : Level.leqCore (n + 1) (.imax a b) (.imax x y) d = Level.imaxRules n (.imax a b) (.imax x y) d ∨
      (a = x ∧ b = y) := by
    by_cases h : a = x ∧ b = y
    · exact .inr h
    · left; simp only [Level.leqCore, Level.rest]; simp_all
  cases h1 : decide (a = x) <;> cases h2 : decide (b = y) <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine T_imx12 ha ha41 hl hr he hg hB hz ?_
    rcases hI2 with h | h; · exact h
    · exact absurd (decide_eq_true h.1) (by simp [h1])
  · refine T_imx12 ha ha41 hl hr he hg hB hz ?_
    rcases hI2 with h | h; · exact h
    · exact absurd (decide_eq_true h.1) (by simp [h1])
  · refine T_imx12 ha ha41 hl hr he hg hB hz ?_
    rcases hI2 with h | h; · exact h
    · exact absurd (decide_eq_true h.2) (by simp [h2])
  · simp only [decide_eq_true_iff] at h1 h2
    exact T_ret12 ha ha41 true rfl hz (by subst h1 h2; simp [Level.leqCore, Level.rest]; omega)

theorem T_and12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {a b : Level} {g : UInt64}
    (hk : k.length + 7 < 2 ^ 64) (hz : StkA nms s k z.toNat st)
    (hl : LvIn nms s l.toNat (.max a b)) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62) (hrv : ∀ x, rv ≠ .succ x) (hw : ¬(rv = .zero ∧ d < 0)) :
    Step12 nms k (.eval (.max a b) rv d (n + 1) st)
      (.inr (s, na, bpush (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) 0) z,
        bsize k + 1, 0, bget s (3 * l + 1), r, e, g, v)) := by
  refine T_push12 ha ha41 ⟨0, b, rv, d, n, default⟩ hk hz rfl (by simp) (rd_max hl (by omega)).2 hr rfl rfl
    (rd_max hl (by omega)).1 hr he hg hB ?_
  rw [← K12_and (fr := ⟨0, b, rv, d, n, default⟩) rfl]
  congr 1
  simp only [Level.leqCore]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false hw),
    rest_max _ _ _ _ _ hrv]

theorem T_or12 (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) {x y : Level} {g : UInt64}
    (hk : k.length + 7 < 2 ^ 64) (hz : StkA nms s k z.toNat st)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat (.max x y)) (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62) (hlv : (lv = .zero ∧ d < 0) ∨ ∃ a, lv = .param a) :
    Step12 nms k (.eval lv (.max x y) d (n + 1) st)
      (.inr (s, na, bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z,
        bsize k + 1, 0, l, bget s (3 * r + 1), e, g, v)) := by
  refine T_push12 ha ha41 ⟨1, lv, y, d, n, default⟩ hk hz rfl (by simp) hl (rd_max hr (by omega)).2 rfl rfl
    hl (rd_max hr (by omega)).1 he hg hB ?_
  rw [← K12_or (fr := ⟨1, lv, y, d, n, default⟩) rfl]
  congr 1
  rcases hlv with ⟨rfl, hd⟩ | ⟨a, rfl⟩
  · simp [Level.leqCore, rest_orZ, hd, show ¬ 0 ≤ d by omega]
  · simp [Level.leqCore, rest_orP]

end TE

-- `first` below: a simp argument used by some goals only is reported unused
set_option linter.unusedSimpArgs false in
attribute [local irreducible] Step12 in
theorem step_eval12 {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {lv rv : Level}
    {d : Int} {fn : Nat} {st : List Fr12} (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41)
    (hk : k.length + 7 < 2 ^ 64) (hI : Inj nms)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hf : f.toNat = fn)
    (hB : d.natAbs + fn < 2 ^ 62) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.eval lv rv d fn st) (S12 s na k z 0 l r e f v) := by
  by_cases f0 : f = 0
  · subst f0; simp (config := {etaStruct := .none}) [S12, Step12]
  obtain ⟨n, rfl⟩ : ∃ n, fn = n + 1 := ⟨fn - 1, by have : f.toNat ≠ 0 := fun h => f0 (UInt64.toNat_inj.mp (by simpa using h)); omega⟩
  have hg : (f - 1).toNat = n := by
    rw [UInt64.toNat_sub_of_le]; · simp; omega
    · rw [UInt64.le_iff_toNat_le]; simp; omega
  have hf0 : (f == 0) = false := by simpa using f0
  have ta := rd_tag hl (by omega)
  have tb := rd_tag hr (by omega)
  have hlt := dec_lt he
  cases lv <;> cases rv <;> by_cases hd : d < 0 <;>
    simp (config := {decide := true, etaStruct := .none}) only [S12, C12, hf0, ta, tb, tagOf, hlt, hd,
      ↓reduceIte]
  all_goals have hd' : 0 ≤ d ↔ ¬ d < 0 := by omega
  all_goals first
    | exact T_U12
    | exact T_U12'
    | (refine T_ret12 ha ha41 false rfl hz ?_; simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ret12 ha ha41 true rfl hz ?_; simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ev12 ha ha41 (rd_succ hl (by omega)) hr (dec_sub he (by omega)) hg (by omega) hz ?_
       simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ev12 ha ha41 hl (rd_succ hr (by omega)) (dec_add he (by omega)) hg (by omega) hz ?_
       simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_imx12 ha ha41 hl hr he hg (by omega) hz ?_
       simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_and12 ha ha41 hk hz hl hr he hg (by omega) (fun _ h => Level.noConfusion h) (by simp [hd]); done)
    | (refine T_or12 ha ha41 hk hz hl hr he hg (by omega) (by simp [hd]); done)
    | (refine T_pp12 ha ha41 hI hz hl hr (by simp [hd]); done)
    | (exact T_ii12 ha ha41 hI hl hr he hd hg (by omega) hz)


/-! ## Mode 2: `imaxRules` -/

theorem lv_node {nms : List Name} {s : Buf} {u : Nat} (hs : s.length = 3 * u) {T P Q : UInt64} {L1 L2 : Level}
    (h1 : LvIn nms s P.toNat L1) (h2 : LvIn nms s Q.toNat L2) :
    (T = 3 → LvIn nms (s ++ [T, P, Q]) u (.imax L1 L2)) ∧ (T = 2 → LvIn nms (s ++ [T, P, Q]) u (.max L1 L2)) := by
  obtain ⟨w0, w1, w2⟩ := w_new hs T P Q
  have c1 := LvIn.lt hs h1
  have c2 := LvIn.lt hs h2
  have m1 := h1.1.mono [T, P, Q] h1.2
  have m2 := h2.1.mono [T, P, Q] h2.2
  rw [← w1] at m1; rw [← w2] at m2
  constructor
  · intro hT; subst hT
    exact ⟨.imax (by rw [w0]; rfl) (by rw [w1]; exact c1) (by rw [w2]; exact c2) m1 m2, by simp; omega⟩
  · intro hT; subst hT
    exact ⟨.max (by rw [w0]; rfl) (by rw [w1]; exact c1) (by rw [w2]; exact c2) m1 m2, by simp; omega⟩

theorem push9 (s : Buf) (a b c d e f g h i : UInt64) :
    bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s a) b) c) d) e) f) g) h) i =
      s ++ [a, b, c] ++ [d, e, f] ++ [g, h, i] := by simp [bpush]

/-- the three nodes of a distribution rule: `max (imax L1 L2) (imax L3 L4)` at node `na + 2` -/
theorem dist_ok {nms : List Name} {s : Buf} {na P1 Q1 P2 Q2 : UInt64} {L1 L2 L3 L4 : Level}
    (ha : s.length = 3 * na.toNat) (h40 : s.length < 2 ^ 40)
    (h1 : LvIn nms s P1.toNat L1) (h2 : LvIn nms s Q1.toNat L2) (h3 : LvIn nms s P2.toNat L3)
    (h4 : LvIn nms s Q2.toNat L4) :
    (∃ t, bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) P1) Q1) 3) P2) Q2) 2) na) (na + 1) =
      s ++ t) ∧
    (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) P1) Q1) 3) P2) Q2) 2) na) (na + 1)).length =
      3 * (na + 3).toNat ∧
    (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) P1) Q1) 3) P2) Q2) 2) na) (na + 1)).length <
      2 ^ 41 ∧
    LvIn nms (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) P1) Q1) 3) P2) Q2) 2) na) (na + 1))
      (na + 2).toNat (.max (.imax L1 L2) (.imax L3 L4)) := by
  rw [push9]
  have e1 : (na + 1).toNat = na.toNat + 1 := by simp [UInt64.toNat_add]; omega
  have e2 : (na + 2).toNat = na.toNat + 2 := by simp [UInt64.toNat_add]; omega
  have e3 : (na + 3).toNat = na.toNat + 3 := by simp [UInt64.toNat_add]; omega
  have n1 := (lv_node (T := 3) ha h1 h2).1 rfl
  have hs1 : (s ++ [3, P1, Q1]).length = 3 * (na.toNat + 1) := by simp; omega
  have n2 := (lv_node (T := 3) hs1 (h3.mono _) (h4.mono _)).1 rfl
  have hs2 : (s ++ [3, P1, Q1] ++ [3, P2, Q2]).length = 3 * (na.toNat + 2) := by simp; omega
  have n1' : LvIn nms (s ++ [3, P1, Q1] ++ [3, P2, Q2]) na.toNat (.imax L1 L2) := n1.mono _
  rw [← e1] at n2
  have n3 := (lv_node (T := 2) hs2 n1' n2).2 rfl
  refine ⟨⟨[3, P1, Q1, 3, P2, Q2, 2, na, na + 1], by simp⟩, by simp; omega, by simp; omega, ?_⟩
  rw [e2]; exact n3

section TI
variable {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {lv rv : Level} {d : Int}
  {fn : Nat} {st : List Fr12}

theorem T_go12 {S' t : Buf} {na' l' r' : UInt64} {lv' rv' : Level} (hS : S' = s ++ t)
    (hlen : S'.length = 3 * na'.toNat) (h41 : S'.length < 2 ^ 41) (hl' : LvIn nms S' l'.toNat lv')
    (hr' : LvIn nms S' r'.toNat rv') (he : Dec e d) (hf : f.toNat = fn) (hB : d.natAbs + fn < 2 ^ 62)
    (hz : StkA nms s k z.toNat st) (sem : Level.imaxRules fn lv rv d = Level.leqCore fn lv' rv' d) :
    Step12 nms k (.imx lv rv d fn st) (.inr (S', na', k, z, 0, l', r', e, f, v)) :=
  ⟨.eval lv' rv' d fn st, ⟨hlen, h41, rfl, hl', hr', he, hf, hB, hS ▸ hz.monoS t⟩, by simp [Ans12, sem], by simp⟩

theorem T_s13 {S' t : Buf} {na' x : UInt64} {L : Level} (Fc : Buf → UInt64 → UInt64 → UInt64 ⊕ St12)
    (hS : S' = s ++ t) (hlen : S'.length = 3 * na'.toNat) (h41 : S'.length < 2 ^ 41) (hx : LvIn nms S' x.toNat L)
    (hF : ∀ t' s1 n1 x0, s1 = s ++ t' → s1.length = 3 * n1.toNat → s1.length < 2 ^ 41 →
      LvIn nms s1 x0.toNat (Level.simplify L) → Step12 nms k σ (Fc s1 n1 x0)) :
    Step12 nms k σ (match s13 S' na' x with
      | (s1, q1) => match q1 with
        | (n1, x0) => if x0 == 18446744073709551615 then .inl U else Fc s1 n1 x0) := by
  rcases h1 : s13 S' na' x with ⟨s1, n1, x0⟩
  by_cases u1 : (x0 == 18446744073709551615) = true
  · simp only [u1, ↓reduceIte]; exact T_U12
  simp only [u1, Bool.false_eq_true, ↓reduceIte]
  have x0U : x0 ≠ U := fun e => u1 (by simp [e, U])
  obtain ⟨⟨t1, rfl⟩, hl1, h41', hx0⟩ := s13_ok hlen (by omega) hx h1 x0U
  exact hF (t ++ t1) _ n1 x0 (by simp [hS]) hl1 h41' hx0

/-- `byCases`: substitute `p := zero` on both sides, push a BYCASES frame -/
theorem T_bc12 (hI : Inj nms) (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (hk : k.length + 7 < 2 ^ 64)
    {h : UInt64} {pn : Name} (hp : nms[h.toNat]? = some pn)
    (sem : Level.imaxRules fn lv rv d = Level.byCases fn pn lv rv d)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hf : f.toNat = fn)
    (hB : d.natAbs + fn < 2 ^ 62) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.imx lv rv d fn st) (match s11 s na l h 0 with
      | (s1, q1) => match q1 with
        | (n1, x0) => if x0 == 18446744073709551615 then .inl U else
          match s11 s1 n1 r h 0 with
          | (s2, q2) => match q2 with
            | (n2, y0) => if y0 == 18446744073709551615 then .inl U else
              .inr (s2, n2, bpush (bpush (bpush (bpush (bpush (bpush (bpush k 2) l) r) e) f) h) z, bsize k + 1, 0,
                x0, y0, e, f, v)) := by
  refine two_s11 hI hp (.inl rfl) ha ha41 hl hr
    (fun s2 n2 x0 y0 => .inr (s2, n2, bpush (bpush (bpush (bpush (bpush (bpush (bpush k 2) l) r) e) f) h) z,
      bsize k + 1, 0, x0, y0, e, f, v)) ?_
  intro t s2 n2 x0 y0 hs2 hl2 h41 hx0 hy0
  have v0 : vOf 0 pn = .zero := by simp [vOf]
  rw [v0] at hx0 hy0
  refine ⟨.eval _ _ d fn (⟨2, lv, rv, d, fn, pn⟩ :: st), ⟨hl2, h41, rfl, hx0, hy0, he, hf, hB, ?_⟩, ?_, by simp [bpush]⟩
  · subst hs2
    exact (hz.monoS t).push hk (fr := ⟨2, lv, rv, d, fn, pn⟩) rfl (by simp) (hl.mono t) (hr.mono t) he hf hB
      (fun _ => hp)
  · simp only [Ans12, sem, K12_bc]

end TI

theorem rd_pid {nms : List Name} {s : Buf} {x : UInt64} {pn : Name} (hx : LvIn nms s x.toNat (.param pn))
    (hs : s.length < 2 ^ 64) (hN : nms.length < 2 ^ 64 - 1) :
    nms[(bget s (3 * x + 1)).toNat]? = some pn ∧ (bget s (3 * x + 1) == 18446744073709551615) = false := by
  have e1 := rd_w (d := s) (x := x) 1 (by omega) hx.2 hs
  simp only [UInt64.reduceOfNat] at e1
  cases hx.1 with
  | param _ hn =>
    rw [← e1] at hn
    refine ⟨hn, ?_⟩
    have := (List.getElem?_eq_some_iff.mp hn).1
    simp only [beq_eq_false_iff_ne]
    intro h; rw [h] at this; simp at this; omega


theorem T_guard {nms : List Name} {s k : Buf} {σ : Sem12} {X : UInt64 ⊕ St12} (hs : s.length < 2 ^ 64)
    (h : s.length < 2 ^ 40 → Step12 nms k σ X) :
    Step12 nms k σ (if bsize s < 1099511627776 then X else .inl U) := by
  by_cases g : bsize s < 1099511627776
  · simp only [g, ↓reduceIte]; exact h (bsize_lt hs g)
  · simp only [g, ↓reduceIte]; exact T_U12


theorem T_d6 {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {lv x j k' : Level}
    {d : Int} {fn : Nat} {st : List Fr12} (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat (.imax x (.max j k'))) (hP : Plain lv)
    (he : Dec e d) (hf : f.toNat = fn) (hB : d.natAbs + fn < 2 ^ 62) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.imx lv (.imax x (.max j k')) d fn st) (if bsize s < 1099511627776 then
      (match s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * r + 1))) (bget s (3 * bget s (3 * r + 2) + 1))) 3) (bget s (3 * r + 1)))
                (bget s (3 * bget s (3 * r + 2) + 2))) 2) na) (na + 1)) (na + 3) (na + 2) with
        | (s1, q1) => match q1 with
          | (n1, x0) => if x0 == 18446744073709551615 then .inl U else .inr (s1, n1, k, z, 0, l, x0, e, f, v))
      else .inl U) := by
  have hs : s.length < 2 ^ 64 := by omega
  refine T_guard hs (fun h40 => ?_)
  have i1 := rd_imax hr hs
  have i2 := rd_max i1.2 hs
  obtain ⟨⟨t, ht⟩, hlen, h41, hN'⟩ := dist_ok ha h40 i1.1 i2.1 i1.1 i2.2
  refine T_s13 (fun s1 n1 x0 => .inr (s1, n1, k, z, 0, l, x0, e, f, v)) ht hlen h41 hN' ?_
  intro t' s1 n1 x0 hs1 hl1 h41' hx0
  exact T_go12 hs1 hl1 h41' (by rw [hs1]; exact hl.mono t') hx0 he hf hB hz (imR_6 hP)

set_option linter.unusedSimpArgs false in
attribute [local irreducible] Step12 in
theorem step_imx12 {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z l r e f v : UInt64} {lv rv : Level}
    {d : Int} {fn : Nat} {st : List Fr12} (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41)
    (hk : k.length + 7 < 2 ^ 64) (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hf : f.toNat = fn)
    (hB : d.natAbs + fn < 2 ^ 62) (hz : StkA nms s k z.toNat st) :
    Step12 nms k (.imx lv rv d fn st) (S12 s na k z 2 l r e f v) := by
  have hs : s.length < 2 ^ 64 := by omega
  have ta := rd_tag hl hs
  have tb := rd_tag hr hs
  have tx : ∀ a b, lv = .imax a b → bget s (3 * bget s (3 * l + 2)) = tagOf b := by
    rintro a b rfl; exact rd_tag (rd_imax hl hs).2 hs
  have ty : ∀ a b, rv = .imax a b → bget s (3 * bget s (3 * r + 2)) = tagOf b := by
    rintro a b rfl; exact rd_tag (rd_imax hr hs).2 hs
  have px : ∀ a pn, lv = .imax a (.param pn) → (bget s (3 * bget s (3 * l + 2) + 1) == 18446744073709551615) = false := by
    rintro a pn rfl; exact (rd_pid (rd_imax hl hs).2 hs hN).2
  have py : ∀ a pn, rv = .imax a (.param pn) → (bget s (3 * bget s (3 * r + 2) + 1) == 18446744073709551615) = false := by
    rintro a pn rfl; exact (rd_pid (rd_imax hr hs).2 hs hN).2
  rcases lv with _ | _ | _ | ⟨a, _ | _ | _ | _ | _⟩ | _ <;>
  rcases rv with _ | _ | _ | ⟨c, _ | _ | _ | _ | _⟩ | _
  all_goals first | have tx' := tx _ _ rfl | have tx' : True := trivial
  all_goals first | have ty' := ty _ _ rfl | have ty' : True := trivial
  all_goals first | have px' := px _ _ rfl | have px' : True := trivial
  all_goals first | have py' := py _ _ rfl | have py' : True := trivial
  all_goals simp (config := {decide := true, etaStruct := .none}) only [S12, C12, ta, tb, tx', ty', px', py', tagOf,
    ↓reduceIte, ite_self]
  all_goals first
    | exact T_U12
    | exact T_U12'
    | (exact T_bc12 hI ha ha41 hk (rd_pid (rd_imax hl hs).2 hs hN).1 (imR_l rfl) hl hr he hf hB hz)
    | (exact T_bc12 hI ha ha41 hk (rd_pid (rd_imax hr hs).2 hs hN).1 (imR_r rfl rfl) hl hr he hf hB hz)
    | (refine T_guard hs (fun h40 => ?_)
       have i1 := rd_imax hl hs
       have i2 := rd_imax i1.2 hs
       obtain ⟨⟨t, ht⟩, hlen, h41, hN'⟩ := dist_ok ha h40 i1.1 i2.2 i2.1 i2.2
       exact T_go12 ht hlen h41 hN' (by rw [ht]; exact hr.mono t) he hf hB hz (imR_3 rfl))
    | (refine T_guard hs (fun h40 => ?_)
       have i1 := rd_imax hl hs
       have i2 := rd_max i1.2 hs
       obtain ⟨⟨t, ht⟩, hlen, h41, hN'⟩ := dist_ok ha h40 i1.1 i2.1 i1.1 i2.2
       refine T_s13 (fun s1 n1 x0 => .inr (s1, n1, k, z, 0, x0, r, e, f, v)) ht hlen h41 hN' ?_
       intro t' s1 n1 x0 hs1 hl1 h41' hx0
       exact T_go12 hs1 hl1 h41' hx0 (by rw [hs1]; exact hr.mono t') he hf hB hz (imR_4 rfl))
    | (refine T_guard hs (fun h40 => ?_)
       have i1 := rd_imax hr hs
       have i2 := rd_imax i1.2 hs
       obtain ⟨⟨t, ht⟩, hlen, h41, hN'⟩ := dist_ok ha h40 i1.1 i2.2 i2.1 i2.2
       exact T_go12 ht hlen h41 (by rw [ht]; exact hl.mono t) hN' he hf hB hz (imR_5 trivial))
    | (exact T_d6 ha ha41 hl hr trivial he hf hB hz)


theorem step12 {nms : List Name} {s : Buf} {na : UInt64} {k : Buf} {z m l r e f v : UInt64} {σ : Sem12}
    (hk : k.length + 7 < 2 ^ 64) (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1)
    (h : R12 nms (s, na, k, z, m, l, r, e, f, v) σ) :
    Step12 nms k σ (S12 s na k z m l r e f v) := by
  obtain ⟨ha, ha41, h⟩ := h
  cases σ with
  | eval lv rv d fn st =>
    obtain ⟨rfl, hl, hr, he, hf, hB, hz⟩ := h
    exact step_eval12 ha ha41 hk hI hl hr he hf hB hz
  | imx lv rv d fn st =>
    obtain ⟨rfl, hl, hr, he, hf, hB, hz⟩ := h
    exact step_imx12 ha ha41 hk hI hN hl hr he hf hB hz
  | ret b st =>
    obtain ⟨rfl, hv, hz⟩ := h
    exact step_ret12 hI ha ha41 hk hv hz

theorem y12_run {nms : List Name} (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1) :
    ∀ n (s : Buf) (na : UInt64) (k : Buf) (z m l r e f v : UInt64) (σ : Sem12),
      R12 nms (s, na, k, z, m, l, r, e, f, v) σ → k.length + 7 * n < 2 ^ 64 →
      y12 n s na k z m l r e f v ≠ U → Ans12 σ = some (y12 n s na k z m l r e f v == 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | succ n ih =>
    intro s na k z m l r e f v σ hR hk hU
    have hS := step12 (by omega) hI hN hR
    rw [y12_succ] at hU ⊢
    revert hS hU
    cases S12 s na k z m l r e f v with
    | inl x => intro hU hS; exact hS hU
    | inr q =>
      obtain ⟨s', na', k', z', m', l', r', e', f', v'⟩ := q
      rintro hU ⟨σ', hR', hA, hlen⟩
      rw [← hA]
      exact ih s' na' k' z' m' l' r' e' f' v' σ' hR' (by simp at hlen; omega) hU

/-- **`y12` refines con-leche's full `Level.leqCore`** (all arms, `imax` included; partial refinement). Started on
the task `(i, j, d, f)` over an arena `s` of `na` nodes with an empty stack, any answer other than `U` is
con-leche's verdict. -/
theorem y12_sound {nms : List Name} {s k : Buf} {na i j e f : UInt64} {l r : Level} {d : Int} (n : Nat)
    (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (hk : k.length + 7 * n < 2 ^ 64)
    (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1)
    (hl : LvIn nms s i.toNat l) (hr : LvIn nms s j.toNat r) (he : (e.toNat : Int) = d + 2 ^ 63)
    (hB : d.natAbs + f.toNat < 2 ^ 62) (hU : y12 n s na k 0 0 i j e f 0 ≠ U) :
    Level.leqCore f.toNat l r d = some (y12 n s na k 0 0 i j e f 0 == 1) :=
  y12_run hI hN n s na k 0 0 i j e f 0 (.eval l r d f.toNat []) ⟨ha, ha41, rfl, hl, hr, he, rfl, hB, .nil⟩ hk hU

end Depfree
