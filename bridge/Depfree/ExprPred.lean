import Depfree.ExprILP

/-! DEPFREE M2, slice 4: the bottom-up predicates, by tabulation over the mixed level/expr arena (`tab` pattern).

One result word per node, children before parents, so each loop is `Depfree.tab` with step `cNN`:
* `z26`/`c26` `Expr.bvarBound` (= the `bvarB` field). Exact below `2^40`; a value `≥ 2^40` means undetermined.
* `z27`/`c27` `Expr.fvarRange` (= the `fvarB` field). Same convention.
* `z28`/`c28` `Expr.hasLevelParam` (= the `hasLP` field), also `Level.hasParam`, level lists, PropWhen. 1/0, exact.
* `z29`/`c29` `Expr.allLevelParamsDefined params` (params = the name ids `q`), also levels, level lists, PropWhen.
  1/0, or 2 = undetermined (the membership search `y2` ran out of fuel).
* `z30`/`c30` `wsI`, the `d`-independent half of `Expr.wscopedB` (`wscopedB d e = (fvarRange e ≤ d && wsI e)`,
  `wscopedB_eq`). Reads the `fvarRange` table `r`. 1/0, or 2 = undetermined.
A loop may start from a nonempty table (`o` = the results of the first `o.length` nodes, `p = 3·o.length`), so the
tables extend incrementally as the arena grows. -/

set_option linter.unusedVariables false

-- nk:begin
def m26 (a b : UInt64) : UInt64 := if a < b then b else a

def d26 (b : UInt64) : UInt64 := if b == 0 then 0 else if b < 1099511627776 then b - 1 else b

def c26 (s o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p;
  if t == 5 then (if bget s (p + 1) < 1099511627775 then bget s (p + 1) + 1 else 1099511627776)
  else if t == 11 then m26 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 12 then m26 (bget o (bget s (p + 1))) (d26 (bget o (bget s (3 * bget s (p + 2) + 1))))
  else if t == 13 then m26 (bget o (bget s (p + 1))) (d26 (bget o (bget s (3 * bget s (p + 2) + 1))))
  else if t == 14 then
    m26 (m26 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (d26 (bget o (bget s (3 * bget s (p + 2) + 2))))
  else if t == 18 then bget o (bget s (p + 1))
  else 0

def z26 : Nat → Buf → Buf → UInt64 → Buf
  | 0, s, o, p => o
  | n + 1, s, o, p => if p < bsize s then z26 n s (bpush o (c26 s o p)) (p + 3) else o

def c27 (s o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p;
  if t == 6 then (if bget s (p + 1) < 1099511627775 then bget s (p + 1) + 1 else 1099511627776)
  else if t == 11 then m26 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 12 then m26 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1)))
  else if t == 13 then m26 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1)))
  else if t == 14 then
    m26 (m26 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 18 then bget o (bget s (p + 1))
  else 0

def z27 : Nat → Buf → Buf → UInt64 → Buf
  | 0, s, o, p => o
  | n + 1, s, o, p => if p < bsize s then z27 n s (bpush o (c27 s o p)) (p + 3) else o

def o28 (a b : UInt64) : UInt64 := if a == 1 then 1 else b

def c28 (s o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p;
  if t == 1 then bget o (bget s (p + 1))
  else if t == 2 then o28 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 3 then o28 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 4 then 1
  else if t == 10 then o28 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 21 then 1
  else if t == 6 then bget o (bget s (p + 2))
  else if t == 7 then bget o (bget s (p + 1))
  else if t == 8 then bget o (bget s (p + 2))
  else if t == 11 then o28 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 12 then
    o28 (o28 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 13 then
    o28 (o28 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 14 then
    o28 (o28 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 18 then bget o (bget s (p + 1))
  else 0

def z28 : Nat → Buf → Buf → UInt64 → Buf
  | 0, s, o, p => o
  | n + 1, s, o, p => if p < bsize s then z28 n s (bpush o (c28 s o p)) (p + 3) else o

def a29 (c d : UInt64) : UInt64 := if c == 0 then 0 else if d == 0 then 0 else if c == 2 then 2 else d

def c29 (s q o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p;
  if t == 1 then bget o (bget s (p + 1))
  else if t == 2 then a29 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 3 then a29 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 4 then y2 4294967296 q (bget s (p + 1)) 0
  else if t == 10 then a29 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 21 then a29 (y2 4294967296 q (bget s (p + 1)) 0) (bget o (bget s (p + 2)))
  else if t == 6 then bget o (bget s (p + 2))
  else if t == 7 then bget o (bget s (p + 1))
  else if t == 8 then bget o (bget s (p + 2))
  else if t == 11 then a29 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 12 then
    a29 (a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 13 then
    a29 (a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 14 then
    a29 (a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 18 then bget o (bget s (p + 1))
  else 1

def z29 : Nat → Buf → Buf → Buf → UInt64 → Buf
  | 0, s, q, o, p => o
  | n + 1, s, q, o, p => if p < bsize s then z29 n s q (bpush o (c29 s q o p)) (p + 3) else o

def c30 (s r o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p;
  if t == 6 then
    (if bget r (bget s (p + 2)) < 1099511627776 then
      (if bget s (p + 1) < bget r (bget s (p + 2)) then 0 else bget o (bget s (p + 2)))
    else 2)
  else if t == 11 then a29 (bget o (bget s (p + 1))) (bget o (bget s (p + 2)))
  else if t == 12 then a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1)))
  else if t == 13 then a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1)))
  else if t == 14 then
    a29 (a29 (bget o (bget s (p + 1))) (bget o (bget s (3 * bget s (p + 2) + 1))))
      (bget o (bget s (3 * bget s (p + 2) + 2)))
  else if t == 18 then bget o (bget s (p + 1))
  else 1

def z30 : Nat → Buf → Buf → Buf → UInt64 → Buf
  | 0, s, r, o, p => o
  | n + 1, s, r, o, p => if p < bsize s then z30 n s r (bpush o (c30 s r o p)) (p + 3) else o
-- nk:end

namespace Depfree
open ConLeche

/-- the `d`-independent half of `Expr.wscopedB`: every `fvar` annotation is scoped below its own index -/
def wsI : Expr → Bool
  | .fvar idx ty => decide (ty.fvarRange ≤ idx) && wsI ty
  | .app f a => wsI f && wsI a
  | .lam ty b _ | .forallE ty b _ => wsI ty && wsI b
  | .letE ty v b => wsI ty && wsI v && wsI b
  | .proj _ _ e => wsI e
  | _ => true

theorem wscopedB_eq : ∀ (e : Expr) (d : Nat), e.wscopedB d = (decide (e.fvarRange ≤ d) && wsI e) := by
  intro e
  induction e with
  | bvar => intro d; simp [Expr.wscopedB, Expr.fvarRange, wsI]
  | sort => intro d; simp [Expr.wscopedB, Expr.fvarRange, wsI]
  | const => intro d; simp [Expr.wscopedB, Expr.fvarRange, wsI]
  | lit => intro d; simp [Expr.wscopedB, Expr.fvarRange, wsI]
  | fvar i ty ih =>
    intro d; rw [Expr.wscopedB, ih]; simp only [Expr.fvarRange, wsI]
    rw [show decide (i < d) = decide (i + 1 ≤ d) from by simp [Nat.lt_iff_add_one_le]]; rfl
  | app f a ihf iha =>
    intro d; rw [Expr.wscopedB, ihf, iha]; simp only [Expr.fvarRange, wsI, Nat.max_le]
    cases wsI f <;> cases wsI a <;> simp
  | lam ty b m iht ihb =>
    intro d; rw [Expr.wscopedB, iht, ihb]; simp only [Expr.fvarRange, wsI, Nat.max_le]
    cases wsI ty <;> cases wsI b <;> simp
  | forallE ty b m iht ihb =>
    intro d; rw [Expr.wscopedB, iht, ihb]; simp only [Expr.fvarRange, wsI, Nat.max_le]
    cases wsI ty <;> cases wsI b <;> simp
  | letE ty v b iht ihv ihb =>
    intro d; rw [Expr.wscopedB, iht, ihv, ihb]; simp only [Expr.fvarRange, wsI, Nat.max_le]
    cases wsI ty <;> cases wsI v <;> cases wsI b <;> simp
  | proj s i e ih => intro d; rw [Expr.wscopedB, ih]; rfl

end Depfree
