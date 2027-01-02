/- Nano/Parser/ParInduct: ONE induction principle for the reference grammar's 8 mutual functions
(`pExpr pBin pLoop pApp pCallDef pArgs pAtom pTup` of ParSpec).

A property of the parser is given as one MOTIVE per function (a relation between the function's arguments and its
successful result) and one OBLIGATION per equation clause of the grammar, stated on the sub-results: the clause's
sub-calls (as equations, at the fuel of the recursive calls), its side conditions, and the motives of the sub-results.
The fuel induction, the base cases, the `unfold` / `split` / `Option.bind` / `Option.map` plumbing are proven here, once.

* `ExprCl … TupCl`: the obligations, one structure per function, one field per clause;
* `pExpr_step … pTup_step`: fuel `f` → fuel `f + 1` for one function, given its clauses;
* `p_induct`: the 8-way fuel induction from the clauses; `pLoop_induct`: the same for the operator loop alone.

Motives take the fuel first (`Nat → MotE`): a clause shows the motive at `f + 1` from the motives of its sub-results
at `f`, so a motive may speak of ANOTHER parse at the same fuel (ParSpecTail: the parse with the tail flag flipped).
Such a property evaluates the other parse on the clause's tokens (`simp only [pExpr, hw, hs, …]`); for the clauses that
are fall-throughs (`ExprCl.bin`, `AppCl.atom`, `AppCl.call`: taken for the tokens no earlier clause matches) the clause
gives the equation itself (`hft`).  A property that ignores the fuel writes `fun _ cx … => …`.

How a property is written: `refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor` gives one goal
per clause, tagged `E.let_ … U.more` (function letter, clause name; `C` for `pCallDef`'s one clause).  A default tactic
(`all_goals first | … | skip`) closes the clauses that need no argument of their own for this property (pass-throughs:
the result is a sub-result's; clauses nothing is asked of; …); the others are `case E.ite => …`.

A new grammar clause = one new field here (and its line in the step proof).  Each property then either closes the new
goal by its default, or stops with `unsolved goals case T.<name>` and needs exactly that clause's own argument.
Users: SelfOKP, MainTyP, ParSerLen, ParSpecTail, ParSpecLen, NoContZ.
* `NdCl`, `nd_all`, `pExpr_nd`: the instance for a node predicate `P : Nd → Prop` closed under the constructors the
  parser uses (users: OwnWF `NdAr`, DBPar `PAr`): a new clause that builds its node from these constructors needs no
  edit in those users. -/
import Nano.Parser.ParSpec
namespace ParSpec

/-! ## motives: arguments, then the components of the result -/
abbrev MotE : Type := Cx → Bool → List Tok → Nat → Nd → Ty → List Tok → Nat → Prop
abbrev MotB : Type := Cx → Bool → Nat → List Tok → Nat → Nd → Ty → List Tok → Nat → Prop
abbrev MotL : Type := Cx → Nat → Nd → Ty → List Tok → Nat → Nd → Ty → List Tok → Nat → Prop
abbrev MotC : Type := Cx → List Nat → List Tok → Nat → Nd → Ty → List Tok → Nat → Prop
abbrev MotG : Type := Cx → List Ps → List Tok → Nat → List (Nd × Ty) → List Tok → Nat → Prop
abbrev MotU : Type := Cx → List Tok → Nat → Nd → Sh → List Tok → Nat → Prop

/-- "the motive holds of every successful call at fuel `f`", per function -/
abbrev HE (ME : Nat → MotE) (f : Nat) : Prop :=
  ∀ cx tl ts nx e ty r nx', pExpr f cx tl ts nx = some (e, ty, r, nx') → ME f cx tl ts nx e ty r nx'
abbrev HB (MB : Nat → MotB) (f : Nat) : Prop :=
  ∀ cx tl minp ts nx e ty r nx', pBin f cx tl minp ts nx = some (e, ty, r, nx') → MB f cx tl minp ts nx e ty r nx'
abbrev HL (ML : Nat → MotL) (f : Nat) : Prop :=
  ∀ cx minp a ta ts nx e ty r nx', pLoop f cx minp a ta ts nx = some (e, ty, r, nx') → ML f cx minp a ta ts nx e ty r nx'
abbrev HA (MA : Nat → MotE) (f : Nat) : Prop :=
  ∀ cx tl ts nx e ty r nx', pApp f cx tl ts nx = some (e, ty, r, nx') → MA f cx tl ts nx e ty r nx'
abbrev HC (MC : Nat → MotC) (f : Nat) : Prop :=
  ∀ cx n ts nx e ty r nx', pCallDef f cx n ts nx = some (e, ty, r, nx') → MC f cx n ts nx e ty r nx'
abbrev HG (MG : Nat → MotG) (f : Nat) : Prop :=
  ∀ cx ps ts nx as r nx', pArgs f cx ps ts nx = some (as, r, nx') → MG f cx ps ts nx as r nx'
abbrev HT (MT : Nat → MotE) (f : Nat) : Prop :=
  ∀ cx tl ts nx e ty r nx', pAtom f cx tl ts nx = some (e, ty, r, nx') → MT f cx tl ts nx e ty r nx'
abbrev HU (MU : Nat → MotU) (f : Nat) : Prop :=
  ∀ cx ts nx e sh r nx', pTup f cx ts nx = some (e, sh, r, nx') → MU f cx ts nx e sh r nx'

/-! ## the obligations, one field per clause (`f` = the fuel of the sub-calls) -/
-- the hypotheses of a clause are named (documentation, named arguments); the linter would flag each name as unused
set_option linter.unusedVariables false

/-- `pExpr`: `let x := w; b`, `let (x, y) := w; b`, `if a (==|<) b then t else e`, or a binary expression.
`hft` (here and in `AppCl`): the clause is a fall-through, taken for the tokens no earlier clause matches, whatever the
tail flag: the function is the next one on these tokens -/
structure ExprCl (ME : Nat → MotE) (MB : Nat → MotB) (f : Nat) : Prop where
  let_ : ∀ (cx : Cx) (tl : Bool) (x : List Nat) (r : List Tok) (nx : Nat) (w : Nd) (tw : Ty) (r2 : List Tok) (nx1 : Nat)
      (s : Sh) (b : Nd) (tb : Ty) (r3 : List Tok) (nx3 : Nat)
      (hw : pExpr f cx false r nx = some (w, tw, .k 13 :: r2, nx1)) (hs : tyLet tw = some s)
      (hb : pExpr f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width) = some (b, tb, r3, nx3)) (hni : tb ≠ .inp),
    ME f cx false r nx w tw (.k 13 :: r2) nx1 →
    ME f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width) b tb r3 nx3 →
    ME (f + 1) cx tl (.k 2 :: .id x :: .k 9 :: r) nx (.letE nx1 s.width w b) tb r3 nx3
  letp : ∀ (cx : Cx) (tl : Bool) (x y : List Nat) (r : List Tok) (nx : Nat) (w : Nd) (tw : Ty) (r2 : List Tok) (nx1 : Nat)
      (l rr : Sh) (b : Nd) (tb : Ty) (r3 : List Tok) (nx3 : Nat)
      (hw : pExpr f cx false r nx = some (w, tw, .k 13 :: r2, nx1)) (hs : tyShape tw = some (.p l rr))
      (hb : pExpr f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2
        (nx1 + l.width + rr.width) = some (b, tb, r3, nx3)) (hni : tb ≠ .inp),
    ME f cx false r nx w tw (.k 13 :: r2) nx1 →
    ME f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2 (nx1 + l.width + rr.width) b tb r3 nx3 →
    ME (f + 1) cx tl (.k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) nx (.letE nx1 (l.width + rr.width) w b) tb r3 nx3
  ite : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (c : Nat) (r2 : List Tok) (nx1 : Nat)
      (b : Nd) (tb : Ty) (r4 : List Tok) (nx2 : Nat) (t : Nd) (tt : Ty) (r6 : List Tok) (nx3 : Nat)
      (e : Nd) (te : Ty) (r7 : List Tok) (nx4 : Nat) (ty : Ty)
      (ha : pBin f cx false 0 r nx = some (a, ta, .k c :: r2, nx1)) (hua : isNum ta = true) (hc : (c = 23) ∨ (c = 20) ∨ (c = 60))
      (hb : pBin f cx false 0 r2 nx1 = some (b, tb, .k 33 :: r4, nx2)) (hub : isNum tb = true) (hj : (ta.join tb).isSome = true)
      (ht : pExpr f cx tl r4 nx2 = some (t, tt, .k 34 :: r6, nx3)) (he : pExpr f cx tl r6 nx3 = some (e, te, r7, nx4))
      (hj : tt.join te = some ty),
    MB f cx false 0 r nx a ta (.k c :: r2) nx1 → MB f cx false 0 r2 nx1 b tb (.k 33 :: r4) nx2 →
    ME f cx tl r4 nx2 t tt (.k 34 :: r6) nx3 → ME f cx tl r6 nx3 e te r7 nx4 →
    ME (f + 1) cx tl (.k 32 :: r) nx (.ite (if c = 23 then 1 else if c = 20 then 2 else 4) a b t e) ty r7 nx4
  bin : ∀ (cx : Cx) (tl : Bool) (ts : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r : List Tok) (nx' : Nat)
      (hb : pBin f cx tl 0 ts nx = some (e, ty, r, nx'))
      (hft : ∀ (tl' : Bool), pExpr (f + 1) cx tl' ts nx = pBin f cx tl' 0 ts nx),
    MB f cx tl 0 ts nx e ty r nx' → ME (f + 1) cx tl ts nx e ty r nx'

/-- `pBin`: the first operand, then the operator loop.  `op`: in tail position with an operator following, the operand
is parsed again as a non-tail one; `one`: every other case -/
structure BinCl (MB : Nat → MotB) (MA : Nat → MotE) (ML : Nat → MotL) (f : Nat) : Prop where
  op : ∀ (cx : Cx) (minp : Nat) (ts : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (t : Nat) (r0 : List Tok) (nx1 : Nat)
      (a' : Nd) (ta' : Ty) (r' : List Tok) (nx2 : Nat) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (ha : pApp f cx true ts nx = some (a, ta, .k t :: r0, nx1)) (hop : (opInfo t).isSome = true)
      (ha' : pApp f cx false ts nx = some (a', ta', r', nx2)) (hl : pLoop f cx minp a' ta' r' nx2 = some (e, ty, rr, nxr)),
    MA f cx true ts nx a ta (.k t :: r0) nx1 → MA f cx false ts nx a' ta' r' nx2 → ML f cx minp a' ta' r' nx2 e ty rr nxr →
    MB (f + 1) cx true minp ts nx e ty rr nxr
  one : ∀ (cx : Cx) (tl : Bool) (minp : Nat) (ts : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat)
      (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (ha : pApp f cx tl ts nx = some (a, ta, r1, nx1))
      (hno : ∀ (t : Nat) (r0 : List Tok), tl = true → r1 = .k t :: r0 → (opInfo t).isSome = false)
      (hl : pLoop f cx minp a ta r1 nx1 = some (e, ty, rr, nxr)),
    MA f cx tl ts nx a ta r1 nx1 → ML f cx minp a ta r1 nx1 e ty rr nxr → MB (f + 1) cx tl minp ts nx e ty rr nxr

/-- the two forms of an operator between Nats: `+ - *` a prim of two arguments, `/ %` the operator in a pair with one field -/
theorem natNd_cases {op : Nat} {a b c : Nd} (h : natNd op a b = some c) :
    (((op = 1) ∨ (op = 2) ∨ (op = 3)) ∧ (c = .prim (10 + op) [a, b])) ∨ (((op = 9) ∨ (op = 10)) ∧ (c = .pair [.bin op a b])) := by
  unfold natNd at h
  split at h
  · rename_i e; subst e; cases h; exact .inl ⟨.inl rfl, rfl⟩
  · split at h
    · rename_i e; subst e; cases h; exact .inl ⟨.inr (.inl rfl), rfl⟩
    · split at h
      · rename_i e; subst e; cases h; exact .inl ⟨.inr (.inr rfl), rfl⟩
      · split at h
        · rename_i e; cases h; exact .inr ⟨e, rfl⟩
        · cases h

/-- `pLoop`: stop (no operator, or one that binds less than `minp`), or an operator and its right operand -/
structure LoopCl (ML : Nat → MotL) (MB : Nat → MotB) (f : Nat) : Prop where
  ret : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (ts : List Tok) (nx : Nat), ML (f + 1) cx minp a ta ts nx a ta ts nx
  bin : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (tb : Ty)
      (r' : List Tok) (nx2 : Nat) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hu : isU ta = true)
      (hb : pBin f cx false (p + 1) r nx = some (b, tb, r', nx2)) (hub : isU tb = true)
      (hl : pLoop f cx minp (.bin op a b) (.s .uw) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b tb r' nx2 → ML f cx minp (.bin op a b) (.s .uw) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: r) nx e ty rr nxr
  /-- an operator between two Nats: the node is `natNd` (`natNd_cases`) -/
  nat : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (tb : Ty)
      (r' : List Tok) (nx2 : Nat) (c e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hu : isNum ta = true)
      (hb : pBin f cx false (p + 1) r nx = some (b, tb, r', nx2)) (hub : isNum tb = true) (hj : ta.join tb = some (.s .nt))
      (hc : natNd op a b = some c)
      (hl : pLoop f cx minp c (.s .nt) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b tb r' nx2 → ML f cx minp c (.s .nt) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: r) nx e ty rr nxr
  /-- on two bytes or two `UInt32` -/
  bin8 : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (tb : Ty)
      (r' : List Tok) (nx2 : Nat) (w : Sh) (m k : UInt64) (hw : (w = .b8 ∧ m = 7 ∧ k = 255) ∨ (w = .w32 ∧ m = 31 ∧ k = 4294967295)) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hj : ta.join tb = some (.s w))
      (hb : pBin f cx false (p + 1) r nx = some (b, tb, r', nx2))
      (hl : pLoop f cx minp (byteOp m k op a b) (.s w) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b tb r' nx2 → ML f cx minp (byteOp m k op a b) (.s w) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: r) nx e ty rr nxr

/-- `pApp`: a conversion (`mark`), a prim application, an atom, a tail self-call (CONTINUE), a non-tail self-call (G5), a call of an earlier def -/
structure AppCl (MA : Nat → MotE) (MG : Nat → MotG) (MT : Nat → MotE) (MC : Nat → MotC) (f : Nat) : Prop where
  mark : ∀ (cx : Cx) (tl : Bool) (t : Nat) (r : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat) (e : Nd) (ty : Ty)
      (ht : 128 < t ∧ t < 134) (ha : pAtom f cx false r nx = some (a, ta, r1, nx1)) (hm : ParSpec.mark t a ta = some (e, ty)),
    MT f cx false r nx a ta r1 nx1 → MA (f + 1) cx tl (.k t :: r) nx e ty r1 nx1
  prim : ∀ (cx : Cx) (tl : Bool) (t : Nat) (r : List Tok) (nx pid : Nat) (ps : List Ps) (rs : Sh) (as : List (Nd × Ty))
      (r1 : List Tok) (nx1 : Nat)
      (hp : primSig t = some (pid, ps, rs)) (hg : pArgs f cx ps r nx = some (as, r1, nx1)),
    MG f cx ps r nx as r1 nx1 → MA (f + 1) cx tl (.k t :: r) nx (.prim pid (dropInp ps (as.map (·.1)))) (.s rs) r1 nx1
  blt : ∀ (cx : Cx) (tl : Bool) (t : Nat) (r : List Tok) (nx pid : Nat) (ps : List Ps) (rs : Sh) (as : List (Nd × Ty))
      (r1 : List Tok) (nx1 : Nat)
      (hp : primSig t = some (pid, ps, rs)) (h0 : pArgs f cx ps r nx = none) (ht : 38 < t ∧ t < 42)
      (hg : pArgs f cx (bltSig t) r nx = some (as, r1, nx1)),
    MG f cx (bltSig t) r nx as r1 nx1 → MA (f + 1) cx tl (.k t :: r) nx (bltNd pid (as.map (·.1))) (.s rs) r1 nx1
  /-- `put` of a list element: a UInt64 or a UInt32 -/
  pte : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat) (as : List (Nd × Ty)) (r1 : List Tok) (nx1 : Nat)
      (hg : pArgs f cx [.sh .ls, .sh .any] r nx = some (as, r1, nx1)) (hb : (as.map (·.2)).getLast? ≠ some (.s .b8)),
    MG f cx [.sh .ls, .sh .any] r nx as r1 nx1 → MA (f + 1) cx tl (.k 134 :: r) nx (.prim 4 (dropInp [.sh .ls, .sh .any] (as.map (·.1)))) (.s .ls) r1 nx1
  atom : ∀ (cx : Cx) (tl : Bool) (ts : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r : List Tok) (nx' : Nat)
      (ht : pAtom f cx tl ts nx = some (e, ty, r, nx'))
      (hft : ∀ (tl' : Bool), pApp (f + 1) cx tl' ts nx = pAtom f cx tl' ts nx),
    MT f cx tl ts nx e ty r nx' → MA (f + 1) cx tl ts nx e ty r nx'
  cont : ∀ (cx : Cx) (n fn : List Nat) (r r1 : List Tok) (nx : Nat) (sn : List Nat) (sps : List Ps) (s0 : Nat)
      (as0 : List (Nd × Ty)) (nx0 : Nat) (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (hn : findEnv cx.env n = none) (hself : cx.self = some (sn, sps)) (hsn : (sn == n) = true)
      (hg0 : pArgs f cx (sps.take cx.sj) r nx = some (as0, .id fn :: r1, nx0))
      (hfn : findEnv cx.env fn = some (s0, .fuel)) (hg : pArgs f cx (sps.drop cx.sj) r1 nx0 = some (as, r2, nx2))
      (hne : dropInp sps ((as0 ++ as).map (·.1)) ≠ []),
    MG f cx (sps.take cx.sj) r nx as0 (.id fn :: r1) nx0 → MG f cx (sps.drop cx.sj) r1 nx0 as r2 nx2 →
    MA (f + 1) cx true (.id n :: r) nx (.cont (mkPairFlat (dropInp sps ((as0 ++ as).map (·.1))))) .bot r2 nx2
  self : ∀ (cx : Cx) (n fn : List Nat) (r r1 : List Tok) (nx : Nat) (sn : List Nat) (sps : List Ps) (s0 : Nat)
      (as0 : List (Nd × Ty)) (nx0 : Nat) (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (hn : findEnv cx.env n = none) (hself : cx.self = some (sn, sps)) (hsn : (sn == n) = true)
      (hg0 : pArgs f cx (sps.take cx.sj) r nx = some (as0, .id fn :: r1, nx0))
      (hfn : findEnv cx.env fn = some (s0, .fuel)) (hg : pArgs f cx (sps.drop cx.sj) r1 nx0 = some (as, r2, nx2)),
    MG f cx (sps.take cx.sj) r nx as0 (.id fn :: r1) nx0 → MG f cx (sps.drop cx.sj) r1 nx0 as r2 nx2 →
    MA (f + 1) cx false (.id n :: r) nx (.call cx.defs.length (.loc 0 1 :: dropInp sps ((as0 ++ as).map (·.1)))) (.s cx.sres) r2 nx2
  call : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r' : List Tok) (nx' : Nat)
      (hn : findEnv cx.env n = none) (hc : pCallDef f cx n r nx = some (e, ty, r', nx'))
      (hft : ∀ (tl' : Bool), pApp (f + 1) cx tl' (.id n :: r) nx = pCallDef f cx n r nx),
    MC f cx n r nx e ty r' nx' → MA (f + 1) cx tl (.id n :: r) nx e ty r' nx'

/-- `pCallDef`: the call of an earlier def -/
structure CallCl (MC : Nat → MotC) (MG : Nat → MotG) (f : Nat) : Prop where
  call : ∀ (cx : Cx) (n : List Nat) (r : List Tok) (nx id : Nat) (d : DefI) (as : List (Nd × Ty)) (r1 : List Tok) (nx1 : Nat)
      (hd : findDef cx.defs n = some (id, d)) (hg : pArgs f cx (mv d.cj d.params) r nx = some (as, r1, nx1))
      (hc : cntOk d.cj (fr d.cj as) = true),
    MG f cx (mv d.cj d.params) r nx as r1 nx1 → MC (f + 1) cx n r nx (.call id (dropInp d.params (fr d.cj (as.map (·.1))))) (.s d.res) r1 nx1

/-- `pArgs`: one atom per parameter -/
structure ArgsCl (MG : Nat → MotG) (MT : Nat → MotE) (f : Nat) : Prop where
  nil : ∀ (cx : Cx) (ts : List Tok) (nx : Nat), MG (f + 1) cx [] ts nx [] ts nx
  cons : ∀ (cx : Cx) (p : Ps) (ps : List Ps) (ts : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat)
      (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (ha : pAtom f cx false ts nx = some (a, ta, r1, nx1)) (hm : tyMatch p ta = true)
      (hg : pArgs f cx ps r1 nx1 = some (as, r2, nx2)),
    MT f cx false ts nx a ta r1 nx1 → MG f cx ps r1 nx1 as r2 nx2 → MG (f + 1) cx (p :: ps) ts nx ((a, ta) :: as) r2 nx2

/-- `pAtom`: numeral, `[]`, `bnew`, a variable, the input, a constant def, `( e )`, a tuple `( e1 , … )` -/
structure AtomCl (MT : Nat → MotE) (ME : Nat → MotE) (MU : Nat → MotU) (f : Nat) : Prop where
  num : ∀ (cx : Cx) (tl : Bool) (k : Nat) (r : List Tok) (nx : Nat),
    MT (f + 1) cx tl (.num k :: r) nx (.const (UInt64.ofNat k)) (numTy k) r nx
  lnil : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat), MT (f + 1) cx tl (.k 30 :: .k 31 :: r) nx (.prim 5 []) (.s .ls) r nx
  bnew : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat), MT (f + 1) cx tl (.k 43 :: r) nx (.prim 5 []) (.s .bf) r nx
  var : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx slot : Nat) (s : Sh)
      (hn : findEnv cx.env n = some (slot, .sh s)),
    MT (f + 1) cx tl (.id n :: r) nx (.loc slot s.width) (.s s) r nx
  inp : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx slot : Nat) (hn : findEnv cx.env n = some (slot, .inp)),
    MT (f + 1) cx tl (.id n :: r) nx (.loc slot 0) .inp r nx
  ctr : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx slot : Nat) (hn : findEnv cx.env n = some (slot, .fuel)),
    MT (f + 1) cx tl (.id n :: r) nx (.loc slot 1) (.s .nt) r nx
  const : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx id : Nat) (d : DefI)
      (hn : findEnv cx.env n = none) (hd : findDef cx.defs n = some (id, d)) (hp : d.params.isEmpty = true),
    MT (f + 1) cx tl (.id n :: r) nx (.call id []) (.s d.res) r nx
  paren : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat) (e : Nd) (t : Ty) (r2 : List Tok) (nx1 : Nat)
      (he : pExpr f cx tl r nx = some (e, t, .k 7 :: r2, nx1)),
    ME f cx tl r nx e t (.k 7 :: r2) nx1 → MT (f + 1) cx tl (.k 6 :: r) nx e t r2 nx1
  tup : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat) (e : Nd) (t : Ty) (r0 : List Tok) (nx0 : Nat)
      (e1 : Nd) (t1 : Ty) (r1 : List Tok) (nx1 : Nat) (s1 : Sh) (e2 : Nd) (st : Sh) (r3 : List Tok) (nx3 : Nat)
      (he : pExpr f cx tl r nx = some (e, t, .k 15 :: r0, nx0)) (he1 : pExpr f cx false r nx = some (e1, t1, r1, nx1))
      (hs : tyShape t1 = some s1) (hu : pTup f cx r1 nx1 = some (e2, st, r3, nx3)),
    ME f cx tl r nx e t (.k 15 :: r0) nx0 → ME f cx false r nx e1 t1 r1 nx1 → MU f cx r1 nx1 e2 st r3 nx3 →
    MT (f + 1) cx tl (.k 6 :: r) nx (.pair [e1, e2]) (.s (.p s1 st)) r3 nx3

/-- `pTup`: `, e )` or `, e , …` -/
structure TupCl (MU : Nat → MotU) (ME : Nat → MotE) (f : Nat) : Prop where
  last : ∀ (cx : Cx) (r : List Tok) (nx : Nat) (e : Nd) (t : Ty) (r2 : List Tok) (nx1 : Nat) (s : Sh)
      (he : pExpr f cx false r nx = some (e, t, .k 7 :: r2, nx1)) (hs : tyShape t = some s),
    ME f cx false r nx e t (.k 7 :: r2) nx1 → MU (f + 1) cx (.k 15 :: r) nx e s r2 nx1
  more : ∀ (cx : Cx) (r : List Tok) (nx : Nat) (e : Nd) (t : Ty) (r2 : List Tok) (nx1 : Nat) (s : Sh)
      (e2 : Nd) (sr : Sh) (r3 : List Tok) (nx3 : Nat)
      (he : pExpr f cx false r nx = some (e, t, .k 15 :: r2, nx1)) (hs : tyShape t = some s)
      (hu : pTup f cx (.k 15 :: r2) nx1 = some (e2, sr, r3, nx3)),
    ME f cx false r nx e t (.k 15 :: r2) nx1 → MU f cx (.k 15 :: r2) nx1 e2 sr r3 nx3 →
    MU (f + 1) cx (.k 15 :: r) nx (.pair [e, e2]) (.p s sr) r3 nx3

/-! ## the steps: the plumbing, once per function -/
set_option linter.unusedVariables true

/-- the match on the fuel leaves `f + 1 = g + 1` in each branch -/
local macro "fuel_eq" : tactic => `(tactic| (have hf := Nat.succ.inj ‹_ + 1 = Nat.succ _›; subst hf))

theorem pExpr_step {ME : Nat → MotE} {MB : Nat → MotB} {f : Nat} (c : ExprCl ME MB f) (hB : HB MB f) (hE : HE ME f) : HE ME (f + 1) := by
  intro cx tl ts nx e ty r nx' h
  unfold pExpr at h
  split at h
  · cases h
  · fuel_eq
    obtain ⟨⟨w, tw, r1, nx1⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hs
      obtain ⟨⟨b, tb, r3, nx3⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · cases h
      rename_i hni
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.let_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hb hni (hE _ _ _ _ _ _ _ _ hw) (hE _ _ _ _ _ _ _ _ hb)
    · cases h
  · fuel_eq
    obtain ⟨⟨w, tw, r1, nx1⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hs
      obtain ⟨⟨b, tb, r3, nx3⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · cases h
      rename_i hni
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.letp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hb hni (hE _ _ _ _ _ _ _ _ hw) (hE _ _ _ _ _ _ _ _ hb)
    · cases h
  · fuel_eq
    obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hua
      split at h
      · rename_i hc
        obtain ⟨⟨b, tb, r3, nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i hub
          obtain ⟨⟨t, tt, r5, nx3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h
          split at h
          · obtain ⟨⟨el, te, r7, nx4⟩, hel, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨ty', hj, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
            have hub := Bool.and_eq_true_iff.mp hub
            exact c.ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hua hc hb hub.1 hub.2 ht hel hj
              (hB _ _ _ _ _ _ _ _ _ ha) (hB _ _ _ _ _ _ _ _ _ hb) (hE _ _ _ _ _ _ _ _ ht) (hE _ _ _ _ _ _ _ _ hel)
          · cases h
        · cases h
      · cases h
    · cases h
  · fuel_eq
    exact c.bin _ _ _ _ _ _ _ _ h (fun _ => pExpr.eq_5 _ _ _ _ _ ‹_› ‹_› ‹_›) (hB _ _ _ _ _ _ _ _ _ h)

theorem pBin_step {MB : Nat → MotB} {MA : Nat → MotE} {ML : Nat → MotL} {f : Nat} (c : BinCl MB MA ML f) (hA : HA MA f) (hL : HL ML f) :
    HB MB (f + 1) := by
  intro cx tl minp ts nx e ty r nx' h
  unfold pBin at h
  obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · rename_i hop
      obtain ⟨⟨a', ta', r1', nx1'⟩, ha', h⟩ := Option.bind_eq_some_iff.1 h
      exact c.op _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hop ha' h (hA _ _ _ _ _ _ _ _ ha) (hA _ _ _ _ _ _ _ _ ha')
        (hL _ _ _ _ _ _ _ _ _ _ h)
    · rename_i hop
      refine c.one _ _ _ _ _ _ _ _ _ _ _ _ _ ha (fun t r0 _ he => ?_) h (hA _ _ _ _ _ _ _ _ ha) (hL _ _ _ _ _ _ _ _ _ _ h)
      simp only [List.cons.injEq, Tok.k.injEq] at he; obtain ⟨rfl, -⟩ := he; simpa using hop
  · rename_i hn
    exact c.one _ _ _ _ _ _ _ _ _ _ _ _ _ ha (fun t r0 ht he => (hn t r0 ht he).elim) h (hA _ _ _ _ _ _ _ _ ha)
      (hL _ _ _ _ _ _ _ _ _ _ h)

theorem pLoop_step {ML : Nat → MotL} {MB : Nat → MotB} {f : Nat} (c : LoopCl ML MB f) (hB : HB MB f) (hL : HL ML f) : HL ML (f + 1) := by
  intro cx minp a ta ts nx e ty r nx' h
  unfold pLoop at h
  split at h
  · split at h
    · rename_i hop
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.ret _ _ _ _ _ _
      · rename_i hp
        split at h
        · rename_i hu
          obtain ⟨⟨b, tb, r', nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h
          obtain ⟨⟨n, t⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
          unfold binTy at hn
          split at hn
          · rename_i hub
            simp only [Option.some.injEq, Prod.mk.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
            exact c.bin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp hub.1 hb hub.2 h
              (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
          split at hn
          · rename_i hj
            simp only [Option.some.injEq, Prod.mk.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
            exact c.bin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) _ _ _ _ hop hp hj hb h (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
          split at hn
          · rename_i hj
            simp only [Option.some.injEq, Prod.mk.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
            exact c.bin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.inr ⟨rfl, rfl, rfl⟩) _ _ _ _ hop hp hj hb h (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
          split at hn
          · rename_i hj
            obtain ⟨e1, hc, h9⟩ := Option.map_eq_some_iff.1 hn
            simp only [Prod.mk.injEq] at h9; obtain ⟨rfl, rfl⟩ := h9
            exact c.nat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp hu hb hj.1 hj.2 hc h (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
          · cases hn
        · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.ret _ _ _ _ _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.ret _ _ _ _ _ _

theorem pApp_step {MA : Nat → MotE} {MG : Nat → MotG} {MT : Nat → MotE} {MC : Nat → MotC} {f : Nat} (c : AppCl MA MG MT MC f) (hT : HT MT f)
    (hG : HG MG f) (hC : HC MC f) : HA MA (f + 1) := by
  intro cx tl ts nx e ty r nx' h
  unfold pApp at h
  split at h
  · cases h
  · fuel_eq
    split at h
    · rename_i ht
      obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨n, t'⟩, hm, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.mark _ _ _ _ _ _ _ _ _ _ _ ht ha hm (hT _ _ _ _ _ _ _ _ ha)
    rename_i hnm
    split at h
    · rename_i h134; subst h134
      obtain ⟨⟨as, r1, nx1⟩, hg, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · cases h
      rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.pte _ _ _ _ _ _ _ hg hb (hG _ _ _ _ _ _ _ hg)
    rename_i h134
    split at h
    · rename_i hp
      split at h
      · rename_i hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact c.prim _ _ _ _ _ _ _ _ _ _ _ hp hg (hG _ _ _ _ _ _ _ hg)
      · rename_i h0
        split at h
        · rename_i ht
          obtain ⟨⟨as, r1, nx1⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          exact c.blt _ _ _ _ _ _ _ _ _ _ _ hp h0 ht hg (hG _ _ _ _ _ _ _ hg)
        · cases h
    · rename_i hp
      exact c.atom _ _ _ _ _ _ _ _ h (fun _ => by simp only [pApp, hnm, h134, hp, ite_false]) (hT _ _ _ _ _ _ _ _ h)
  · fuel_eq
    split at h
    · rename_i hn
      exact c.atom _ _ _ _ _ _ _ _ h (fun _ => by simp only [pApp, hn]) (hT _ _ _ _ _ _ _ _ h)
    · rename_i hn
      split at h
      · rename_i hself
        split at h
        · rename_i hsn
          split at h
          · rename_i htl; subst htl
            obtain ⟨⟨as0, r0, nx0⟩, hg0, h⟩ := Option.bind_eq_some_iff.1 h
            simp only at h
            split at h
            · split at h
              · rename_i hfn
                obtain ⟨⟨as, r2, nx2⟩, hg, h⟩ := Option.bind_eq_some_iff.1 h
                simp only at h
                split at h
                · cases h
                · rename_i hne
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  exact c.cont _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hself hsn hg0 hfn hg
                    (hne := fun e0 => hne e0) (hG _ _ _ _ _ _ _ hg0) (hG _ _ _ _ _ _ _ hg)
              · cases h
            · cases h
          · rename_i htl; simp only [Bool.not_eq_true] at htl; subst htl
            obtain ⟨⟨as0, r0, nx0⟩, hg0, h⟩ := Option.bind_eq_some_iff.1 h
            simp only at h
            split at h
            · split at h
              · rename_i hfn
                obtain ⟨⟨as, r2, nx2⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
                simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
                exact c.self _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hself hsn hg0 hfn hg (hG _ _ _ _ _ _ _ hg0) (hG _ _ _ _ _ _ _ hg)
              · cases h
            · cases h
        · rename_i hsn
          exact c.call _ _ _ _ _ _ _ _ _ hn h (fun _ => by simp only [pApp, hn, hself, hsn]; rfl) (hC _ _ _ _ _ _ _ _ h)
      · rename_i hself
        exact c.call _ _ _ _ _ _ _ _ _ hn h (fun _ => by simp only [pApp, hn, hself]) (hC _ _ _ _ _ _ _ _ h)
  · fuel_eq
    exact c.atom _ _ _ _ _ _ _ _ h (fun _ => pApp.eq_4 _ _ _ _ _ ‹_› ‹_›) (hT _ _ _ _ _ _ _ _ h)

theorem pCallDef_step {MC : Nat → MotC} {MG : Nat → MotG} {f : Nat} (c : CallCl MC MG f) (hG : HG MG f) : HC MC (f + 1) := by
  intro cx n ts nx e ty r nx' h
  unfold pCallDef at h
  split at h
  · rename_i hd
    obtain ⟨⟨as, r1, nx1⟩, hg, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · cases h
    rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact c.call _ _ _ _ _ _ _ _ _ hd hg (by simpa using hc) (hG _ _ _ _ _ _ _ hg)
  · cases h

theorem pArgs_step {MG : Nat → MotG} {MT : Nat → MotE} {f : Nat} (c : ArgsCl MG MT f) (hT : HT MT f) (hG : HG MG f) : HG MG (f + 1) := by
  intro cx ps ts nx as r nx' h
  unfold pArgs at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact c.nil _ _ _
  · fuel_eq
    obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hm
      obtain ⟨⟨as0, r2, nx2⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
      exact c.cons _ _ _ _ _ _ _ _ _ _ _ _ ha hm hg (hT _ _ _ _ _ _ _ _ ha) (hG _ _ _ _ _ _ _ hg)
    · cases h

theorem pAtom_step {MT : Nat → MotE} {ME : Nat → MotE} {MU : Nat → MotU} {f : Nat} (c : AtomCl MT ME MU f) (hE : HE ME f) (hU : HU MU f) :
    HT MT (f + 1) := by
  intro cx tl ts nx e ty r nx' h
  unfold pAtom at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.num _ _ _ _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.lnil _ _ _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.bnew _ _ _ _
  · split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.var _ _ _ _ _ _ _ hn
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.inp _ _ _ _ _ _ hn
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact c.ctr _ _ _ _ _ _ hn
    · rename_i hn
      split at h
      · rename_i hd
        split at h
        · rename_i hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact c.const _ _ _ _ _ _ _ hn hd hp
        · cases h
      · cases h
  · fuel_eq
    obtain ⟨⟨e1, t1, r1, nx1⟩, he, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.paren _ _ _ _ _ _ _ _ he (hE _ _ _ _ _ _ _ _ he)
    · obtain ⟨⟨e2, t2, r2, nx2⟩, he1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · rename_i hs
        obtain ⟨⟨rest, st, r3, nx3⟩, hu, he'⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl, rfl⟩ := he'
        exact c.tup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he he1 hs hu (hE _ _ _ _ _ _ _ _ he) (hE _ _ _ _ _ _ _ _ he1)
          (hU _ _ _ _ _ _ _ hu)
      · cases h
    · cases h
  · cases h

theorem pTup_step {MU : Nat → MotU} {ME : Nat → MotE} {f : Nat} (c : TupCl MU ME f) (hE : HE ME f) (hU : HU MU f) : HU MU (f + 1) := by
  intro cx ts nx e sh r nx' h
  unfold pTup at h
  split at h
  · cases h
  · fuel_eq
    obtain ⟨⟨e1, t1, r1, nx1⟩, he, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact c.last _ _ _ _ _ _ _ _ he hs (hE _ _ _ _ _ _ _ _ he)
    · rename_i hs
      obtain ⟨⟨rest, sr, r3, nx3⟩, hu, he'⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl, rfl⟩ := he'
      exact c.more _ _ _ _ _ _ _ _ _ _ _ _ he hs hu (hE _ _ _ _ _ _ _ _ he) (hU _ _ _ _ _ _ _ hu)
    · cases h
  · cases h

/-! ## the fuel induction -/

/-- **the parser's induction principle**: a motive per function (indexed by the fuel, so that it may speak of other
parses at the same fuel) and its clauses give the motive of every successful parse, at every fuel.  The 8-way fuel
induction and the base cases (fuel 0 parses nothing), once -/
theorem p_induct {ME : Nat → MotE} {MB : Nat → MotB} {ML : Nat → MotL} {MA : Nat → MotE} {MC : Nat → MotC}
    {MG : Nat → MotG} {MT : Nat → MotE} {MU : Nat → MotU}
    (cE : ∀ (f : Nat), ExprCl ME MB f) (cB : ∀ (f : Nat), BinCl MB MA ML f) (cL : ∀ (f : Nat), LoopCl ML MB f)
    (cA : ∀ (f : Nat), AppCl MA MG MT MC f) (cC : ∀ (f : Nat), CallCl MC MG f) (cG : ∀ (f : Nat), ArgsCl MG MT f)
    (cT : ∀ (f : Nat), AtomCl MT ME MU f) (cU : ∀ (f : Nat), TupCl MU ME f) :
    ∀ (f : Nat), (HE ME f) ∧ (HB MB f) ∧ (HL ML f) ∧ (HA MA f) ∧ (HC MC f) ∧ (HG MG f) ∧ (HT MT f) ∧ (HU MU f)
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ h => ?_,
      fun _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ h => ?_,
      fun _ _ _ _ _ _ _ h => ?_⟩
    · rw [pExpr.eq_1] at h; cases h
    · rw [pBin.eq_1] at h; cases h
    · rw [pLoop.eq_1] at h; cases h
    · rw [pApp.eq_1] at h; cases h
    · rw [pCallDef.eq_1] at h; cases h
    · rw [pArgs.eq_1] at h; cases h
    · rw [pAtom.eq_1] at h; cases h
    · rw [pTup.eq_1] at h; cases h
  | f + 1 => by
    obtain ⟨pE, pB, pL, pA, pC, pG, pT, pU⟩ := p_induct cE cB cL cA cC cG cT cU f
    exact ⟨pExpr_step (cE f) pB pE, pBin_step (cB f) pA pL, pLoop_step (cL f) pB pL, pApp_step (cA f) pT pG pC,
      pCallDef_step (cC f) pG, pArgs_step (cG f) pT pG, pAtom_step (cT f) pE pU, pTup_step (cU f) pE pU⟩

/-- the principle for a property of the operator loop alone (nothing is asked of its right operands) -/
theorem pLoop_induct {ML : Nat → MotL} (cL : ∀ (f : Nat), LoopCl ML (fun _ _ _ _ _ _ _ _ _ _ => True) f) :
    ∀ (f : Nat), HL ML f
  | 0 => fun _ _ _ _ _ _ _ _ _ _ h => by rw [pLoop.eq_1] at h; cases h
  | f + 1 => pLoop_step (cL f) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (pLoop_induct cL f)

/-! ## node predicates: the principle for "every node the parser builds is `P`" (users: OwnWF `NdAr`, DBPar `PAr`) -/

theorem dropInp_mem (ps : List Ps) (xs : List Nd) (x : Nd) (h : x ∈ dropInp ps xs) : x ∈ xs := by
  simp only [dropInp, List.mem_filterMap] at h
  obtain ⟨⟨p, a⟩, hm, he⟩ := h
  have := (List.of_mem_zip hm).2
  cases p <;> simp at he <;> subst he <;> exact this

/-- `P` holds of every node the grammar builds from `P` nodes, one field per `Nd` constructor the parser uses.
`prim`: a table primitive applied to one argument per parameter, the inputs dropped; `nil`: `[]` / `bnew` -/
structure NdCl (P : Nd → Prop) : Prop where
  const : ∀ (c : UInt64), P (.const c)
  loc : ∀ (slot w : Nat), P (.loc slot w)
  bin : ∀ (op : Nat) (a b : Nd), P a → P b → P (.bin op a b)
  nat : ∀ (op : Nat) (a b c : Nd), natNd op a b = some c → P a → P b → P c
  ite : ∀ (c : Nat) (a b t e : Nd), P a → P b → P t → P e → P (.ite c a b t e)
  letE : ∀ (slot w : Nat) (x b : Nd), P x → P b → P (.letE slot w x b)
  pair : ∀ (cs : List Nd), cs.length ≠ 1 → (∀ c ∈ cs, P c) → P (.pair cs)
  call : ∀ (id : Nat) (as : List Nd), (∀ a ∈ as, P a) → P (.call id as)
  prim : ∀ (t pid : Nat) (ps : List Ps) (rs : Sh) (xs : List Nd), primSig t = some (pid, ps, rs) →
    xs.length = ps.length → (∀ x ∈ xs, P x) → P (.prim pid (dropInp ps xs))
  blt : ∀ (t pid : Nat) (ps : List Ps) (rs : Sh) (xs : List Nd), primSig t = some (pid, ps, rs) → 38 < t ∧ t < 42 →
    xs.length = (bltSig t).length → (∀ x ∈ xs, P x) → P (bltNd pid xs)
  hid : ∀ (a : Nd), P a → P (ParSpec.hide a)
  one : ∀ (op : Nat) (a b : Nd), P (.bin op a b) → P (.pair [.bin op a b])
  nil : P (.prim 5 [])
  cont : ∀ (e : Nd), P e → P (.cont e)

theorem NdCl.mkPairFlat {P : Nd → Prop} (c : NdCl P) (cs : List Nd) (h : ∀ x ∈ cs, P x) : P (mkPairFlat cs) := by
  match cs with
  | [x] => exact h x (by simp)
  | [] => exact c.pair _ (by simp) h
  | _ :: _ :: _ => exact c.pair _ (by simp) h

/-! ### the counter's place: `mv` (inside → source) and `fr` (source → inside) -/
section
universe u v
variable {α : Type u} {β : Type v}
theorem mv_mem {j : Nat} {l : List α} {x : α} : x ∈ mv j l ↔ x ∈ l := by
  cases l with
  | nil => simp [mv]
  | cons a l =>
    have h : x ∈ l ↔ x ∈ l.take j ∨ x ∈ l.drop j := by rw [← List.mem_append, List.take_append_drop]
    simp only [mv, List.mem_append, List.mem_cons, h]
    exact ⟨fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim .inl (fun h => .inr (.inr h))),
      fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim .inl (fun h => .inr (.inr h)))⟩
theorem mv_length (j : Nat) (l : List α) : (mv j l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => simp [mv]; omega
theorem mv_perm (j : Nat) (l : List α) : (mv j l).Perm l := by
  cases l with
  | nil => exact .refl _
  | cons a l =>
    refine List.perm_middle.trans ?_
    rw [List.take_append_drop]
theorem fr_mv (j : Nat) (l : List α) : fr j (mv j l) = l := by
  cases l with
  | nil => simp [mv, fr]
  | cons a l =>
    have h1 : min j ((mv j (a :: l)).length - 1) = (l.take j).length := by rw [mv_length]; simp
    unfold fr; simp only [h1]
    simp [mv, List.eraseIdx_append_of_length_le]
theorem mv_fr (j : Nat) (l : List α) : mv j (fr j l) = l := by
  cases hl : l.length with
  | zero => rw [List.length_eq_zero_iff.1 hl]; simp [fr, mv]
  | succ m =>
    have hj : min j (l.length - 1) < l.length := by omega
    unfold fr; simp only [List.getElem?_eq_getElem hj, mv]
    generalize hk : min j (l.length - 1) = k at hj ⊢
    have e : l.eraseIdx k = l.take k ++ l.drop (k + 1) := List.eraseIdx_eq_take_drop_succ ..
    have h1 : (l.eraseIdx k).take j = l.take k ∧ (l.eraseIdx k).drop j = l.drop (k + 1) := by
      rw [e]
      by_cases h : j ≤ l.length - 1
      · have : k = j := by omega
        subst this
        have : (l.take k).length = k := by simp; omega
        exact ⟨List.take_left' this, List.drop_left' this⟩
      · have h2 : l.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [h2, List.append_nil]
        exact ⟨List.take_of_length_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)⟩
    rw [h1.1, h1.2, List.getElem_cons_drop, List.take_append_drop]
theorem fr_zero (l : List α) : fr 0 l = l := by
  have := fr_mv 0 l; cases l with
  | nil => simp [fr]
  | cons a l => simpa [mv] using this
/-- entry `i` of `fr j l` -/
theorem fr_get {α : Type} {j : Nat} {l : List α} (hj : j < l.length) (i : Nat) :
    (fr j l)[i]? = if i = 0 then l[j]? else if i ≤ j then l[i - 1]? else l[i]? := by
  unfold fr
  simp only [show min j (l.length - 1) = j by omega, List.getElem?_eq_getElem hj]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_eraseIdx]
    by_cases h : i < j
    · rw [ite_eq_left h]; simp [show i + 1 ≤ j from h]
    · rw [ite_eq_right h]; simp [show ¬ i + 1 ≤ j by omega]
theorem fr_mem {j : Nat} {l : List α} {x : α} : x ∈ fr j l ↔ x ∈ l := by
  conv => rhs; rw [← mv_fr j l]
  exact mv_mem.symm
theorem fr_perm (j : Nat) (l : List α) : (fr j l).Perm l := by
  have := mv_perm j (fr j l); rw [mv_fr] at this; exact this.symm
theorem fr_length (j : Nat) (l : List α) : (fr j l).length = l.length := by
  conv => rhs; rw [← mv_fr j l, mv_length]
theorem mv_map (g : α → β) (j : Nat) (l : List α) : mv j (l.map g) = (mv j l).map g := by
  cases l <;> simp [mv, List.map_take, List.map_drop]
theorem fr_map (g : α → β) (j : Nat) (l : List α) : fr j (l.map g) = (fr j l).map g := by
  have h := congrArg (fr j) (mv_map g j (fr j l)); rw [fr_mv, mv_fr] at h; exact h.symm
theorem mv_zip : ∀ (j : Nat) (l : List α) (m : List β), l.length = m.length → List.zip (mv j l) (mv j m) = mv j (List.zip l m)
  | _, [], [], _ => rfl
  | j, a :: l, b :: m, h => by
    simp only [mv, List.zip_cons_cons]
    rw [List.zip_append (by simp at h; simp [h]), List.zip_cons_cons]
    simp [List.zip, List.take_zipWith, List.drop_zipWith]
end

/-- "each argument fits its parameter", by position, for the source order and for the inside order -/
theorem zip_idx {α β : Type} {G : α → β → Prop} {ps : List α} {as : List β} (hl : as.length = ps.length) :
    (∀ i (h1 : i < ps.length) (h2 : i < as.length), G ps[i] as[i]) ↔ (∀ x ∈ List.zip ps as, G x.1 x.2) := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_zip] at hi
    simpa using h i (by omega) (by omega)
  · intro h i h1 h2
    have : (ps[i], as[i]) ∈ List.zip ps as := by
      rw [show (ps[i], as[i]) = (List.zip ps as)[i]'(by rw [List.length_zip]; omega) by simp]; exact List.getElem_mem _
    exact h _ this
theorem zip_fr {α β : Type} (j : Nat) {ps : List α} {as : List β} (hl : as.length = (mv j ps).length) (x : α × β) :
    x ∈ List.zip ps (fr j as) ↔ x ∈ List.zip (mv j ps) as := by
  have h := mv_zip j ps (fr j as) (by rw [fr_length, hl, mv_length])
  rw [mv_fr] at h; rw [h, mv_mem]

theorem dropInp_append {p1 p2 : List Ps} {a1 a2 : List Nd} (h : a1.length = p1.length) :
    dropInp (p1 ++ p2) (a1 ++ a2) = dropInp p1 a1 ++ dropInp p2 a2 := by
  unfold dropInp; rw [List.zip_append h.symm, List.filterMap_append]
/-- the arguments of a self-call, read before and after the counter -/
theorem dropInp_split (j : Nat) {ps : List Ps} {a0 a : List (Nd × Ty)} (h : a0.length = (ps.take j).length) :
    dropInp ps ((a0 ++ a).map (·.1)) = dropInp (ps.take j) (a0.map (·.1)) ++ dropInp (ps.drop j) (a.map (·.1)) := by
  conv => lhs; rw [← List.take_append_drop j ps]
  rw [List.map_append, dropInp_append (by simpa using h)]

/-- the arguments of a call: the non-input ones of `P` argument nodes -/
theorem NdCl.args {P : Nd → Prop} {as : List (Nd × Ty)} (h : ∀ x ∈ as, P x.1) (ps : List Ps) :
    ∀ x ∈ dropInp ps (as.map (·.1)), P x := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact h y hy

/-- `rd`, `len`, `len'` of a built list -/
theorem bltSig_split {t pid : Nat} {ps : List Ps} {rs : Sh} (hp : primSig t = some (pid, ps, rs)) (ht : 38 < t ∧ t < 42) :
    (t = 39 ∧ pid = 1 ∧ rs = .nt) ∨ (t = 40 ∧ pid = 2 ∧ rs = .uw) ∨ (t = 41 ∧ pid = 3 ∧ rs = .uw) := by
  have : t = 39 ∨ t = 40 ∨ t = 41 := by omega
  rcases this with rfl | rfl | rfl <;> simp [primSig] at hp <;> simp [hp]
/-- the clause `blt` from the constructors of its node -/
theorem blt_of {P : Nd → Prop} (h1 : ∀ e, P e → P (.pair [e])) (hb : ∀ a b, P a → P b → P (.bin 4 a b)) (hc : P (.const 255))
    (hp : ∀ (t pid : Nat) (ps : List Ps) (rs : Sh) (xs : List Nd), primSig t = some (pid, ps, rs) → xs.length = ps.length → (∀ x ∈ xs, P x) →
      P (.prim pid (dropInp ps xs))) {t pid : Nat} {ps : List Ps} {rs : Sh} {xs : List Nd} (h0 : primSig t = some (pid, ps, rs))
    (ht : 38 < t ∧ t < 42) (hl : xs.length = (bltSig t).length) (h : ∀ x ∈ xs, P x) : P (bltNd pid xs) := by
  rcases bltSig_split h0 ht with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · match xs, hl with
    | [a], _ => exact h1 _ (h1 _ (hp 44 6 _ _ [a] rfl rfl h))
  · match xs, hl with
    | [a, b], _ => exact hb _ _ (hp 45 7 _ _ [a, b] rfl rfl h) (h1 _ hc)
  · match xs, hl with
    | [a], _ => exact h1 _ (hp 44 6 _ _ [a] rfl rfl h)

/-! ### the clauses of `pApp` for a token `t`, forward -/
theorem primSig_nm {t : Nat} {x : Nat × List Ps × Sh} (h : primSig t = some x) : ¬ (128 < t ∧ t < 134) ∧ t ≠ 134 := by
  refine ⟨?_, by rintro rfl; cases h⟩
  rintro ⟨h1, h2⟩
  have : t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 ∨ t = 133 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> cases h
theorem pApp_mark {f : Nat} {cx : Cx} {tl : Bool} {t : Nat} {r : List Tok} {nx : Nat} {a : Nd} {ta : Ty} {r1 : List Tok} {nx1 : Nat} {e : Nd} {ty : Ty}
    (ht : 128 < t ∧ t < 134) (ha : pAtom f cx false r nx = some (a, ta, r1, nx1)) (hm : ParSpec.mark t a ta = some (e, ty)) :
    pApp (f + 1) cx tl (.k t :: r) nx = some (e, ty, r1, nx1) := by
  simp only [pApp, ht, and_self, ite_true, ha, Option.bind_some, hm, Option.map_some]
theorem pApp_prim {f : Nat} {cx : Cx} {tl : Bool} {t : Nat} {r : List Tok} {nx pid : Nat} {ps : List Ps} {rs : Sh} {as : List (Nd × Ty)} {r1 : List Tok} {nx1 : Nat}
    (hp : primSig t = some (pid, ps, rs)) (hg : pArgs f cx ps r nx = some (as, r1, nx1)) :
    pApp (f + 1) cx tl (.k t :: r) nx = some (.prim pid (dropInp ps (as.map (·.1))), .s rs, r1, nx1) := by
  simp only [pApp, (primSig_nm hp).1, (primSig_nm hp).2, ite_false, hp, hg]
theorem pApp_blt {f : Nat} {cx : Cx} {tl : Bool} {t : Nat} {r : List Tok} {nx pid : Nat} {ps : List Ps} {rs : Sh} {as : List (Nd × Ty)} {r1 : List Tok} {nx1 : Nat}
    (hp : primSig t = some (pid, ps, rs)) (h0 : pArgs f cx ps r nx = none) (ht : 38 < t ∧ t < 42) (hg : pArgs f cx (bltSig t) r nx = some (as, r1, nx1)) :
    pApp (f + 1) cx tl (.k t :: r) nx = some (bltNd pid (as.map (·.1)), .s rs, r1, nx1) := by
  simp only [pApp, (primSig_nm hp).1, (primSig_nm hp).2, ite_false, hp, h0, ht, and_self, ite_true, hg, Option.map_some]

theorem pApp_pte {f : Nat} {cx : Cx} {tl : Bool} {r : List Tok} {nx : Nat} {as : List (Nd × Ty)} {r1 : List Tok} {nx1 : Nat}
    (hg : pArgs f cx [.sh .ls, .sh .any] r nx = some (as, r1, nx1)) (hb : (as.map (·.2)).getLast? ≠ some (.s .b8)) :
    pApp (f + 1) cx tl (.k 134 :: r) nx = some (.prim 4 (dropInp [.sh .ls, .sh .any] (as.map (·.1))), .s .ls, r1, nx1) := by
  rw [pApp, ite_eq_right (by decide), ite_eq_left rfl, hg, Option.bind_some]; simp only; rw [ite_eq_right hb]

theorem byteOp_of {P : Nd → Prop} (hb : ∀ op a b, P a → P b → P (.bin op a b)) (hc : ∀ v, P (.const v)) {m k : UInt64} {op : Nat} {a b : Nd} (h1 : P a) (h2 : P b) : P (byteOp m k op a b) := by
  have h : P (if op = 6 ∨ op = 7 then .bin 4 b (.const m) else b) := by split <;> first | exact h2 | exact hb _ _ _ h2 (hc _)
  unfold byteOp; simp only
  split
  · exact hb _ _ _ (hb _ _ _ h1 h) (hc _)
  · exact hb _ _ _ h1 h
/-- a conversion gives a byte, a UInt64 or a UInt32 -/
theorem mark_s {t : Nat} {a e : Nd} {ta ty : Ty} (hm : ParSpec.mark t a ta = some (e, ty)) : ty = .s .b8 ∨ ty = .s .uw ∨ ty = .s .w32 := by
  unfold ParSpec.mark at hm; repeat' split at hm
  all_goals first | (cases hm; simp) | cases hm
theorem mark_of {P : Nd → Prop} (h1 : ∀ e, P e → P (ParSpec.hide e)) (h2 : ∀ op a b, P (.bin op a b) → P (.pair [.bin op a b])) (hb : ∀ op a b, P a → P b → P (.bin op a b)) (hc : ∀ v, P (.const v)) {t : Nat} {a e : Nd} {ta ty : Ty}
    (hm : ParSpec.mark t a ta = some (e, ty)) (h : P a) : P e := by
  unfold ParSpec.mark at hm
  repeat' split at hm
  all_goals first
    | (cases hm; done)
    | (cases hm; exact h1 _ h)
    | (cases hm; exact h2 _ _ _ (hb _ _ _ h (hc _)))

/-- **every node of a successful parse is `P`** (`pLoop`: given that its left operand is; `pArgs`: one `P` node per
parameter) -/
theorem nd_all {P : Nd → Prop} (c : NdCl P) (f : Nat) :
    (HE (fun _ _ _ _ _ e _ _ _ => P e) f) ∧ (HB (fun _ _ _ _ _ _ e _ _ _ => P e) f) ∧
    (HL (fun _ _ _ a _ _ _ e _ _ _ => P a → P e) f) ∧ (HA (fun _ _ _ _ _ e _ _ _ => P e) f) ∧
    (HC (fun _ _ _ _ _ e _ _ _ => P e) f) ∧
    (HG (fun _ _ ps _ _ as _ _ => (as.length = ps.length) ∧ (∀ x ∈ as, P x.1)) f) ∧
    (HT (fun _ _ _ _ _ e _ _ _ => P e) f) ∧ (HU (fun _ _ _ _ e _ _ _ => P e) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  -- by default: the clause returns a sub-result as it is (fall-throughs, parentheses), so its motive is the goal
  all_goals try (intros; first | assumption | (rename_i n h; exact n h))
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ _ nw nb; exact c.letE _ _ _ _ nw nb
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ _ nw nb; exact c.letE _ _ _ _ nw nb
  case E.ite =>
    intro cx tl r nx a ta k r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ _ na nb nt ne
    exact c.ite _ _ _ _ _ na nb nt ne
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na nl; exact nl na
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl na
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl na; exact nl (c.bin _ _ _ na nb)
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c' e ty rr nxr _ _ _ _ _ _ hc _ nb nl na; exact nl (c.nat _ _ _ _ hc na nb)
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr _ _ _ _ _ nb nl na; exact nl (byteOp_of c.bin c.const na nb)
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty _ _ hm na; exact mark_of c.hid c.one c.bin c.const hm na
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ng
    exact c.prim _ _ _ _ _ hp (by simp [ng.1]) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy)
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ht _ ng
    exact c.blt _ _ _ _ _ hp ht (by simp [ng.1]) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy)
  case A.pte =>
    intro cx tl r nx as r1 nx1 _ _ ng
    match as, ng with
    | [a, b], ng =>
      exact c.prim 42 4 [.sh .ls, .sh .uw] .ls [a.1, b.1] rfl rfl (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> exact ng.2 _ (by simp))
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ _ _ _ _ _ _ ng0 ng
    exact c.cont _ (c.mkPairFlat _ (NdCl.args (fun x hx => (List.mem_append.1 hx).elim (ng0.2 x) (ng.2 x)) _))
  case A.self =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ _ _ _ _ _ ng0 ng
    refine c.call _ _ (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact c.loc _ _
    · exact NdCl.args (fun x hx => (List.mem_append.1 hx).elim (ng0.2 x) (ng.2 x)) _ x hx
  case C =>
    intro cx n r nx id d as r1 nx1 _ _ _ ng; rw [fr_map]; exact c.call _ _ (NdCl.args (fun x hx => ng.2 x (fr_mem.1 hx)) _)
  case G.nil =>
    intro cx ts nx; exact ⟨rfl, fun _ h => by simp at h⟩
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng
    refine ⟨by simp [ng.1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact na
    · exact ng.2 x hx
  case T.num =>
    intros; exact c.const _
  case T.lnil =>
    intros; exact c.nil
  case T.bnew =>
    intros; exact c.nil
  case T.var =>
    intros; exact c.loc _ _
  case T.inp =>
    intros; exact c.loc _ _
  case T.ctr =>
    intros; exact c.loc _ _
  case T.const =>
    intros; exact c.call _ _ (fun _ h => by simp at h)
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3
    exact c.pair _ (by simp) (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2
    exact c.pair _ (by simp) (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> assumption)

theorem pExpr_nd {P : Nd → Prop} (c : NdCl P) {f : Nat} {cx : Cx} {tl : Bool} {ts : List Tok} {nx : Nat} {e : Nd} {ty : Ty}
    {r : List Tok} {nx' : Nat} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : P e :=
  (nd_all c f).1 _ _ _ _ _ _ _ _ h

/-! ## `pDef` taken apart, once: a loop or a plain def (users: every fact about a parsed def) -/

/-- `pDef fuel defs ts = some (di, da, rest)`, with every step of the parse; `u`: the def has no input -/
inductive PDef (fuel : Nat) (defs : List DefI) (u : Bool) : List Tok → DefI → DefA → List Tok → Prop
  | loop (name : List Nat) (r : List Tok) (tys : List TyR) (r1 : List Tok) (resT : TyR) (revSt : List TyR) (j : Nat) (ps : List Ps) (res : Sh) (npw : Nat)
      (z0 : List (List Nat)) (r2 : List Tok) (z1 : List (List Nat)) (r3 : List Tok) (envZ : List (List Nat × Nat × Ps)) (z : Nd) (tz : Ty) (r4 : List Tok)
      (nx1 : Nat) (s0 : List (List Nat)) (nb : List Nat) (r5 : List Tok) (s1 : List (List Nat)) (r6 : List Tok) (envS : List (List Nat × Nat × Ps))
      (s : Nd) (ts' : Ty) (r7 : List Tok) (nx2 : Nat) (sh : Sh)
      (hfr : (findDef defs name).isSome = false) (hlp : isLoop fuel (.k 8 :: r) = true) (hty : pArrows fuel r = some (tys, .k 18 :: r1)) (hrev : tys.reverse = resT :: revSt)
      (hj : j = cntAt r1) (hjl : (revSt.reverse[j]?).any isNt = true) (hps : ps = stateKinds u (revSt.reverse.eraseIdx j)) (hres : res = trRes resT)
      (hnpw : npw = 1 + (ps.map Ps.width).foldl (· + ·) 0)
      (hz0 : armPre j r1 = some (z0, .num 0 :: r2)) (hz1 : armPat 0 r2 = some (z1, r3)) (hzn : (z0 ++ z1).eraseDups.length = (z0 ++ z1).length)
      (heZ : mkEnv 1 ps (z0 ++ z1) = some envZ) (hz : pExpr fuel { defs := defs, env := envZ.reverse, self := none } false r3 npw = some (z, tz, .k 18 :: r4, nx1))
      (htz : tyOk res tz = true) (hs0 : armPre j r4 = some (s0, .id nb :: .k 10 :: .num 1 :: r5)) (hs1 : armPat 0 r5 = some (s1, r6))
      (hsn : (nb :: (s0 ++ s1)).eraseDups.length = (s0 ++ s1).length + 1) (heS : mkEnv 1 ps (s0 ++ s1) = some envS)
      (hs : pExpr fuel { defs := defs, env := (nb, 0, .fuel) :: envS.reverse, self := some (name, ps), sres := res, sj := j } true r6 nx1 = some (s, ts', r7, nx2))
      (hts : sh = res ∧ ts'.join (.s res) = some (.s sh)) (hb1 : nx2 < 2 ^ 20) (hb2 : res.width < 2 ^ 20) :
      PDef fuel defs u (.k (if u then 21 else 1) :: .id name :: .k 8 :: r) { name, params := .fuel :: ps, res, resLst := false, npw, cj := j }
        { id := defs.length, npw, nslots := nx2, kind := 1, nres := res.width, body := .loop z s } r7
  | plain (name : List Nat) (ts : List Tok) (groups : List (List (List Nat) × TyR)) (r2 : List Tok) (resT : TyR) (r4 : List Tok)
      (env : List (List Nat × Nat × Ps)) (ps : List Ps) (npw : Nat) (b : Nd) (tb : Ty) (r5 : List Tok) (nx : Nat)
      (hfr : (findDef defs name).isSome = false) (hlp : isLoop fuel ts = false) (hbi : pBinders fuel true ts = some (groups, .k 8 :: r2)) (hty : pTy fuel r2 = some (resT, .k 9 :: r4))
      (hsl : bindSlots 0 u groups = (env, ps, npw))
      (hb : pExpr fuel { defs := defs, env := env.reverse, self := none } false r4 npw = some (b, tb, r5, nx)) (htb : tyOk (trRes resT) tb = true)
      (hb1 : nx < 2 ^ 20) (hb2 : (trRes resT).width < 2 ^ 20) :
      PDef fuel defs u (.k (if u then 21 else 1) :: .id name :: ts) { name, params := ps, res := trRes resT, resLst := (match resT with | .lst => true | _ => false), npw }
        { id := defs.length, npw, nslots := nx, kind := kindOf name, nres := (trRes resT).width, body := b } r5

theorem isLoop_k8 {fuel : Nat} {ts : List Tok} (h : isLoop fuel ts = true) : ∃ r tys r1, ts = .k 8 :: r ∧ pArrows fuel r = some (tys, .k 18 :: r1) := by
  unfold isLoop at h
  split at h
  · rename_i r
    split at h
    · rename_i tys r1 e; exact ⟨r, tys, r1, rfl, e⟩
    · cases h
  · cases h

theorem pDef_inv {fuel : Nat} {defs : List DefI} {ts : List Tok} {di : DefI} {da : DefA} {rest : List Tok} (h : pDef fuel defs ts = some (di, da, rest)) :
    ∃ u, PDef fuel defs u ts di da rest := by
  unfold pDef at h
  split at h
  case h_2 => cases h
  rename_i d name ts
  simp only at h
  split at h
  · cases h
  rename_i hfr
  obtain ⟨hd, hfr⟩ : d = (if d == 21 then 21 else 1) ∧ (findDef defs name).isSome = false := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfr; refine ⟨?_, hfr.2⟩
    clear h; by_cases e : d = 21 <;> simp_all
  rw [hd]; generalize (d == 21) = u at h ⊢; refine ⟨u, ?_⟩
  cases hlp : isLoop fuel ts with
  | true =>
    obtain ⟨r, tys, r1, rfl, hty⟩ := isLoop_k8 hlp
    simp only [hlp, hty, Option.bind_some] at h
    split at h
    case h_2 => cases h
    rename_i resT revSt hrev
    split at h
    · cases h
    rename_i hjl
    obtain ⟨⟨z0, q1⟩, hz0, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i r2
    obtain ⟨⟨z1, r3⟩, hz1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · cases h
    rename_i hzn
    obtain ⟨envZ, heZ, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨z, tz, q2, nx1⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · cases h
    rename_i htz
    split at h
    case h_2 => cases h
    rename_i r4
    obtain ⟨⟨s0, q3⟩, hs0, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i nb r5
    obtain ⟨⟨s1, r6⟩, hs1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · cases h
    rename_i hsn
    obtain ⟨envS, heS, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s, ts', r7, nx2⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i sh hts
    split at h
    · cases h
    rename_i hsh
    split at h
    · cases h
    rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [not_or, Nat.not_le] at hb
    exact .loop name r tys r1 resT revSt _ _ _ _ z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev rfl (by simpa using hjl) rfl rfl
      rfl hz0 hz1 (by simpa using hzn) heZ hz (by simpa using htz) hs0 hs1 (by simpa using hsn) heS hs ⟨by simpa using hsh, hts⟩ hb.1 hb.2
  | false =>
    simp only [hlp] at h
    obtain ⟨⟨groups, q1⟩, hbi, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i r2
    obtain ⟨⟨resT, q2⟩, hty, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i r4
    obtain ⟨⟨b, tb, r5, nx⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · cases h
    rename_i htb
    split at h
    · cases h
    rename_i hbd
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [not_or, Nat.not_le] at hbd
    exact .plain name ts groups r2 resT r4 _ _ _ b tb r5 nx hfr hlp hbi hty rfl hb (by simpa using htb) hbd.1 hbd.2

/-- `armPre` drops the names and commas -/
theorem armPre_eq : ∀ {j : Nat} {r : List Tok} {l : List (List Nat)} {r' : List Tok}, armPre j r = some (l, r') →
    l.length = j ∧ r = (l.flatMap fun a => [.id a, .k 15]) ++ r'
  | 0, _, _, _, h => by simp only [armPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | j + 1, r, l, r', h => by
    cases r with
    | nil => simp [armPre] at h
    | cons t r =>
    cases r with
    | nil => cases t <;> simp [armPre] at h
    | cons u r =>
      unfold armPre at h
      split at h
      · rename_i hj; cases hj
      · rename_i hj e; cases hj; cases e
        obtain ⟨⟨l0, r0⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨h2, h3⟩ := armPre_eq h1
        exact ⟨by simp [h2], by simp [h3]⟩
      · cases h
theorem armPre_le {j : Nat} {r : List Tok} {l : List (List Nat)} {r' : List Tok} (h : armPre j r = some (l, r')) : r'.length ≤ r.length := by
  have := (armPre_eq h).2; rw [this]; simp

theorem pArgs_len {f cx ps ts nx as r nx'} (h : pArgs f cx ps ts nx = some (as, r, nx')) : as.length = ps.length :=
  ((nd_all (P := fun _ => True) (by constructor <;> intros <;> trivial) f).2.2.2.2.2.1 _ _ _ _ _ _ _ h).1

end ParSpec
