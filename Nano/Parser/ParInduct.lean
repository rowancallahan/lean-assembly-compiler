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
      (hw : pExpr f cx false r nx = some (w, tw, .k 13 :: r2, nx1)) (hs : tyShape tw = some s)
      (hb : pExpr f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width) = some (b, tb, r3, nx3)),
    ME f cx false r nx w tw (.k 13 :: r2) nx1 →
    ME f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width) b tb r3 nx3 →
    ME (f + 1) cx tl (.k 2 :: .id x :: .k 9 :: r) nx (.letE nx1 s.width w b) tb r3 nx3
  letp : ∀ (cx : Cx) (tl : Bool) (x y : List Nat) (r : List Tok) (nx : Nat) (w : Nd) (tw : Ty) (r2 : List Tok) (nx1 : Nat)
      (l rr : Sh) (b : Nd) (tb : Ty) (r3 : List Tok) (nx3 : Nat)
      (hw : pExpr f cx false r nx = some (w, tw, .k 13 :: r2, nx1)) (hs : tyShape tw = some (.p l rr))
      (hb : pExpr f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2
        (nx1 + l.width + rr.width) = some (b, tb, r3, nx3)),
    ME f cx false r nx w tw (.k 13 :: r2) nx1 →
    ME f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2 (nx1 + l.width + rr.width) b tb r3 nx3 →
    ME (f + 1) cx tl (.k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) nx (.letE nx1 (l.width + rr.width) w b) tb r3 nx3
  ite : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (c : Nat) (r2 : List Tok) (nx1 : Nat)
      (b : Nd) (tb : Ty) (r4 : List Tok) (nx2 : Nat) (t : Nd) (tt : Ty) (r6 : List Tok) (nx3 : Nat)
      (e : Nd) (te : Ty) (r7 : List Tok) (nx4 : Nat) (ty : Ty)
      (ha : pBin f cx false 0 r nx = some (a, ta, .k c :: r2, nx1)) (hc : (c = 23) ∨ (c = 20))
      (hb : pBin f cx false 0 r2 nx1 = some (b, tb, .k 33 :: r4, nx2)) (hcm : cmpTy a ta b tb = true)
      (ht : pExpr f cx tl r4 nx2 = some (t, tt, .k 34 :: r6, nx3)) (he : pExpr f cx tl r6 nx3 = some (e, te, r7, nx4))
      (hj : tt.join te = some ty),
    MB f cx false 0 r nx a ta (.k c :: r2) nx1 → MB f cx false 0 r2 nx1 b tb (.k 33 :: r4) nx2 →
    ME f cx tl r4 nx2 t tt (.k 34 :: r6) nx3 → ME f cx tl r6 nx3 e te r7 nx4 →
    ME (f + 1) cx tl (.k 32 :: r) nx (.ite (if c = 23 then 1 else 2) a b t e) ty r7 nx4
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

/-- `pLoop`: stop (no operator, or one that binds less than `minp`), a shift by a numeral, or another operator -/
structure LoopCl (ML : Nat → MotL) (MB : Nat → MotB) (f : Nat) : Prop where
  ret : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (ts : List Tok) (nx : Nat), ML (f + 1) cx minp a ta ts nx a ta ts nx
  shift : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t k : Nat) (r' : List Tok) (nx op p : Nat)
      (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hu : isU ta = true) (ht : (t = 28) ∨ (t = 29))
      (hl : pLoop f cx minp (.bin op a (.const (UInt64.ofNat k))) (.s .uw) r' nx = some (e, ty, rr, nxr)),
    ML f cx minp (.bin op a (.const (UInt64.ofNat k))) (.s .uw) r' nx e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: .num k :: r') nx e ty rr nxr
  bin : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (tb : Ty)
      (r' : List Tok) (nx2 : Nat) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hu : isU ta = true) (ht : ¬ ((t = 28) ∨ (t = 29)))
      (hb : pBin f cx false (p + 1) r nx = some (b, tb, r', nx2)) (hub : isU tb = true)
      (hl : pLoop f cx minp (.bin op a b) (.s .uw) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b tb r' nx2 → ML f cx minp (.bin op a b) (.s .uw) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: r) nx e ty rr nxr
  /-- a numeral, then a `UInt<k>` operand -/
  binLU : ∀ (cx : Cx) (minp : Nat) (a : Nd) (ta : Ty) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (k : UW)
      (r' : List Tok) (nx2 : Nat) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (hu : isU ta = true) (ht : ¬ ((t = 28) ∨ (t = 29)))
      (hb : pBin f cx false (p + 1) r nx = some (b, .s (.un k), r', nx2)) (hlit : litU k.bits a ta = true)
      (hl : pLoop f cx minp (binU k.bits op a b) (.s (.un k)) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b (.s (.un k)) r' nx2 → ML f cx minp (binU k.bits op a b) (.s (.un k)) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a ta (.k t :: r) nx e ty rr nxr
  /-- a `UInt<k>` value shifted by a numeral -/
  shiftU : ∀ (cx : Cx) (minp : Nat) (a : Nd) (k : UW) (t n : Nat) (r' : List Tok) (nx op p : Nat)
      (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (ht : (t = 28) ∨ (t = 29))
      (hl : pLoop f cx minp (shiftU k.bits op a n) (.s (.un k)) r' nx = some (e, ty, rr, nxr)),
    ML f cx minp (shiftU k.bits op a n) (.s (.un k)) r' nx e ty rr nxr →
    ML (f + 1) cx minp a (.s (.un k)) (.k t :: .num n :: r') nx e ty rr nxr
  /-- a `UInt<k>` left operand and a `UInt<k>` / numeral right operand -/
  binU : ∀ (cx : Cx) (minp : Nat) (a : Nd) (k : UW) (t : Nat) (r : List Tok) (nx op p : Nat) (b : Nd) (tb : Ty)
      (r' : List Tok) (nx2 : Nat) (e : Nd) (ty : Ty) (rr : List Tok) (nxr : Nat)
      (hop : opInfo t = some (op, p)) (hp : ¬ p < minp) (ht : ¬ ((t = 28) ∨ (t = 29)))
      (hb : pBin f cx false (p + 1) r nx = some (b, tb, r', nx2)) (hub : okUn k b tb = true)
      (hl : pLoop f cx minp (binU k.bits op a b) (.s (.un k)) r' nx2 = some (e, ty, rr, nxr)),
    MB f cx false (p + 1) r nx b tb r' nx2 → ML f cx minp (binU k.bits op a b) (.s (.un k)) r' nx2 e ty rr nxr →
    ML (f + 1) cx minp a (.s (.un k)) (.k t :: r) nx e ty rr nxr

/-- `pApp`: a prim application, an atom, a tail self-call (CONTINUE), a non-tail self-call (G5), a call of an earlier def -/
structure AppCl (MA : Nat → MotE) (MG : Nat → MotG) (MT : Nat → MotE) (MC : Nat → MotC) (f : Nat) : Prop where
  prim : ∀ (cx : Cx) (tl : Bool) (t : Nat) (r : List Tok) (nx pid : Nat) (ps : List Ps) (rs : Sh) (as : List (Nd × Ty))
      (r1 : List Tok) (nx1 : Nat)
      (hp : primSig t = some (pid, ps, rs)) (hg : pArgs f cx ps r nx = some (as, r1, nx1)),
    MG f cx ps r nx as r1 nx1 → MA (f + 1) cx tl (.k t :: r) nx (.prim pid (dropInp ps (as.map (·.1)))) (.s rs) r1 nx1
  atom : ∀ (cx : Cx) (tl : Bool) (ts : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r : List Tok) (nx' : Nat)
      (ht : pAtom f cx tl ts nx = some (e, ty, r, nx'))
      (hft : ∀ (tl' : Bool), pApp (f + 1) cx tl' ts nx = pAtom f cx tl' ts nx),
    MT f cx tl ts nx e ty r nx' → MA (f + 1) cx tl ts nx e ty r nx'
  cont : ∀ (cx : Cx) (n fn : List Nat) (r1 : List Tok) (nx : Nat) (sn : List Nat) (sps : List Ps) (s0 : Nat)
      (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (hn : findEnv cx.env n = none) (hself : cx.self = some (sn, sps)) (hsn : (sn == n) = true)
      (hfn : findEnv cx.env fn = some (s0, .fuel)) (hg : pArgs f cx sps r1 nx = some (as, r2, nx2))
      (hne : dropInp sps (as.map (·.1)) ≠ []),
    MG f cx sps r1 nx as r2 nx2 →
    MA (f + 1) cx true (.id n :: .id fn :: r1) nx (.cont (mkPairFlat (dropInp sps (as.map (·.1))))) .bot r2 nx2
  self : ∀ (cx : Cx) (n fn : List Nat) (r1 : List Tok) (nx : Nat) (sn : List Nat) (sps : List Ps) (s0 : Nat)
      (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (hn : findEnv cx.env n = none) (hself : cx.self = some (sn, sps)) (hsn : (sn == n) = true)
      (hfn : findEnv cx.env fn = some (s0, .fuel)) (hg : pArgs f cx sps r1 nx = some (as, r2, nx2)),
    MG f cx sps r1 nx as r2 nx2 →
    MA (f + 1) cx false (.id n :: .id fn :: r1) nx (.call cx.defs.length (.loc 0 1 :: dropInp sps (as.map (·.1)))) (.s cx.sres) r2 nx2
  call : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r' : List Tok) (nx' : Nat)
      (hn : findEnv cx.env n = none) (hc : pCallDef f cx n r nx = some (e, ty, r', nx'))
      (hft : ∀ (tl' : Bool), pApp (f + 1) cx tl' (.id n :: r) nx = pCallDef f cx n r nx),
    MC f cx n r nx e ty r' nx' → MA (f + 1) cx tl (.id n :: r) nx e ty r' nx'
  /-- the conversion `toU32 a` -/
  to32 : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat)
      (hn : findEnv cx.env n = none) (hcv : convName cx n = true) (h32 : n = TOU32)
      (ha : pAtom f cx false r nx = some (a, ta, r1, nx1)) (hu : isU ta = true),
    MT f cx false r nx a ta r1 nx1 → MA (f + 1) cx tl (.id n :: r) nx (toU32Nd a) (.s (.un .w32)) r1 nx1
  /-- the conversion `toU64 a` -/
  to64 : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat)
      (hn : findEnv cx.env n = none) (hcv : convName cx n = true) (h32 : ¬ n = TOU32)
      (ha : pAtom f cx false r nx = some (a, ta, r1, nx1)) (hu : okUn .w32 a ta = true),
    MT f cx false r nx a ta r1 nx1 → MA (f + 1) cx tl (.id n :: r) nx (toU64Nd a) (.s .uw) r1 nx1

/-- `pCallDef`: the call of an earlier def -/
structure CallCl (MC : Nat → MotC) (MG : Nat → MotG) (f : Nat) : Prop where
  call : ∀ (cx : Cx) (n : List Nat) (r : List Tok) (nx id : Nat) (d : DefI) (as : List (Nd × Ty)) (r1 : List Tok) (nx1 : Nat)
      (hd : findDef cx.defs n = some (id, d)) (hg : pArgs f cx d.params r nx = some (as, r1, nx1)),
    MG f cx d.params r nx as r1 nx1 → MC (f + 1) cx n r nx (.call id (dropInp d.params (as.map (·.1)))) (.s d.res) r1 nx1

/-- `pArgs`: one atom per parameter -/
structure ArgsCl (MG : Nat → MotG) (MT : Nat → MotE) (f : Nat) : Prop where
  nil : ∀ (cx : Cx) (ts : List Tok) (nx : Nat), MG (f + 1) cx [] ts nx [] ts nx
  cons : ∀ (cx : Cx) (p : Ps) (ps : List Ps) (ts : List Tok) (nx : Nat) (a : Nd) (ta : Ty) (r1 : List Tok) (nx1 : Nat)
      (as : List (Nd × Ty)) (r2 : List Tok) (nx2 : Nat)
      (ha : pAtom f cx false ts nx = some (a, ta, r1, nx1)) (hm : tyMatchN p a ta = true)
      (hg : pArgs f cx ps r1 nx1 = some (as, r2, nx2)),
    MT f cx false ts nx a ta r1 nx1 → MG f cx ps r1 nx1 as r2 nx2 → MG (f + 1) cx (p :: ps) ts nx ((a, ta) :: as) r2 nx2

/-- `pAtom`: numeral, `[]`, `bnew`, a variable, the input, a constant def, `( e )`, a tuple `( e1 , … )` -/
structure AtomCl (MT : Nat → MotE) (ME : Nat → MotE) (MU : Nat → MotU) (f : Nat) : Prop where
  num : ∀ (cx : Cx) (tl : Bool) (k : Nat) (r : List Tok) (nx : Nat),
    MT (f + 1) cx tl (.num k :: r) nx (.const (UInt64.ofNat k)) .lit r nx
  lnil : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat), MT (f + 1) cx tl (.k 30 :: .k 31 :: r) nx (.prim 5 []) (.s .ls) r nx
  bnew : ∀ (cx : Cx) (tl : Bool) (r : List Tok) (nx : Nat), MT (f + 1) cx tl (.k 43 :: r) nx (.prim 5 []) (.s .bf) r nx
  var : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx slot : Nat) (s : Sh)
      (hn : findEnv cx.env n = some (slot, .sh s)),
    MT (f + 1) cx tl (.id n :: r) nx (.loc slot s.width) (.s s) r nx
  inp : ∀ (cx : Cx) (tl : Bool) (n : List Nat) (r : List Tok) (nx slot : Nat) (hn : findEnv cx.env n = some (slot, .inp)),
    MT (f + 1) cx tl (.id n :: r) nx (.loc slot 0) .inp r nx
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
      obtain ⟨⟨b, tb, r3, nx3⟩, hb, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact c.let_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hb (hE _ _ _ _ _ _ _ _ hw) (hE _ _ _ _ _ _ _ _ hb)
    · cases h
  · fuel_eq
    obtain ⟨⟨w, tw, r1, nx1⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · rename_i hs
      obtain ⟨⟨b, tb, r3, nx3⟩, hb, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact c.letp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hb (hE _ _ _ _ _ _ _ _ hw) (hE _ _ _ _ _ _ _ _ hb)
    · cases h
  · fuel_eq
    obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · split at h
      · rename_i hc
        obtain ⟨⟨b, tb, r3, nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i hcm
          obtain ⟨⟨t, tt, r5, nx3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h
          split at h
          · obtain ⟨⟨el, te, r7, nx4⟩, hel, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨ty', hj, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
            exact c.ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hc hb hcm ht hel hj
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
          split at h
          · rename_i ht
            split at h
            · exact c.shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp hu ht h (hL _ _ _ _ _ _ _ _ _ _ h)
            · cases h
          · rename_i ht
            obtain ⟨⟨b, tb, r', nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
            simp only at h
            split at h
            · rename_i hub
              exact c.bin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp hu ht hb hub h
                (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
            · split at h
              · split at h
                · rename_i hlit
                  exact c.binLU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp hu ht hb hlit h
                    (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
                · cases h
              · cases h
        · split at h
          · split at h
            · rename_i ht
              split at h
              · exact c.shiftU _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp ht h (hL _ _ _ _ _ _ _ _ _ _ h)
              · cases h
            · rename_i ht
              obtain ⟨⟨b, tb, r', nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · rename_i hub
                exact c.binU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop hp ht hb hub h
                  (hB _ _ _ _ _ _ _ _ _ hb) (hL _ _ _ _ _ _ _ _ _ _ h)
              · cases h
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
    · rename_i hp
      obtain ⟨⟨as, r1, nx1⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact c.prim _ _ _ _ _ _ _ _ _ _ _ hp hg (hG _ _ _ _ _ _ _ hg)
    · rename_i hp
      exact c.atom _ _ _ _ _ _ _ _ h (fun _ => by simp only [pApp, hp]) (hT _ _ _ _ _ _ _ _ h)
  · fuel_eq
    split at h
    · rename_i hn
      exact c.atom _ _ _ _ _ _ _ _ h (fun _ => by simp only [pApp, hn]) (hT _ _ _ _ _ _ _ _ h)
    · rename_i hn
      split at h
      · rename_i hcv
        obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i h32
          split at h
          · rename_i hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact c.to32 _ _ _ _ _ _ _ _ _ hn hcv h32 ha hu (hT _ _ _ _ _ _ _ _ ha)
          · cases h
        · rename_i h32
          split at h
          · rename_i hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact c.to64 _ _ _ _ _ _ _ _ _ hn hcv h32 ha hu (hT _ _ _ _ _ _ _ _ ha)
          · cases h
      rename_i hcv
      split at h
      · rename_i hself
        split at h
        · rename_i hsn
          split at h
          · rename_i htl; subst htl
            split at h
            · split at h
              · rename_i hfn
                obtain ⟨⟨as, r2, nx2⟩, hg, h⟩ := Option.bind_eq_some_iff.1 h
                simp only at h
                split at h
                · cases h
                · rename_i hne
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  exact c.cont _ _ _ _ _ _ _ _ _ _ _ hn hself hsn hfn hg
                    (hne := fun e0 => hne e0) (hG _ _ _ _ _ _ _ hg)
              · cases h
            · cases h
          · rename_i htl; simp only [Bool.not_eq_true] at htl; subst htl
            split at h
            · split at h
              · rename_i hfn
                obtain ⟨⟨as, r2, nx2⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
                simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
                exact c.self _ _ _ _ _ _ _ _ _ _ _ hn hself hsn hfn hg (hG _ _ _ _ _ _ _ hg)
              · cases h
            · cases h
        · rename_i hsn
          exact c.call _ _ _ _ _ _ _ _ _ hn h (fun _ => by simp only [pApp, hn, hcv, hself, hsn]; rfl) (hC _ _ _ _ _ _ _ _ h)
      · rename_i hself
        exact c.call _ _ _ _ _ _ _ _ _ hn h (fun _ => by simp only [pApp, hn, hcv, hself]; rfl) (hC _ _ _ _ _ _ _ _ h)
  · fuel_eq
    exact c.atom _ _ _ _ _ _ _ _ h (fun _ => pApp.eq_4 _ _ _ _ _ ‹_› ‹_›) (hT _ _ _ _ _ _ _ _ h)

theorem pCallDef_step {MC : Nat → MotC} {MG : Nat → MotG} {f : Nat} (c : CallCl MC MG f) (hG : HG MG f) : HC MC (f + 1) := by
  intro cx n ts nx e ty r nx' h
  unfold pCallDef at h
  split at h
  · rename_i hd
    obtain ⟨⟨as, r1, nx1⟩, hg, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact c.call _ _ _ _ _ _ _ _ _ hd hg (hG _ _ _ _ _ _ _ hg)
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
    · cases h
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
  ite : ∀ (c : Nat) (a b t e : Nd), P a → P b → P t → P e → P (.ite c a b t e)
  letE : ∀ (slot w : Nat) (x b : Nd), P x → P b → P (.letE slot w x b)
  pair : ∀ (cs : List Nd), (∀ c ∈ cs, P c) → P (.pair cs)
  call : ∀ (id : Nat) (as : List Nd), (∀ a ∈ as, P a) → P (.call id as)
  prim : ∀ (t pid : Nat) (ps : List Ps) (rs : Sh) (xs : List Nd), primSig t = some (pid, ps, rs) →
    xs.length = ps.length → (∀ x ∈ xs, P x) → P (.prim pid (dropInp ps xs))
  nil : P (.prim 5 [])
  cont : ∀ (e : Nd), P e → P (.cont e)

theorem NdCl.mkPairFlat {P : Nd → Prop} (c : NdCl P) (cs : List Nd) (h : ∀ x ∈ cs, P x) : P (mkPairFlat cs) := by
  match cs with
  | [x] => exact h x (by simp)
  | [] => exact c.pair _ h
  | _ :: _ :: _ => exact c.pair _ h

/-- the `UInt<k>` forms are `bin` / `const` nodes (and `len'` for the `toU32` marker) -/
theorem NdCl.maskU {P : Nd → Prop} (c : NdCl P) (k : Nat) (e : Nd) (h : P e) : P (maskU k e) :=
  c.bin _ _ _ (c.bin _ _ _ h (c.const _)) (c.const _)
theorem NdCl.binU {P : Nd → Prop} (c : NdCl P) (k op : Nat) (a b : Nd) (ha : P a) (hb : P b) : P (binU k op a b) := by
  unfold ParSpec.binU; split
  · exact c.maskU _ _ (c.bin _ _ _ ha hb)
  · exact c.bin _ _ _ ha hb
theorem NdCl.shiftU {P : Nd → Prop} (c : NdCl P) (k op : Nat) (a : Nd) (n : Nat) (ha : P a) : P (shiftU k op a n) := by
  unfold ParSpec.shiftU; simp only; split
  · exact c.maskU _ _ (c.bin _ _ _ ha (c.bin _ _ _ (c.const _) (c.const _)))
  · exact c.bin _ _ _ ha (c.bin _ _ _ (c.const _) (c.const _))
theorem NdCl.toU32Nd {P : Nd → Prop} (c : NdCl P) (e : Nd) (h : P e) : P (toU32Nd e) := by
  have hl : P (.prim 1 []) := c.prim 39 1 [.inp] .nt [.const 0] rfl rfl (fun x _ => by
    have : x = .const 0 := by simpa using ‹x ∈ [Nd.const 0]›
    rw [this]; exact c.const _)
  exact c.bin _ _ _ (c.maskU _ _ h) (c.bin _ _ _ hl hl)
theorem NdCl.toU64Nd {P : Nd → Prop} (c : NdCl P) (e : Nd) (h : P e) : P (toU64Nd e) := c.bin _ _ _ h (c.const _)

/-- the arguments of a call: the non-input ones of `P` argument nodes -/
theorem NdCl.args {P : Nd → Prop} {as : List (Nd × Ty)} (h : ∀ x ∈ as, P x.1) (ps : List Ps) :
    ∀ x ∈ dropInp ps (as.map (·.1)), P x := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact h y hy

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
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ nw nb; exact c.letE _ _ _ _ nw nb
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ nw nb; exact c.letE _ _ _ _ nw nb
  case E.ite =>
    intro cx tl r nx a ta k r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ na nb nt ne
    exact c.ite _ _ _ _ _ na nb nt ne
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na nl; exact nl na
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl na
  case L.shift =>
    intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl na; exact nl (c.bin _ _ _ na (c.const _))
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl na; exact nl (c.bin _ _ _ na nb)
  case L.binLU =>
    intro cx minp a ta t r nx op p b k r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl na; exact nl (c.binU _ _ _ _ na nb)
  case L.shiftU =>
    intro cx minp a k t n r' nx op p e ty rr nxr _ _ _ _ nl na; exact nl (c.shiftU _ _ _ _ na)
  case L.binU =>
    intro cx minp a k t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl na; exact nl (c.binU _ _ _ _ na nb)
  case A.to32 =>
    intro cx tl n r nx a ta r1 nx1 _ _ _ _ _ na; exact c.toU32Nd _ na
  case A.to64 =>
    intro cx tl n r nx a ta r1 nx1 _ _ _ _ _ na; exact c.toU64Nd _ na
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ng
    exact c.prim _ _ _ _ _ hp (by simp [ng.1]) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy)
  case A.cont =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    exact c.cont _ (c.mkPairFlat _ (NdCl.args ng.2 _))
  case A.self =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ ng
    refine c.call _ _ (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact c.loc _ _
    · exact NdCl.args ng.2 _ x hx
  case C =>
    intro cx n r nx id d as r1 nx1 _ _ ng; exact c.call _ _ (NdCl.args ng.2 _)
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
  case T.const =>
    intros; exact c.call _ _ (fun _ h => by simp at h)
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3
    exact c.pair _ (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2
    exact c.pair _ (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> assumption)

theorem pExpr_nd {P : Nd → Prop} (c : NdCl P) {f : Nat} {cx : Cx} {tl : Bool} {ts : List Tok} {nx : Nat} {e : Nd} {ty : Ty}
    {r : List Tok} {nx' : Nat} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : P e :=
  (nd_all c f).1 _ _ _ _ _ _ _ _ h

end ParSpec
