/- Bridge.EvSkeleton: the Ev induction (DENOTES_SPIKE.md §3, task 5) against a STANDALONE trimmed copy of
con-leche's `Denotes` (`D` below; this file does not import con-leche).

Shape of the result (`ev_denotes`): if `Ev P env e v`, then whatever `tr e` denotes at `ρE env` is `enc v`
("uniqueness" form).  EXISTENCE of the denotation is not claimed here: in the real bridge it comes from
`Model.mem` (every subterm of a stored `f = body` theorem denotes), see Transfer.lean `Inhab.eq`.

The per-constant facts are the fields of `Facts`, ONE PER Ev RULE THAT TOUCHES A CONSTANT.  Each field is a
local statement about one head constant applied to denoted arguments; in the real bridge each is a transfer
from one or two stored theorems + typing (Transfer.lean).  The skeleton does the plumbing: application
spines, environments (`ρE`), binders (let as a beta-redex, Prod.casesOn, Nat.casesOn), argument lists and
calls (`strip`, `vs.reverse`).

STATUS: proved, no sorry (the `Facts` fields are HYPOTHESES, i.e. the open per-constant lemmas).
NOT on the headline path: `Facts` here quantify over arbitrary type/instance arguments, so they cannot all hold
in a real model; the general theorem (`GenMain.general_frag`) is stated against real con-leche instead.  This file
keeps the trimmed `D`, `tr`, the inversions and `PrimFacts`/`BinFacts`; other files use only `Fa2` (Gen/InferN). -/
import Nano.Expr.Correct

namespace Bridge.Skel
open ExprSpec

/-! ## trimmed `Denotes` (con-leche ConLeche/Denotes.lean:134; rules bvar 137, const 144, app 151, lam 157,
natLit 184).  Levels are nano's `List Nat` and passed to `cval` (con-leche: `Level.substFn`); the set
operations `app`, `∈`, `lamR` are parameters; `lam`'s regime is dropped (Transfer.lean `beta` shows beta holds
in both regimes). -/

inductive E | bvar (i : Nat) | const (n : String) (ls : List Nat) | app (f a : E) | lam (t b : E)
  | forallE (t b : E) | lit (k : Nat)

def natLitToConstructor : Nat → E    -- ConLeche/Kernel/CoreDefs.lean:123
  | 0 => .const "Nat.zero" []
  | k + 1 => .app (.const "Nat.succ" []) (.lit k)

def push {S : Type} (x : S) (ρ : Nat → S) : Nat → S    -- ConLeche/Denotes.lean:118
  | 0 => x
  | i + 1 => ρ i

section
variable {S : Type} (sapp : S → S → S) (mem : S → S → Prop) (lamS : S → (S → S) → S)
  (cval : String → List Nat → S)

inductive D : (Nat → S) → E → S → Prop
  | bvar {ρ i} : D ρ (.bvar i) (ρ i)
  | const {ρ n ls} : D ρ (.const n ls) (cval n ls)
  | app {ρ f a F X} : D ρ f F → D ρ a X → D ρ (.app f a) (sapp F X)
  | lam {ρ t b A F} : D ρ t A → (∀ x, mem x A → D (push x ρ) b (F x)) → D ρ (.lam t b) (lamS A F)
  | natLit {ρ k X} : D ρ (natLitToConstructor k) X → D ρ (.lit k) X
end

/-- nano's Expr → the term language.  `let` is emitted as a beta-redex (allowed change, DENOTES_SPIKE §2). -/
def tr : X → E
  | .bv i => .bvar i
  | .c n ls => .const n ls
  | .app f a => .app (tr f) (tr a)
  | .lam t b => .lam (tr t) (tr b)
  | .pi t b => .forallE (tr t) (tr b)
  | .lt _ t v b => .app (.lam (tr t) (tr b)) (tr v)
  | .nat k => .lit k

variable {S : Type} {sapp : S → S → S} {mem : S → S → Prop} {lamS : S → (S → S) → S}
  {cval : String → List Nat → S}

/-- the variable environment of an Ev environment (head = bvar 0) -/
def ρE (enc : ExprSpec.V → S) (junk : S) (env : List ExprSpec.V) (i : Nat) : S :=
  (env[i]?.map enc).getD junk

/-- `List.Forall₂` (not in core): pointwise relation of two lists -/
inductive Fa2 {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Fa2 r [] []
  | cons {a b as bs} : r a b → Fa2 r as bs → Fa2 r (a :: as) (b :: bs)

/-! ## inversions -/

theorem D_app_inv {ρ : Nat → S} {f a : E} {R : S} (h : D sapp mem lamS cval ρ (.app f a) R) :
    ∃ F X, D sapp mem lamS cval ρ f F ∧ D sapp mem lamS cval ρ a X ∧ R = sapp F X := by
  cases h with
  | app hf ha => exact ⟨_, _, hf, ha, rfl⟩


/-! ## the per-rule facts (open lemmas of the real bridge) -/

/-- What the model must give, one field per constant-touching Ev rule.  `H` is always what the head with its
type/instance arguments denotes; the value arguments are encodings (the IH has already been used). -/
structure Facts (sapp : S → S → S) (mem : S → S → Prop) (lamS : S → (S → S) → S)
    (cval : String → List Nat → S) (P : Prog) (enc : ExprSpec.V → S) (junk : S) : Prop where
  /-- `have x : t := v; b` as `(λ t. b) v`: beta + typing of the let value (`enc a ∈ ⟦t⟧`) -/
  letβ : ∀ {env nd t v b a R}, Ev P env v a →
    D sapp mem lamS cval (ρE enc junk env) (tr (.lt nd t v b)) R →
    D sapp mem lamS cval (ρE enc junk (a :: env)) (tr b) R
  litU : ∀ {ρ ls k i R}, D sapp mem lamS cval ρ (tr (apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i])) R →
    R = enc (.w (UInt64.ofNat k))
  litN : ∀ {ρ ls k i R}, D sapp mem lamS cval ρ (tr (apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i])) R →
    R = enc (.n k)
  bin : ∀ {ρ n ls t1 t2 t3 i H x y z}, binV n x y = some z →
    D sapp mem lamS cval ρ (tr (apps (.c n ls) [t1, t2, t3, i])) H →
    sapp (sapp H (enc (.w x))) (enc (.w y)) = enc (.w z)
  /-- ite: `H` = ⟦ite T c d⟧; the condition is given by its `EvB` derivation -/
  ite : ∀ {env ls T c d bc H Xt Xe}, EvB P env c bc →
    D sapp mem lamS cval (ρE enc junk env) (tr (apps (.c "ite" ls) [T, c, d])) H →
    sapp (sapp H Xt) Xe = if bc then Xt else Xe
  pair : ∀ {ρ ls A B H x y}, D sapp mem lamS cval ρ (tr (apps (.c "Prod.mk" ls) [A, B])) H →
    sapp (sapp H (enc x)) (enc y) = enc (.p x y)
  /-- Prod.casesOn iota + beta twice (+ typing of the components) -/
  cases : ∀ {ρ ls A B M T1 T2 body H L x y R},
    D sapp mem lamS cval ρ (tr (apps (.c "Prod.casesOn" ls) [A, B, M])) H →
    D sapp mem lamS cval ρ (tr (.lam T1 (.lam T2 body))) L → R = sapp (sapp H (enc (.p x y))) L →
    D sapp mem lamS cval (push (enc y) (push (enc x) ρ)) (tr body) R
  natZ : ∀ {ρ ls M H Z L}, D sapp mem lamS cval ρ (tr (apps (.c "Nat.casesOn" ls) [M])) H →
    sapp (sapp (sapp H (enc (.n 0))) Z) L = Z
  /-- Nat.casesOn succ iota + beta (+ typing of `k`) -/
  natS : ∀ {ρ ls M T s H Z L k R}, D sapp mem lamS cval ρ (tr (apps (.c "Nat.casesOn" ls) [M])) H →
    D sapp mem lamS cval ρ (tr (.lam T s)) L → R = sapp (sapp (sapp H (enc (.n (k + 1)))) Z) L →
    D sapp mem lamS cval (push (enc (.n k)) ρ) (tr s) R
  nil : ∀ {ρ ls T R}, D sapp mem lamS cval ρ (tr (.app (.c "List.nil" ls) T)) R → R = enc (.l [])
  prim : ∀ {n : String} {vs : List ExprSpec.V} {r : ExprSpec.V}, ExprSpec.prim n vs = some r → (vs.map enc).foldl sapp (cval n []) = enc r
  /-- a program def: its stored equation `∀ xs, f xs = body` + typing of the arguments; `hb` is the
  induction hypothesis for the body (uniqueness), existence comes from `mem` -/
  call : ∀ {n : String} {vs : List ExprSpec.V} {body b : X} {r : ExprSpec.V}, P.lookup n = some body → strip vs.length body = some b →
    (∀ R, D sapp mem lamS cval (ρE enc junk vs.reverse) (tr b) R → R = enc r) →
    (vs.map enc).foldl sapp (cval n []) = enc r

/-! ## the induction -/

section
variable {P : Prog} {enc : ExprSpec.V → S} {junk : S} (F : Facts sapp mem lamS cval P enc junk)
include F

omit F in


end


/-! ## `Facts.prim` and `Facts.bin` split per op (the form of DENOTES-S2's `BridgeOpsSet` lemmas: `len'_set`,
`len64_set`, `rd_set`, `put_set`, `bget_set`, `bset_set`, `bpush_set`; `bnew` is the constructor encoding) -/

structure PrimFacts (sapp : S → S → S) (cval : String → List Nat → S) (enc : ExprSpec.V → S) : Prop where
  rd : ∀ x i, sapp (sapp (cval "rd" []) (enc (.l x))) (enc (.w i)) = enc (.w (x.getD i.toNat 0).toUInt64)
  len : ∀ x, sapp (cval "len" []) (enc (.l x)) = enc (.w x.length.toUInt64)
  len' : ∀ x, sapp (cval "len'" []) (enc (.l x)) = enc (.n x.length)
  put : ∀ o v, sapp (sapp (cval "put" []) (enc (.l o))) (enc (.w v)) = enc (.l (o ++ [v.toUInt8]))
  bnew : cval "bnew" [] = enc (.b [])
  bsize : ∀ b, sapp (cval "bsize" []) (enc (.b b)) = enc (.w b.length.toUInt64)
  bget : ∀ b i, sapp (sapp (cval "bget" []) (enc (.b b))) (enc (.w i)) = enc (.w (b.getD i.toNat 0))
  bset : ∀ b i v, sapp (sapp (sapp (cval "bset" []) (enc (.b b))) (enc (.w i))) (enc (.w v)) =
    enc (.b (b.set i.toNat v))
  bpush : ∀ b v, sapp (sapp (cval "bpush" []) (enc (.b b))) (enc (.w v)) = enc (.b (b ++ [v]))

theorem PrimFacts.prim {enc : ExprSpec.V → S} (F : PrimFacts sapp cval enc) :
    ∀ {n : String} {vs : List ExprSpec.V} {r : ExprSpec.V}, ExprSpec.prim n vs = some r →
      (vs.map enc).foldl sapp (cval n []) = enc r := by
  intro n vs r h
  unfold ExprSpec.prim at h
  split at h <;> (try cases h) <;> simp only [List.map, List.foldl]
  · exact F.rd _ _
  · exact F.len _
  · exact F.len' _
  · exact F.put _ _
  · exact F.bnew
  · exact F.bsize _
  · exact F.bget _ _
  · exact F.bset _ _ _
  · exact F.bpush _ _

/-- one field per `.bin` op: the head (with its type and instance arguments) acts as the UInt64 op -/
structure BinFacts (sapp : S → S → S) (mem : S → S → Prop) (lamS : S → (S → S) → S)
    (cval : String → List Nat → S) (enc : ExprSpec.V → S) : Prop where
  op : ∀ {n ρ ls t1 t2 t3 i H} (f : UInt64 → UInt64 → UInt64), (∀ x y, binV n x y = some (f x y)) →
    D sapp mem lamS cval ρ (tr (apps (.c n ls) [t1, t2, t3, i])) H →
    ∀ x y, sapp (sapp H (enc (.w x))) (enc (.w y)) = enc (.w (f x y))

theorem binV_some {n : String} {x y z : UInt64} (h : binV n x y = some z) :
    ∃ f : UInt64 → UInt64 → UInt64, (∀ a b, binV n a b = some (f a b)) ∧ z = f x y := by
  unfold binV at h ⊢
  split at h <;> first
    | (cases h; exact ⟨_, fun _ _ => rfl, rfl⟩)
    | cases h

theorem BinFacts.bin {enc : ExprSpec.V → S} (F : BinFacts sapp mem lamS cval enc) :
    ∀ {ρ n ls t1 t2 t3 i H x y z}, binV n x y = some z →
      D sapp mem lamS cval ρ (tr (apps (.c n ls) [t1, t2, t3, i])) H →
      sapp (sapp H (enc (.w x))) (enc (.w y)) = enc (.w z) := by
  intro ρ n ls t1 t2 t3 i H x y z hz hH
  obtain ⟨f, hf, rfl⟩ := binV_some hz
  exact F.op f hf hH x y

end Bridge.Skel
