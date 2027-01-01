/- JointLean (ENTRY-SRC): **`nano_theorem` read against Lean's own declarations**, with the front end as a
HYPOTHESIS. `FrontEndOk o leanDecls` says: the declarations con-leche parsed from Lean's export of the program
(`leanDecls`; the bytes → Declaration parse is con-leche's, trusted as for the prelude) agree with the emitted table
`o` def by def, up to the normalization of Testing/notes/archive/EXPR.md §3, applied to both sides:
* N1: for a recursive def, Lean's value is the right-hand side of its `f.eq_def` theorem (λ over its binders), not
  the `brecOn`-compiled kernel value;
* N2: matcher constants (`*.match_<i>`) are delta-unfolded (their stored value, at the use's universe levels);
* N4: binder names / infos: con-leche's terms have none;
* `let`s are inlined (`inlineLet`) and the result is β-normalized (`betaF`, fuel `k`); this also identifies the
  bridge's `let` encoding (`app (lam …)`) with Lean's `letE`;
* names: Lean's `f` is compared with the emitted entry named `f` (before the `nanoProg` renaming).
`FrontEndOk` (bundling `emitXs src = .ok o`) is NOT proved: it is the user's front-end step, like `hemit`. It IS the trust boundary (Lean's elaborator output = nano's emitted Exprs) and is
not gated: no script builds a `FrontEndOk` term (run_check.py compares on the S format; archive/NANO_LEAN.md, PAUSED).
The conclusions speak of models of the emitted program (`Consts`), not of `leanDecls`;
`FrontEndOk` only identifies Lean's main with the emitted one. -/
import Joint

namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc

universe w

/-- a definition's (level params, type, value) in a declaration list -/
def findDefn (lds : Array Declaration) (n : Name) : Option (List Name × Expr × Expr) :=
  lds.toList.findSome? fun
    | .defnDecl cv v _ => if cv.name == n then some (cv.levelParams, cv.type, v) else none
    | _ => none

/-- a theorem's statement in a declaration list -/
def findThmTy (lds : Array Declaration) (n : Name) : Option Expr :=
  lds.toList.findSome? fun
    | .thmDecl cv _ => if cv.name == n then some cv.type else none
    | _ => none

/-- `∀ xs, @Eq α lhs rhs` ↦ `λ xs, rhs` -/
def eqDefRhs : Expr → Option Expr
  | .forallE t b => (eqDefRhs b).map fun r => .lam t r
  | .app (.app (.app (.const n _) _) _) rhs => if n == NanoDen.nm "Eq" then some rhs else none
  | _ => none

/-- N1: Lean's value of `n`: its `eq_def` right-hand side when Lean stored one (a recursive def), else its value -/
def leanVal (lds : Array Declaration) (n : Name) : Option Expr :=
  match findThmTy lds (n.str "eq_def") with
  | some ty => eqDefRhs ty
  | none => (findDefn lds n).map (·.2.2)

def isMatcherName : Name → Bool
  | .str _ s => s.startsWith "match_"
  | _ => false

/-- N2: delta-unfold every matcher constant -/
def unfoldM (lds : Array Declaration) : Expr → Expr
  | .const n us =>
    if isMatcherName n then
      match findDefn lds n with
      | some (ks, _, v) => v.instantiateLevelParams ks us
      | none => .const n us
    else .const n us
  | .app f a => .app (unfoldM lds f) (unfoldM lds a)
  | .lam t b => .lam (unfoldM lds t) (unfoldM lds b)
  | .forallE t b => .forallE (unfoldM lds t) (unfoldM lds b)
  | .letE t v b => .letE (unfoldM lds t) (unfoldM lds v) (unfoldM lds b)
  | .proj s i e => .proj s i (unfoldM lds e)
  | e => e

/-- every `let` replaced by its body at the value -/
def inlineLet : Expr → Expr
  | .app f a => .app (inlineLet f) (inlineLet a)
  | .lam t b => .lam (inlineLet t) (inlineLet b)
  | .forallE t b => .forallE (inlineLet t) (inlineLet b)
  | .letE _ v b => (inlineLet b).instantiate1Lift (inlineLet v)
  | .proj s i e => .proj s i (inlineLet e)
  | e => e

/-- β-normalization with fuel -/
def betaF : Nat → Expr → Expr
  | 0, e => e
  | k + 1, .app f a =>
    match betaF k f with
    | .lam _ b => betaF k (b.instantiate1Lift (betaF k a))
    | f' => .app f' (betaF k a)
  | k + 1, .lam t b => .lam (betaF k t) (betaF k b)
  | k + 1, .forallE t b => .forallE (betaF k t) (betaF k b)
  | _ + 1, e => e

/-- the normal form both sides are compared in -/
def normF (lds : Array Declaration) (k : Nat) (e : Expr) : Expr :=
  betaF k (inlineLet (unfoldM lds e))

/-- the emitted table and Lean's declarations agree def by def in the normal form `normF` (at fuel `k`): every emitted
def has a Lean definition of the same name whose type and (N1) value normalize to the emitted ones -/
def DeclsMatch (o : List (String × X × X)) (lds : Array Declaration) (k : Nat) : Prop :=
  ∀ e ∈ o, ∃ ty v, (findDefn lds (trName e.1)).map (·.2.1) = some ty ∧ leanVal lds (trName e.1) = some v ∧
    normF lds k ty = normF lds k (tr e.2.1) ∧ normF lds k v = normF lds k (tr e.2.2)

/-- **the user's front-end step, as a hypothesis** (like `hemit`, a plain check, not proved here): nano accepts the
source, emitting `o`, and the emitted declarations are what Lean elaborates from the same source: they match the
declarations con-leche parsed from Lean's export (`lds`) in the normal form, at some fuel `k`. Both fields are
checked per program by running the code (`emitXs`; `DeclsMatch` at a chosen `k` is a finite comparison). -/
structure FrontEndOk (src : List UInt8) (o : List (String × X × X)) (lds : Array Declaration) : Prop where
  emits : emitXs src = .ok o
  decls : ∃ k, DeclsMatch o lds k

/-- **`nano_theorem` against Lean's declarations.** Hypotheses: the front end (`hfe`: nano accepts the source and its
emitted declarations are Lean's, see `FrontEndOk`) and the one prelude fact (`hpre`). Conclusion: Lean's `m` (as read
by `leanVal`) is, in the normal form, the emitted main, and `nano_theorem`'s conclusion holds for the emitted program,
whose `m` is that main. -/
theorem nano_theorem_lean (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    {leanDecls : Array Declaration} (hfe : FrontEndOk src o leanDecls)
    {pre : Array Declaration} (hpre : PreludeOk V pre) :
    (∃ (ty v : X) (k : Nat) (vL : Expr), ("m", ty, v) ∈ o ∧ leanVal leanDecls (trName "m") = some vL ∧
      normF leanDecls k vL = normF leanDecls k (tr v)) ∧
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  refine ⟨?_, nano_theorem V machine compile H src o pre ⟨hfe.emits, hpre⟩⟩
  have hm := Bridge.Gen.MainSig.emitXs_main hfe.emits
  unfold GenNorm.sigOf at hm
  obtain ⟨⟨ty, v⟩, hl, -⟩ := Option.bind_eq_some_iff.1 hm
  have hmem : ("m", ty, v) ∈ o := GenCases.lookup_mem hl
  obtain ⟨k, hk⟩ := hfe.decls
  obtain ⟨-, vL, -, hvL, -, hv⟩ := hk _ hmem
  exact ⟨ty, v, k, vL, hmem, hvL, hv⟩

end Joint
