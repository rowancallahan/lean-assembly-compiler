/- Mask and field facts for ArmBlock's Nat-built words (`ArmBlock.movz`, `addi`, …): the premises of the `dm_*`
lemmas, for symbolic register numbers and immediates in range. `mask32` decides the opcode mask bit by bit. -/
import Blocks.ArmBlockDefs
import Blocks.Base
set_option linter.unusedSimpArgs false
namespace Proven.Apc.Blocks

abbrev wd (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

theorem fin32 : ∀ j < 32, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
    j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
    j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by intro j hj; omega

set_option hygiene false in
/-- `wd n &&& K = C` for `n` = literal opcode + bounded fields: bit by bit, each by `omega` -/
macro "mask32" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  rcases fin32 j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp <;> omega))

/-- a field of `wd n`, as a number -/
theorem fld (n i k : Nat) : ((wd n).extractLsb' i k).toNat = n % 2 ^ 32 / 2 ^ i % 2 ^ k := by
  simp [Nat.shiftRight_eq_div_pow]

/-- a field equation `(wd n).extractLsb' i k).toNat = v` -/
macro "fldt" : tactic => `(tactic| (rw [fld]; omega))
/-- an immediate equation `((wd n).extractLsb' i k).setWidth 64 = BitVec.ofNat 64 v` -/
-- by `rw`, not `simp [Nat.shiftRight_eq_div_pow]`: on a word with three fields (`movk`/`movn`/`movz` with `hw`) the kernel
-- spent ~70 s and ~10 GB on the `simp` proof term (Testing/notes/ARM_SPEED.md)
macro "immt" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, fld, BitVec.toNat_ofNat]; omega))

open Lean in
/-- the subterms `BitVec.toNat x` of `e` whose `x` mentions a `wd` word (candidates for `fldnorm`) -/
partial def wdFields (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 && !e.hasLooseBVars && (e.appArg!.find? (·.isConstOf ``wd)).isSome then
    if acc.contains e then acc else acc.push e
  else match e with
    | .app f a => wdFields a (wdFields f acc)
    | .lam _ t b _ | .forallE _ t b _ => wdFields b (wdFields t acc)
    | .letE _ t v b _ => wdFields b (wdFields v (wdFields t acc))
    | .mdata _ b | .proj _ _ b => wdFields b acc
    | _ => acc

open Lean Meta Elab Tactic in
/-- `fldnorm at h` (or `fldnorm` on the goal): rewrite every field `((wd n).extractLsb' i k).toNat` (also through
`fd`/`fn`/`fm`) to the `Nat` variable of `n` it equals, each equation proved by `fldt`; a field that no variable of `n`
matches stays -/
def fldnormCore (loc : Option Ident) : TacticM Unit := do
  let mut hyp : Option FVarId ← match loc with
    | some h => withMainContext do pure (some (← getFVarId h))
    | none => pure none
  let ty ← withMainContext do
    instantiateMVars (← match hyp with | some fid => fid.getType | none => getMainTarget)
  for f in wdFields ty do
    let ok ← withMainContext do pure ((← whnfR f.appArg!).isAppOf ``BitVec.extractLsb')
    unless ok do continue
    for v in (collectFVars {} f).fvarIds do
      let pf? ← withMainContext do
        unless ← isDefEq (← v.getType) (mkConst ``Nat) do return none
        let stx ← `(show $(← Term.exprToSyntax f) = $(← Term.exprToSyntax (.fvar v)) by fldt)
        try
          let pf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm stx none
          pure (some (← instantiateMVars pf))
        catch _ => pure none
      let some pf := pf? | continue
      withMainContext do
        let g ← getMainGoal
        match hyp with
        | some fid =>
          let r ← g.rewrite (← fid.getType) pf
          let res ← g.replaceLocalDecl fid r.eNew r.eqProof
          replaceMainGoal (res.mvarId :: r.mvarIds)
        | none =>
          let r ← g.rewrite (← g.getType) pf
          let g' ← g.replaceTargetEq r.eNew r.eqProof
          replaceMainGoal (g' :: r.mvarIds)
          evalTactic (← `(tactic| try with_reducible rfl))
      if let some h := loc then
        hyp ← withMainContext do pure (some (← getFVarId h))
      break

/-- `fldnorm at h`: `fldnormCore` on hypothesis `h` -/
elab "fldnorm" " at " h:ident : tactic => fldnormCore (some h)
/-- `fldnorm`: `fldnormCore` on the goal -/
elab "fldnorm" : tactic => fldnormCore none

set_option hygiene false in
/-- the fetched word at the pc as `hA : At t w`, for `hw : WordAt … (ArmEnc.f …)` and `hx : FetchX …` (unfolds `f`) -/
macro "afetch " f:ident : tactic => `(tactic| (have hA := fetch hc hp hw (xat hx); simp only [$f:ident] at hA))

end Proven.Apc.Blocks
