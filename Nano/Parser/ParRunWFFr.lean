/- Nano/Parser/ParRunWFFr: per-frame facts for the preservation of `WF`: the shape of the pushed frames (`ks_all`), the
context is unchanged by non-final frames (`cx_all`). -/
import Nano.Parser.ParRunWFInv
namespace ParRun
open ParSpec

/-- what a frame may push -/
def KOK (f : Frame) (k : List Frame) : Prop :=
  finalsLast k = true ∧ (f.final = false → ∀ x ∈ k, x.final = false) ∧ (f.isTy = true → ∀ x ∈ k, x.isTy = true) ∧
  (∀ a, .group a ∈ k → k = [.group a] ∧ f.final = true) ∧
  (∀ a sz, .assign a sz ∈ k → (f = .group a ∧ k = [.tyAtom, .rparen, .assign a sz, .binders]) ∨ (f = .assign (a - 1) sz ∧ 1 ≤ a ∧ k = [.assign a sz]))

set_option hygiene false in
macro "step_norm" : tactic => `(tactic| (
  simp only [stepF, stateF, startA, nextA, armK] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
      mkNode_eq, locOf_eq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right',
      exists_const] at h <;>
    (repeat (obtain ⟨_, h⟩ := h)) <;> (try subst_vars)))

/-- every frame pushes only what `KOK` allows -/
theorem ks_all {f st k st'} (h : stepF f st = some (k, st')) : KOK f k := by
  cases f with
  | armCnt stp i => cases stp <;> step_norm <;> simp [KOK, finalsLast, Frame.final, Frame.isTy]
  | armBind stp i => cases stp <;> step_norm <;> simp [KOK, finalsLast, Frame.final, Frame.isTy]
  | _ => step_norm <;> simp [KOK, finalsLast, Frame.final, Frame.isTy] <;> (try split) <;> first | omega | simp

/-- the frames whose step leaves the context unchanged (`cx_all`) -/
def Frame.keepsCtx : Frame → Bool
  | .expr .. | .binLoop .. | .prim .. | .rparen | .mkBin .. | .ifCmp .. | .ifThen .. | .ifElse | .mkIte .. | .letSemi .. | .letEnd .. | .parenClose | .letStart .. | .mkPair | .argAtom | .args .. | .mkCallN .. | .selfArgs .. | .cntArg | .argCheck .. | .mkCall .. | .letPairX .. | .letPairY .. | .stash .. | .letPairSemi .. | .mkCont .. | .argName | .tyAtom | .tyCross | .tyPair .. | .mkLoop | .flat .. | .flatL .. | .tupRest => true
  | _ => false

theorem cx_all {f st k st'} (h : stepF f st = some (k, st')) (hf : f.keepsCtx = true) : st'.ctx = st.ctx := by
  cases f
  case mkCall c n =>
    cases c with
    | pr p => obtain ⟨-, -, v, ar, rfl, -⟩ := mkCall_pr h; rfl
    | df j => step_norm; rfl
  case mkBin op => obtain ⟨-, y, x, r, -, ⟨-, rfl⟩ | ⟨-, w, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := mkBin_inv h <;> rfl
  all_goals simp [Frame.keepsCtx] at hf
  all_goals step_norm
  all_goals simp [St.ctx, rows, leaf]

end ParRun
