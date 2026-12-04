/- Nano/Parser/ParRunWFFr: per-frame facts for the preservation of `WF`: the shape of the pushed frames (`ks_all`), the
context is unchanged by non-final frames (`cx_all`), binder shape codes stay set outside binder groups (`bs_all`). -/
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
  simp only [stepF] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
      mkNode_eq, locOf_eq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right',
      exists_const] at h <;>
    (repeat (obtain ⟨_, h⟩ := h)) <;> (try subst_vars)))

/-- every frame pushes only what `KOK` allows -/
theorem ks_all {f st k st'} (h : stepF f st = some (k, st')) : KOK f k := by
  cases f <;> step_norm <;> simp [KOK, finalsLast, Frame.final, Frame.isTy] <;> omega

/-- the frames whose step leaves the context unchanged (`cx_all`) -/
def Frame.keepsCtx : Frame → Bool
  | .expr .. | .binLoop .. | .prim .. | .rparen | .mkBin .. | .ifCmp .. | .ifThen .. | .ifElse | .mkIte .. | .letSemi .. | .letEnd .. | .parenClose | .letStart .. | .mkPair | .argAtom | .args .. | .mkCallN .. | .selfArgs .. | .argCheck .. | .mkCall .. | .shiftNum .. | .letPairX .. | .letPairY .. | .stash .. | .letPairSemi .. | .mkCont .. | .argName | .tyAtom | .tyCross | .tyPair .. | .mkLoop | .flat .. | .flatL .. | .tupRest => true
  | _ => false

/-- the frames whose step keeps every binder's shape code set (`bs_all`) -/
def Frame.keepsBs : Frame → Bool
  | .expr .. | .binLoop .. | .prim .. | .mkBin .. | .ifCmp .. | .ifThen .. | .ifElse | .mkIte .. | .letSemi .. | .letEnd .. | .parenClose | .letStart .. | .mkPair | .argAtom | .args .. | .mkCallN .. | .selfArgs .. | .argCheck .. | .mkCall .. | .shiftNum .. | .letPairX .. | .letPairY .. | .stash .. | .letPairSemi .. | .mkCont .. | .argName | .defs | .binders | .plainBody | .afterColon | .stateTy | .armsStart | .armBind .. | .zeroDone | .mkLoop | .defEnd | .flat .. | .flatL .. | .defClose | .tupRest => true
  | _ => false

theorem cx_all {f st k st'} (h : stepF f st = some (k, st')) (hf : f.keepsCtx = true) : st'.ctx = st.ctx := by
  cases f <;> simp [Frame.keepsCtx] at hf <;> step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_all {f st k st'} (h : stepF f st = some (k, st')) (hf : f.keepsBs = true) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  cases f <;> simp [Frame.keepsBs] at hf <;> step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))
  all_goals (intro bd hbd; (try simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbd); rcases hbd with hbd | rfl | rfl <;> first | exact hb _ hbd | simp [hi.1.1] | simp)

theorem bt_rparen {st k st'} (h : stepF .rparen st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem bt_tyAtom {st k st'} (h : stepF .tyAtom st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem bt_tyCross {st k st'} (h : stepF .tyCross st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem bt_tyPair {l} {st k st'} (h : stepF (.tyPair l) st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

end ParRun
