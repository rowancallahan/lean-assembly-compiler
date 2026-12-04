/- Nano/Parser/ParRunWFFr: per-frame facts for the preservation of `WF`: the shape of the pushed frames (`ks_all`), the
context is unchanged by non-final frames (`cx_*`), binder shape codes stay set outside binder groups (`bs_*`). -/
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

theorem cx_expr {m tl} {st k st'} (h : stepF (.expr m tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_expr {m tl} {st k st'} (h : stepF (.expr m tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_binLoop {m} {st k st'} (h : stepF (.binLoop m) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_binLoop {m} {st k st'} (h : stepF (.binLoop m) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_prim {tl} {st k st'} (h : stepF (.prim tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_prim {tl} {st k st'} (h : stepF (.prim tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_rparen {st k st'} (h : stepF .rparen st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bt_rparen {st k st'} (h : stepF .rparen st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem cx_mkBin {op} {st k st'} (h : stepF (.mkBin op) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkBin {op} {st k st'} (h : stepF (.mkBin op) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_ifCmp {tl} {st k st'} (h : stepF (.ifCmp tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_ifCmp {tl} {st k st'} (h : stepF (.ifCmp tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_ifThen {c tl} {st k st'} (h : stepF (.ifThen c tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_ifThen {c tl} {st k st'} (h : stepF (.ifThen c tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_ifElse {st k st'} (h : stepF .ifElse st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_ifElse {st k st'} (h : stepF .ifElse st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_mkIte {c} {st k st'} (h : stepF (.mkIte c) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkIte {c} {st k st'} (h : stepF (.mkIte c) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_letSemi {x tl} {st k st'} (h : stepF (.letSemi x tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letSemi {x tl} {st k st'} (h : stepF (.letSemi x tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))
  all_goals (intro bd hbd; (try simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbd); rcases hbd with hbd | rfl | rfl <;> first | exact hb _ hbd | simp [hi.1.1] | simp)

theorem cx_letEnd {s d} {st k st'} (h : stepF (.letEnd s d) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letEnd {s d} {st k st'} (h : stepF (.letEnd s d) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_parenClose {st k st'} (h : stepF .parenClose st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_parenClose {st k st'} (h : stepF .parenClose st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_letStart {tl} {st k st'} (h : stepF (.letStart tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letStart {tl} {st k st'} (h : stepF (.letStart tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_mkPair {st k st'} (h : stepF .mkPair st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkPair {st k st'} (h : stepF .mkPair st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_argAtom {st k st'} (h : stepF .argAtom st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_argAtom {st k st'} (h : stepF .argAtom st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_args {c n} {st k st'} (h : stepF (.args c n) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_args {c n} {st k st'} (h : stepF (.args c n) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_mkCallN {c d} {st k st'} (h : stepF (.mkCallN c d) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkCallN {c d} {st k st'} (h : stepF (.mkCallN c d) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_selfArgs {nt} {st k st'} (h : stepF (.selfArgs nt) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_selfArgs {nt} {st k st'} (h : stepF (.selfArgs nt) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_argCheck {c n} {st k st'} (h : stepF (.argCheck c n) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_argCheck {c n} {st k st'} (h : stepF (.argCheck c n) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_mkCall {c n} {st k st'} (h : stepF (.mkCall c n) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkCall {c n} {st k st'} (h : stepF (.mkCall c n) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_shiftNum {op} {st k st'} (h : stepF (.shiftNum op) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_shiftNum {op} {st k st'} (h : stepF (.shiftNum op) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_letPairX {tl} {st k st'} (h : stepF (.letPairX tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letPairX {tl} {st k st'} (h : stepF (.letPairX tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_letPairY {x tl} {st k st'} (h : stepF (.letPairY x tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letPairY {x tl} {st k st'} (h : stepF (.letPairY x tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_stash {x} {st k st'} (h : stepF (.stash x) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_stash {x} {st k st'} (h : stepF (.stash x) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_letPairSemi {y tl} {st k st'} (h : stepF (.letPairSemi y tl) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_letPairSemi {y tl} {st k st'} (h : stepF (.letPairSemi y tl) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))
  all_goals (intro bd hbd; (try simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbd); rcases hbd with hbd | rfl | rfl <;> first | exact hb _ hbd | simp [hi.1.1] | simp)

theorem cx_mkCont {f n} {st k st'} (h : stepF (.mkCont f n) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkCont {f n} {st k st'} (h : stepF (.mkCont f n) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_argName {st k st'} (h : stepF .argName st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_argName {st k st'} (h : stepF .argName st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_defs {st k st'} (h : stepF .defs st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_tyAtom {st k st'} (h : stepF .tyAtom st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bt_tyAtom {st k st'} (h : stepF .tyAtom st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem cx_tyCross {st k st'} (h : stepF .tyCross st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bt_tyCross {st k st'} (h : stepF .tyCross st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem cx_tyPair {l} {st k st'} (h : stepF (.tyPair l) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bt_tyPair {l} {st k st'} (h : stepF (.tyPair l) st = some (k, st')) : st'.binds = st.binds := by
  step_norm <;> rfl

theorem bs_binders {st k st'} (h : stepF .binders st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_plainBody {st k st'} (h : stepF .plainBody st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_afterColon {st k st'} (h : stepF .afterColon st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_stateTy {st k st'} (h : stepF .stateTy st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_armsStart {st k st'} (h : stepF .armsStart st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_armBind {stp i} {st k st'} (h : stepF (.armBind stp i) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))
  all_goals (intro bd hbd; (try simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbd); rcases hbd with hbd | rfl | rfl <;> first | exact hb _ hbd | simp [hi.1.1] | simp)

theorem bs_zeroDone {st k st'} (h : stepF .zeroDone st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_mkLoop {st k st'} (h : stepF .mkLoop st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_mkLoop {st k st'} (h : stepF .mkLoop st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_defEnd {st k st'} (h : stepF .defEnd st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_flat {nd} {st k st'} (h : stepF (.flat nd) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_flat {nd} {st k st'} (h : stepF (.flat nd) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_flatL {ns} {st k st'} (h : stepF (.flatL ns) st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_flatL {ns} {st k st'} (h : stepF (.flatL ns) st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem bs_defClose {st k st'} (h : stepF .defClose st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

theorem cx_tupRest {st k st'} (h : stepF .tupRest st = some (k, st')) : st'.ctx = st.ctx := by
  step_norm <;> simp [St.ctx, rows, leaf]

theorem bs_tupRest {st k st'} (h : stepF .tupRest st = some (k, st')) (hi : SInv st)
    (hb : ∀ bd ∈ st.binds, bd.sh.isSome) : ∀ bd ∈ st'.binds, bd.sh.isSome := by
  step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> (try (intro bd hbd; exact hb bd (List.mem_of_mem_take hbd))) <;>
    (try (intro bd hbd; rcases hbd with hbd | hbd | hbd <;> (first | exact hb _ hbd | (subst hbd; simp [hi.1.1]) | (subst hbd; simp))))

end ParRun
