import Depfree.HTab

/-! DEPFREE M3a, step 2: hash-consing pays off. If the arena's node triples are unique (`HC`), unused words are
zero (`Pad`), and PropWhen name lists are strictly sorted by name id (`Srt`), then a level, level list, PropWhen or
expression is encoded by at most ONE node: structural equality is node-id equality, so memo keys are node ids.

Hypotheses on the tables: name ids and literal ids are injective (`nms`, `lits` have no duplicates). -/

namespace Depfree
open ConLeche

def Tri (s : Buf) (k : Nat) : Nat × Nat × Nat := (w s (3 * k), w s (3 * k + 1), w s (3 * k + 2))

/-- no node triple occurs twice among the first `N` nodes -/
def HC (s : Buf) (N : Nat) : Prop := ∀ k k', k < N → k' < N → Tri s k = Tri s k' → k = k'

/-- unused words are zero -/
def Pad (s : Buf) (N : Nat) : Prop := ∀ k, k < N →
  (w s (3 * k) = 0 ∨ w s (3 * k) = 9 ∨ w s (3 * k) = 20 ∨ w s (3 * k) = 22 → w s (3 * k + 1) = 0 ∧ w s (3 * k + 2) = 0) ∧
  (w s (3 * k) = 1 ∨ w s (3 * k) = 4 ∨ w s (3 * k) = 5 ∨ w s (3 * k) = 7 ∨ w s (3 * k) = 17 → w s (3 * k + 2) = 0)

/-- name-list cells are strictly increasing in name id -/
def Srt (s : Buf) (N : Nat) : Prop := ∀ k, k < N → w s (3 * k) = 21 → w s (3 * w s (3 * k + 2)) = 21 →
  w s (3 * k + 1) < w s (3 * w s (3 * k + 2) + 1)

def Uniq {α : Type} (l : List α) : Prop := ∀ (i j : Nat) (a : α), l[i]? = some a → l[j]? = some a → i = j

section Inj
variable {nms : List Name} {lits : List Literal} {s : Buf} {N : Nat}

theorem tri_eq {k k' : Nat} (h0 : w s (3 * k) = w s (3 * k')) (h1 : w s (3 * k + 1) = w s (3 * k' + 1))
    (h2 : w s (3 * k + 2) = w s (3 * k' + 2)) : Tri s k = Tri s k' := by simp [Tri, h0, h1, h2]

theorem LvAt_inj (hHC : HC s N) (hP : Pad s N) (hn : Uniq nms) :
    ∀ (l : Level) k k', k < N → k' < N → LvAt nms s k l → LvAt nms s k' l → k = k' := by
  intro l
  induction l with
  | zero =>
    intro k k' hk hk' h h'; cases h with | zero h0 => cases h' with | zero h0' =>
    have a := (hP k hk).1 (by omega); have b := (hP k' hk').1 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (by omega))
  | succ l ih =>
    intro k k' hk hk' h h'; cases h with | succ h0 h1 d => cases h' with | succ h0' h1' d' =>
    have e := ih _ _ (by omega) (by omega) d d'
    have a := (hP k hk).2 (by omega); have b := (hP k' hk').2 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) e (by omega))
  | max l r ihl ihr =>
    intro k k' hk hk' h h'; cases h with | max h0 h1 h2 d1 d2 => cases h' with | max h0' h1' h2' d1' d2' =>
    exact hHC k k' hk hk' (tri_eq (by omega) (ihl _ _ (by omega) (by omega) d1 d1') (ihr _ _ (by omega) (by omega) d2 d2'))
  | imax l r ihl ihr =>
    intro k k' hk hk' h h'; cases h with | imax h0 h1 h2 d1 d2 => cases h' with | imax h0' h1' h2' d1' d2' =>
    exact hHC k k' hk hk' (tri_eq (by omega) (ihl _ _ (by omega) (by omega) d1 d1') (ihr _ _ (by omega) (by omega) d2 d2'))
  | param n =>
    intro k k' hk hk' h h'; cases h with | param h0 h1 => cases h' with | param h0' h1' =>
    have a := (hP k hk).2 (by omega); have b := (hP k' hk').2 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (hn _ _ _ h1 h1') (by omega))

theorem LsAt_inj (hHC : HC s N) (hP : Pad s N) (hn : Uniq nms) :
    ∀ (us : List Level) k k', k < N → k' < N → LsAt nms s k us → LsAt nms s k' us → k = k' := by
  intro us
  induction us with
  | nil =>
    intro k k' hk hk' h h'; cases h with | nil h0 => cases h' with | nil h0' =>
    have a := (hP k hk).1 (by omega); have b := (hP k' hk').1 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (by omega))
  | cons u us ih =>
    intro k k' hk hk' h h'; cases h with | cons h0 h1 du h2 dt => cases h' with | cons h0' h1' du' h2' dt' =>
    exact hHC k k' hk hk' (tri_eq (by omega) (LvAt_inj hHC hP hn u _ _ (by omega) (by omega) du du')
      (ih _ _ (by omega) (by omega) dt dt'))

/-- every name of a list node has an id above the head cell's id (strictly, for the tail) -/
theorem NlAt.ids (hS : Srt s N) {k : Nat} {ns : List Name} (h : NlAt nms s k ns) (hk : k < N) :
    ∀ m ∈ ns, ∃ j, nms[j]? = some m ∧ (w s (3 * k) = 21 → w s (3 * k + 1) ≤ j) := by
  induction h with
  | nil => intro m hm; simp at hm
  | @cons k n ns h0 h1 h2 d ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, h1, fun _ => Nat.le_refl _⟩
    · obtain ⟨j, hj, hle⟩ := ih (by omega) m hm
      refine ⟨j, hj, fun _ => ?_⟩
      cases d with
      | nil h0' => simp at hm
      | cons h0' => have := hS k hk h0 h0'; have := hle h0'; omega

theorem NlAt_inj (hHC : HC s N) (hP : Pad s N) (hS : Srt s N) (hn : Uniq nms) :
    ∀ (ns : List Name) ns' k k', k < N → k' < N → NlAt nms s k ns → NlAt nms s k' ns' →
      (∀ m, m ∈ ns ↔ m ∈ ns') → k = k' := by
  intro ns
  induction ns with
  | nil =>
    intro ns' k k' hk hk' h h' hm
    cases ns' with
    | cons n _ => exact absurd ((hm n).mpr (by simp)) (by simp)
    | nil =>
      cases h with | nil h0 => cases h' with | nil h0' =>
      have a := (hP k hk).1 (by omega); have b := (hP k' hk').1 (by omega)
      exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (by omega))
  | cons n ns ih =>
    intro ns' k k' hk hk' h h' hm
    cases ns' with
    | nil => exact absurd ((hm n).mp (by simp)) (by simp)
    | cons n' ns' =>
      cases h with | cons h0 h1 h2 d => cases h' with | cons h0' h1' h2' d' =>
      -- the heads are the id-minimal names, so they agree
      have i1 := NlAt.ids hS (.cons h0 h1 h2 d) hk
      have i2 := NlAt.ids hS (.cons h0' h1' h2' d') hk'
      obtain ⟨j1, hj1, le1⟩ := i2 n ((hm n).mp (by simp))
      obtain ⟨j2, hj2, le2⟩ := i1 n' ((hm n').mpr (by simp))
      have e1 := hn _ _ _ hj1 h1   -- id of n
      have e2 := hn _ _ _ hj2 h1'  -- id of n'
      have hid : w s (3 * k + 1) = w s (3 * k' + 1) := by have := le1 h0'; have := le2 h0; omega
      have hnn : n = n' := by rw [hid] at h1; rw [h1] at h1'; exact Option.some.inj h1'
      subst hnn
      -- strict sortedness: the head is not in the tail
      have notin : ∀ {k ns}, NlAt nms s k (n :: ns) → k < N → n ∉ ns := by
        intro k ns hc hkN hmem
        cases hc with
        | cons c0 c1 c2 cd =>
          cases cd with
          | nil => simp at hmem
          | @cons _ m ms c0' c1' c2' cd' =>
            obtain ⟨j, hj, hle⟩ := NlAt.ids hS (.cons c0' c1' c2' cd') (by omega) n hmem
            have := hS k hkN c0 c0'; have := hle c0'
            have := hn _ _ _ hj c1; omega
      have n1 := notin (.cons h0 h1 h2 d) hk
      have n2 := notin (.cons h0' h1' h2' d') hk'
      have ht : ∀ m, m ∈ ns ↔ m ∈ ns' := by
        intro m
        by_cases hmn : m = n
        · subst hmn; simp [n1, n2]
        · have := hm m; simp [hmn] at this; exact this
      have e := ih ns' _ _ (by omega) (by omega) d d' ht
      exact hHC k k' hk hk' (tri_eq (by omega) hid e)

theorem PwAt_inj (hHC : HC s N) (hP : Pad s N) (hS : Srt s N) (hn : Uniq nms) {pw : PropWhen} {k k' : Nat}
    (hk : k < N) (hk' : k' < N) (h : PwAt nms s k pw) (h' : PwAt nms s k' pw) : k = k' := by
  rcases h with ⟨h0, rfl⟩ | ⟨ns, d, rfl⟩ <;> rcases h' with ⟨h0', e⟩ | ⟨ns', d', e⟩
  · have a := (hP k hk).1 (by omega); have b := (hP k' hk').1 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (by omega))
  · exact absurd e.symm (PropWhen.ifAllZero_ne_never ns')
  · exact absurd e (PropWhen.ifAllZero_ne_never ns)
  · exact NlAt_inj hHC hP hS hn ns ns' k k' hk hk' d d' ((PropWhen.ifAllZero_eq_iff ns ns').mp e)

theorem ExAt.bvar_inv {k i : Nat} (h : ExAt nms lits s k (.bvar i)) : w s (3 * k) = 5 ∧ w s (3 * k + 1) = i := by
  cases h; exact ⟨‹_›, rfl⟩

theorem ExAt.fvar_inv {k i : Nat} {ty : Expr} (h : ExAt nms lits s k (.fvar i ty)) :
    w s (3 * k) = 6 ∧ w s (3 * k + 1) = i ∧ w s (3 * k + 2) < k ∧ ExAt nms lits s (w s (3 * k + 2)) ty := by
  cases h; exact ⟨‹_›, rfl, ‹_›, ‹_›⟩

theorem ExAt.proj_inv {k i : Nat} {sn : Name} {e : Expr} (h : ExAt nms lits s k (.proj sn i e)) :
    w s (3 * k) = 18 ∧ w s (3 * k + 1) < k ∧ w s (3 * k + 2) < k ∧ w s (3 * w s (3 * k + 2)) = 19 ∧
      nms[w s (3 * w s (3 * k + 2) + 1)]? = some sn ∧ w s (3 * w s (3 * k + 2) + 2) = i ∧
      ExAt nms lits s (w s (3 * k + 1)) e := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, ‹_›⟩

/-- **hash-consing**: an expression is encoded by at most one node -/
theorem ExAt_inj (hHC : HC s N) (hP : Pad s N) (hS : Srt s N) (hn : Uniq nms) (hl : Uniq lits) :
    ∀ (e : Expr) k k', k < N → k' < N → ExAt nms lits s k e → ExAt nms lits s k' e → k = k' := by
  intro e
  induction e with
  | bvar i =>
    intro k k' hk hk' h h'
    obtain ⟨h0, e1⟩ := h.bvar_inv; obtain ⟨h0', e1'⟩ := h'.bvar_inv
    have a := (hP k hk).2 (by omega); have b := (hP k' hk').2 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (by omega))
  | fvar i ty ih =>
    intro k k' hk hk' h h'
    obtain ⟨h0, e1, h2, d⟩ := h.fvar_inv; obtain ⟨h0', e1', h2', d'⟩ := h'.fvar_inv
    exact hHC k k' hk hk' (tri_eq (by omega) (by omega) (ih _ _ (by omega) (by omega) d d'))
  | sort u =>
    intro k k' hk hk' h h'; cases h with | sort h0 h1 d => cases h' with | sort h0' h1' d' =>
    have a := (hP k hk).2 (by omega); have b := (hP k' hk').2 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (LvAt_inj hHC hP hn u _ _ (by omega) (by omega) d d') (by omega))
  | const n us =>
    intro k k' hk hk' h h'; cases h with | const h0 h1 h2 d => cases h' with | const h0' h1' h2' d' =>
    exact hHC k k' hk hk' (tri_eq (by omega) (hn _ _ _ h1 h1') (LsAt_inj hHC hP hn us _ _ (by omega) (by omega) d d'))
  | app f a ihf iha =>
    intro k k' hk hk' h h'; cases h with | app h0 h1 h2 d1 d2 => cases h' with | app h0' h1' h2' d1' d2' =>
    exact hHC k k' hk hk' (tri_eq (by omega) (ihf _ _ (by omega) (by omega) d1 d1') (iha _ _ (by omega) (by omega) d2 d2'))
  | lam ty b m iht ihb =>
    intro k k' hk hk' h h'; cases h with | lam h0 h1 h2 h3 h4 h5 d1 d2 dp => cases h' with
    | lam h0' h1' h2' h3' h4' h5' d1' d2' dp' =>
    have eq := hHC _ _ (by omega) (by omega) (tri_eq (by omega) (ihb _ _ (by omega) (by omega) d2 d2')
      (PwAt_inj hHC hP hS hn (by omega) (by omega) dp dp'))
    exact hHC k k' hk hk' (tri_eq (by omega) (iht _ _ (by omega) (by omega) d1 d1') eq)
  | forallE ty b m iht ihb =>
    intro k k' hk hk' h h'; cases h with | forallE h0 h1 h2 h3 h4 h5 d1 d2 dp => cases h' with
    | forallE h0' h1' h2' h3' h4' h5' d1' d2' dp' =>
    have eq := hHC _ _ (by omega) (by omega) (tri_eq (by omega) (ihb _ _ (by omega) (by omega) d2 d2')
      (PwAt_inj hHC hP hS hn (by omega) (by omega) dp dp'))
    exact hHC k k' hk hk' (tri_eq (by omega) (iht _ _ (by omega) (by omega) d1 d1') eq)
  | letE ty v b iht ihv ihb =>
    intro k k' hk hk' h h'; cases h with | letE h0 h1 h2 h3 h4 h5 d1 d2 d3 => cases h' with
    | letE h0' h1' h2' h3' h4' h5' d1' d2' d3' =>
    have eq := hHC _ _ (by omega) (by omega) (tri_eq (by omega) (ihv _ _ (by omega) (by omega) d2 d2')
      (ihb _ _ (by omega) (by omega) d3 d3'))
    exact hHC k k' hk hk' (tri_eq (by omega) (iht _ _ (by omega) (by omega) d1 d1') eq)
  | lit l =>
    intro k k' hk hk' h h'; cases h with | lit h0 h1 => cases h' with | lit h0' h1' =>
    have a := (hP k hk).2 (by omega); have b := (hP k' hk').2 (by omega)
    exact hHC k k' hk hk' (tri_eq (by omega) (hl _ _ _ h1 h1') (by omega))
  | proj sn i e ih =>
    intro k k' hk hk' h h'
    obtain ⟨h0, h1, h2, h3, h4, ei, d⟩ := h.proj_inv; obtain ⟨h0', h1', h2', h3', h4', ei', d'⟩ := h'.proj_inv
    have eq := hHC _ _ (by omega) (by omega) (tri_eq (by omega) (hn _ _ _ h4 h4') (by omega))
    exact hHC k k' hk hk' (tri_eq (by omega) (ih _ _ (by omega) (by omega) d d') eq)

end Inj

end Depfree
