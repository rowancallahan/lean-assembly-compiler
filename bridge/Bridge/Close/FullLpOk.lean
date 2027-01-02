/- Bridge.Close.FullLpOk (PROGCK-ALT-C): FullOk's loop conjunct `LpOk` for every accepted program, from the
conjunct groups of `lpB` (`LpParts*`) and the loop group's avoidance (`lpAv_emitXs`). -/
import Bridge.Close.FullLpK
import Bridge.Close.LoopSuf
import Bridge.Close.FullOkEv

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- a `.lp` record of a def's records is THE loop group of that def -/
theorem lp_of_defRecs {sig : String → Option (List Sh × Sh)} {kf : Nat} {e : String × X × X}
    {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat} {sAux : List RK} {hint : ReducibilityHint}
    (hx : RK.lp nS cj rest res z s iz isu sAux hint ∈ defRecs sig kf e) :
    ∃ ps res' ls Mo fi T0, sigTy e.2.1 = some (ps, res') ∧
      strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) ∧
      ps.reverse[fi]? = some Sh.nt ∧
      RK.lp nS cj rest res z s iz isu sAux hint = RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res' z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK)
        (.regular 1) := by
  have noIt : ∀ (l : List Thm), RK.lp nS cj rest res z s iz isu sAux hint ∉ l.filterMap itRK := fun l hm => by
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hm; obtain ⟨s', e'⟩ := itRK_it ht; cases e'
  have noTh : ∀ (l : List Thm), RK.lp nS cj rest res z s iz isu sAux hint ∉ l.filterMap thmRK := fun l hm => by
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hm
    obtain ⟨k, -, hr, -⟩ := thmRK_form ht; simp [RK.rhs?] at hr
  cases hs : sigTy e.2.1 with
  | none => simp [defRecs, hs] at hx
  | some p =>
    obtain ⟨ps, res'⟩ := p
    cases hb : strip ps.length e.2.2 with
    | none => simp [defRecs, hs, hb] at hx
    | some b =>
      unfold defRecs at hx; rw [hs] at hx; simp only at hx; rw [hb] at hx; simp only at hx
      split at hx
      · rename_i ls Mo fi z' T0 s'
        split at hx
        · rename_i hc
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | hx
          · exact absurd hx (noIt _)
          · exact absurd hx (noTh _)
          · simp only [RK.lp.injEq] at hx
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
            exact ⟨ps, _, ls, Mo, fi, T0, rfl, hb, hc, rfl⟩
        · simp at hx
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | hx
        · exact absurd hx (noIt _)
        · exact absurd hx (noTh _)
        · cases hx


/-- the full-table `lpB` of a loop record (`True` for the others) -/
def lpFullP (o : List (String × X × X)) (kf : Nat) (x : RK) (K : Nat) : Prop :=
  match x with
  | .lp nS cj rest res z s iz isu sAux hint => lpB (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K
      (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) nS cj rest res z s iz isu sAux hint = true
  | _ => True

theorem ev_list {α : Type} {P : α → Nat → Prop} : ∀ (l : List α), (∀ x ∈ l, ∃ K0, ∀ K, K0 ≤ K → P x K) →
    ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ l, P x K
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | a :: l, h => by
    obtain ⟨A, hA⟩ := h a List.mem_cons_self
    obtain ⟨B, hB⟩ := ev_list l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨max A B, fun K hK x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hA K (by omega))
      (fun hx => hB K (by omega) x hx)⟩

/-- **FullOk's loop conjunct for an accepted program**, from `LpParts` of every loop def (`hparts`, the conjunct
groups) and the program check at all large `kf` (`hprog`) -/
theorem lpOk_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hall : ∃ kf0, ∀ kf, kf0 ≤ kf → Gen.progOkB kf (renameProg o) = true ∧
      ∀ e ps res ls Mo fi z T0 s, LoopCtx o kf e ps res ls Mo fi z T0 s →
        ∃ K0, ∀ K, K0 ≤ K → LpParts (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o))
          e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s)
          (.regular 1)) :
    Ev2 fun K kf => LpOk K kf (renameProg o) := by
  obtain ⟨kf0, hall⟩ := hall
  refine ⟨kf0, fun kf hk => ?_⟩
  -- every loop record of `genClose`, at all large `K`
  have hlp : ∀ x ∈ genClose kf (renameProg o), ∃ K0, ∀ K, K0 ≤ K → lpFullP o kf x K := by
    intro x hx
    cases x with
    | lp nS cj rest res z s iz isu sAux hint =>
      have hF : RK.lp nS cj rest res z s iz isu sAux hint ∈ (renameProg o).flatMap (defRecs (sigOf (renameProg o)) kf) := by
        have : RK.lp nS cj rest res z s iz isu sAux hint ∈
            ((renameProg o).flatMap (defRecs (sigOf (renameProg o)) kf)).foldl ddStep [] := by
          rw [← dedupRK_eq]; exact hx
        exact (dd_mem _ [] _ this).resolve_left (by simp)
      obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hF
      obtain ⟨ps, res', ls, Mo, fi, T0, hs, hb, hsh, heq⟩ := lp_of_defRecs hxe
      obtain ⟨K0, hK0⟩ := (hall kf hk).2 e ps res' ls Mo fi z T0 s ⟨⟨src, h⟩, (hall kf hk).1, he, hs, hb, hsh⟩
      refine ⟨K0, fun K hK => ?_⟩
      show lpB _ _ _ _ _ _ nS cj rest res z s iz isu sAux hint = true
      simp only [RK.lp.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := heq
      exact lpB_of_parts (hK0 K hK)
    | _ => exact ⟨0, fun _ _ => trivial⟩
  obtain ⟨K0, hK0⟩ := ev_list (P := lpFullP o kf) _ hlp
  refine ⟨K0, fun K hK x S hs => ?_⟩
  have hx : x ∈ genClose kf (renameProg o) := hs.subset List.mem_cons_self
  have hb := hK0 K hK x hx
  cases x with
  | lp nS cj rest res z s iz isu sAux hint =>
    exact ⟨hb, lpAv_emitXs h (Bridge.Gen.Calls.emitXs_FL h) kf _ S hs nS cj rest res z s iz isu sAux hint rfl⟩
  | _ => trivial

end Bridge.Close
