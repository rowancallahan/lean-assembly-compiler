/- Bridge.Close.AvoidGen (PROGCK-ALT-C): the avoidance at every suffix of `genClose`, from the flat record list.
`dedupRK` keeps first occurrences, so a record before `x` in the flat list has an equal record before `x` in
`genClose`. With `ProgCk`'s distinct record names, a name of such a record is off `x`'s suffix (`avoidP_dedup`).
What is left is per split of the FLAT list `F = A ++ x :: B`: `x` avoids the record names of `F` that are not
names of `A`. -/
import Bridge.Close.AvoidAux

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-! ## `AvoidP` is antitone and closed under union -/

theorem auxOff_mono {L L' : Name → Bool} (h : ∀ n, L n = true → L' n = true) {d : Name} (hA : AuxOff L' d) :
    AuxOff L d := fun j => by
  have g : ∀ n, L' n = false → L n = false := fun n hn => by
    cases e : L n
    · rfl
    · rw [h n e] at hn; cases hn
  exact ⟨g _ (hA j).1, fun t => g _ ((hA j).2 t)⟩

theorem AvoidP.mono {L L' : Name → Bool} (h : ∀ n, L n = true → L' n = true) : ∀ {x : RK}, AvoidP L' x → AvoidP L x
  | .aux .., ⟨h1, h2, h3⟩ => ⟨fun T hT => avoidC_mono h (h1 T hT), avoidC_mono h h2, avoidC_mono h h3⟩
  | .cs .., ⟨h1, h2, h3, h4, h5⟩ => ⟨fun T hT => avoidC_mono h (h1 T hT), avoidC_mono h h2, avoidC_mono h h3,
      avoidC_mono h h4, avoidC_mono h h5⟩
  | .pd .., ⟨h1, h2⟩ => ⟨avoidX_mono h h1, auxOff_mono h h2⟩
  | .it _, _ => trivial
  | .lp .., _ => trivial

theorem avoidC_or {L1 L2 : Name → Bool} : ∀ {e : Expr}, avoidC L1 e = true → avoidC L2 e = true →
    avoidC (fun n => L1 n || L2 n) e = true
  | .const n _, h1, h2 => by simp_all [avoidC]
  | .app f a, h1, h2 | .lam f a _, h1, h2 | .forallE f a _, h1, h2 => by
    simp only [avoidC, Bool.and_eq_true] at h1 h2 ⊢; exact ⟨avoidC_or h1.1 h2.1, avoidC_or h1.2 h2.2⟩
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .letE .., _, _ | .lit _, _, _ | .proj .., _, _ => rfl

theorem avoidX_or {L1 L2 : Name → Bool} : ∀ {x : X}, avoidX L1 x = true → avoidX L2 x = true →
    avoidX (fun n => L1 n || L2 n) x = true
  | .c n _, h1, h2 => by simp_all [avoidX]
  | .app f a, h1, h2 | .lam f a, h1, h2 | .pi f a, h1, h2 => by
    simp only [avoidX, Bool.and_eq_true] at h1 h2 ⊢; exact ⟨avoidX_or h1.1 h2.1, avoidX_or h1.2 h2.2⟩
  | .lt _ t v b, h1, h2 => by
    simp only [avoidX, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨avoidX_or h1.1.1 h2.1.1, avoidX_or h1.1.2 h2.1.2⟩, avoidX_or h1.2 h2.2⟩
  | .bv _, _, _ | .nat _, _, _ => rfl

theorem AvoidP.or {L1 L2 : Name → Bool} : ∀ {x : RK}, AvoidP L1 x → AvoidP L2 x →
    AvoidP (fun n => L1 n || L2 n) x
  | .aux .., ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ => ⟨fun T hT => avoidC_or (a1 T hT) (b1 T hT), avoidC_or a2 b2, avoidC_or a3 b3⟩
  | .cs .., ⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩ => ⟨fun T hT => avoidC_or (a1 T hT) (b1 T hT), avoidC_or a2 b2,
      avoidC_or a3 b3, avoidC_or a4 b4, avoidC_or a5 b5⟩
  | .pd .., ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨avoidX_or a1 b1, fun j => by simp [(a2 j).1, (b2 j).1, (a2 j).2, (b2 j).2]⟩
  | .it _, _, _ => trivial
  | .lp .., _, _ => trivial

/-! ## `dedupRK` keeps first occurrences -/

/-- the fold step of `dedupRK` -/
def ddStepE (acc : List RK) (x : RK) : List RK :=
  if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]

theorem dedupRK_foldl (F : List RK) : dedupRK F = F.foldl ddStepE [] := rfl

theorem dd_prefix : ∀ (F acc : List RK), acc <+: F.foldl ddStepE acc
  | [], _ => List.prefix_refl _
  | f :: F, acc => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (dd_prefix F _)
    unfold ddStepE; split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

theorem dd_mem : ∀ (F acc : List RK), ∀ y ∈ F.foldl ddStepE acc, y ∈ acc ∨ y ∈ F
  | [], _, y, h => .inl h
  | f :: F, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases dd_mem F _ y h with h | h
    · unfold ddStepE at h; split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem dd_split : ∀ (F acc P : List RK) (x : RK) (ys : List RK), acc.length ≤ P.length →
    F.foldl ddStepE acc = P ++ x :: ys → ∃ A B, F = A ++ x :: B ∧ ∀ y ∈ A, ∃ z ∈ P, z.toG = y.toG
  | [], acc, P, x, ys, hl, h => by
    simp only [List.foldl_nil] at h
    have := congrArg List.length h
    simp at this; omega
  | f :: F, acc, P, x, ys, hl, h => by
    simp only [List.foldl_cons] at h
    have hpre := dd_prefix F (ddStepE acc f)
    rw [h] at hpre
    unfold ddStepE at h hpre
    split at h
    · rename_i hd
      obtain ⟨A, B, e, hA⟩ := dd_split F acc P x ys hl h
      obtain ⟨z, hz, hzf⟩ := List.any_eq_true.mp hd
      refine ⟨f :: A, B, by rw [e]; rfl, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [if_pos hd] at hpre
        have hzP : z ∈ P :=
          (List.prefix_of_prefix_length_le hpre (List.prefix_append P (x :: ys)) hl).subset hz
        exact ⟨z, hzP, of_decide_eq_true hzf⟩
      · exact hA y hy
    · rename_i hd
      by_cases hlt : acc.length < P.length
      · obtain ⟨A, B, e, hA⟩ := dd_split F (acc ++ [f]) P x ys (by simp; omega) h
        refine ⟨f :: A, B, by rw [e]; rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [if_neg hd] at hpre
          obtain ⟨t, ht⟩ := hpre
          refine ⟨y, ?_, rfl⟩
          have hlen : acc.length < P.length := hlt
          have : (P ++ x :: ys)[acc.length]'(by simp; omega) = y := by
            simp only [← ht, List.getElem_append_left (by simp : acc.length < (acc ++ [y]).length)]; simp
          rw [List.getElem_append_left hlen] at this
          exact this ▸ List.getElem_mem hlen
        · exact hA y hy
      · rw [if_neg hd] at hpre
        obtain ⟨t, ht⟩ := hpre
        have hPl : P.length = acc.length := by omega
        have : (P ++ x :: ys)[acc.length]'(by simp; omega) = f := by
          simp only [← ht, List.getElem_append_left (by simp : acc.length < (acc ++ [f]).length)]; simp
        rw [List.getElem_append_right (by omega)] at this
        simp [hPl] at this
        subst this
        exact ⟨[], F, rfl, fun y hy => by simp at hy⟩

theorem mem_recNames_map {l : List RK} {n : Name} : n ∈ recNames (l.map RK.toG) ↔ ∃ y ∈ l, n ∈ gNames y.toG := by
  simp only [recNames, List.flatMap_map, List.mem_flatMap]

theorem recNames_app (P S : List (List Ent)) : recNames (P ++ S) = recNames P ++ recNames S := by
  simp [recNames, List.flatMap_append]

/-- the names of the flat list `F` not already names of its prefix `A` -/
def offA (F A : List RK) (n : Name) : Bool :=
  (recNames (F.map RK.toG)).contains n && !(recNames (A.map RK.toG)).contains n

/-- **the avoidance at every suffix of `dedupRK F`**, from the avoidance at every split of `F` against the names
`offA F A` and `ProgCk`'s distinct record names -/
theorem avoidP_dedup {F : List RK} (hnd : (recNames ((dedupRK F).map RK.toG)).Nodup)
    (hF : ∀ A x B, F = A ++ x :: B → AvoidP (offA F A) x) :
    ∀ x ys, x :: ys <:+ dedupRK F → AvoidP (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x := by
  intro x ys hs
  obtain ⟨P, hP⟩ := hs
  obtain ⟨A, B, e, hA⟩ := dd_split F [] P x ys (Nat.zero_le _) (by rw [← dedupRK_foldl, ← hP])
  refine AvoidP.mono (fun n hn => ?_) (hF A x B e)
  have hn' := mem_recNames_map.mp (List.contains_iff_mem.mp hn)
  obtain ⟨y, hy, hny⟩ := hn'
  simp only [offA, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  refine ⟨mem_recNames_map.mpr ⟨y, ?_, hny⟩, ?_⟩
  · have hy' : y ∈ dedupRK F := hP ▸ List.mem_append_right _ hy
    rw [dedupRK_foldl] at hy'
    exact (dd_mem F [] y hy').resolve_left (by simp)
  · cases hc : (recNames (A.map RK.toG)).contains n
    · rfl
    · exfalso
      obtain ⟨w, hw, hnw⟩ := mem_recNames_map.mp (List.contains_iff_mem.mp hc)
      obtain ⟨z, hz, hzw⟩ := hA w hw
      rw [← hP, List.map_append, recNames_app] at hnd
      exact (List.nodup_append.mp hnd).2.2 n (mem_recNames_map.mpr ⟨z, hz, hzw ▸ hnw⟩) n
        (mem_recNames_map.mpr ⟨y, hy, hny⟩) rfl

/-! ## splitting the flat list by def -/

theorem flatMap_split {α β : Type} (f : α → List β) : ∀ (o : List α) (A : List β) (x : β) (B : List β),
    o.flatMap f = A ++ x :: B → ∃ o1 e o2 Aj Bj, o = o1 ++ e :: o2 ∧ f e = Aj ++ x :: Bj ∧
      A = o1.flatMap f ++ Aj ∧ B = Bj ++ o2.flatMap f
  | [], A, x, B, h => by cases A <;> simp at h
  | e :: o, A, x, B, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hA, hfe⟩ | ⟨c', hfe, hxB⟩
    · -- `A` reaches past `f e`
      obtain ⟨o1, e', o2, Aj, Bj, h1, h2, h3, h4⟩ := flatMap_split f o a' x B hfe
      exact ⟨e :: o1, e', o2, Aj, Bj, by rw [h1]; rfl, h2, by rw [hA, h3, List.flatMap_cons, List.append_assoc], h4⟩
    · cases c' with
      | nil =>
        simp only [List.append_nil] at hfe
        obtain ⟨o1, e', o2, Aj, Bj, h1, h2, h3, h4⟩ := flatMap_split f o [] x B (by simpa using hxB.symm)
        exact ⟨e :: o1, e', o2, Aj, Bj, by rw [h1]; rfl, h2,
          by rw [List.flatMap_cons, List.append_assoc, ← h3, List.append_nil, hfe], h4⟩
      | cons y c' =>
        simp only [List.cons_append, List.cons.injEq] at hxB
        obtain ⟨rfl, rfl⟩ := hxB
        exact ⟨[], e, o, A, c', rfl, hfe, by simp, rfl⟩

/-- **the avoidance at every suffix of `genClose`**, from the within-def part (`hW`: a record avoids the names of
itself and its def's later records) and the cross-def part (`hX`: a record of def `e` avoids the names of the later
defs' records that no earlier def has) -/
theorem avoidP_genClose {kf : Nat} {o : List (String × X × X)}
    (hnd : (recNames (groupsOf kf o)).Nodup)
    (hW : ∀ e ∈ o, ∀ Aj x Bj, defRecs (sigOf o) kf e = Aj ++ x :: Bj →
      AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x)
    (hX : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ x ∈ defRecs (sigOf o) kf e,
      AvoidP (fun n => (recNames ((o2.flatMap (defRecs (sigOf o) kf)).map RK.toG)).contains n &&
        !(recNames ((o1.flatMap (defRecs (sigOf o) kf)).map RK.toG)).contains n) x) :
    ∀ x ys, x :: ys <:+ genClose kf o → AvoidP (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x := by
  refine avoidP_dedup hnd fun A x B hs => ?_
  obtain ⟨o1, e, o2, Aj, Bj, ho, hd, hA, hB⟩ := flatMap_split _ o A x B hs
  have he : e ∈ o := ho ▸ List.mem_append_right _ List.mem_cons_self
  have hx : x ∈ defRecs (sigOf o) kf e := hd ▸ List.mem_append_right _ List.mem_cons_self
  refine AvoidP.mono (fun n hn => ?_) (AvoidP.or (hW e he Aj x Bj hd) (hX o1 e o2 ho x hx))
  simp only [offA, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hn ⊢
  obtain ⟨h1, h2⟩ := hn
  have h1' := mem_recNames_map.mp (List.contains_iff_mem.mp h1)
  obtain ⟨y, hy, hny⟩ := h1'
  rw [hs, hA, hB] at hy
  have hnA : ∀ z ∈ o1.flatMap (defRecs (sigOf o) kf) ++ Aj, n ∉ gNames z.toG := fun z hz hz' => by
    have : (recNames (A.map RK.toG)).contains n = true :=
      List.contains_iff_mem.mpr (mem_recNames_map.mpr ⟨z, hA ▸ hz, hz'⟩)
    rw [this] at h2; cases h2
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with (hy | hy) | (rfl | hy | hy)
  · exact absurd hny (hnA y (List.mem_append_left _ hy))
  · exact absurd hny (hnA y (List.mem_append_right _ hy))
  · exact .inl (List.contains_iff_mem.mpr (mem_recNames_map.mpr ⟨_, List.mem_cons_self, hny⟩))
  · exact .inl (List.contains_iff_mem.mpr (mem_recNames_map.mpr ⟨y, List.mem_cons_of_mem _ hy, hny⟩))
  · refine .inr ⟨List.contains_iff_mem.mpr (mem_recNames_map.mpr ⟨y, hy, hny⟩), ?_⟩
    cases hc : (recNames ((o1.flatMap (defRecs (sigOf o) kf)).map RK.toG)).contains n
    · rfl
    · obtain ⟨z, hz, hnz⟩ := mem_recNames_map.mp (List.contains_iff_mem.mp hc)
      exact absurd hnz (hnA z (List.mem_append_left _ hz))

end Bridge.Close
