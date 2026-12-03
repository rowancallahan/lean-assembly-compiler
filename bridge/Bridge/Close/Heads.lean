/- Bridge.Close.Heads (PROGCK-ALT-A): `progHeadsF kf o ⊆ recNames (groupsOf kf o)` and `m ∈ recNames`, from `progOkB`
alone (the dedup keeps a record EQUAL to every generated one). Replaces those two `ProgCk` conjuncts. -/
import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## dedup by record equality keeps an equal record -/

abbrev dstep (acc : List RK) (x : RK) : List RK :=
  if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]

theorem dfold_sub : ∀ (xs acc : List RK), ∀ y ∈ acc, y ∈ xs.foldl dstep acc
  | [], _, _, h => h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons]
    apply dfold_sub xs
    unfold dstep; split
    · exact h
    · exact List.mem_append_left _ h

theorem dfold_eq : ∀ (xs acc : List RK), ∀ x ∈ xs, ∃ y ∈ xs.foldl dstep acc, y.toG = x.toG
  | [], _, _, h => by simp at h
  | z :: xs, acc, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · unfold dstep; split
      · rename_i ha
        obtain ⟨y, hy, e⟩ := List.any_eq_true.mp ha
        exact ⟨y, dfold_sub xs _ y hy, of_decide_eq_true e⟩
      · exact ⟨_, dfold_sub xs _ _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
    · exact dfold_eq xs _ x h

/-- every generated record's entries are in `groupsOf` -/
theorem gen_mem {kf : Nat} {o : List (String × X × X)} {x : RK} (hx : x ∈ o.flatMap (defRecs (sigOf o) kf)) :
    ∃ g ∈ groupsOf kf o, g = x.toG := by
  obtain ⟨y, hy, e⟩ := dfold_eq _ [] x hx
  exact ⟨y.toG, List.mem_map.mpr ⟨y, hy, rfl⟩, e⟩

theorem gen_names {kf : Nat} {o : List (String × X × X)} {x : RK} (hx : x ∈ o.flatMap (defRecs (sigOf o) kf)) :
    ∀ n ∈ gNames x.toG, n ∈ recNames (groupsOf kf o) := fun n hn => by
  obtain ⟨g, hg, rfl⟩ := gen_mem hx
  exact List.mem_flatMap.mpr ⟨_, hg, hn⟩

theorem key_mem {x : RK} (h : x.key ≠ .anonymous) : x.key ∈ gNames x.toG := by
  unfold RK.key at h ⊢
  cases hg : x.toG with
  | nil => rw [hg] at h; exact absurd rfl h
  | cons e es => simp [gNames]

theorem lp_key (nS : String) rest res z s iz isu sAux hint : (RK.lp nS rest res z s iz isu sAux hint).key = trName nS := by
  simp [RK.key, RK.toG, Ent.name]
theorem pd_key ps res b n en hint : (RK.pd ps res b n en hint).key = n := by simp [RK.key, RK.toG, Ent.name]
theorem aux_key t k hint : (RK.aux t k hint).key = k := by simp [RK.key, RK.toG, Ent.name]
theorem cs_key envTs A B S rhs a0 b0 k n hint : (RK.cs envTs A B S rhs a0 b0 k n hint).key = k := by
  simp [RK.key, RK.toG, Ent.name]
theorem it_key (s : Sh) : (RK.it s).key = (nm "ite_lt").str (shN s) := by
  simp [RK.key, RK.toG, iteRecs, iteThms, iteLtT, Ent.name]

theorem auxName_ne {n k : Name} (h : Gen.auxName? n = some k) : k ≠ .anonymous := by
  unfold Gen.auxName? auxNameOf? at h
  split at h
  · split at h
    · rename_i k' hk; cases h; intro e; subst e; simp [isAuxName] at hk
    · cases h
  · cases h

theorem thmRK_key {t : Thm} {k : Name} (h : Gen.auxName? t.n = some k) : ∃ x, thmRK t = some x ∧ x.key = k := by
  unfold thmRK; rw [h]; simp only
  split
  · exact ⟨_, rfl, cs_key ..⟩
  · exact ⟨_, rfl, aux_key ..⟩

theorem thmRK_key' {t : Thm} {x : RK} (h : thmRK t = some x) : ∃ k, Gen.auxName? t.n = some k ∧ x.key = k := by
  unfold thmRK at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · cases h; exact ⟨k, hk, cs_key ..⟩
    · cases h; exact ⟨k, hk, aux_key ..⟩

theorem auxName_eq {n k : Name} (h : Gen.auxName? n = some k) : n = k.str "eq" := by
  unfold Gen.auxName? auxNameOf? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem trName_ne (s : String) : trName s ≠ .anonymous := by
  have hf : ∀ (l : List String) (n : Name), n ≠ .anonymous → l.foldl trComp n ≠ .anonymous := by
    intro l; induction l with
    | nil => intro n h; exact h
    | cons p l ih => intro n _; exact ih _ (by unfold trComp; split <;> exact fun h => by cases h)
  have hs : ∀ (acc l : List Char), splitDots acc l ≠ [] := by
    intro acc l; induction l generalizing acc with
    | nil => rw [splitDots.eq_1]; simp
    | cons c cs ih =>
      by_cases hc : c = '.'
      · subst hc; rw [splitDots.eq_2]; simp
      · rw [splitDots.eq_3 _ _ _ hc]; exact ih _
  unfold trName
  cases hl : splitDots [] s.toList with
  | nil => exact absurd hl (hs _ _)
  | cons p l => exact hf l (trComp .anonymous p) (by unfold trComp; split <;> exact fun h => by cases h)

/-- a def with an accepted entry has its own record -/
theorem def_rec (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (h : Gen.entryOkB sig kf (n, ty, val) = true) : ∃ x ∈ defRecs sig kf (n, ty, val), x.key = trName n := by
  unfold Gen.entryOkB at h
  unfold defRecs
  simp only at h ⊢
  cases hs : sigTy ty with
  | none => rw [hs] at h; cases h
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at h; simp only at h ⊢
    cases hb : strip ps.length val with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; simp only [Bool.and_eq_true] at h ⊢
      have hbo := h.2
      unfold Gen.bodyOkB at hbo
      split
      · rename_i ls Mo fi z T s
        have hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt := by
          simp [GenR.noNC, GenR.outside] at hbo
          exact hbo.1.1.1.1.1.1
        rw [if_pos hc]
        exact ⟨_, List.mem_append_right _ List.mem_cons_self, lp_key ..⟩
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, pd_key ..⟩

/-- an aux equation of a def asks for an aux head that a record of the def has: a top-level record, or (in a
fuel loop's succ body) a record nested in the loop's group, which comes last -/
theorem aux_rec (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) {t : Thm} {k : Name}
    (ht : t ∈ defEqs sig kf (n, ty, val)) (hk : Gen.auxName? t.n = some k) :
    (∃ x ∈ defRecs sig kf (n, ty, val), x.key = k) ∨
    (∃ L lp, defRecs sig kf (n, ty, val) = L ++ [lp] ∧ lp.key = trName n ∧
      k ∈ gNames lp.toG) ∨ k = trName n := by
  have top : ∀ (d : Name) (i : Nat) (Γ : List Sh) (b : X) (L : List RK), t ∈ auxEqs sig kf d i Γ b →
      (∀ x ∈ (auxEqs sig kf d i Γ b).reverse.filterMap thmRK, x ∈ L) → ∃ x ∈ L, x.key = k := by
    intro d i Γ b L htm hL
    obtain ⟨x, hx, hxk⟩ := thmRK_key hk
    exact ⟨x, hL x (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr htm, hx⟩), hxk⟩
  unfold defEqs at ht
  unfold defRecs
  simp only at ht ⊢
  cases hs : sigTy ty with
  | none => rw [hs] at ht; simp at ht
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at ht; simp only at ht ⊢
    cases hb : strip ps.length val with
    | none => rw [hb] at ht; simp at ht
    | some b =>
      rw [hb] at ht; simp only at ht ⊢
      split
      · rename_i ls Mo fi z T s
        split at ht
        rotate_left
        · rename_i hx; exact (hx _ _ _ _ _ _ rfl).elim
        rename_i heq
        cases heq
        by_cases hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt
        · rw [if_pos hc] at ht ⊢
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | rfl | ht | ht
          · simp [Gen.auxName?, auxNameOf?] at hk
          · simp [Gen.auxName?, auxNameOf?] at hk
          · left
            exact top _ _ _ _ _ ht (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
          · right; left
            refine ⟨_, _, rfl, lp_key .., ?_⟩
            · obtain ⟨x, hx, hxk⟩ := thmRK_key hk
              have hxm : x ∈ (auxEqs sig kf (trName n) _ (.nt :: ps.reverse) s).reverse.filterMap thmRK :=
                List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hx⟩
              have hkx : k ≠ .anonymous := auxName_ne hk
              have := key_mem (hxk ▸ hkx : x.key ≠ .anonymous)
              rw [hxk] at this
              simp only [RK.toG, gNames, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
                List.map_flatten, List.mem_flatten, List.map_map]
              exact .inr (.inl ⟨_, List.mem_map.mpr ⟨x, hxm, rfl⟩, this⟩)
        · rw [if_neg hc] at ht; simp at ht
      · rename_i hnl
        try dsimp only
        split at ht
        · exact absurd rfl (hnl _ _ _ _ _ _)
        · simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · have := auxName_eq hk; simp only [Name.str.injEq] at this; exact .inr (.inr this.1.symm)
          · left
            exact top _ _ _ _ _ ht (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))

theorem auxHead_name {t : Thm} {p : Name × Head} (h : Gen.auxHead t = some p) : Gen.auxName? t.n = some p.1 := by
  unfold Gen.auxHead at h
  cases hk : Gen.auxName? t.n with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> (cases h; rfl)

/-- **the program's heads are records** -/
theorem heads_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true) :
    ∀ p ∈ Gen.progHeadsF kf o, p.1 ∈ recNames (groupsOf kf o) := by
  have hent : ∀ e ∈ o, Gen.entryOkB (sigOf o) kf e = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1
  have viaKey : ∀ x ∈ o.flatMap (defRecs (sigOf o) kf), x.key ≠ .anonymous → x.key ∈ recNames (groupsOf kf o) :=
    fun x hx hxa => gen_names hx _ (key_mem hxa)
  have own : ∀ n ty val, (n, ty, val) ∈ o → trName n ∈ recNames (groupsOf kf o) := by
    intro n ty val he
    obtain ⟨x, hx, hxk⟩ := def_rec (sigOf o) kf n ty val (hent _ he)
    have := viaKey x (List.mem_flatMap.mpr ⟨_, he, hx⟩) (hxk ▸ trName_ne n)
    rwa [hxk] at this
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
    cases hs : sigTy e.2.1 with
    | none => rw [hs] at hep; cases hep
    | some q =>
      rw [hs] at hep; cases hep
      obtain ⟨n, ty, val⟩ := e
      exact own n ty val he
  · obtain ⟨t, htm, htp⟩ := List.mem_filterMap.mp hp
    have hk := auxHead_name htp
    obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp htm
    obtain ⟨n, ty, val⟩ := e
    have hkx : p.1 ≠ .anonymous := auxName_ne hk
    rcases aux_rec (sigOf o) kf n ty val ht hk with ⟨x, hx, hxk⟩ | ⟨L, lp, hdr, -, hkn⟩ | hkn
    · have := viaKey x (List.mem_flatMap.mpr ⟨_, he, hx⟩) (hxk ▸ hkx)
      rwa [hxk] at this
    · exact gen_names (List.mem_flatMap.mpr ⟨_, he, hdr ▸ List.mem_append_right _ List.mem_cons_self⟩) _ hkn
    · rw [hkn]; exact own n ty val he

/-- `m` has a program head: main's shape check reads `m`'s signature -/
theorem m_progHead {kf : Nat} {o : List (String × X × X)} (h : Gen.progOkB kf o = true) :
    ∃ hd, (nm "m", hd) ∈ Gen.progHeadsF kf o := by
  have hx := Gen.main_of h
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    have hx' : xshApp (sigOf o) (xsh (sigOf o) k) [.ls] (ExprSpec.apps (.c "m" []) [.bv 0]) = some .ls := hx
    obtain ⟨ps, -, hs⟩ := xshApp_call (by decide) hx'
    rcases hs with hs | ⟨-, hp⟩
    · simp only [sigOf, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨ty, body⟩, hl, hty⟩ := hs
      exact ⟨_, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, GenCases.lookup_mem hl, by
        simp only [hty, Option.map_some]; rfl⟩)⟩
    · have := primSig_names hp; simp at this

end Bridge.Close
