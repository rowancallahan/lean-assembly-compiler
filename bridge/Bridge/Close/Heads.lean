/- Bridge.Close.Heads (PROGCK-ALT-A): `progHeadsF kf o ⊆ recNames (groupsOf kf o)`, from `progOkB` and the
program's names being distinct and dot-free (`ProgAll.emitXs_names`). Replaces the `ProgCk` conjuncts
`(progHeadsF kf o).all (∈ recNames)` and `nm "m" ∈ recNames`. -/
import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- a one-component name -/
def isOne : Name → Bool
  | .str .anonymous _ => true
  | _ => false

/-- the program's names: distinct and dot-free -/
def NamesOk (o : List (String × X × X)) : Prop :=
  (o.map (·.1)).Nodup ∧ ∀ e ∈ o, '.' ∉ e.1.toList

/-! ## dedup -/

abbrev dstep (acc : List RK) (x : RK) : List RK := if acc.any (·.key == x.key) then acc else acc ++ [x]

theorem dfold_sub : ∀ (xs acc : List RK), ∀ y ∈ acc, y ∈ xs.foldl dstep acc
  | [], _, _, h => h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons]
    apply dfold_sub xs
    unfold dstep; split
    · exact h
    · exact List.mem_append_left _ h

theorem dfold_elems : ∀ (xs acc : List RK), ∀ y ∈ xs.foldl dstep acc, y ∈ acc ∨ y ∈ xs
  | [], _, _, h => .inl h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases dfold_elems xs _ y h with h | h
    · unfold dstep at h; split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem dfold_key : ∀ (xs acc : List RK), ∀ x ∈ xs, ∃ y ∈ xs.foldl dstep acc, y.key = x.key
  | [], _, _, h => by simp at h
  | z :: xs, acc, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · unfold dstep; split
      · rename_i ha
        obtain ⟨y, hy, e⟩ := List.any_eq_true.mp ha
        exact ⟨y, dfold_sub xs _ y hy, beq_iff_eq.mp e⟩
      · exact ⟨_, dfold_sub xs _ _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
    · exact dfold_key xs _ x h

theorem dedup_key {xs : List RK} {x : RK} (h : x ∈ xs) : ∃ y ∈ dedupRK xs, y.key = x.key :=
  dfold_key xs [] x h

/-- `x` survives the dedup when no earlier record has its key -/
theorem dedup_first {pre post : List RK} {x : RK} (hpre : ∀ y ∈ pre, y.key ≠ x.key) :
    x ∈ dedupRK (pre ++ x :: post) := by
  unfold dedupRK
  rw [List.foldl_append, List.foldl_cons]
  apply dfold_sub
  have : (pre.foldl dstep []).any (·.key == x.key) = false := by
    rw [List.any_eq_false]
    intro y hy e
    rcases dfold_elems pre [] y hy with h | h
    · simp at h
    · exact hpre y h (beq_iff_eq.mp e)
  show x ∈ dstep (pre.foldl dstep []) x
  unfold dstep; rw [this]; exact List.mem_append_right _ List.mem_cons_self

/-! ## keys -/

theorem key_mem {x : RK} (h : x.key ≠ .anonymous) : x.key ∈ gNames x.toG := by
  unfold RK.key at h ⊢
  cases hg : x.toG with
  | nil => rw [hg] at h; exact absurd rfl h
  | cons e es => simp [gNames]

theorem names_sub {kf : Nat} {o : List (String × X × X)} {y : RK} (hy : y ∈ genClose kf o) : ∀ n ∈ gNames y.toG, n ∈ recNames (groupsOf kf o) :=
  fun n hn => List.mem_flatMap.mpr ⟨y.toG, List.mem_map.mpr ⟨y, hy, rfl⟩, hn⟩

theorem lp_key (nS : String) rest res z s sAux hint : (RK.lp nS rest res z s sAux hint).key = trName nS := by
  simp [RK.key, RK.toG, Ent.name]
theorem pd_key ps res b n en hint : (RK.pd ps res b n en hint).key = n := by simp [RK.key, RK.toG, Ent.name]
theorem aux_key t k hint : (RK.aux t k hint).key = k := by simp [RK.key, RK.toG, Ent.name]
theorem cs_key envTs A B S rhs a0 b0 k n hint : (RK.cs envTs A B S rhs a0 b0 k n hint).key = k := by
  simp [RK.key, RK.toG, Ent.name]
theorem it_key (s : Sh) : (RK.it s).key = (nm "ite_lt").str (shN s) := by
  simp [RK.key, RK.toG, iteRecs, iteThms, iteLtT, Ent.name]

theorem auxName_some {n k : Name} (h : Gen.auxName? n = some k) : ∃ a h', k = .str (.str .anonymous a) h' := by
  unfold Gen.auxName? at h; split at h <;> first | (cases h; exact ⟨_, _, rfl⟩) | cases h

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

theorem isOne_key_thm {t : Thm} {x : RK} (h : thmRK t = some x) : isOne x.key = false := by
  obtain ⟨k, hk, e⟩ := thmRK_key' h
  obtain ⟨a, h', rfl⟩ := auxName_some hk
  rw [e]; rfl

theorem isOne_key_it {t : Thm} {x : RK} (h : itRK t = some x) : isOne x.key = false := by
  unfold itRK at h
  split at h
  · split at h
    · cases h; rw [it_key]; rfl
    · cases h
  · cases h

theorem trName_nodot {s : String} (h : '.' ∉ s.toList) : trName s = .str .anonymous s := by
  have : ∀ (l acc : List Char), '.' ∉ l → splitDots acc l = [String.ofList (acc.reverse ++ l)] := by
    intro l
    induction l with
    | nil => intro acc _; simp [splitDots]
    | cons c cs ih =>
      intro acc hc
      have hc' : c ≠ '.' := fun e => hc (e ▸ List.mem_cons_self)
      have hcs : '.' ∉ cs := fun e => hc (List.mem_cons_of_mem _ e)
      have : splitDots acc (c :: cs) = splitDots (c :: acc) cs := splitDots.eq_3 acc c cs hc'
      rw [this, ih (c :: acc) hcs]; simp
  unfold trName
  rw [this s.toList [] h]
  simp


/-- every record of a def is the def's own (key `trName e.1`) or an aux / `ite` record (a key of two components) -/
theorem defRecs_keys (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) :
    ∀ x ∈ defRecs sig kf e, x.key = trName e.1 ∨ isOne x.key = false := by
  intro x hx
  unfold defRecs at hx
  split at hx
  · split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
          rcases hx with (⟨t, -, ht⟩ | ⟨t, -, ht⟩) | rfl
          · exact .inr (isOne_key_it ht)
          · exact .inr (isOne_key_thm ht)
          · exact .inl (lp_key ..)
        · simp at hx
      · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
        rcases hx with (⟨t, -, ht⟩ | ⟨t, -, ht⟩) | rfl
        · exact .inr (isOne_key_it ht)
        · exact .inr (isOne_key_thm ht)
        · exact .inl (pd_key ..)
    · simp at hx
  · simp at hx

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
    (ht : t ∈ defEqs sig kf (n, ty, val)) (hk : Gen.auxName? t.n = some k) (hd : '.' ∉ n.toList) :
    (∃ x ∈ defRecs sig kf (n, ty, val), x.key = k) ∨
    (∃ L lp, defRecs sig kf (n, ty, val) = L ++ [lp] ∧ (∀ y ∈ L, isOne y.key = false) ∧ lp.key = trName n ∧
      k ∈ gNames lp.toG) := by
  have top : ∀ (Γ : List Sh) (b : X) (L : List RK), t ∈ auxEqs sig kf Γ b →
      (∀ x ∈ (auxEqs sig kf Γ b).reverse.filterMap thmRK, x ∈ L) → ∃ x ∈ L, x.key = k := by
    intro Γ b L htm hL
    obtain ⟨x, hx, hxk⟩ := thmRK_key hk
    exact ⟨x, hL x (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr htm, hx⟩), hxk⟩
  have hne : t.n ≠ (trName n).str "eq" := by
    intro e; rw [e, trName_nodot hd] at hk; simp [Gen.auxName?] at hk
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
          · simp [Gen.auxName?] at hk
          · simp [Gen.auxName?] at hk
          · left
            exact top _ _ _ ht (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
          · right
            refine ⟨_, _, rfl, ?_, lp_key .., ?_⟩
            · intro y hy
              simp only [List.mem_append, List.mem_filterMap] at hy
              rcases hy with ⟨t', -, ht'⟩ | ⟨t', -, ht'⟩
              · exact isOne_key_it ht'
              · exact isOne_key_thm ht'
            · obtain ⟨x, hx, hxk⟩ := thmRK_key hk
              have hxm : x ∈ (auxEqs sig kf (.nt :: ps.reverse) s).reverse.filterMap thmRK :=
                List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hx⟩
              have hkx : k ≠ .anonymous := by obtain ⟨a, h', rfl⟩ := auxName_some hk; exact fun e => by cases e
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
          · exact absurd rfl hne
          · left
            exact top _ _ _ ht (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))

theorem auxHead_name {t : Thm} {p : Name × Head} (h : Gen.auxHead t = some p) : Gen.auxName? t.n = some p.1 := by
  unfold Gen.auxHead at h
  cases hk : Gen.auxName? t.n with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> (cases h; rfl)

/-- **the program's heads are records** -/
theorem heads_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true) (hn : NamesOk o) :
    ∀ p ∈ Gen.progHeadsF kf o, p.1 ∈ recNames (groupsOf kf o) := by
  have hent : ∀ e ∈ o, Gen.entryOkB (sigOf o) kf e = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1
  have hne : ∀ e ∈ o, trName e.1 ≠ .anonymous := fun e he => by rw [trName_nodot (hn.2 e he)]; exact fun h => by cases h
  have viaKey : ∀ x ∈ o.flatMap (defRecs (sigOf o) kf), x.key ≠ .anonymous → x.key ∈ recNames (groupsOf kf o) := by
    intro x hx hxa
    obtain ⟨y, hy, e⟩ := dedup_key hx
    exact names_sub hy _ (e ▸ key_mem (e ▸ hxa))
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
    cases hs : sigTy e.2.1 with
    | none => rw [hs] at hep; cases hep
    | some q =>
      rw [hs] at hep; cases hep
      obtain ⟨n, ty, val⟩ := e
      obtain ⟨x, hx, hxk⟩ := def_rec (sigOf o) kf n ty val (hent _ he)
      have := viaKey x (List.mem_flatMap.mpr ⟨_, he, hx⟩) (hxk ▸ hne _ he)
      rw [hxk] at this; exact this
  · obtain ⟨t, htm, htp⟩ := List.mem_filterMap.mp hp
    have hk := auxHead_name htp
    obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp htm
    obtain ⟨n, ty, val⟩ := e
    have hkx : p.1 ≠ .anonymous := by obtain ⟨a, h', e⟩ := auxName_some hk; rw [e]; exact fun h => by cases h
    rcases aux_rec (sigOf o) kf n ty val ht hk (hn.2 _ he) with ⟨x, hx, hxk⟩ | ⟨L, lp, hdr, hL, hlk, hkn⟩
    · have := viaKey x (List.mem_flatMap.mpr ⟨_, he, hx⟩) (hxk ▸ hkx)
      rw [hxk] at this; exact this
    · -- the loop group survives the dedup: no earlier record has the def's key
      obtain ⟨oa, ob, rfl⟩ := List.append_of_mem he
      have hnd := hn.1
      simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      have hlp : lp ∈ genClose kf (oa ++ (n, ty, val) :: ob) := by
        unfold genClose
        rw [List.flatMap_append, List.flatMap_cons, hdr]
        rw [show oa.flatMap (defRecs (sigOf (oa ++ (n, ty, val) :: ob)) kf) ++
            ((L ++ [lp]) ++ ob.flatMap (defRecs (sigOf (oa ++ (n, ty, val) :: ob)) kf)) =
            (oa.flatMap (defRecs (sigOf (oa ++ (n, ty, val) :: ob)) kf) ++ L) ++
              lp :: ob.flatMap (defRecs (sigOf (oa ++ (n, ty, val) :: ob)) kf) by simp]
        apply dedup_first
        intro y hy hyk
        rw [hlk] at hyk
        have hone : isOne (trName n) = true := by rw [trName_nodot (hn.2 _ he)]; rfl
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp hy
          rcases defRecs_keys _ kf e' y hy' with h | h
          · rw [hyk, trName_nodot (hn.2 _ (List.mem_append_left _ he')),
              trName_nodot (hn.2 _ he)] at h
            cases h
            exact hnd.2.2 _ (List.mem_map.mpr ⟨e', he', rfl⟩) _ List.mem_cons_self rfl
          · rw [hyk, hone] at h; cases h
        · have := hL y hy; rw [hyk, hone] at this; cases this
      exact names_sub hlp _ hkn

end Bridge.Close
