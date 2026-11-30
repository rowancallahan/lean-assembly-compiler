/- Bridge.Close.Nodup (PROGCK-ALT-A, WIP): toward `recNames (groupsOf kf (renameProg o))` Nodup. -/
import Bridge.Close.Names

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## `shN` is injective (a prefix code) -/

theorem shN_toList_p (a b : Sh) : (shN (.p a b)).toList = 'p' :: '_' :: ((shN a).toList ++ '_' :: (shN b).toList) := by
  simp [shN, String.toList_append]

theorem shN_code (s1 : Sh) : ∀ (s2 : Sh) (r1 r2 : List Char), (shN s1).toList ++ r1 = (shN s2).toList ++ r2 →
    s1 = s2 ∧ r1 = r2 := by
  induction s1 with
  | p a1 b1 iha ihb =>
    intro s2 r1 r2 h
    cases s2 with
    | p a2 b2 =>
      rw [shN_toList_p, shN_toList_p] at h
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := iha a2 _ _ h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := ihb b2 _ _ h2
      exact ⟨rfl, rfl⟩
    | _ => rw [shN_toList_p] at h; simp [shN] at h
  | _ =>
    intro s2 r1 r2 h
    cases s2 with
    | p a2 b2 => rw [shN_toList_p] at h; simp [shN] at h
    | _ => first | (simp [shN] at h; exact ⟨rfl, h⟩) | simp [shN] at h

theorem shN_inj {s1 s2 : Sh} (h : shN s1 = shN s2) : s1 = s2 :=
  (shN_code s1 s2 [] [] (by rw [h])).1

/-! ## the dedup keeps pairwise different groups -/

theorem dfold_pw : ∀ (xs acc : List RK), acc.Pairwise (fun a b => a.toG ≠ b.toG) →
    (xs.foldl dstep acc).Pairwise (fun a b => a.toG ≠ b.toG)
  | [], _, h => h
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply dfold_pw xs
    unfold dstep; split
    · exact h
    · rename_i hn
      rw [List.pairwise_append]
      refine ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      intro e
      exact hn (List.any_eq_true.mpr ⟨a, ha, decide_eq_true e⟩)

theorem dedup_pw (xs : List RK) : (dedupRK xs).Pairwise (fun a b => a.toG ≠ b.toG) :=
  dfold_pw xs [] List.Pairwise.nil

/-! ## name families -/

/-- a renamed def name: `m` or `nanoProg.x` -/
def DefShape (D : Name) : Prop := D = .str .anonymous "m" ∨ ∃ x, D = .str (.str .anonymous "nanoProg") x

/-- the def's own names -/
def OwnN (D n : Name) : Prop := n = D ∨ n = D.str "eq" ∨ n = D.str "zero" ∨ n = D.str "succ"

/-- an aux name of the def and its equation's name -/
def AuxN (D n : Name) : Prop := ∃ j k, IsAt D j k ∧ (n = k ∨ n = k.str "eq")

theorem own_own {D1 D2 n : Name} (h1 : DefShape D1) (h2 : DefShape D2) (o1 : OwnN D1 n) (o2 : OwnN D2 n) :
    D1 = D2 := by
  rcases h1 with rfl | ⟨x1, rfl⟩ <;> rcases h2 with rfl | ⟨x2, rfl⟩ <;>
  unfold OwnN at o1 o2 <;>
  rcases o1 with rfl | rfl | rfl | rfl <;> rcases o2 with h | h | h | h <;> simp_all

theorem own_aux {D1 D2 n : Name} (h1 : DefShape D1) (h2 : DefShape D2) (o1 : OwnN D1 n) (a2 : AuxN D2 n) : False := by
  obtain ⟨j, k, hk, hn⟩ := a2
  unfold IsAt kname kbname at hk
  rcases h1 with rfl | ⟨x1, rfl⟩ <;> rcases h2 with rfl | ⟨x2, rfl⟩ <;>
  unfold OwnN at o1 <;>
  rcases hk with rfl | rfl | rfl <;> rcases hn with rfl | rfl <;>
  rcases o1 with h | h | h | h <;> simp at h

theorem aux_aux {D1 D2 n : Name} (h1 : DefShape D1) (h2 : DefShape D2) {j1 j2 : Nat} {k1 k2 : Name}
    (hk1 : IsAt D1 j1 k1) (hk2 : IsAt D2 j2 k2) (hn1 : n = k1 ∨ n = k1.str "eq") (hn2 : n = k2 ∨ n = k2.str "eq") :
    k1 = k2 := by
  have hk1' := hk1; have hk2' := hk2
  unfold IsAt kname kbname at hk1 hk2
  rcases hn1 with rfl | rfl <;> rcases hn2 with h | h
  · exact h
  · exfalso
    rcases h1 with rfl | ⟨x1, rfl⟩ <;> rcases h2 with rfl | ⟨x2, rfl⟩ <;>
    rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl <;> simp at h
  · exfalso
    rcases h1 with rfl | ⟨x1, rfl⟩ <;> rcases h2 with rfl | ⟨x2, rfl⟩ <;>
    rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl <;> simp at h
  · simpa using h

theorem aux_owner {D1 D2 k : Name} {j1 j2 : Nat} (hk1 : IsAt D1 j1 k) (hk2 : IsAt D2 j2 k) : D1 = D2 ∧ j1 = j2 :=
  ⟨isAt_def hk1 hk2, by have := isAt_def hk1 hk2; subst this; exact isAt_inj hk1 hk2⟩

/-- the `ite` names at a pair shape -/
def IteN (s : Sh) (n : Name) : Prop := n ∈ (iteThms s).map (·.n)

theorem ite_ite {s1 s2 : Sh} {n : Name} (h1 : IteN s1 n) (h2 : IteN s2 n) : s1 = s2 := by
  unfold IteN at h1 h2
  simp only [iteThms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h <;>
  simp [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, nm] at h <;> first | exact shN_inj h | exact (shN_inj h.symm).symm | skip

theorem ite_root {s : Sh} {n : Name} (h : IteN s n) : ∃ r, nameRoot n = some r ∧ r ∈ iteRoots := by
  unfold IteN at h
  simp only [iteThms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"ite_lt", root_str rfl _, by simp [iteRoots]⟩
  · exact ⟨"cond_t", root_str rfl _, by simp [iteRoots]⟩
  · exact ⟨"cond_f", root_str rfl _, by simp [iteRoots]⟩
  · exact ⟨"ite_ltN", root_str rfl _, by simp [iteRoots]⟩
  · exact ⟨"ite_beq", root_str rfl _, by simp [iteRoots]⟩
  · exact ⟨"ite_beqN", root_str rfl _, by simp [iteRoots]⟩

theorem def_root {D : Name} (h : DefShape D) : ∃ r, nameRoot D = some r ∧ r ∉ iteRoots := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact ⟨"m", rfl, by simp [iteRoots]⟩
  · exact ⟨"nanoProg", rfl, by simp [iteRoots]⟩

theorem own_root {D n : Name} (h : DefShape D) (o : OwnN D n) : ∃ r, nameRoot n = some r ∧ r ∉ iteRoots := by
  obtain ⟨r, hr, hr'⟩ := def_root h
  refine ⟨r, ?_, hr'⟩
  rcases o with rfl | rfl | rfl | rfl
  · exact hr
  all_goals exact root_str hr _

theorem aux_root {D n : Name} (h : DefShape D) (a : AuxN D n) : ∃ r, nameRoot n = some r ∧ r ∉ iteRoots := by
  obtain ⟨r, hr, hr'⟩ := def_root h
  refine ⟨r, ?_, hr'⟩
  obtain ⟨j, k, hk, hn⟩ := a
  have hkr : nameRoot k = some r := by
    unfold IsAt kname kbname at hk
    rcases hk with rfl | rfl | rfl <;> exact root_str (root_str hr _) _
  rcases hn with rfl | rfl
  · exact hkr
  · exact root_str hkr _

theorem ite_not {D n : Name} {s : Sh} (h : DefShape D) (hi : IteN s n) (ho : OwnN D n ∨ AuxN D n) : False := by
  obtain ⟨r, hr, hri⟩ := ite_root hi
  obtain ⟨r', hr', hri'⟩ := ho.elim (own_root h) (aux_root h)
  rw [hr] at hr'; cases hr'; exact hri' hri

theorem own_eq_noaux {D : Name} (h : DefShape D) : auxNameOf? (D.str "eq") = none := by
  rcases h with rfl | ⟨x, rfl⟩ <;> simp [auxNameOf?, isAuxName]

/-- per def (renamed name): the aux names are distinct and at that def -/
theorem defNames_spec' (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hs : DefShape (trName e.1)) :
    (AN (defEqs sig k e)).Nodup ∧ ∀ m ∈ AN (defEqs sig k e), ∃ j, IsAt (trName e.1) j m := by
  obtain ⟨n, ty, val⟩ := e
  have hd := own_eq_noaux hs
  suffices ∃ a b, Spec (trName n) a b (AN (defEqs sig k (n, ty, val))) by
    obtain ⟨a, b, h⟩ := this
    exact ⟨h.1, fun m hm => let ⟨j, _, _, hj⟩ := h.2 m hm; ⟨j, hj⟩⟩
  unfold defEqs
  dsimp only
  split
  · exact ⟨0, 0, Spec.nil _ _ _⟩
  · split
    · exact ⟨0, 0, Spec.nil _ _ _⟩
    · rename_i ps res hsig b hb
      split
      · rename_i ls M fi z T s
        split
        · refine ⟨2 + size (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)),
            1 + size (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) + 1 + size T + size s, ?_⟩
          simp only [AN, List.filterMap_append, List.filterMap_cons, auxName_str (show "zero" ≠ "eq" by decide),
            auxName_str (show "succ" ≠ "eq" by decide), List.filterMap_nil, List.nil_append]
          exact Spec.app (auxNames_spec sig k _ _ _ _) (auxNames_spec sig k _ _ _ _) (by simp [size] <;> omega)
            (by simp [size] <;> omega) (by simp [size] <;> omega)
        · exact ⟨0, 0, Spec.nil _ _ _⟩
      · refine ⟨0, 0 + size b, ?_⟩
        simp only [AN, List.filterMap_cons, hd]
        exact auxNames_spec sig k _ _ _ _

/-- a `filterMap` without duplicates is injective on the elements it keeps -/
theorem fm_inj {α β : Type} (f : α → Option β) : ∀ {L : List α}, (L.filterMap f).Nodup →
    ∀ {x y : α} {b : β}, x ∈ L → y ∈ L → f x = some b → f y = some b → x = y
  | [], _, _, _, _, hx, _, _, _ => by simp at hx
  | a :: L, hnd, x, y, b, hx, hy, fx, fy => by
    rw [List.filterMap_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · rw [fx] at hnd
      have := (List.nodup_cons.mp hnd).1
      exact absurd (List.mem_filterMap.mpr ⟨y, hy', fy⟩) this
    · rw [fy] at hnd
      have := (List.nodup_cons.mp hnd).1
      exact absurd (List.mem_filterMap.mpr ⟨x, hx', fx⟩) this
    · cases h : f a with
      | none => rw [h] at hnd; exact fm_inj f hnd hx' hy' fx fy
      | some c => rw [h] at hnd; exact fm_inj f (List.nodup_cons.mp hnd).2 hx' hy' fx fy

/-! ## where a def's aux equations go: top-level records, or nested in the loop group -/

def topE (sig : String → Option (List Sh × Sh)) (kf : Nat) : String × X × X → List Thm
  | (n, ty, val) => match sigTy ty with
    | some (ps, _) => match strip ps.length val with
      | some b => match b with
        | .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam _ _) =>
          if fi + 1 = ps.length ∧ ps.head? = some .nt then auxEqs sig kf (trName n) (loopZPos ls Mo fi) ps.reverse z
          else []
        | _ => auxEqs sig kf (trName n) 0 ps.reverse b
      | none => []
    | none => []

def nestE (sig : String → Option (List Sh × Sh)) (kf : Nat) : String × X × X → List Thm
  | (n, ty, val) => match sigTy ty with
    | some (ps, _) => match strip ps.length val with
      | some b => match b with
        | .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) =>
          if fi + 1 = ps.length ∧ ps.head? = some .nt then
            auxEqs sig kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s
          else []
        | _ => []
      | none => []
    | none => []

theorem AN_split (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (hs : DefShape (trName n)) :
    AN (defEqs sig kf (n, ty, val)) = AN (topE sig kf (n, ty, val)) ++ AN (nestE sig kf (n, ty, val)) := by
  unfold defEqs topE nestE
  simp only
  cases hsig : sigTy ty with
  | none => rfl
  | some p =>
    obtain ⟨ps, res⟩ := p
    simp only
    cases hb : strip ps.length val with
    | none => rfl
    | some b =>
      simp only
      by_cases hl : ∃ ls Mo fi z T s, b = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)
      · obtain ⟨ls, Mo, fi, z, T, s, rfl⟩ := hl
        split
        · rename_i heq
          cases heq
          split
          · rename_i hc
            simp only [hc, and_self, if_true, AN, List.filterMap_append, List.filterMap_cons,
              auxName_str (show "zero" ≠ "eq" by decide), auxName_str (show "succ" ≠ "eq" by decide),
              List.filterMap_nil, List.nil_append]
            rfl
          · rename_i hc
            simp only [hc, if_false]; rfl
        · rename_i hx; exact (hx _ _ _ _ _ _ rfl).elim
      · have hl' : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) :=
          fun ls Mo fi z T s e => hl ⟨ls, Mo, fi, z, T, s, e⟩
        split
        · exact absurd rfl (hl' _ _ _ _ _ _)
        · simp only [AN, List.filterMap_cons, own_eq_noaux hs, List.filterMap_nil, List.append_nil]

/-! ## the shape of a def's records -/

/-- the names of a def's own record -/
def OwnRecN (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) (x : RK) : Prop :=
  gNames x.toG = [trName e.1, (trName e.1).str "eq"] ∨
  gNames x.toG = trName e.1 :: ((((nestE sig kf e).reverse.filterMap thmRK).flatMap (fun y => gNames y.toG)) ++
    [(trName e.1).str "zero", (trName e.1).str "succ"])

section
variable (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) {ps : List Sh} {res : Sh}
  (hsig : sigTy ty = some (ps, res))
include hsig

theorem topE_loop {ls : List Nat} {Mo z T s : X} {fi : Nat}
    (hb : strip ps.length val = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s))) :
    topE sig kf (n, ty, val) =
      if fi + 1 = ps.length ∧ ps.head? = some .nt then auxEqs sig kf (trName n) (loopZPos ls Mo fi) ps.reverse z
      else [] := by
  unfold topE; simp only; rw [hsig]; simp only; rw [hb]; simp only

theorem nestE_loop {ls : List Nat} {Mo z T s : X} {fi : Nat}
    (hb : strip ps.length val = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s))) :
    nestE sig kf (n, ty, val) =
      if fi + 1 = ps.length ∧ ps.head? = some .nt then
        auxEqs sig kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s
      else [] := by
  unfold nestE; simp only; rw [hsig]; simp only; rw [hb]; simp only

theorem topE_plain {b : X} (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    topE sig kf (n, ty, val) = auxEqs sig kf (trName n) 0 ps.reverse b := by
  unfold topE; simp only; rw [hsig]; simp only; rw [hb]; simp only
  try (split <;> first | exact absurd rfl (hl _ _ _ _ _ _) | rfl)

theorem nestE_plain {b : X} (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    nestE sig kf (n, ty, val) = [] := by
  unfold nestE; simp only; rw [hsig]; simp only; rw [hb]; simp only
  try (split <;> first | exact absurd rfl (hl _ _ _ _ _ _) | rfl)
end

theorem topE_none (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) {ps : List Sh} {res : Sh}
    (hsig : sigTy ty = some (ps, res)) (hb : strip ps.length val = none) :
    topE sig kf (n, ty, val) = [] ∧ nestE sig kf (n, ty, val) = [] := by
  unfold topE nestE; simp only; rw [hsig]; simp only; rw [hb]; exact ⟨rfl, rfl⟩

theorem topE_nosig (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (hsig : sigTy ty = none) : topE sig kf (n, ty, val) = [] ∧ nestE sig kf (n, ty, val) = [] := by
  unfold topE nestE; simp only; rw [hsig]; exact ⟨rfl, rfl⟩

theorem defRecs_shape (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) :
    ∃ O, defRecs sig kf (n, ty, val) = (topE sig kf (n, ty, val) ++ nestE sig kf (n, ty, val)).filterMap itRK ++
      (topE sig kf (n, ty, val)).reverse.filterMap thmRK ++ O ∧
      (O = [] ∨ ∃ x, O = [x] ∧ OwnRecN sig kf (n, ty, val) x) := by
  cases hsig : sigTy ty with
  | none =>
    obtain ⟨h1, h2⟩ := topE_nosig sig kf n ty val hsig
    refine ⟨[], ?_, .inl rfl⟩
    rw [h1, h2]; unfold defRecs; simp only; rw [hsig]; rfl
  | some p =>
    obtain ⟨ps, res⟩ := p
    cases hb : strip ps.length val with
    | none =>
      obtain ⟨h1, h2⟩ := topE_none sig kf n ty val hsig hb
      refine ⟨[], ?_, .inl rfl⟩
      rw [h1, h2]; unfold defRecs; simp only; rw [hsig]; simp only; rw [hb]; rfl
    | some b =>
      by_cases hl : ∃ ls Mo fi z T s, b = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)
      · obtain ⟨ls, Mo, fi, z, T, s, rfl⟩ := hl
        rw [topE_loop sig kf n ty val hsig hb, nestE_loop sig kf n ty val hsig hb]
        unfold defRecs; simp only [hsig, hb]
        by_cases hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt
        · simp only [if_pos hc]
          refine ⟨_, rfl, .inr ⟨_, rfl, .inr ?_⟩⟩
          rw [nestE_loop sig kf n ty val hsig hb, if_pos hc]
          simp [RK.toG, gNames, List.map_flatten, List.flatMap_def, List.map_append, Ent.name, Function.comp_def]
        · simp only [if_neg hc]
          exact ⟨[], rfl, .inl rfl⟩
      · have hl' : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) :=
          fun ls Mo fi z T s e => hl ⟨ls, Mo, fi, z, T, s, e⟩
        rw [topE_plain sig kf n ty val hsig hb hl', nestE_plain sig kf n ty val hsig hb hl']
        unfold defRecs; simp only [hsig, hb]
        try (split; exact absurd rfl (hl' _ _ _ _ _ _))
        refine ⟨_, by rw [List.append_nil], .inr ⟨_, rfl, .inl ?_⟩⟩
        simp [RK.toG, gNames, Ent.name]

end Bridge.Close
