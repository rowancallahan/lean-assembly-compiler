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

/-! ## the names of each kind of record -/

abbrev NM (x : RK) : List Name := gNames x.toG

theorem nm_thm {t : Thm} {x : RK} (hx : thmRK t = some x) {k : Name} (hk : Gen.auxName? t.n = some k) :
    NM x = [k, k.str "eq"] := by
  have hn := auxName_eq hk
  unfold thmRK at hx
  rw [hk] at hx; simp only at hx
  split at hx <;> (cases hx; simp [RK.toG, gNames, Ent.name, hn])

theorem thmRK_none {t : Thm} (h : Gen.auxName? t.n = none) : thmRK t = none := by
  unfold thmRK; rw [h]

theorem nm_it {t : Thm} {x : RK} (hx : itRK t = some x) :
    ∃ a b, x = .it (.p a b) ∧ ∀ m, m ∈ NM x ↔ IteN (.p a b) m := by
  unfold itRK at hx
  split at hx
  · split at hx
    · rename_i a b _
      cases hx
      refine ⟨a, b, rfl, fun m => ?_⟩
      simp [NM, RK.toG, gNames, iteRecs, IteN, Ent.name, Function.comp_def]
    · cases hx
  · cases hx

theorem str_ne_self (k : Name) (s : String) : k.str s ≠ k := by
  intro h; have := congrArg sizeOf h; simp at this; omega

theorem nodup_it (a b : Sh) : (NM (.it (.p a b))).Nodup := by
  simp [NM, RK.toG, gNames, iteRecs, iteThms, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, nm, Ent.name]

/-- the names of the records of a list of aux equations at one def -/
theorem aux_names {D : Name} (hD : DefShape D) : ∀ L : List Thm, (AN L).Nodup → (∀ k ∈ AN L, ∃ j, IsAt D j k) →
    ((L.filterMap thmRK).flatMap NM).Nodup ∧
      ∀ m ∈ (L.filterMap thmRK).flatMap NM, ∃ k ∈ AN L, m = k ∨ m = k.str "eq"
  | [], _, _ => by simp
  | t :: L, hnd, hat => by
    cases hk : Gen.auxName? t.n with
    | none =>
      have hAN : AN (t :: L) = AN L := by
        simp only [AN, List.filterMap_cons]; rw [show auxNameOf? t.n = Gen.auxName? t.n from rfl, hk]
      rw [hAN] at hnd hat
      simp only [List.filterMap_cons, thmRK_none hk]
      obtain ⟨h1, h2⟩ := aux_names hD L hnd hat
      exact ⟨h1, fun m hm => let ⟨k, hk', e⟩ := h2 m hm; ⟨k, by rw [hAN]; exact hk', e⟩⟩
    | some k =>
      obtain ⟨x, hx, -⟩ := thmRK_key hk
      have hAN : AN (t :: L) = k :: AN L := by
        simp only [AN, List.filterMap_cons]; rw [show auxNameOf? t.n = Gen.auxName? t.n from rfl, hk]
      rw [hAN] at hnd hat
      have hkL := (List.nodup_cons.mp hnd).1
      obtain ⟨h1, h2⟩ := aux_names hD L (List.nodup_cons.mp hnd).2 (fun k' h => hat k' (List.mem_cons_of_mem _ h))
      obtain ⟨j, hj⟩ := hat k List.mem_cons_self
      simp only [List.filterMap_cons, hx, List.flatMap_cons]
      rw [nm_thm hx hk]
      refine ⟨?_, fun m hm => ?_⟩
      · rw [List.nodup_append]
        refine ⟨by simp [str_ne_self k "eq" |>.symm], h1, fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨k', hk', e⟩ := h2 a hb
        obtain ⟨j', hj'⟩ := hat k' (List.mem_cons_of_mem _ hk')
        have : k = k' := aux_aux hD hD hj hj' (by simp at ha; rcases ha with rfl | rfl <;> simp) e
        subst this; exact hkL hk'
      · rcases List.mem_append.mp hm with hm | hm
        · exact ⟨k, by rw [hAN]; exact List.mem_cons_self, by simpa using hm⟩
        · obtain ⟨k', hk', e⟩ := h2 m hm; exact ⟨k', by rw [hAN]; exact List.mem_cons_of_mem _ hk', e⟩

theorem mem_aux_names {L : List Thm} {m : Name} (hm : m ∈ (L.filterMap thmRK).flatMap NM) :
    ∃ k ∈ AN L, m = k ∨ m = k.str "eq" := by
  obtain ⟨y, hy, hmy⟩ := List.mem_flatMap.mp hm
  obtain ⟨t, ht, hty⟩ := List.mem_filterMap.mp hy
  obtain ⟨k, hk, -⟩ := thmRK_key' hty
  rw [nm_thm hty hk] at hmy
  exact ⟨k, List.mem_filterMap.mpr ⟨t, ht, hk⟩, by simpa using hmy⟩

theorem AN_reverse (L : List Thm) : AN L.reverse = (AN L).reverse := List.filterMap_reverse

/-- **the name classes of a def's records** -/
theorem cls (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) {x : RK}
    (hx : x ∈ defRecs sig kf (n, ty, val)) {m : Name} (hm : m ∈ NM x) :
    (∃ a b, x = .it (.p a b) ∧ IteN (.p a b) m) ∨
    (∃ t ∈ topE sig kf (n, ty, val), thmRK t = some x ∧ ∃ k, Gen.auxName? t.n = some k ∧ (m = k ∨ m = k.str "eq")) ∨
    ((∃ L, defRecs sig kf (n, ty, val) = L ++ [x]) ∧
      (OwnN (trName n) m ∨ ∃ k ∈ AN (nestE sig kf (n, ty, val)), m = k ∨ m = k.str "eq")) := by
  obtain ⟨O, hdr, hO⟩ := defRecs_shape sig kf n ty val
  have hx' := hx
  rw [hdr] at hx'
  rcases List.mem_append.mp hx' with hx' | hx'
  · rcases List.mem_append.mp hx' with hx' | hx'
    · obtain ⟨t, -, hxt⟩ := List.mem_filterMap.mp hx'
      obtain ⟨a, b, rfl, hiff⟩ := nm_it hxt
      exact .inl ⟨a, b, rfl, (hiff m).mp hm⟩
    · obtain ⟨t, ht, hxt⟩ := List.mem_filterMap.mp hx'
      obtain ⟨k, hk, -⟩ := thmRK_key' hxt
      rw [nm_thm hxt hk] at hm
      exact .inr (.inl ⟨t, List.mem_reverse.mp ht, hxt, k, hk, by simpa using hm⟩)
  · rcases hO with rfl | ⟨x', rfl, hown⟩
    · simp at hx'
    · simp only [List.mem_singleton] at hx'; subst hx'
      refine .inr (.inr ⟨⟨_, hdr⟩, ?_⟩)
      unfold NM at hm
      rcases hown with h | h <;> rw [h] at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact .inl (.inl rfl)
        · exact .inl (.inr (.inl rfl))
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | hm | rfl | rfl
        · exact .inl (.inl rfl)
        · obtain ⟨k, hk, e⟩ := mem_aux_names hm
          rw [AN_reverse, List.mem_reverse] at hk
          exact .inr ⟨k, hk, e⟩
        · exact .inl (.inr (.inr (.inl rfl)))
        · exact .inl (.inr (.inr (.inr rfl)))

/-- **a def's records have no repeated names** -/
theorem rec_nodup (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (hs : DefShape (trName n)) {x : RK} (hx : x ∈ defRecs sig kf (n, ty, val)) : (NM x).Nodup := by
  have hspec := defNames_spec' sig kf (n, ty, val) hs
  rw [AN_split sig kf n ty val hs] at hspec
  obtain ⟨O, hdr, hO⟩ := defRecs_shape sig kf n ty val
  rw [hdr] at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨t, -, hxt⟩ := List.mem_filterMap.mp hx
      obtain ⟨a, b, rfl, -⟩ := nm_it hxt
      exact nodup_it a b
    · obtain ⟨t, -, hxt⟩ := List.mem_filterMap.mp hx
      obtain ⟨k, hk, -⟩ := thmRK_key' hxt
      rw [nm_thm hxt hk]
      simp [str_ne_self k "eq" |>.symm]
  · rcases hO with rfl | ⟨x', rfl, hown⟩
    · simp at hx
    · simp only [List.mem_singleton] at hx; subst hx
      unfold NM
      rcases hown with h | h <;> rw [h]
      · simp [str_ne_self (trName n) "eq" |>.symm]
      · have hnN : (AN (nestE sig kf (n, ty, val)).reverse).Nodup := by
          rw [AN_reverse]; exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_append.mp hspec.1).2.1
        have hat : ∀ k ∈ AN (nestE sig kf (n, ty, val)).reverse, ∃ j, IsAt (trName n) j k := by
          intro k hk; rw [AN_reverse, List.mem_reverse] at hk
          exact hspec.2 k (List.mem_append_right _ hk)
        obtain ⟨h1, h2⟩ := aux_names hs _ hnN hat
        have notIn : ∀ m, OwnN (trName n) m → m ∉ ((nestE sig kf (n, ty, val)).reverse.filterMap thmRK).flatMap NM := by
          intro m ho hm
          obtain ⟨k, hk, e⟩ := h2 m hm
          obtain ⟨j, hj⟩ := hat k hk
          exact own_aux hs hs ho ⟨j, k, hj, e⟩
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨notIn _ (.inl rfl), fun h => str_ne_self _ _ h.symm, fun h => str_ne_self _ _ h.symm⟩
        · rw [List.nodup_append]
          refine ⟨h1, by simp, fun a ha b hb hab => ?_⟩
          subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact notIn _ (.inr (.inr (.inl rfl))) ha
          · exact notIn _ (.inr (.inr (.inr rfl))) ha

/-! ## the program's records -/

section prog
variable (kf : Nat) (P : List (String × X × X)) (hs : ∀ e ∈ P, DefShape (trName e.1))
  (hn : (P.map (fun e => trName e.1)).Nodup)

include hs in
/-- the aux names of a def: distinct, top vs nested apart, at the def -/
theorem def_aux (e : String × X × X) (he : e ∈ P) :
    (AN (topE (sigOf P) kf e) ++ AN (nestE (sigOf P) kf e)).Nodup ∧
      ∀ k ∈ AN (topE (sigOf P) kf e) ++ AN (nestE (sigOf P) kf e), ∃ j, IsAt (trName e.1) j k := by
  obtain ⟨n, ty, val⟩ := e
  have h := defNames_spec' (sigOf P) kf (n, ty, val) (hs _ he)
  rw [AN_split (sigOf P) kf n ty val (hs _ he)] at h
  exact h

include hs hn in
/-- **two records of the program sharing a name are the same record** -/
theorem same_name {x1 x2 : RK} (h1 : x1 ∈ P.flatMap (defRecs (sigOf P) kf))
    (h2 : x2 ∈ P.flatMap (defRecs (sigOf P) kf)) {m : Name} (hm1 : m ∈ NM x1) (hm2 : m ∈ NM x2) : x1 = x2 := by
  obtain ⟨⟨n1, ty1, v1⟩, he1, hx1⟩ := List.mem_flatMap.mp h1
  obtain ⟨⟨n2, ty2, v2⟩, he2, hx2⟩ := List.mem_flatMap.mp h2
  have hs1 := hs _ he1
  have hs2 := hs _ he2
  obtain ⟨hnd1, hat1⟩ := def_aux kf P hs _ he1
  obtain ⟨hnd2, hat2⟩ := def_aux kf P hs _ he2
  have same : trName n1 = trName n2 → (n1, ty1, v1) = (n2, ty2, v2) := fun h => inj_nodup _ hn he1 he2 h
  have auxT : ∀ {n ty v} {t : Thm} {k : Name}, (∀ k ∈ AN (topE (sigOf P) kf (n, ty, v)) ++ AN (nestE (sigOf P) kf (n, ty, v)),
      ∃ j, IsAt (trName n) j k) → t ∈ topE (sigOf P) kf (n, ty, v) → Gen.auxName? t.n = some k → ∃ j, IsAt (trName n) j k :=
    fun hat ht hk => hat _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, ht, hk⟩))
  have auxN : ∀ {n ty v} {k : Name}, (∀ k ∈ AN (topE (sigOf P) kf (n, ty, v)) ++ AN (nestE (sigOf P) kf (n, ty, v)),
      ∃ j, IsAt (trName n) j k) → k ∈ AN (nestE (sigOf P) kf (n, ty, v)) → ∃ j, IsAt (trName n) j k :=
    fun hat hk => hat _ (List.mem_append_right _ hk)
  rcases cls _ kf n1 ty1 v1 hx1 hm1 with ⟨a, b, rfl, hi1⟩ | ⟨t1, ht1, hxt1, k1, hk1, e1⟩ | ⟨⟨L1, hL1⟩, o1⟩ <;>
  rcases cls _ kf n2 ty2 v2 hx2 hm2 with ⟨c, d, rfl, hi2⟩ | ⟨t2, ht2, hxt2, k2, hk2, e2⟩ | ⟨⟨L2, hL2⟩, o2⟩
  -- ite / ite
  · rw [ite_ite hi1 hi2]
  · obtain ⟨j, hj⟩ := auxT hat2 ht2 hk2; exact (ite_not hs2 hi1 (.inr ⟨j, k2, hj, e2⟩)).elim
  · rcases o2 with o2 | ⟨k2, hk2, e2⟩
    · exact (ite_not hs2 hi1 (.inl o2)).elim
    · obtain ⟨j, hj⟩ := auxN hat2 hk2; exact (ite_not hs2 hi1 (.inr ⟨j, k2, hj, e2⟩)).elim
  -- top aux / _
  · obtain ⟨j, hj⟩ := auxT hat1 ht1 hk1; exact (ite_not hs1 hi2 (.inr ⟨j, k1, hj, e1⟩)).elim
  · obtain ⟨j1, hj1⟩ := auxT hat1 ht1 hk1
    obtain ⟨j2, hj2⟩ := auxT hat2 ht2 hk2
    have hkk := aux_aux hs1 hs2 hj1 hj2 e1 e2
    subst hkk
    have hD := isAt_def hj1 hj2
    cases same hD
    have := fm_inj (fun t : Thm => auxNameOf? t.n) (L := topE (sigOf P) kf (n1, ty1, v1)) (List.nodup_append.mp hnd1).1 ht1 ht2 hk1 hk2
    subst this
    rw [hxt1] at hxt2; cases hxt2; rfl
  · obtain ⟨j1, hj1⟩ := auxT hat1 ht1 hk1
    rcases o2 with o2 | ⟨k2, hk2', e2⟩
    · exact (own_aux hs2 hs1 o2 ⟨j1, k1, hj1, e1⟩).elim
    · obtain ⟨j2, hj2⟩ := auxN hat2 hk2'
      have hkk := aux_aux hs1 hs2 hj1 hj2 e1 e2
      subst hkk
      cases same (isAt_def hj1 hj2)
      exact ((List.nodup_append.mp hnd1).2.2 _ (List.mem_filterMap.mpr ⟨_, ht1, hk1⟩) _ hk2' rfl).elim
  -- own record / _
  · rcases o1 with o1 | ⟨k1, hk1', e1⟩
    · exact (ite_not hs1 hi2 (.inl o1)).elim
    · obtain ⟨j, hj⟩ := auxN hat1 hk1'; exact (ite_not hs1 hi2 (.inr ⟨j, k1, hj, e1⟩)).elim
  · obtain ⟨j2, hj2⟩ := auxT hat2 ht2 hk2
    rcases o1 with o1 | ⟨k1, hk1', e1⟩
    · exact (own_aux hs1 hs2 o1 ⟨j2, k2, hj2, e2⟩).elim
    · obtain ⟨j1, hj1⟩ := auxN hat1 hk1'
      have hkk := aux_aux hs1 hs2 hj1 hj2 e1 e2
      subst hkk
      cases same (isAt_def hj1 hj2)
      exact ((List.nodup_append.mp hnd1).2.2 _ (List.mem_filterMap.mpr ⟨_, ht2, hk2⟩) _ hk1' rfl).elim
  · have hD : trName n1 = trName n2 := by
      rcases o1 with o1 | ⟨k1, hk1', e1⟩ <;> rcases o2 with o2 | ⟨k2, hk2', e2⟩
      · exact own_own hs1 hs2 o1 o2
      · obtain ⟨j2, hj2⟩ := auxN hat2 hk2'; exact (own_aux hs1 hs2 o1 ⟨j2, k2, hj2, e2⟩).elim
      · obtain ⟨j1, hj1⟩ := auxN hat1 hk1'; exact (own_aux hs2 hs1 o2 ⟨j1, k1, hj1, e1⟩).elim
      · obtain ⟨j1, hj1⟩ := auxN hat1 hk1'
        obtain ⟨j2, hj2⟩ := auxN hat2 hk2'
        have hkk := aux_aux hs1 hs2 hj1 hj2 e1 e2
        subst hkk
        exact isAt_def hj1 hj2
    cases same hD
    have := congrArg List.getLast? (hL1.symm.trans hL2)
    simpa using this

include hs hn in
/-- **the program's record names have no duplicates** -/
theorem nodup_rec : (recNames (groupsOf kf P)).Nodup := by
  have hR : recNames (groupsOf kf P) = (genClose kf P).flatMap NM := by
    simp only [recNames, groupsOf, List.flatMap_map]
  rw [hR]
  have hG : ∀ y ∈ genClose kf P, y ∈ P.flatMap (defRecs (sigOf P) kf) := by
    intro y hy
    rcases dfold_elems _ [] y hy with h | h
    · simp at h
    · exact h
  refine nodup_flatMap' (fun y hy => ?_) ?_
  · obtain ⟨⟨n, ty, val⟩, he, hye⟩ := List.mem_flatMap.mp (hG y hy)
    exact rec_nodup (sigOf P) kf n ty val (hs _ he) hye
  · refine (dedup_pw (P.flatMap (defRecs (sigOf P) kf))).imp_of_mem ?_
    intro a b ha hb hab m hma hmb
    exact hab (congrArg RK.toG (same_name kf P hs hn (hG a ha) (hG b hb) hma hmb))
end prog

/-! ## the renamed program: `m` / `nanoProg.x` names, distinct -/

theorem trName_ren (o : List (String × X × X)) {a : String} (ha : a ∈ o.map (·.1)) (hd : '.' ∉ a.toList) :
    (a = "m" ∧ trName (renN (renDom o) a) = .str .anonymous "m") ∨
    (a ≠ "m" ∧ trName (renN (renDom o) a) = .str (.str .anonymous "nanoProg") a) := by
  by_cases hm : a = "m"
  · subst hm
    left; refine ⟨rfl, ?_⟩
    have : (renDom o).contains "m" = false := by
      simp [renDom]
    simp only [renN, this, Bool.false_eq_true, ite_false]
    rfl
  · right; refine ⟨hm, ?_⟩
    have : (renDom o).contains a = true := by
      simp only [renDom, List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨ha, hm⟩
    simp only [renN, this, ite_true]
    unfold trName
    have e : ("nanoProg." ++ a).toList = "nanoProg".toList ++ '.' :: a.toList := by
      rw [String.toList_append]; rfl
    rw [e, splitDots_dot _ _ _ (by decide), splitDots_nodot [] _ hd]
    simp

theorem ren_shape (o : List (String × X × X)) (hd : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, DefShape (trName e.1) := by
  intro e he
  simp only [renameProg, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  rcases trName_ren o (List.mem_map.mpr ⟨e0, he0, rfl⟩) (hd _ he0) with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr ⟨_, h⟩

theorem ren_nodup (o : List (String × X × X)) (hnd : (o.map (·.1)).Nodup) (hd : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ((renameProg o).map (fun e => trName e.1)).Nodup := by
  have : (renameProg o).map (fun e => trName e.1) = (o.map (·.1)).map (fun a => trName (renN (renDom o) a)) := by
    simp [renameProg, List.map_map, Function.comp_def]
  rw [this]
  have inj : ∀ a ∈ o.map (·.1), ∀ b ∈ o.map (·.1),
      trName (renN (renDom o) a) = trName (renN (renDom o) b) → a = b := by
    intro a ha b hb hab
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    rcases trName_ren o ha (hd _ hea) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases trName_ren o hb (hd _ heb) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [e1, e2] at hab
    · rw [h1, h2]
    · simp at hab
    · simp at hab
    · simpa using hab
  unfold List.Nodup at hnd ⊢
  rw [List.pairwise_map]
  exact hnd.imp_of_mem fun {a b} ha hb hne hab => hne (inj a ha b hb hab)

end Bridge.Close

namespace Bridge.Close
open ExprSpec

theorem builtins_reserved : builtins.all reserved = true := by decide

/-- an `emitXs` def name (not `reserved`) avoids `Ev`'s names and has no dot -/
theorem reserved_ok {n : String} (h : reserved n = false) : builtins.contains n = false ∧ '.' ∉ n.toList := by
  refine ⟨?_, fun hd => ?_⟩
  · cases hc : builtins.contains n
    · rfl
    · have := List.all_eq_true.mp builtins_reserved n (List.contains_iff_mem.mp hc)
      rw [h] at this; cases this
  · unfold reserved at h
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
    exact h.1 '.' hd (by decide)

end Bridge.Close
