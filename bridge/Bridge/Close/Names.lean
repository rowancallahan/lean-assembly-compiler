/- Bridge.Close.Names (PROGCK-ALT-A): every record name is a `closeName`, from the per-def check that each def name's
root is `nanoProg`, `m`, `k` or `kb` (`defNameB`); and that check holds of every renamed program (`renameProg`).
Replaces the `ProgCk` conjunct `(recNames R).all closeName`. -/
import Bridge.Close.Hd

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem root_str {n : Name} {r : String} (h : nameRoot n = some r) (s : String) : nameRoot (.str n s) = some r := by
  cases n with
  | anonymous => simp [nameRoot] at h
  | str p s' => rw [nameRoot] <;> first | exact h | (intro e; cases e)
  | num p k => rw [nameRoot] <;> first | exact h | (intro e; cases e)

theorem closeName_root_Names {n : Name} {r : String} (h : nameRoot n = some r) (hr : closeRoots.contains r = true) :
    closeName n = true := by
  unfold closeName; rw [h]; simp only [Bool.or_eq_true]; left; simpa [closeRoots] using hr

theorem names_thmRK {t : Thm} {x : RK} (hx : thmRK t = some x) {r : String}
    (hk : ∀ k, Gen.auxName? t.n = some k → nameRoot k = some r) (hr : closeRoots.contains r = true) :
    ∀ en ∈ x.toG, closeName en.name = true := by
  obtain ⟨k, hk', -⟩ := thmRK_key' hx
  have hkr := hk k hk'
  have hnr : nameRoot t.n = some r := by rw [auxName_eq hk']; exact root_str hkr _
  unfold thmRK at hx
  rw [hk'] at hx; simp only at hx
  split at hx
  · cases hx
    intro en hen
    simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
    rcases hen with rfl | rfl
    · exact closeName_root_Names hkr hr
    · exact closeName_root_Names hnr hr
  · cases hx
    intro en hen
    simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
    rcases hen with rfl | rfl
    · exact closeName_root_Names hkr hr
    · exact closeName_root_Names hnr hr

theorem p_prefix (a b : Sh) : (shN (.p a b)).startsWith "p_" = true := by
  rw [String.startsWith_string_iff]
  simp only [shN, String.toList_append]
  exact List.prefix_append _ _

theorem names_it (a b : Sh) : ∀ en ∈ (RK.it (.p a b)).toG, closeName en.name = true := by
  intro en hen
  simp only [RK.toG, iteRecs, List.map_map, List.mem_map, Function.comp] at hen
  obtain ⟨t, ht, rfl⟩ := hen
  have hp := p_prefix a b
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold closeName
    simp only [Ent.name, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, nm, nameRoot, iteRoots]
    simp [hp]

theorem names_itU (w : UW) : ∀ en ∈ (RK.it (.un w)).toG, closeName en.name = true := by
  intro en hen
  simp only [RK.toG, iteRecs, List.map_map, List.mem_map, Function.comp] at hen
  obtain ⟨t, ht, rfl⟩ := hen
  cases w
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem names_itRK {t : Thm} {x : RK} (hx : itRK t = some x) : ∀ en ∈ x.toG, closeName en.name = true := by
  unfold itRK at hx
  split at hx
  · split at hx
    · rename_i a b _
      cases hx
      exact names_it a b
    · cases hx
      exact names_itU _
    · cases hx
  · cases hx

theorem names_auxRec {sig : String → Option (List Sh × Sh)} {kf : Nat} {d : Name} {i : Nat} {Γ : List Sh} {b : X}
    {x : RK} (hx : x ∈ (auxEqs sig kf d i Γ b).reverse.filterMap thmRK) {r : String} (hd : nameRoot d = some r)
    (hr : closeRoots.contains r = true) : ∀ en ∈ x.toG, closeName en.name = true := by
  obtain ⟨t, ht, hxt⟩ := List.mem_filterMap.mp hx
  refine names_thmRK hxt (fun k hk => ?_) hr
  have hm : k ∈ AN (auxEqs sig kf d i Γ b) := List.mem_filterMap.mpr ⟨t, List.mem_reverse.mp ht, hk⟩
  obtain ⟨j, -, -, hj⟩ := (auxNames_spec sig kf d i Γ b).2 k hm
  rcases hj with rfl | rfl | rfl <;> exact root_str (root_str hd _) _

/-- **every record of a def with a program name has close names** -/
theorem names_rec (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (hd : defNameB n = true) : ∀ x ∈ defRecs sig kf (n, ty, val), ∀ en ∈ x.toG, closeName en.name = true := by
  have hr : ∃ r, nameRoot (trName n) = some r ∧ closeRoots.contains r = true := by
    unfold defNameB at hd
    cases h : nameRoot (trName n) with
    | none => rw [h] at hd; cases hd
    | some r => rw [h] at hd; exact ⟨r, rfl, hd⟩
  obtain ⟨r, hn, hrr⟩ := hr
  have own : ∀ s, closeName ((trName n).str s) = true := fun s => closeName_root_Names (root_str hn s) hrr
  have own0 : closeName (trName n) = true := closeName_root_Names hn hrr
  intro x hx
  unfold defRecs at hx
  simp only at hx
  split at hx
  · split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
          rcases hx with (⟨t, -, ht⟩ | hx) | rfl
          · exact names_itRK ht
          · exact names_auxRec (List.mem_filterMap.mpr hx) hn hrr
          · intro en hen
            simp only [RK.toG, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map, List.not_mem_nil,
              or_false] at hen
            rcases hen with rfl | ⟨g, ⟨y, hy, rfl⟩, hen⟩ | rfl | rfl
            · exact own0
            · exact names_auxRec hy hn hrr en hen
            · exact own _
            · exact own _
        · simp at hx
      · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
        rcases hx with (⟨t, -, ht⟩ | hx) | rfl
        · exact names_itRK ht
        · exact names_auxRec (List.mem_filterMap.mpr hx) hn hrr
        · intro en hen
          simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
          rcases hen with rfl | rfl
          · exact own0
          · exact own _
    · simp at hx
  · simp at hx

/-- **every record name is a `closeName`** -/
theorem close_rec {kf : Nat} {o : List (String × X × X)} (hd : o.all (fun e => defNameB e.1) = true) :
    (recNames (groupsOf kf o)).all closeName = true := by
  apply List.all_eq_true.mpr
  intro nme hnm
  obtain ⟨g, hg, hn⟩ := List.mem_flatMap.mp hnm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hn
  have hy' : y ∈ o.flatMap (defRecs (sigOf o) kf) := by
    rcases dd_mem _ [] y hy with h | h
    · simp at h
    · exact h
  obtain ⟨⟨n, ty, val⟩, he, hye⟩ := List.mem_flatMap.mp hy'
  exact names_rec (sigOf o) kf n ty val (List.all_eq_true.mp hd _ he) y hye en hen

/-! ## the renamed program's def names -/

theorem splitDots_dot : ∀ (l1 l2 acc : List Char), '.' ∉ l1 →
    splitDots acc (l1 ++ '.' :: l2) = String.ofList (acc.reverse ++ l1) :: splitDots [] l2
  | [], l2, acc, _ => by rw [List.nil_append, splitDots.eq_2]; simp
  | c :: l1, l2, acc, h => by
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, splitDots.eq_3 _ _ _ hc, splitDots_dot l1 l2 (c :: acc) (fun e => h (List.mem_cons_of_mem _ e))]
    simp

theorem root_trComp {n : Name} {r : String} (h : nameRoot n = some r) (s : String) : nameRoot (trComp n s) = some r := by
  unfold trComp; split
  · cases n with
    | anonymous => simp [nameRoot] at h
    | str p s' => rw [nameRoot] <;> first | exact h | (intro e; cases e)
    | num p k => rw [nameRoot] <;> first | exact h | (intro e; cases e)
  · exact root_str h s

theorem root_foldl {r : String} : ∀ (l : List String) (n : Name), nameRoot n = some r →
    nameRoot (l.foldl trComp n) = some r
  | [], _, h => h
  | p :: l, _, h => root_foldl l _ (root_trComp h p)

theorem defNameB_prog (s : String) : defNameB ("nanoProg." ++ s) = true := by
  unfold defNameB trName
  have : ("nanoProg." ++ s).toList = "nanoProg".toList ++ '.' :: s.toList := by
    rw [String.toList_append]; rfl
  rw [this, splitDots_dot _ _ _ (by decide)]
  simp only [List.reverse_nil, List.nil_append, List.foldl_cons]
  rw [root_foldl _ _ (show nameRoot (trComp .anonymous (String.ofList "nanoProg".toList)) = some "nanoProg" by
    simp [nameRoot, trComp, rootStr])]
  rfl

theorem defNameB_m : defNameB "m" = true := by decide

/-- **the renamed program's def names are program names** -/
theorem renamed_names (o : List (String × X × X)) : (renameProg o).all (fun e => defNameB e.1) = true := by
  apply List.all_eq_true.mpr
  intro e he
  simp only [renameProg, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  simp only [renN]
  split
  · exact defNameB_prog _
  · rename_i hc
    have : e0.1 = "m" := by
      apply Decidable.byContradiction; intro hm
      apply hc
      simp only [renDom, List.contains_iff_mem, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq]
      exact ⟨⟨e0, he0, rfl⟩, hm⟩
    rw [this]; exact defNameB_m

end Bridge.Close
