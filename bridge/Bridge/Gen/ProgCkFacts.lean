/- Bridge.Gen.ProgCkFacts: ProgCk0's conjuncts that are facts about the program alone.
(1) table extension: `infer`, `Thm.ok` and `kbOkB` survive extending the table (`closeTab` extends `fragTab` when no
program head is `Decidable` / `instDecidableEqBool`), so `progOnlyB`'s `fragTab` conjuncts give ProgCk0's `closeTab`
ones. -/
import Bridge.Gen.ProgAll
import Bridge.Gen.RenProg
import Bridge.Gen.Ann
import Bridge.Close.Gen

namespace Bridge.Gen.ProgCkFacts
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Gen
open Bridge.Real.NanoDen (nm)
open Bridge.GenNorm

/-- `tab'` extends `tab` -/
def Ext (tab tab' : Tab) : Prop := ∀ n h, tab n = some h → tab' n = some h

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_ext (hx : Ext tab tab') :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab' eqs Γ k e = some T
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rw [hx n hd htn]; dsimp only
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_ext hx k _ _ _ _ _ hc.2)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_ext (hx : Ext tab tab') :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_ext hx k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_ext hx k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem tyOk_ext (hx : Ext tab tab') {k : Nat} {e S : Expr} (h : tyOk tab eqs Γ k e S = true) :
    tyOk tab' eqs Γ k e S = true := by
  unfold tyOk at h ⊢
  split at h
  · rename_i T hT; rw [infer_ext hx k _ _ hT]; exact h
  · cases h
end

theorem thmOk_ext {tab tab' : Tab} {eqs : List (Expr × Expr)} (hx : Ext tab tab') {t : Thm} {k : Nat}
    (h : t.ok tab eqs k = true) : t.ok tab' eqs k = true := by
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, tyOk_ext hx e⟩, tyOk_ext hx f⟩, tyOk_ext hx g⟩

theorem kbOkB_ext {tab tab' : Tab} (hx : Ext tab tab') {thms : List Thm} (h : kbOkB tab thms = true) :
    kbOkB tab' thms = true := by
  unfold kbOkB at h ⊢
  refine List.all_eq_true.2 fun t ht => ?_
  have h1 := List.all_eq_true.1 h t ht
  split
  · rename_i n heq
    rw [heq] at h1
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 ⊢
    rcases h1 with h1 | h1
    · exact .inl h1
    · exact .inr (hx _ _ h1)
  · rfl

/-- the names `closeTab` adds before the program heads -/
def deqNames : List Name := Close.deqHeads.map (·.1)

theorem lookup_append_none {l₁ l₂ : List (Name × Head)} {n : Name} (h : l₁.lookup n = none) :
    (l₁ ++ l₂).lookup n = l₂.lookup n := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h ⊢
    split at h
    · cases h
    · rename_i hne; simp only [List.cons_append, List.lookup, hne]; exact ih h

theorem lookup_append_some {l₁ l₂ : List (Name × Head)} {n : Name} {h : Head} (hs : l₁.lookup n = some h) :
    (l₁ ++ l₂).lookup n = some h := by
  induction l₁ with
  | nil => cases hs
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at hs ⊢
    split at hs
    · rename_i he; simp only [List.cons_append, List.lookup, he]; exact hs
    · rename_i hne; simp only [List.cons_append, List.lookup, hne]; exact ih hs

theorem lookup_none_of {l : List (Name × Head)} {n : Name} (h : n ∉ l.map (·.1)) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (n == a) = false := by simpa using h.1
    simp only [List.lookup, hb]; exact ih h.2

/-- **`closeTab` extends `fragTab`** when no head of `ph` is a `deqHeads` name -/
theorem closeTab_ext {ph : List (Name × Head)} (hph : ∀ p ∈ ph, p.1 ∉ deqNames) :
    Ext (fragTab ph) (Close.closeTab ph) := by
  intro n h hs
  unfold fragTab fragTabL at hs
  unfold Close.closeTab Close.closeTabL
  rw [List.append_assoc]
  cases hp : fragPre.lookup n with
  | some h' =>
    rw [lookup_append_some hp] at hs
    rw [lookup_append_some hp, hs]
  | none =>
    rw [lookup_append_none hp] at hs
    rw [lookup_append_none hp]
    have hn : n ∉ deqNames := by
      obtain ⟨p, hp', hpn⟩ : ∃ p ∈ ph, p.1 = n := by
        clear hp
        induction ph with
        | nil => cases hs
        | cons q l ih =>
          obtain ⟨a, b⟩ := q
          simp only [List.lookup] at hs
          split at hs
          · rename_i he; exact ⟨(a, b), List.mem_cons_self .., (beq_iff_eq.1 he).symm⟩
          · obtain ⟨p, hp, e⟩ := ih (fun p hp => hph p (List.mem_cons_of_mem _ hp)) hs
            exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
      subst hpn; exact hph p hp'
    rw [lookup_append_none (lookup_none_of hn)]; exact hs

/-- **ProgCk0's `kbOkB` and `fragThms` conjuncts from `progOnlyB`**, for any program whose heads avoid `deqNames` -/
theorem close_of_progOnly {K kf : Nat} {o : List (String × ExprSpec.X × ExprSpec.X)}
    (hph : ∀ p ∈ progHeadsF kf o, p.1 ∉ deqNames) (h : progOnlyB K kf o = true) :
    progOkB kf o = true ∧ GenMain.sigFlatB o = true ∧
      kbOkB (Close.closeTab (progHeadsF kf o)) (fragThms kf o) = true ∧
      (fragThms kf o).all (fun t => t.ok (Close.closeTab (progHeadsF kf o)) fragEqs K) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := progOnlyB_parts h
  have hx := closeTab_ext hph
  exact ⟨h1, h2, kbOkB_ext hx h3, List.all_eq_true.2 fun t ht => thmOk_ext hx (List.all_eq_true.1 h4 t ht)⟩

/-! ## the renamed program's names -/

theorem nano_toList : "nanoProg.".toList = ['n', 'a', 'n', 'o', 'P', 'r', 'o', 'g', '.'] := by decide

theorem trName_nano {s : String} (h : '.' ∉ s.toList) :
    trName ("nanoProg." ++ s) = .str (.str .anonymous "nanoProg") s := by
  unfold trName
  rw [String.toList_append, nano_toList]
  simp only [List.cons_append, List.nil_append]
  simp [splitDots, splitDots_nodot [] _ h, trComp, rootStr]

/-- no prelude name lives under `nanoProg` -/
theorem fragPre_nano : fragPre.all (fun p => match p.1 with
    | .str (.str .anonymous r) _ => r != "nanoProg"
    | _ => true) = true := by decide +kernel

theorem fragPre_lookup_nano (s : String) : fragPre.lookup (.str (.str .anonymous "nanoProg") s) = none :=
  lookup_none_of fun hm => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := List.all_eq_true.1 fragPre_nano p hp
    rw [e] at this
    simp at this

/-- the renamed name of a dot-free name -/
theorem trName_renS {a : String} (h : '.' ∉ a.toList) :
    trName (RenProg.renS a) = if a = "m" then .str .anonymous a else .str (.str .anonymous "nanoProg") a := by
  unfold RenProg.renS
  split
  · exact trName_nodot h
  · exact trName_nano h

/-- **`NamesOk` of the renamed program** (from dot-free, distinct, non-reserved names) -/
theorem namesOk_ren {o : List (String × ExprSpec.X × ExprSpec.X)} (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, ExprSpec.reserved e.1 = false) : NamesOk (Close.renameProg o) := by
  have hdot : ∀ a ∈ o.map (·.1), '.' ∉ a.toList := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact ProgAll.nodot_of_reserved (hres e he)
  have hres' : ∀ a ∈ o.map (·.1), ExprSpec.reserved a = false := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hres e he
  unfold NamesOk
  rw [RenProg.renameProg_names]
  have htr : ∀ a ∈ o.map (·.1), ∀ b ∈ o.map (·.1), trName (RenProg.renS a) = trName (RenProg.renS b) → a = b := by
    intro a ha b hb e
    rw [trName_renS (hdot a ha), trName_renS (hdot b hb)] at e
    split at e <;> split at e <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold List.Nodup; rw [List.pairwise_map]
    exact hnd.imp_of_mem fun ha hb hne e => hne (htr _ ha _ hb (by rw [e]))
  · intro a' ha' b' hb' e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [htr a ha b hb e]
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [trName_renS (hdot a ha)]
    split
    · exact isAux_one a
    · simp [isAuxName]
  · intro a' ha' hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [trName_renS (hdot a ha)]
    split
    · rename_i h; exact absurd (by simp [RenProg.renS, h]) hm
    · exact fragPre_lookup_nano a

/-- an aux head's name is an aux name -/
theorem auxHead_name {t : Thm} {p : Name × Head} (h : auxHead t = some p) : isAuxName p.1 = true := by
  unfold auxHead at h
  simp only [bind, Option.bind] at h
  cases hk : auxName? t.n with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    simp only at h
    have hax : isAuxName k = true := by
      unfold auxName? auxNameOf? at hk
      split at hk
      · split at hk
        · cases hk; assumption
        · cases hk
      · cases hk
    split at h <;> (simp only [Option.some.injEq] at h; subst h; exact hax)

/-- the renamed program's heads avoid `deqNames` (aux heads have two or more components; the program's are `m` or
`nanoProg.x`) -/
theorem heads_deq {kf : Nat} {o : List (String × ExprSpec.X × ExprSpec.X)}
    (hres : ∀ e ∈ o, ExprSpec.reserved e.1 = false) :
    ∀ p ∈ progHeadsF kf (Close.renameProg o), p.1 ∉ deqNames := by
  intro p hp hd
  have hdn : p.1 = nm "Decidable" ∨ p.1 = nm "instDecidableEqBool" := by
    simpa [deqNames, Close.deqHeads] using hd
  unfold progHeadsF at hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨e, he, hpe⟩ := List.mem_filterMap.1 hp
    cases hs : sigTy e.2.1 with
    | none => rw [hs] at hpe; cases hpe
    | some q =>
      rw [hs] at hpe; simp only [Option.map_some, Option.some.injEq] at hpe
      subst hpe
      have hm : e.1 ∈ (Close.renameProg o).map (·.1) := List.mem_map_of_mem he
      rw [RenProg.renameProg_names] at hm
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
      have hdot := ProgAll.nodot_of_reserved (hres e0 he0)
      simp only at hdn
      rw [← hae, trName_renS hdot] at hdn
      split at hdn
      · rename_i h0
        have := hres e0 he0
        rcases hdn with h1 | h1 <;> simp [nm] at h1 <;> rw [h0] at h1 <;> exact absurd h1 (by decide)
      · rcases hdn with h1 | h1 <;> simp [nm] at h1
  · obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hp
    have := auxHead_name ht
    rcases hdn with h1 | h1 <;> rw [h1] at this <;> cases this

/-- **ProgCk0's program-only conjuncts for every program the front end accepts**: for `o' = renameProg o`, at some
fuels `K kf`: `progOkB kf o'`, `sigFlatB o'`, `kbOkB` and `fragThms`-ok at `closeTab (progHeadsF kf o')`. -/
theorem emitXs_progCk_facts {src : List UInt8} {o : List (String × ExprSpec.X × ExprSpec.X)}
    (h : ExprSpec.emitXs src = .ok o) :
    ∃ K kf, progOkB kf (Close.renameProg o) = true ∧ GenMain.sigFlatB (Close.renameProg o) = true ∧
      kbOkB (Close.closeTab (progHeadsF kf (Close.renameProg o))) (fragThms kf (Close.renameProg o)) = true ∧
      (fragThms kf (Close.renameProg o)).all
        (fun t => t.ok (Close.closeTab (progHeadsF kf (Close.renameProg o))) fragEqs K) = true := by
  obtain ⟨hnd, hres⟩ := ProgAll.emitXs_names h
  obtain ⟨kf, hp, hf⟩ := RenProg.emitXs_ren_prog h
  obtain ⟨K, hK⟩ := ProgAll.progOnly_names (namesOk_ren hnd hres) (RenProg.emitXs_main_ren h)
    (RenProg.emitXs_sig_res_ren h) hp hf
  exact ⟨K, kf, close_of_progOnly (heads_deq hres) hK⟩

/-- **the same for all large fuels**: from some `kf0` on, every `kf` has a `K0` from which on every `K` makes the four
conjuncts true (`progOkB` is monotone in `kf`, `Thm.ok` in `K`; the rest does not read `K`) -/
theorem emitXs_progCk_facts_ev {src : List UInt8} {o : List (String × ExprSpec.X × ExprSpec.X)}
    (h : ExprSpec.emitXs src = .ok o) :
    ∃ kf0, ∀ kf, kf0 ≤ kf → ∃ K0, ∀ K, K0 ≤ K →
      progOkB kf (Close.renameProg o) = true ∧ GenMain.sigFlatB (Close.renameProg o) = true ∧
      kbOkB (Close.closeTab (progHeadsF kf (Close.renameProg o))) (fragThms kf (Close.renameProg o)) = true ∧
      (fragThms kf (Close.renameProg o)).all
        (fun t => t.ok (Close.closeTab (progHeadsF kf (Close.renameProg o))) fragEqs K) = true := by
  obtain ⟨hnd, hres⟩ := ProgAll.emitXs_names h
  obtain ⟨kf0, hp, hf⟩ := RenProg.emitXs_ren_prog h
  refine ⟨kf0, fun kf hkf => ?_⟩
  have hp' := Ann.progOkB_mono hp hkf
  obtain ⟨K0, hK⟩ := ProgAll.progOnly_names (namesOk_ren hnd hres) (RenProg.emitXs_main_ren h)
    (RenProg.emitXs_sig_res_ren h) hp' hf
  obtain ⟨h1, h2, h3, h4⟩ := close_of_progOnly (heads_deq hres) hK
  refine ⟨K0, fun K hK0 => ⟨h1, h2, h3, List.all_eq_true.2 fun t ht => ?_⟩⟩
  exact InferN.thmOk_fuel_mono hK0 (List.all_eq_true.1 h4 t ht)

end Bridge.Gen.ProgCkFacts
