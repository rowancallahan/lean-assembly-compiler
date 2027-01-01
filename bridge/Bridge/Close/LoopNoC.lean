/- Bridge.Close.LoopNoC: the two non-equation `noC` conjuncts of `lpB` (`Close/LoopGroup.lean`) for a fuel loop of the
(renamed) program:
  (1) `noC (trName nS) (tr (sRemap nS cj rest.length s)) = true`   from `selfOk nS s` (every `nS` is a self-call head)
  (2) `noCs (· ∈ recNames Rs) (tr (sRemap nS cj rest.length s)) = true`   from `allC nmOk s` (no constant of `s` has an
      aux-shaped `trName`) and `Rs = sAux.map RK.toG` with `sAux` made of `thmRK` kinds (as `defRecs` makes it). -/
import Bridge.Close.Common
import Bridge.Close.Gen
import Bridge.Close.NGood

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## `trName` is injective, and computes on dot-free / one-dot strings -/

/-- the dotted string of a component list -/
def joinD : List String → List Char
  | [] => []
  | [s] => s.toList
  | s :: r@(_ :: _) => s.toList ++ '.' :: joinD r

theorem splitDots_ne (acc cs : List Char) : ∃ h t, splitDots acc cs = h :: t := by
  induction cs generalizing acc with
  | nil => exact ⟨_, [], rfl⟩
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc; exact ⟨_, _, rfl⟩
    · obtain ⟨h, t, e⟩ := ih (c :: acc)
      exact ⟨h, t, by simp only [splitDots, e]⟩

theorem splitDots_join (cs : List Char) : ∀ acc : List Char, joinD (splitDots acc cs) = acc.reverse ++ cs := by
  induction cs with
  | nil => intro acc; simp [splitDots, joinD]
  | cons c cs ih =>
    intro acc
    by_cases hc : c = '.'
    · subst hc
      obtain ⟨h, t, e⟩ := splitDots_ne [] cs
      have := ih []
      simp only [splitDots, e] at this ⊢
      simp only [joinD, this]; simp
    · have := ih (c :: acc)
      have e : splitDots acc (c :: cs) = splitDots (c :: acc) cs := by
        simp [splitDots]
      rw [e, this]; simp

def comps : Name → List String
  | .anonymous => []
  | .str p s => comps p ++ [s]
  | .num p k => comps p ++ [toString k]

theorem comps_trComp (n : Name) (p : String) : comps (trComp n p) = comps n ++ [p] := by
  unfold trComp; split
  · rename_i h; obtain ⟨rfl, -⟩ := h; rfl
  · rfl

theorem comps_foldl (l : List String) : ∀ n : Name, comps (l.foldl trComp n) = comps n ++ l := by
  induction l with
  | nil => intro n; simp
  | cons a l ih => intro n; simp only [List.foldl, ih, comps_trComp]; simp

theorem comps_trName (s : String) : comps (trName s) = splitDots [] s.toList := by
  simp [trName, comps_foldl, comps]

/-- **`trName` is injective** -/
theorem trName_inj {a b : String} (h : trName a = trName b) : a = b := by
  have h1 : splitDots [] a.toList = splitDots [] b.toList := by
    rw [← comps_trName, ← comps_trName, h]
  have h2 := congrArg joinD h1
  rw [splitDots_join, splitDots_join] at h2
  exact String.toList_injective (by simpa using h2)

theorem splitDots_nodot (cs : List Char) (hcs : ∀ ch ∈ cs, ch ≠ '.') :
    ∀ acc : List Char, splitDots acc cs = [String.ofList (acc.reverse ++ cs)] := by
  induction cs with
  | nil => intro acc; simp [splitDots]
  | cons c cs ih =>
    intro acc
    have hc : c ≠ '.' := hcs c List.mem_cons_self
    have := ih (fun ch h => hcs ch (List.mem_cons_of_mem _ h)) (c :: acc)
    simp [splitDots, this]

theorem splitDots_one (cs : List Char) (hcs : ∀ ch ∈ cs, ch ≠ '.') (r : List Char) :
    ∀ acc : List Char, splitDots acc (cs ++ '.' :: r) = String.ofList (acc.reverse ++ cs) :: splitDots [] r := by
  induction cs with
  | nil => intro acc; simp [splitDots]
  | cons c cs ih =>
    intro acc
    have hc : c ≠ '.' := hcs c List.mem_cons_self
    have := ih (fun ch h => hcs ch (List.mem_cons_of_mem _ h)) (c :: acc)
    simp [splitDots, this]

/-- no `.` in the string -/
def DotFree (c : String) : Prop := ∀ ch ∈ c.toList, ch ≠ '.'
instance (c : String) : Decidable (DotFree c) := by unfold DotFree; infer_instance

theorem trName_dotFree {c : String} (h : DotFree c) : trName c = .str .anonymous c := by
  simp [trName, splitDots_nodot _ h, List.foldl, trComp, rootStr]

theorem trName_two {a b : String} (ha : DotFree a) (hb : DotFree b) {c : String}
    (hc : c.toList = a.toList ++ '.' :: b.toList) : trName c = trComp (.str .anonymous a) b := by
  have e : trComp .anonymous a = .str .anonymous a := by unfold trComp; simp [rootStr]
  simp [trName, hc, splitDots_one _ ha, splitDots_nodot _ hb, List.foldl, e]

/-! ## aux-shaped names -/

/-- the source constant `c` has a non-aux-shaped Lean name -/
def nmOk (c : String) : Bool := !auxLike (trName c)

theorem auxShaped_str1 (c : String) : auxLike (.str .anonymous c) = false := by
  by_cases hc : c = "eq"
  · subst hc; simp [auxLike, auxNameOf?, isAuxName]
  · simp [auxLike, auxName_str hc, isAuxName]

theorem auxShaped_str2 {a : String} (b : String) (h1 : a ≠ "k") (h2 : a ≠ "kbt") (h3 : a ≠ "kbe") :
    auxLike (.str (.str .anonymous a) b) = false := by
  by_cases hb : b = "eq"
  · subst hb; simp [auxLike, auxNameOf?, isAuxName, h1, h2, h3]
  · simp [auxLike, auxName_str hb, isAuxName, h1, h2, h3]

theorem nmOk_dotFree {c : String} (h : DotFree c) : nmOk c = true := by
  simp [nmOk, trName_dotFree h, auxShaped_str1]

theorem nmOk_two {a b c : String} (ha : DotFree a) (hb : DotFree b) (hc : c.toList = a.toList ++ '.' :: b.toList)
    (h1 : a ≠ "k") (h2 : a ≠ "kbt") (h3 : a ≠ "kbe") : nmOk c = true := by
  rw [nmOk, trName_two ha hb hc]; unfold trComp; split
  · simp [auxLike, auxNameOf?, isAuxName]
  · simp [auxShaped_str2 b h1 h2 h3]

/-- **the renamed program names are fine**: `"nanoProg." ++ n`, `n` dot-free -/
theorem nmOk_ren {n : String} (hn : DotFree n) : nmOk ("nanoProg." ++ n) = true :=
  nmOk_two (a := "nanoProg") (b := n) (by intro ch h; revert ch; decide) hn
    (by simp [String.toList_append]) (by decide) (by decide) (by decide)

/-- every constant the emitter writes besides program def names (`ExprSpec.emit`, `iteX`, `binX`, `primInfo`,
`shTy`, `lit`) -/
def emitConsts : List String :=
  ["UInt64", "Buf", "List", "UInt8", "Nat", "Prod", "OfNat.ofNat", "instOfNatNat", "UInt64.instOfNat",
   "HAdd.hAdd", "instHAdd", "instAddUInt64", "HSub.hSub", "instHSub", "instSubUInt64", "HMul.hMul", "instHMul",
   "instMulUInt64", "HAnd.hAnd", "instHAndOfAndOp", "instAndOpUInt64", "HOr.hOr", "instHOrOfOrOp", "instOrOpUInt64",
   "HShiftLeft.hShiftLeft", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64", "HShiftRight.hShiftRight",
   "instHShiftRightOfShiftRight", "instShiftRightUInt64", "HXor.hXor", "instHXorOfXorOp", "instXorOpUInt64",
   "HDiv.hDiv", "instHDiv", "instDivUInt64", "HMod.hMod", "instHMod", "instModUInt64", "BEq.beq",
   "Std.PreorderPackage.toBEq", "Std.LinearPreorderPackage.toPreorderPackage", "Std.LinearOrderPackage.toLinearPreorderPackage",
   "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64", "instBEqOfDecidableEq", "instDecidableEqNat",
   "instDecidableEqUInt64", "ite", "Eq", "Bool", "Bool.true", "instDecidableEqBool", "LT.lt", "instLTNat",
   "instLTUInt64", "Nat.decLt", "UInt64.decLt", "Prod.casesOn", "Prod.mk", "List.nil", "bnew", "Nat.casesOn",
   "len'", "rd", "len", "put", "bsize", "bget", "bset", "bpush",
   "instAddNat", "instSubNat", "instMulNat", "Nat.instDiv", "Nat.instMod"]

theorem nmOk_emitConsts : ∀ c ∈ emitConsts, nmOk c = true := by
  decide +kernel

theorem nmOk_builtins : ∀ c ∈ builtins, nmOk c = true := by
  decide +kernel

/-! ## constants of an `X` -/

/-- every constant name of `e` satisfies `P` -/
def allC (P : String → Bool) : X → Bool
  | .c n _ => P n
  | .app f a => allC P f && allC P a
  | .lam t b => allC P t && allC P b
  | .pi t b => allC P t && allC P b
  | .lt _ t v b => allC P t && allC P v && allC P b
  | _ => true

theorem allC_mono {P Q : String → Bool} (h : ∀ c, P c = true → Q c = true) : ∀ e : X, allC P e = true → allC Q e = true
  | .c n _, he => h n he
  | .app f a, he => by
    simp only [allC, Bool.and_eq_true] at he ⊢; exact ⟨allC_mono h f he.1, allC_mono h a he.2⟩
  | .lam t b, he => by
    simp only [allC, Bool.and_eq_true] at he ⊢; exact ⟨allC_mono h t he.1, allC_mono h b he.2⟩
  | .pi t b, he => by
    simp only [allC, Bool.and_eq_true] at he ⊢; exact ⟨allC_mono h t he.1, allC_mono h b he.2⟩
  | .lt _ t v b, he => by
    simp only [allC, Bool.and_eq_true] at he ⊢
    exact ⟨⟨allC_mono h t he.1.1, allC_mono h v he.1.2⟩, allC_mono h b he.2⟩
  | .bv _, _ | .nat _, _ => rfl

/-- the source-level name condition on the program BEFORE `renameProg o` (`D = renDom o`): the program's own (renamed)
def names are dot-free; every other constant is a non-aux-shaped name (the emitter's constants `emitConsts`) -/
def srcOk (D : List String) (c : String) : Bool :=
  if D.contains c then decide (DotFree c) else nmOk c

/-- renaming transports the condition: `allC nmOk (renX D x)` from `allC (srcOk D) x` -/
theorem allC_renX (D : List String) : ∀ x : X, allC (srcOk D) x = true → allC nmOk (renX D x) = true
  | .c n _, h => by
    simp only [allC, srcOk, renX, renN] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ite_true]
      exact nmOk_ren (by simpa using h)
    · rename_i hc; simp only [hc]; simpa using h
  | .app f a, h => by
    simp only [allC, renX, Bool.and_eq_true] at h ⊢; exact ⟨allC_renX D f h.1, allC_renX D a h.2⟩
  | .lam t b, h => by
    simp only [allC, renX, Bool.and_eq_true] at h ⊢; exact ⟨allC_renX D t h.1, allC_renX D b h.2⟩
  | .pi t b, h => by
    simp only [allC, renX, Bool.and_eq_true] at h ⊢; exact ⟨allC_renX D t h.1, allC_renX D b h.2⟩
  | .lt _ t v b, h => by
    simp only [allC, renX, Bool.and_eq_true] at h ⊢
    exact ⟨⟨allC_renX D t h.1.1, allC_renX D v h.1.2⟩, allC_renX D b h.2⟩
  | .bv _, _ | .nat _, _ => rfl

/-! ## `remap` and constants -/

theorem lift_bv (g d k : Nat) : (X.bv g).lift d k = .bv (if g < k then g else g + d) := rfl

theorem allC_lift {P} : ∀ (e : X) (d k : Nat), allC P e = true → allC P (e.lift d k) = true
  | .bv _, _, _, _ => rfl
  | .nat _, _, _, _ => rfl
  | .c n _, _, _, h => h
  | .app f a, d, k, h => by
    simp only [allC, X.lift, Bool.and_eq_true] at h ⊢; exact ⟨allC_lift f d k h.1, allC_lift a d k h.2⟩
  | .lam t b, d, k, h => by
    simp only [allC, X.lift, Bool.and_eq_true] at h ⊢; exact ⟨allC_lift t d k h.1, allC_lift b d (k+1) h.2⟩
  | .pi t b, d, k, h => by
    simp only [allC, X.lift, Bool.and_eq_true] at h ⊢; exact ⟨allC_lift t d k h.1, allC_lift b d (k+1) h.2⟩
  | .lt _ t v b, d, k, h => by
    simp only [allC, X.lift, Bool.and_eq_true] at h ⊢
    exact ⟨⟨allC_lift t d k h.1.1, allC_lift v d k h.1.2⟩, allC_lift b d (k+1) h.2⟩

/-- `remap` (any `self`) keeps the constants of `e`, when the substitution `f` is constant-free -/
theorem allC_remapH {P} (self : Option (String × Nat × Nat × Nat)) (f : Nat → X) (hf : ∀ j, allC P (f j) = true) :
    ∀ (e : X) (hd : Bool) (d : Nat), allC P e = true → allC P (Gen.remapH self f hd d e) = true
  | .bv i, _, d, _ => by
    simp only [Gen.remapH]; split
    · rfl
    · exact allC_lift _ _ _ (hf _)
  | .c n ls, true, d, h => rfl
  | .c n ls, false, d, h => h
  | .nat _, _, _, _ => rfl
  | .app g a, hd, d, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp only [Gen.remapH]; split
    · simp only [allC, Bool.and_eq_true]
      exact ⟨allC_remapH self f hf g _ d h.1, allC_remapH self f hf a _ d h.2⟩
    · split
      · exact allC_remapH self f hf g _ d h.1
      · simp only [allC, Bool.and_eq_true]
        exact ⟨allC_remapH self f hf g _ d h.1, allC_remapH self f hf a _ d h.2⟩
  | .lam t b, _, d, h => by
    simp only [allC, Gen.remapH, Bool.and_eq_true] at h ⊢
    exact ⟨allC_remapH self f hf t _ d h.1, allC_remapH self f hf b _ (d+1) h.2⟩
  | .pi t b, _, d, h => by
    simp only [allC, Gen.remapH, Bool.and_eq_true] at h ⊢
    exact ⟨allC_remapH self f hf t _ d h.1, allC_remapH self f hf b _ (d+1) h.2⟩
  | .lt nd t v b, _, d, h => by
    simp only [allC, Gen.remapH, Bool.and_eq_true] at h ⊢
    exact ⟨⟨allC_remapH self f hf t _ d h.1.1, allC_remapH self f hf v _ d h.1.2⟩, allC_remapH self f hf b _ (d+1) h.2⟩

theorem allC_sRemap {P} (nS : String) (cj p : Nat) {s : X} (h : allC P s = true) : allC P (sRemap nS cj p s) = true :=
  allC_remapH _ _ (fun _ => rfl) s false 0 h

/-- a term all of whose constants are not in `New` has `noCs New (tr ·)` -/
theorem noCs_tr (New : Name → Bool) : ∀ x : X, allC (fun c => !New (trName c)) x = true → noCs New (tr x) = true
  | .bv _, _ => rfl
  | .nat _, _ => rfl
  | .c n ls, h => by simpa [allC, tr, noCs] using h
  | .app f a, h => by
    simp only [allC, tr, noCs, Bool.and_eq_true] at h ⊢; exact ⟨noCs_tr New f h.1, noCs_tr New a h.2⟩
  | .lam t b, h => by
    simp only [allC, tr, noCs, Bool.and_eq_true] at h ⊢; exact ⟨noCs_tr New t h.1, noCs_tr New b h.2⟩
  | .pi t b, h => by
    simp only [allC, tr, noCs, Bool.and_eq_true] at h ⊢; exact ⟨noCs_tr New t h.1, noCs_tr New b h.2⟩
  | .lt _ t v b, h => by
    simp only [allC, tr, noCs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noCs_tr New t h.1.1, noCs_tr New b h.2⟩, noCs_tr New v h.1.2⟩

/-! ## (2): `noCs` of the aux records -/

theorem auxNameOf?_some {n k : Name} (h : auxNameOf? n = some k) : n = .str k "eq" ∧ isAuxName k = true := by
  unfold auxNameOf? at h
  split at h
  · rename_i p; split at h
    · rename_i hp; cases h; exact ⟨rfl, hp⟩
    · cases h
  · cases h

theorem auxShaped_eq {k : Name} (hk : isAuxName k = true) : auxLike (.str k "eq") = true := by
  simp [auxLike, auxNameOf?, hk]

/-- the records of `thmRK`-kinds (what `defRecs` puts in `sAux`) have aux-shaped names only -/
theorem recNames_auxShaped {sAux : List RK} (hS : ∀ r ∈ sAux, ∃ t, thmRK t = some r) :
    ∀ m ∈ recNames (sAux.map RK.toG), auxLike m = true := by
  intro m hm
  simp only [recNames, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨g, ⟨r, hr, rfl⟩, hmg⟩ := hm
  obtain ⟨t, ht⟩ := hS r hr
  unfold thmRK at ht
  split at ht
  · cases ht
  · rename_i k hk
    obtain ⟨he, hak⟩ := auxNameOf?_some (show auxNameOf? t.n = some k from hk)
    have hkk : auxLike k = true := by simp [auxLike, hak]
    have hee : auxLike t.n = true := by rw [he]; exact auxShaped_eq hak
    split at ht
    · cases ht; simp [RK.toG, gNames, Ent.name] at hmg; rcases hmg with rfl | rfl <;> assumption
    · cases ht; simp [RK.toG, gNames, Ent.name] at hmg; rcases hmg with rfl | rfl <;> assumption

/-- **(2)**: the succ body avoids every record name of the aux groups of `s` -/
theorem lp_noCs {sAux : List RK} (hS : ∀ r ∈ sAux, ∃ t, thmRK t = some r) (nS : String) (cj p : Nat) {s : X}
    (hs : allC nmOk s = true) :
    noCs (fun m => (recNames (sAux.map RK.toG)).contains m) (tr (sRemap nS cj p s)) = true := by
  refine noCs_tr _ _ (allC_sRemap nS cj p (allC_mono (fun c hc => ?_) s hs))
  have hn : auxLike (trName c) = false := by simpa [nmOk] using hc
  cases hh : (recNames (sAux.map RK.toG)).contains (trName c)
  · rfl
  · have := recNames_auxShaped hS _ (List.contains_iff_mem.mp hh)
    rw [hn] at this; cases this

/-! ## (1): the self-call form -/

/-- every constant `nS` of `e` (at binder depth `d`) is the head of a self-call `nS x₁ … x_cj (bv d)`, as `sRemap` replaces it;
with `hd = true`, `e` is the front `nS x₁ … xᵢ` of such a call -/
def selfOkH (nS : String) (cj : Nat) : Bool → X → Nat → Bool
  | hd, .c n _, _ => hd || n != nS
  | hd, .app a b, d =>
    if hd then selfOkH nS cj true a d && selfOkH nS cj false b d
    else if Gen.isSelf (some (nS, 0, 0, cj)) d a b then selfOkH nS cj true a d
    else selfOkH nS cj false a d && selfOkH nS cj false b d
  | _, .lam t b, d => selfOkH nS cj false t d && selfOkH nS cj false b (d + 1)
  | _, .pi t b, d => selfOkH nS cj false t d && selfOkH nS cj false b (d + 1)
  | _, .lt _ t v b, d => selfOkH nS cj false t d && selfOkH nS cj false v d && selfOkH nS cj false b (d + 1)
  | _, .bv _, _ => true
  | _, .nat _, _ => true

abbrev selfOk (nS : String) (cj : Nat) (x : X) (d : Nat) : Bool := selfOkH nS cj false x d

theorem selfOkH_front (nS : String) (cj : Nat) : ∀ (x : X) (d : Nat), selfOk nS cj x d = true → selfOkH nS cj true x d = true
  | .bv _, _, _ | .nat _, _, _ | .c _ _, _, _ => rfl
  | .lam _ _, _, h | .pi _ _, _, h | .lt _ _ _ _, _, h => h
  | .app a b, d, h => by
    simp only [selfOk, selfOkH, Bool.false_eq_true, ite_false] at h
    simp only [selfOkH, ite_true, Bool.and_eq_true]
    split at h
    · rename_i hs
      obtain ⟨_, _, _, _, -, -, rfl⟩ := isSelf_inv hs
      exact ⟨h, rfl⟩
    · simp only [Bool.and_eq_true] at h
      exact ⟨selfOkH_front nS cj a d h.1, h.2⟩

theorem selfOk_app {nS : String} {cj : Nat} {a b : X} {d : Nat} (ha : selfOk nS cj a d = true) (hb : selfOk nS cj b d = true) :
    selfOk nS cj (.app a b) d = true := by
  simp only [selfOk, selfOkH, Bool.false_eq_true, ite_false]
  split
  · exact selfOkH_front nS cj a d ha
  · simp only [Bool.and_eq_true]; exact ⟨ha, hb⟩

theorem selfOk_c {nS : String} {cj : Nat} {n : String} {ls : List Nat} {d : Nat} (h : (n != nS) = true) : selfOk nS cj (.c n ls) d = true := by
  simpa [selfOk, selfOkH] using h

theorem isSelf_ih (n : String) (k i i' c d : Nat) (a b : X) :
    Gen.isSelf (some (n, k, i, c)) d a b = Gen.isSelf (some (n, k, i', c)) d a b := by
  cases b <;> rfl

theorem noC_tr_remapH (nS : String) (p cj : Nat) (f : Nat → X) (hf : ∀ j, ∃ g, f j = .bv g) :
    ∀ (e : X) (hd : Bool) (d : Nat), selfOkH nS cj hd e d = true →
      noC (trName nS) (tr (Gen.remapH (some (nS, 0, p, cj)) f hd d e)) = true
  | .bv i, _, d, _ => by
    simp only [Gen.remapH]; split
    · rfl
    · obtain ⟨g, hg⟩ := hf (i - d); rw [hg, lift_bv]; rfl
  | .nat _, _, _, _ => rfl
  | .c n ls, true, d, h => rfl
  | .c n ls, false, d, h => by
    have hne : n ≠ nS := by simpa [selfOkH] using h
    simp only [Gen.remapH, Bool.false_eq_true, ite_false, tr, noC, bne_iff_ne, ne_eq]
    exact fun e => hne (trName_inj e)
  | .app g a, true, d, h => by
    simp only [selfOkH, ite_true, Bool.and_eq_true] at h
    simp only [Gen.remapH, ite_true, tr, noC, Bool.and_eq_true]
    exact ⟨noC_tr_remapH nS p cj f hf g _ d h.1, noC_tr_remapH nS p cj f hf a _ d h.2⟩
  | .app g a, false, d, h => by
    simp only [selfOkH, Bool.false_eq_true, ite_false] at h
    simp only [Gen.remapH, Bool.false_eq_true, ite_false, isSelf_ih nS 0 p 0]
    by_cases hs : Gen.isSelf (some (nS, 0, 0, cj)) d g a = true
    · rw [ite_eq_left hs] at h ⊢; exact noC_tr_remapH nS p cj f hf g _ d h
    · rw [ite_eq_right hs] at h ⊢
      simp only [Bool.and_eq_true] at h
      simp only [tr, noC, Bool.and_eq_true]
      exact ⟨noC_tr_remapH nS p cj f hf g _ d h.1, noC_tr_remapH nS p cj f hf a _ d h.2⟩
  | .lam t b, _, d, h => by
    simp only [selfOkH, Bool.and_eq_true] at h
    simp only [Gen.remapH, tr, noC, Bool.and_eq_true]
    exact ⟨noC_tr_remapH nS p cj f hf t _ d h.1, noC_tr_remapH nS p cj f hf b _ (d+1) h.2⟩
  | .pi t b, _, d, h => by
    simp only [selfOkH, Bool.and_eq_true] at h
    simp only [Gen.remapH, tr, noC, Bool.and_eq_true]
    exact ⟨noC_tr_remapH nS p cj f hf t _ d h.1, noC_tr_remapH nS p cj f hf b _ (d+1) h.2⟩
  | .lt nd t v b, _, d, h => by
    simp only [selfOkH, Bool.and_eq_true] at h
    simp only [Gen.remapH, tr, noC, Bool.and_eq_true]
    exact ⟨⟨noC_tr_remapH nS p cj f hf t _ d h.1.1, noC_tr_remapH nS p cj f hf b _ (d+1) h.2⟩, noC_tr_remapH nS p cj f hf v _ d h.1.2⟩

/-- **(1)**: the succ body's self-calls are all `nS x₁ … x_cj (bv 0)` (at depth `d`, `bv d`) -/
theorem lp_noC (nS : String) (cj p : Nat) {s : X} (hs : selfOk nS cj s 0 = true) :
    noC (trName nS) (tr (sRemap nS cj p s)) = true :=
  noC_tr_remapH nS p cj _ (fun _ => ⟨_, rfl⟩) s false 0 hs

theorem selfOk_apps (nS : String) (cj : Nat) (d : Nat) : ∀ (xs : List X) (f : X), selfOk nS cj f d = true →
    (∀ x ∈ xs, selfOk nS cj x d = true) → selfOk nS cj (ExprSpec.apps f xs) d = true
  | [], f, hf, _ => hf
  | x :: xs, f, hf, hx =>
    selfOk_apps nS cj d xs (.app f x) (selfOk_app hf (hx x List.mem_cons_self)) (fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- the front of a self-call -/
theorem front_apps (nS : String) (cj : Nat) (d : Nat) : ∀ (xs : List X) (f : X) (m : Nat), Gen.callArgs nS f = some m → selfOkH nS cj true f d = true →
    (∀ x ∈ xs, selfOk nS cj x d = true) →
    Gen.callArgs nS (ExprSpec.apps f xs) = some (m + xs.length) ∧ selfOkH nS cj true (ExprSpec.apps f xs) d = true
  | [], f, m, hm, hf, _ => ⟨hm, hf⟩
  | x :: xs, f, m, hm, hf, hx => by
    have h := front_apps nS cj d xs (.app f x) (m + 1) (by simp [Gen.callArgs, hm])
      (by simp only [selfOkH, ite_true, Bool.and_eq_true]; exact ⟨hf, hx x List.mem_cons_self⟩) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, show m + (xs.length + 1) = m + 1 + xs.length by omega]; exact h

/-- the emitter's loop call at depth `d`: `nS` on `xs` with the counter `bv d` at its place (`ExprSpec.emit`, `.cont`) passes `selfOk` -/
theorem selfOk_call (nS : String) (j : Nat) (d : Nat) (xs : List X) {cj : Nat} (hc : min j xs.length = cj) (hx : ∀ x ∈ xs, selfOk nS cj x d = true) :
    selfOk nS cj (ExprSpec.apps (.c nS []) (mv j (.bv d :: xs))) d = true := by
  have e : ExprSpec.apps (.c nS []) (mv j (.bv d :: xs)) = ExprSpec.apps (.app (ExprSpec.apps (.c nS []) (xs.take j)) (.bv d)) (xs.drop j) := by
    simp only [mv, ExprSpec.apps, List.foldl_append, List.foldl_cons]
  obtain ⟨h1, h2⟩ := front_apps nS cj d (xs.take j) (.c nS []) 0 (by simp [Gen.callArgs]) rfl (fun x h => hx x (List.mem_of_mem_take h))
  rw [e]
  refine selfOk_apps nS cj d _ _ ?_ (fun x h => hx x (List.mem_of_mem_drop h))
  have hs : Gen.isSelf (some (nS, 0, 0, cj)) d (ExprSpec.apps (.c nS []) (xs.take j)) (.bv d) = true := by
    simp only [Gen.isSelf, h1, List.length_take, hc, Nat.zero_add, beq_self_eq_true, Bool.and_self]
  simp only [selfOk, selfOkH, hs, Bool.false_eq_true, ite_true, ite_false]; exact h2

end Bridge.Close
