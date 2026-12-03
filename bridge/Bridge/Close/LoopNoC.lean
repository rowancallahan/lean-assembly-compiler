/- Bridge.Close.LoopNoC: the two non-equation `noC` conjuncts of `lpB` (`Close/LoopGroup.lean`) for a fuel loop of the
(renamed) program:
  (1) `noC (trName nS) (tr (sRemap nS rest.length s)) = true`   from `selfOk nS s` (every `nS` is a self-call head)
  (2) `noCs (· ∈ recNames Rs) (tr (sRemap nS rest.length s)) = true`   from `allC nmOk s` (no constant of `s` has an
      aux-shaped `trName`) and `Rs = sAux.map RK.toG` with `sAux` made of `thmRK` kinds (as `defRecs` makes it). -/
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
      exact ⟨h, t, by simp only [splitDots, hc, e]⟩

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
        simp [splitDots, hc]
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
    simp [splitDots, hc, this]

theorem splitDots_one (cs : List Char) (hcs : ∀ ch ∈ cs, ch ≠ '.') (r : List Char) :
    ∀ acc : List Char, splitDots acc (cs ++ '.' :: r) = String.ofList (acc.reverse ++ cs) :: splitDots [] r := by
  induction cs with
  | nil => intro acc; simp [splitDots]
  | cons c cs ih =>
    intro acc
    have hc : c ≠ '.' := hcs c List.mem_cons_self
    have := ih (fun ch h => hcs ch (List.mem_cons_of_mem _ h)) (c :: acc)
    simp [splitDots, hc, this]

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

/-- a name of the aux family: `d.k.i`, `d.kbt.i`, `d.kbe.i` or its `.eq` (what `recNames (sAux.map RK.toG)` are) -/
def auxShaped (m : Name) : Bool := isAuxName m || (auxNameOf? m).isSome

/-- the source constant `c` has a non-aux-shaped Lean name -/
def nmOk (c : String) : Bool := !auxShaped (trName c)

theorem auxShaped_str1 (c : String) : auxShaped (.str .anonymous c) = false := by
  by_cases hc : c = "eq"
  · subst hc; simp [auxShaped, auxNameOf?, isAuxName]
  · simp [auxShaped, auxName_str hc, isAuxName]

theorem auxShaped_str2 {a : String} (b : String) (h1 : a ≠ "k") (h2 : a ≠ "kbt") (h3 : a ≠ "kbe") :
    auxShaped (.str (.str .anonymous a) b) = false := by
  by_cases hb : b = "eq"
  · subst hb; simp [auxShaped, auxNameOf?, isAuxName, h1, h2, h3, auxShaped_str1]
  · simp [auxShaped, auxName_str hb, isAuxName, h1, h2, h3]

theorem nmOk_dotFree {c : String} (h : DotFree c) : nmOk c = true := by
  simp [nmOk, trName_dotFree h, auxShaped_str1]

theorem nmOk_two {a b c : String} (ha : DotFree a) (hb : DotFree b) (hc : c.toList = a.toList ++ '.' :: b.toList)
    (h1 : a ≠ "k") (h2 : a ≠ "kbt") (h3 : a ≠ "kbe") : nmOk c = true := by
  rw [nmOk, trName_two ha hb hc]; unfold trComp; split
  · simp [auxShaped, auxNameOf?, isAuxName]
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
   "len'", "rd", "len", "put", "bsize", "bget", "bset", "bpush"]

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
theorem allC_remap {P} (self : Option (String × Nat × Nat)) (f : Nat → X) (hf : ∀ j, allC P (f j) = true) :
    ∀ (e : X) (d : Nat), allC P e = true → allC P (Gen.remap self f d e) = true
  | .bv i, d, _ => by
    simp only [Gen.remap]; split
    · rfl
    · exact allC_lift _ _ _ (hf _)
  | .c n ls, d, h => h
  | .nat _, _, _ => rfl
  | .app g a, d, h => by
    simp only [Gen.remap]; split
    · rfl
    · simp only [allC, Bool.and_eq_true] at h ⊢
      exact ⟨allC_remap self f hf g d h.1, allC_remap self f hf a d h.2⟩
  | .lam t b, d, h => by
    simp only [allC, Gen.remap, Bool.and_eq_true] at h ⊢
    exact ⟨allC_remap self f hf t d h.1, allC_remap self f hf b (d+1) h.2⟩
  | .pi t b, d, h => by
    simp only [allC, Gen.remap, Bool.and_eq_true] at h ⊢
    exact ⟨allC_remap self f hf t d h.1, allC_remap self f hf b (d+1) h.2⟩
  | .lt nd t v b, d, h => by
    simp only [allC, Gen.remap, Bool.and_eq_true] at h ⊢
    exact ⟨⟨allC_remap self f hf t d h.1.1, allC_remap self f hf v d h.1.2⟩, allC_remap self f hf b (d+1) h.2⟩

/-- the succ minor's substitution is made of bound variables -/
theorem allC_sRemap_f {P} (p : Nat) (j : Nat) :
    allC P ((fun i : Nat => (X.bv (if i = 0 then p + 1 else if i ≤ p then i - 1 else i + p + 1))) j) = true := rfl

theorem allC_sRemap {P} (nS : String) (p : Nat) {s : X} (h : allC P s = true) : allC P (sRemap nS p s) = true :=
  allC_remap _ _ (fun _ => rfl) s 0 h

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

theorem auxShaped_eq {k : Name} (hk : isAuxName k = true) : auxShaped (.str k "eq") = true := by
  simp [auxShaped, auxNameOf?, hk]

/-- the records of `thmRK`-kinds (what `defRecs` puts in `sAux`) have aux-shaped names only -/
theorem recNames_auxShaped {sAux : List RK} (hS : ∀ r ∈ sAux, ∃ t, thmRK t = some r) :
    ∀ m ∈ recNames (sAux.map RK.toG), auxShaped m = true := by
  intro m hm
  simp only [recNames, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨g, ⟨r, hr, rfl⟩, hmg⟩ := hm
  obtain ⟨t, ht⟩ := hS r hr
  unfold thmRK at ht
  split at ht
  · cases ht
  · rename_i k hk
    obtain ⟨he, hak⟩ := auxNameOf?_some (show auxNameOf? t.n = some k from hk)
    have hkk : auxShaped k = true := by simp [auxShaped, hak]
    have hee : auxShaped t.n = true := by rw [he]; exact auxShaped_eq hak
    split at ht
    · cases ht; simp [RK.toG, gNames, Ent.name] at hmg; rcases hmg with rfl | rfl <;> assumption
    · cases ht; simp [RK.toG, gNames, Ent.name] at hmg; rcases hmg with rfl | rfl <;> assumption

/-- **(2)**: the succ body avoids every record name of the aux groups of `s` -/
theorem lp_noCs {sAux : List RK} (hS : ∀ r ∈ sAux, ∃ t, thmRK t = some r) (nS : String) (p : Nat) {s : X}
    (hs : allC nmOk s = true) :
    noCs (fun m => (recNames (sAux.map RK.toG)).contains m) (tr (sRemap nS p s)) = true := by
  refine noCs_tr _ _ (allC_sRemap nS p (allC_mono (fun c hc => ?_) s hs))
  have hn : auxShaped (trName c) = false := by simpa [nmOk] using hc
  cases hh : (recNames (sAux.map RK.toG)).contains (trName c)
  · rfl
  · have := recNames_auxShaped hS _ (List.contains_iff_mem.mp hh)
    rw [hn] at this; cases this

/-! ## (1): the self-call form -/

/-- every constant `nS` of `e` (at binder depth `d`) is the head of a self-call `nS (bv d)`, as `sRemap` replaces it -/
def selfOk (nS : String) : X → Nat → Bool
  | .c n _, _ => n != nS
  | .app a b, d => Gen.isSelf (some (nS, 0, 0)) d a b || (selfOk nS a d && selfOk nS b d)
  | .lam t b, d => selfOk nS t d && selfOk nS b (d + 1)
  | .pi t b, d => selfOk nS t d && selfOk nS b (d + 1)
  | .lt _ t v b, d => selfOk nS t d && selfOk nS v d && selfOk nS b (d + 1)
  | _, _ => true

theorem isSelf_ih (n : String) (k i i' d : Nat) (a b : X) :
    Gen.isSelf (some (n, k, i)) d a b = Gen.isSelf (some (n, k, i')) d a b := by
  rcases a with _ | ⟨n', ls⟩ | _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | (cases ls <;> rfl)

theorem noC_tr_remap (nS : String) (p : Nat) (f : Nat → X) (hf : ∀ j, ∃ g, f j = .bv g) :
    ∀ (e : X) (d : Nat), selfOk nS e d = true → noC (trName nS) (tr (Gen.remap (some (nS, 0, p)) f d e)) = true
  | .bv i, d, _ => by
    simp only [Gen.remap]; split
    · rfl
    · obtain ⟨g, hg⟩ := hf (i - d); rw [hg, lift_bv]; rfl
  | .nat _, _, _ => rfl
  | .c n ls, d, h => by
    have hne : n ≠ nS := by simpa [selfOk] using h
    simp only [Gen.remap, tr, noC, bne_iff_ne, ne_eq]
    exact fun e => hne (trName_inj e)
  | .app g a, d, h => by
    by_cases hs : Gen.isSelf (some (nS, 0, p)) d g a = true
    · simp only [Gen.remap, hs, ite_true]; rfl
    · have hs' : Gen.isSelf (some (nS, 0, 0)) d g a = false := by
        rw [← isSelf_ih nS 0 p 0]; simpa using hs
      simp only [selfOk, hs', Bool.false_or, Bool.and_eq_true] at h
      have hs2 : Gen.isSelf (some (nS, 0, p)) d g a = false := by simpa using hs
      simp only [Gen.remap, hs2, Bool.false_eq_true, ite_false, tr, noC, Bool.and_eq_true]
      exact ⟨noC_tr_remap nS p f hf g d h.1, noC_tr_remap nS p f hf a d h.2⟩
  | .lam t b, d, h => by
    simp only [selfOk, Bool.and_eq_true] at h
    simp only [Gen.remap, tr, noC, Bool.and_eq_true]
    exact ⟨noC_tr_remap nS p f hf t d h.1, noC_tr_remap nS p f hf b (d+1) h.2⟩
  | .pi t b, d, h => by
    simp only [selfOk, Bool.and_eq_true] at h
    simp only [Gen.remap, tr, noC, Bool.and_eq_true]
    exact ⟨noC_tr_remap nS p f hf t d h.1, noC_tr_remap nS p f hf b (d+1) h.2⟩
  | .lt nd t v b, d, h => by
    simp only [selfOk, Bool.and_eq_true] at h
    simp only [Gen.remap, tr, noC, Bool.and_eq_true]
    exact ⟨⟨noC_tr_remap nS p f hf t d h.1.1, noC_tr_remap nS p f hf b (d+1) h.2⟩, noC_tr_remap nS p f hf v d h.1.2⟩

/-- **(1)**: the succ body's self-calls are all `nS (bv 0)` (at depth `d`, `bv d`) -/
theorem lp_noC (nS : String) (p : Nat) {s : X} (hs : selfOk nS s 0 = true) :
    noC (trName nS) (tr (sRemap nS p s)) = true :=
  noC_tr_remap nS p _ (fun _ => ⟨_, rfl⟩) s 0 hs

theorem selfOk_apps (nS : String) (d : Nat) : ∀ (xs : List X) (f : X), selfOk nS f d = true →
    (∀ x ∈ xs, selfOk nS x d = true) → selfOk nS (ExprSpec.apps f xs) d = true
  | [], f, hf, _ => hf
  | x :: xs, f, hf, hx => by
    refine selfOk_apps nS d xs (.app f x) ?_ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp [selfOk, hf, hx x List.mem_cons_self]

/-- the emitter's loop call `nS (bv d) x₁ … xₘ` at depth `d` (`ExprSpec.emit`, `.cont`) passes `selfOk` -/
theorem selfOk_call (nS : String) (d : Nat) (xs : List X) (hx : ∀ x ∈ xs, selfOk nS x d = true) :
    selfOk nS (ExprSpec.apps (.c nS []) (.bv d :: xs)) d = true :=
  selfOk_apps nS d xs _ (by simp [selfOk, Gen.isSelf]) hx

end Bridge.Close

#print axioms Bridge.Close.trName_inj
#print axioms Bridge.Close.nmOk_emitConsts
#print axioms Bridge.Close.nmOk_builtins
#print axioms Bridge.Close.allC_renX
#print axioms Bridge.Close.lp_noC
#print axioms Bridge.Close.lp_noCs
#print axioms Bridge.Close.selfOk_call
