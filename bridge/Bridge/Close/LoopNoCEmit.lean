import Bridge.Close.LoopNoC
import Bridge.Gen.EmitScope
import Bridge.Gen.ShapeB

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.EmitScope Bridge.Gen.XshProg

theorem allC_apps (P : String → Bool) : ∀ (l : List X) (f : X),
    allC P (ExprSpec.apps f l) = (allC P f && l.all (allC P))
  | [], f => by simp [ExprSpec.apps]
  | a :: l, f => by
    have := allC_apps P l (.app f a)
    simp only [ExprSpec.apps, List.foldl] at this ⊢
    rw [this]; simp [allC, Bool.and_assoc]

section
variable {P : String → Bool} (hc : ∀ c ∈ emitConsts, P c = true)
include hc

theorem allC_U : allC P U = true := hc "UInt64" (by decide)

theorem allC_shTy : ∀ s : Sh, allC P (shTy s) = true
  | .uw => allC_U hc
  | .nt => hc "Nat" (by decide)
  | .bf => hc "Buf" (by decide)
  | .ls => by
    have h1 := hc "List" (by decide); have h2 := hc "UInt8" (by decide)
    show (P "List" && P "UInt8") = true
    simp [h1, h2]
  | .p a b => by
    have h1 := hc "Prod" (by decide)
    show allC P (ExprSpec.apps _ _) = true
    simp [allC_apps, allC, h1]
    exact ⟨allC_shTy a, allC_shTy b⟩

theorem allC_lit (s : Sh) (n : Nat) : allC P (lit s n) = true := by
  have h1 := hc "OfNat.ofNat" (by decide); have h2 := hc "Nat" (by decide); have h3 := hc "instOfNatNat" (by decide)
  have h4 := hc "UInt64.instOfNat" (by decide)
  have := allC_U hc
  unfold lit; split
  all_goals rw [allC_apps]
  all_goals simp [allC, h1, h2, h3, h4, this]

theorem allC_binX (op : Nat) {a b : X} (ha : allC P a = true) (hb : allC P b = true) :
    allC P (binX op a b) = true := by
  have hU := allC_U hc
  have hh_ite : P "ite" = true := hc "ite" (by decide)
  have hh_Eq : P "Eq" = true := hc "Eq" (by decide)
  have hh_Bool : P "Bool" = true := hc "Bool" (by decide)
  have hh_Bool_true : P "Bool.true" = true := hc "Bool.true" (by decide)
  have hh_BEq_beq : P "BEq.beq" = true := hc "BEq.beq" (by decide)
  have hh_instBEqOfDecidableEq : P "instBEqOfDecidableEq" = true := hc "instBEqOfDecidableEq" (by decide)
  have hh_instDecidableEqNat : P "instDecidableEqNat" = true := hc "instDecidableEqNat" (by decide)
  have hh_instDecidableEqUInt64 : P "instDecidableEqUInt64" = true := hc "instDecidableEqUInt64" (by decide)
  have hh_instDecidableEqBool : P "instDecidableEqBool" = true := hc "instDecidableEqBool" (by decide)
  have hh_LT_lt : P "LT.lt" = true := hc "LT.lt" (by decide)
  have hh_instLTNat : P "instLTNat" = true := hc "instLTNat" (by decide)
  have hh_instLTUInt64 : P "instLTUInt64" = true := hc "instLTUInt64" (by decide)
  have hh_Nat_decLt : P "Nat.decLt" = true := hc "Nat.decLt" (by decide)
  have hh_UInt64_decLt : P "UInt64.decLt" = true := hc "UInt64.decLt" (by decide)
  have hh_HAdd_hAdd : P "HAdd.hAdd" = true := hc "HAdd.hAdd" (by decide)
  have hh_instHAdd : P "instHAdd" = true := hc "instHAdd" (by decide)
  have hh_instAddUInt64 : P "instAddUInt64" = true := hc "instAddUInt64" (by decide)
  have hh_HSub_hSub : P "HSub.hSub" = true := hc "HSub.hSub" (by decide)
  have hh_instHSub : P "instHSub" = true := hc "instHSub" (by decide)
  have hh_instSubUInt64 : P "instSubUInt64" = true := hc "instSubUInt64" (by decide)
  have hh_HMul_hMul : P "HMul.hMul" = true := hc "HMul.hMul" (by decide)
  have hh_instHMul : P "instHMul" = true := hc "instHMul" (by decide)
  have hh_instMulUInt64 : P "instMulUInt64" = true := hc "instMulUInt64" (by decide)
  have hh_HAnd_hAnd : P "HAnd.hAnd" = true := hc "HAnd.hAnd" (by decide)
  have hh_instHAndOfAndOp : P "instHAndOfAndOp" = true := hc "instHAndOfAndOp" (by decide)
  have hh_instAndOpUInt64 : P "instAndOpUInt64" = true := hc "instAndOpUInt64" (by decide)
  have hh_HOr_hOr : P "HOr.hOr" = true := hc "HOr.hOr" (by decide)
  have hh_instHOrOfOrOp : P "instHOrOfOrOp" = true := hc "instHOrOfOrOp" (by decide)
  have hh_instOrOpUInt64 : P "instOrOpUInt64" = true := hc "instOrOpUInt64" (by decide)
  have hh_HShiftLeft_hShiftLeft : P "HShiftLeft.hShiftLeft" = true := hc "HShiftLeft.hShiftLeft" (by decide)
  have hh_instHShiftLeftOfShiftLeft : P "instHShiftLeftOfShiftLeft" = true := hc "instHShiftLeftOfShiftLeft" (by decide)
  have hh_instShiftLeftUInt64 : P "instShiftLeftUInt64" = true := hc "instShiftLeftUInt64" (by decide)
  have hh_HShiftRight_hShiftRight : P "HShiftRight.hShiftRight" = true := hc "HShiftRight.hShiftRight" (by decide)
  have hh_instHShiftRightOfShiftRight : P "instHShiftRightOfShiftRight" = true := hc "instHShiftRightOfShiftRight" (by decide)
  have hh_instShiftRightUInt64 : P "instShiftRightUInt64" = true := hc "instShiftRightUInt64" (by decide)
  have hh_Prod_casesOn : P "Prod.casesOn" = true := hc "Prod.casesOn" (by decide)
  have hh_Prod_mk : P "Prod.mk" = true := hc "Prod.mk" (by decide)
  have hh_List_nil : P "List.nil" = true := hc "List.nil" (by decide)
  have hh_bnew : P "bnew" = true := hc "bnew" (by decide)
  have hh_Nat_casesOn : P "Nat.casesOn" = true := hc "Nat.casesOn" (by decide)
  have hh_len_ : P "len'" = true := hc "len'" (by decide)
  have hh_rd : P "rd" = true := hc "rd" (by decide)
  have hh_len : P "len" = true := hc "len" (by decide)
  have hh_put : P "put" = true := hc "put" (by decide)
  have hh_bsize : P "bsize" = true := hc "bsize" (by decide)
  have hh_bget : P "bget" = true := hc "bget" (by decide)
  have hh_bset : P "bset" = true := hc "bset" (by decide)
  have hh_bpush : P "bpush" = true := hc "bpush" (by decide)
  have hh_UInt8 : P "UInt8" = true := hc "UInt8" (by decide)
  have hh_List : P "List" = true := hc "List" (by decide)
  have hh_Nat : P "Nat" = true := hc "Nat" (by decide)
  have hh_Buf : P "Buf" = true := hc "Buf" (by decide)
  have hh_Prod : P "Prod" = true := hc "Prod" (by decide)
  have hh_UInt64 : P "UInt64" = true := hc "UInt64" (by decide)
  rcases op with _|_|_|_|_|_|_|op <;> simp [binX, allC_apps, allC, hU, ha, hb, *]
end

theorem allC_inst {P : String → Bool} (v : X) (hv : allC P v = true) :
    ∀ (d : X) (k : Nat), allC P d = true → allC P (X.inst v k d) = true
  | .bv i, k, _ => by
    unfold X.inst; split
    · exact allC_lift _ _ _ hv
    · rfl
  | .c _ _, _, h => h
  | .nat _, _, _ => rfl
  | .app f a, k, h => by
    simp only [X.inst, allC, Bool.and_eq_true] at h ⊢; exact ⟨allC_inst v hv f k h.1, allC_inst v hv a k h.2⟩
  | .lam t b, k, h => by
    simp only [X.inst, allC, Bool.and_eq_true] at h ⊢; exact ⟨allC_inst v hv t k h.1, allC_inst v hv b (k+1) h.2⟩
  | .pi t b, k, h => by
    simp only [X.inst, allC, Bool.and_eq_true] at h ⊢; exact ⟨allC_inst v hv t k h.1, allC_inst v hv b (k+1) h.2⟩
  | .lt _ t w b, k, h => by
    simp only [X.inst, allC, Bool.and_eq_true] at h ⊢
    exact ⟨⟨allC_inst v hv t k h.1.1, allC_inst v hv w k h.1.2⟩, allC_inst v hv b (k+1) h.2⟩

theorem allC_dropHead {P : String → Bool} : ∀ y : X, allC P y = true → allC P y.dropHead = true
  | .lt nd t v c, h => by
    unfold X.dropHead
    split
    · exact h
    · simp only [allC, Bool.and_eq_true] at h
      exact allC_inst _ rfl _ _ (allC_dropHead c h.2)
  | .bv _, h | .c _ _, h | .nat _, h | .app _ _, h | .lam _ _, h | .pi _ _, h => by simpa [X.dropHead] using h

section
variable {P : String → Bool} (hc : ∀ c ∈ emitConsts, P c = true)
include hc

theorem allC_iteX (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} (ha : allC P a = true) (hb : allC P b = true)
    (ht : allC P t = true) (he : allC P e = true) : allC P (iteX r n cmp a b t e) = true := by
  have hU := allC_U hc
  have hr := allC_shTy hc r
  have hN : P "Nat" = true := hc "Nat" (by decide)
  have h1 := allC_dropHead a ha; have h2 := allC_dropHead b hb
  have hh_ite : P "ite" = true := hc "ite" (by decide)
  have hh_Eq : P "Eq" = true := hc "Eq" (by decide)
  have hh_Bool : P "Bool" = true := hc "Bool" (by decide)
  have hh_Bool_true : P "Bool.true" = true := hc "Bool.true" (by decide)
  have hh_BEq_beq : P "BEq.beq" = true := hc "BEq.beq" (by decide)
  have hh_instBEqOfDecidableEq : P "instBEqOfDecidableEq" = true := hc "instBEqOfDecidableEq" (by decide)
  have hh_instDecidableEqNat : P "instDecidableEqNat" = true := hc "instDecidableEqNat" (by decide)
  have hh_instDecidableEqUInt64 : P "instDecidableEqUInt64" = true := hc "instDecidableEqUInt64" (by decide)
  have hh_instDecidableEqBool : P "instDecidableEqBool" = true := hc "instDecidableEqBool" (by decide)
  have hh_LT_lt : P "LT.lt" = true := hc "LT.lt" (by decide)
  have hh_instLTNat : P "instLTNat" = true := hc "instLTNat" (by decide)
  have hh_instLTUInt64 : P "instLTUInt64" = true := hc "instLTUInt64" (by decide)
  have hh_Nat_decLt : P "Nat.decLt" = true := hc "Nat.decLt" (by decide)
  have hh_UInt64_decLt : P "UInt64.decLt" = true := hc "UInt64.decLt" (by decide)
  have hh_HAdd_hAdd : P "HAdd.hAdd" = true := hc "HAdd.hAdd" (by decide)
  have hh_instHAdd : P "instHAdd" = true := hc "instHAdd" (by decide)
  have hh_instAddUInt64 : P "instAddUInt64" = true := hc "instAddUInt64" (by decide)
  have hh_HSub_hSub : P "HSub.hSub" = true := hc "HSub.hSub" (by decide)
  have hh_instHSub : P "instHSub" = true := hc "instHSub" (by decide)
  have hh_instSubUInt64 : P "instSubUInt64" = true := hc "instSubUInt64" (by decide)
  have hh_HMul_hMul : P "HMul.hMul" = true := hc "HMul.hMul" (by decide)
  have hh_instHMul : P "instHMul" = true := hc "instHMul" (by decide)
  have hh_instMulUInt64 : P "instMulUInt64" = true := hc "instMulUInt64" (by decide)
  have hh_HAnd_hAnd : P "HAnd.hAnd" = true := hc "HAnd.hAnd" (by decide)
  have hh_instHAndOfAndOp : P "instHAndOfAndOp" = true := hc "instHAndOfAndOp" (by decide)
  have hh_instAndOpUInt64 : P "instAndOpUInt64" = true := hc "instAndOpUInt64" (by decide)
  have hh_HOr_hOr : P "HOr.hOr" = true := hc "HOr.hOr" (by decide)
  have hh_instHOrOfOrOp : P "instHOrOfOrOp" = true := hc "instHOrOfOrOp" (by decide)
  have hh_instOrOpUInt64 : P "instOrOpUInt64" = true := hc "instOrOpUInt64" (by decide)
  have hh_HShiftLeft_hShiftLeft : P "HShiftLeft.hShiftLeft" = true := hc "HShiftLeft.hShiftLeft" (by decide)
  have hh_instHShiftLeftOfShiftLeft : P "instHShiftLeftOfShiftLeft" = true := hc "instHShiftLeftOfShiftLeft" (by decide)
  have hh_instShiftLeftUInt64 : P "instShiftLeftUInt64" = true := hc "instShiftLeftUInt64" (by decide)
  have hh_HShiftRight_hShiftRight : P "HShiftRight.hShiftRight" = true := hc "HShiftRight.hShiftRight" (by decide)
  have hh_instHShiftRightOfShiftRight : P "instHShiftRightOfShiftRight" = true := hc "instHShiftRightOfShiftRight" (by decide)
  have hh_instShiftRightUInt64 : P "instShiftRightUInt64" = true := hc "instShiftRightUInt64" (by decide)
  have hh_Prod_casesOn : P "Prod.casesOn" = true := hc "Prod.casesOn" (by decide)
  have hh_Prod_mk : P "Prod.mk" = true := hc "Prod.mk" (by decide)
  have hh_List_nil : P "List.nil" = true := hc "List.nil" (by decide)
  have hh_bnew : P "bnew" = true := hc "bnew" (by decide)
  have hh_Nat_casesOn : P "Nat.casesOn" = true := hc "Nat.casesOn" (by decide)
  have hh_len_ : P "len'" = true := hc "len'" (by decide)
  have hh_rd : P "rd" = true := hc "rd" (by decide)
  have hh_len : P "len" = true := hc "len" (by decide)
  have hh_put : P "put" = true := hc "put" (by decide)
  have hh_bsize : P "bsize" = true := hc "bsize" (by decide)
  have hh_bget : P "bget" = true := hc "bget" (by decide)
  have hh_bset : P "bset" = true := hc "bset" (by decide)
  have hh_bpush : P "bpush" = true := hc "bpush" (by decide)
  have hh_UInt8 : P "UInt8" = true := hc "UInt8" (by decide)
  have hh_List : P "List" = true := hc "List" (by decide)
  have hh_Nat : P "Nat" = true := hc "Nat" (by decide)
  have hh_Buf : P "Buf" = true := hc "Buf" (by decide)
  have hh_Prod : P "Prod" = true := hc "Prod" (by decide)
  have hh_UInt64 : P "UInt64" = true := hc "UInt64" (by decide)
  unfold iteX
  by_cases hcm : cmp = 1 <;> cases n <;>
    simp [hcm, allC_apps, allC, hU, hr, ha, hb, ht, he, h1, h2, *]
end

def CQ (cx : ExprSpec.Cx) (c : String) : Bool :=
  emitConsts.contains c || cx.defs.any (fun d => nameS d.name == c) || c == cx.self.1

theorem CQ_consts (cx : ExprSpec.Cx) : ∀ c ∈ emitConsts, CQ cx c = true := by
  intro c hc; simp [CQ, List.contains_iff_mem, hc]

theorem CQ_def {cx : ExprSpec.Cx} {d : DefI} (hd : d ∈ cx.defs) : CQ cx (nameS d.name) = true := by
  simp only [CQ, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inl (Or.inr ⟨d, hd, rfl⟩)

theorem primInfo_mem (p : Nat) : (primInfo p).1 ∈ emitConsts := by
  rcases p with _|_|_|_|_|_|_|_|_|p <;> simp [primInfo, emitConsts]

theorem inpX_c {P : String → Bool} {bs : Bs} {x : X} (h : inpX bs = some x) : allC P x = true := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem inps_c {P : String → Bool} {bs : Bs} : ∀ {ps : List Ps} {xs : List X}, inps bs ps = some xs → ∀ x ∈ xs, allC P x = true
  | [], xs, h => by simp [inps] at h; subst h; simp
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | ys <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact inpX_c h1
    · exact inps_c h2 y hy
  | .fuel :: _, _, h | .sh _ :: _, _, h => by simp [inps] at h



section emitInd
variable (cx : ExprSpec.Cx)

def EPc (e : Na) : Prop := ∀ bs exp x os, emit cx bs exp e = some (x, os) → allC (CQ cx) x = true
def APc (as : List Na) : Prop := ∀ bs ps xs, args cx bs ps as = some xs → ∀ x ∈ xs, allC (CQ cx) x = true

variable {cx}

theorem const_case_c (v : UInt64) : EPc cx (.const v) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact allC_lit (CQ_consts cx) _ _

theorem loc_case_c (sl w : Nat) : EPc cx (.loc sl w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; rfl
  · cases h

theorem bin_case_c {op : Nat} {a b : Na} (iha : EPc cx a) (ihb : EPc cx b) : EPc cx (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact allC_binX (CQ_consts cx) _ (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem ite_case_c {c : Nat} {a b t e : Na} (iha : EPc cx a) (ihb : EPc cx b) (iht : EPc cx t)
    (ihe : EPc cx e) : EPc cx (.ite c a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.nat bs a && natE cx.nat bs b) = n at h
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at h
  rcases h1 : emit cx bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases h3 : emit cx bs exp t with _ | ⟨xt, st⟩ <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases h4 : emit cx bs exp e with _ | ⟨xe, se⟩ <;> rw [h4] at h <;> simp only at h
  · cases h
  rcases hr : (exp <|> st <|> se) with _ | r <;> rw [hr] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact allC_iteX (CQ_consts cx) _ _ _ (iha _ _ _ _ h1) (ihb _ _ _ _ h2) (iht _ _ _ _ h3) (ihe _ _ _ _ h4)
  · cases h

theorem let_case_c {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EPc cx v) (ihb : EPc cx b) :
    EPc cx (.letE pr sl w v b) := by
  intro bs exp x os h
  have hPc := CQ_consts cx "Prod.casesOn" (by decide)
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  generalize hv : (if (!pr && cx.nat sl && natE cx.nat bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx := ihv _ _ _ _ h1
  split at h
  · cases h
  cases pr with
  | true =>
    simp only [ite_true] at h
    rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((sl + l.width, .sh r) :: (sl, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · cases h
      have hbx := ihb _ _ _ _ h2
      simp [allC_apps, allC, allC_shTy (CQ_consts cx), hvx, hbx, hPc]
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hbx := ihb _ _ _ _ h2
    simp [allC, allC_shTy (CQ_consts cx), hvx, hbx]

theorem pair_case_c {a b : Na} (iha : EPc cx a) (ihb : EPc cx b) : EPc cx (.pair [a, b]) := by
  intro bs exp x os h
  have hPm := CQ_consts cx "Prod.mk" (by decide)
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (expSplit exp).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expSplit exp).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · cases h
    simp [allC_apps, allC, allC_shTy (CQ_consts cx), iha _ _ _ _ h1, ihb _ _ _ _ h2, hPm]
  · cases h

theorem pair_other_c {cs : List Na} (hc : cs.length ≠ 2) : EPc cx (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem call_case_c {i : Nat} {as : List Na} (ih : APc cx as) : EPc cx (.call i as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hd := CQ_def (List.mem_of_getElem? h1)
  simpa [allC_apps, allC, hd] using ih _ _ _ h2

theorem nil_case_c (lst : Bool) : EPc cx (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [allC, CQ_consts cx "List.nil" (by decide), CQ_consts cx "UInt8" (by decide), CQ_consts cx "bnew" (by decide)]

theorem prim_case_c {p : Nat} {as : List Na} (ih : APc cx as) : EPc cx (.prim p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h
  simp only at h
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hn := CQ_consts cx n (by have := primInfo_mem p; rw [hpi] at this; exact this)
  simpa [allC_apps, allC, hn] using ih _ _ _ h2

theorem loop_case_c (z s : Na) : EPc cx (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem single_c {bs : Bs} {x : X} (hx : allC (CQ cx) x = true) :
    ∀ {sps : List Ps} {xs : List X}, sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs →
      ∀ y ∈ xs, allC (CQ cx) y = true
  | [], xs, h => by simp at h; subst h; simp
  | q :: sps, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · by_cases hqi : q = .inp
      · subst hqi; simp at hy; exact inpX_c hy
      · have : (q == .inp) = false := by simpa using hqi
        simp [this] at hy; subst hy; exact hx
    · exact single_c hx hys z hz

theorem cont_case_c {e : Na} (ihe : EPc cx e) (hcs : ∀ cs, e = .pair cs → APc cx cs) : EPc cx (.cont e) := by
  intro bs exp x os h
  unfold emit at h
  split at h
  · cases h
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h; simp only at h
  have hn : CQ cx n = true := by simp [CQ, hself]
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  have hfv : allC (CQ cx) (.bv fi) = true := rfl
  split at h
  · rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have := single_c (ihe _ _ _ _ hee) hm
    simpa [allC_apps, allC, hn] using this
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [allC_apps, allC, hn] using hcs cs rfl _ _ _ ha
    | _ => simp at h

theorem args_nil_case_c : APc cx [] := by
  intro bs ps xs h
  simp only [args] at h
  exact inps_c h

theorem args_cons_case_c {a : Na} {as : List Na} (iha : EPc cx a) (ihas : APc cx as) : APc cx (a :: as) := by
  intro bs ps xs h
  simp only [args] at h
  rcases hl : leadInp ps with ⟨m, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at h <;> simp only at h
  · cases h
  simp only [bind, Option.bind] at h
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true] at h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.replicate_zero, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact iha _ _ _ _ h1
    · exact ihas _ _ _ h2 y hy
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨-, rfl⟩ | rfl | hy
    · exact inpX_c hix
    · exact iha _ _ _ _ h1
    · exact ihas _ _ _ h2 y hy

mutual
theorem emit_cq : ∀ e : Na, EPc cx e
  | .const v => const_case_c v
  | .loc sl w => loc_case_c sl w
  | .bin _ a b => bin_case_c (emit_cq a) (emit_cq b)
  | .ite _ a b t e => ite_case_c (emit_cq a) (emit_cq b) (emit_cq t) (emit_cq e)
  | .letE _ _ _ v b => let_case_c (emit_cq v) (emit_cq b)
  | .pair [a, b] => pair_case_c (emit_cq a) (emit_cq b)
  | .pair [] => pair_other_c (by simp)
  | .pair [_] => pair_other_c (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other_c (by simp)
  | .call _ as => call_case_c (args_cq as)
  | .prim _ as => prim_case_c (args_cq as)
  | .nil l => nil_case_c l
  | .loop z s => loop_case_c z s
  | .cont (.pair cs) => cont_case_c (emit_cq (.pair cs)) (fun cs' h => by cases h; exact args_cq cs)
  | .cont (.const v) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_case_c (emit_cq _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_case_c (emit_cq _) (fun _ h => by cases h)
theorem args_cq : ∀ as : List Na, APc cx as
  | [] => args_nil_case_c
  | a :: as => args_cons_case_c (emit_cq a) (args_cq as)
end


end emitInd

theorem allC_piX {P : String → Bool} (hc : ∀ c ∈ emitConsts, P c = true) (r : Sh) :
    ∀ ps : List Ps, allC P (piX ps (shTy r)) = true
  | [] => allC_shTy hc r
  | p :: ps => by
    show (allC P (shTy (psSh p)) && allC P (piX ps (shTy r))) = true
    simp [allC_shTy hc, allC_piX hc r ps]

theorem allC_lamX {P : String → Bool} (hc : ∀ c ∈ emitConsts, P c = true) {b : X} (hb : allC P b = true) :
    ∀ ps : List Ps, allC P (lamX ps b) = true
  | [] => hb
  | p :: ps => by
    show (allC P (shTy (psSh p)) && allC P (lamX ps b)) = true
    simp [allC_shTy hc, allC_lamX hc hb ps]

theorem emitDef_allC {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X} {P : String → Bool}
    (hc : ∀ c ∈ emitConsts, P c = true) (hd : ∀ d ∈ ds, P (nameS d.name) = true) (hs : P (nameS di.name) = true)
    (h : emitDef ds nat di b = some (ty, v)) : allC P v = true ∧ allC P ty = true := by
  have hty := emitDef_ty h
  rw [hty]
  refine ⟨?_, allC_piX hc _ _⟩
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  have hmono : ∀ c, CQ cx c = true → P c = true := by
    intro c hq
    simp only [CQ, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hq
    rcases hq with (hq | ⟨d, hdm, rfl⟩) | hq
    · exact hc c hq
    · rw [← hcx] at hdm; exact hd d hdm
    · have : c = nameS di.name := by rw [← hcx] at hq; simpa using hq
      subst this; exact hs
  split at h
  · rename_i z s
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs' : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs'] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := allC_mono hmono _ (emit_cq z _ _ _ _ hz)
      have h2 := allC_mono hmono _ (emit_cq s _ _ _ _ hs')
      refine allC_lamX hc ?_ _
      have hN := hc "Nat" (by decide); have hNc := hc "Nat.casesOn" (by decide)
      simp [allC_apps, allC, allC_shTy hc, hN, hNc, h1, h2]
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact allC_lamX hc (allC_mono hmono _ (emit_cq b _ _ _ _ hb)) _
    · cases h

theorem dotFree_of_reserved {s : String} (h : reserved s = false) : DotFree s := by
  intro ch hch heq
  subst heq
  exact Bridge.Gen.ProgAll.nodot_of_reserved h hch

theorem srcOk_dotFree (D : List String) {c : String} (h : DotFree c) : srcOk D c = true := by
  unfold srcOk
  split
  · simpa using h
  · exact nmOk_dotFree h

/-- **(A)**: every constant of an emitted program's terms (types and values) is `nmOk` after `renX (renDom o)` -/
theorem emitXs_allC_nmOk {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, allC nmOk (renX (renDom o) e.2.2) = true ∧ allC nmOk (renX (renDom o) e.2.1) = true := by
  have hres := (Bridge.Gen.ProgAll.emitXs_names h).2
  obtain ⟨_, _, _, ds, as, _, _, _, _, _, he, _, _, hlen, _⟩ := emitXs_inv h
  have he' := emitAllL_spec (show emitAllL ds 0 _ as _ = some o from he)
  have hD : ∀ j, j < as.length → ∃ di ty v nat b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
      emitDef ds nat di b = some (ty, v) := by
    intro j hj
    obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := he'.2 j hj
    exact ⟨di, ty, v, nat, b, by simpa using e1, e2, e3⟩
  have hdf : ∀ (di : DefI) (ty v : X) (j : Nat), o[j]? = some (nameS di.name, ty, v) → DotFree (nameS di.name) := by
    intro di ty v j hj
    exact dotFree_of_reserved (hres _ (List.mem_of_getElem? hj))
  have hc : ∀ c ∈ emitConsts, srcOk (renDom o) c = true := by
    intro c hc
    unfold srcOk
    split
    · rename_i hcon
      have hm := List.contains_iff_mem.mp hcon
      simp only [renDom, List.mem_filter, List.mem_map] at hm
      obtain ⟨⟨e, he, rfl⟩, -⟩ := hm
      simpa using dotFree_of_reserved (hres e he)
    · exact nmOk_emitConsts c hc
  intro e hm
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  have hjo := he'.1
  obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hD j (by omega)
  rw [List.getElem?_eq_getElem hj, hje] at e2
  cases e2
  have hd : ∀ d ∈ ds, srcOk (renDom o) (nameS d.name) = true := by
    intro d hd
    obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
    obtain ⟨di', ty', v', nat', b', f1, f2, f3⟩ := hD k (by omega)
    rw [List.getElem?_eq_getElem hk, hkd] at f1
    cases f1
    exact srcOk_dotFree _ (hdf d ty' v' k f2)
  have hs : srcOk (renDom o) (nameS di.name) = true :=
    srcOk_dotFree _ (hdf di ty v j (by rw [List.getElem?_eq_getElem hj, hje]))
  obtain ⟨h1, h2⟩ := emitDef_allC hc hd hs e3
  exact ⟨allC_renX _ _ h1, allC_renX _ _ h2⟩

/-! ## (B): the self-call form of an emitted loop body -/

theorem selfOk_free (nS : String) : ∀ (x : X) (d : Nat), allC (fun c => c != nS) x = true → selfOk nS x d = true
  | .bv _, _, _ | .nat _, _, _ => rfl
  | .c n _, _, h => h
  | .app f a, d, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp [selfOk, selfOk_free nS f d h.1, selfOk_free nS a d h.2]
  | .lam t b, d, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp [selfOk, selfOk_free nS t d h.1, selfOk_free nS b (d+1) h.2]
  | .pi t b, d, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp [selfOk, selfOk_free nS t d h.1, selfOk_free nS b (d+1) h.2]
  | .lt _ t v b, d, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp [selfOk, selfOk_free nS t d h.1.1, selfOk_free nS v d h.1.2, selfOk_free nS b (d+1) h.2]

theorem sk_apps {nS : String} {d : Nat} {f : X} {xs : List X} (hf : selfOk nS f d = true)
    (hx : ∀ x ∈ xs, selfOk nS x d = true) : selfOk nS (ExprSpec.apps f xs) d = true := selfOk_apps nS d xs f hf hx

/-- instantiating a (unused) head binder keeps the self-call form -/
theorem selfOk_inst (nS : String) : ∀ (c : X) (k e : Nat), k < e → selfOk nS c e = true →
    selfOk nS (X.inst (.bv 0) k c) (e - 1) = true
  | .bv i, k, e, _, _ => by
    unfold X.inst; split
    · simp [X.lift, selfOk]
    · rfl
  | .nat _, _, _, _, _ => rfl
  | .c _ _, _, _, _, h => h
  | .app f a, k, e, hk, h => by
    by_cases hs : Gen.isSelf (some (nS, 0, 0)) e f a = true
    · rcases f with _ | ⟨n', ls⟩ | _ | _ | _ | _ | _ <;> rcases a with _ | _ | _ | _ | _ | _ | _ <;>
        first | (simp [Gen.isSelf] at hs; done) | skip
      rename_i j
      cases ls with
      | cons _ _ => simp [Gen.isSelf] at hs
      | nil =>
        simp only [Gen.isSelf, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hne : ¬ e = k := by omega
        have h2 : ¬ e < k := by omega
        simp [X.inst, selfOk, Gen.isSelf, hne, h2]
    · simp only [selfOk, hs, Bool.false_or, Bool.and_eq_true, Bool.false_eq_true] at h
      simp only [X.inst, selfOk, Bool.and_eq_true]
      have := selfOk_inst nS f k e hk h.1
      have := selfOk_inst nS a k e hk h.2
      simp [*]
  | .lam t b, k, e, hk, h | .pi t b, k, e, hk, h => by
    simp only [selfOk, Bool.and_eq_true] at h
    simp only [X.inst, selfOk, Bool.and_eq_true]
    have h2 := selfOk_inst nS b (k+1) (e+1) (by omega) h.2
    simp only [Nat.add_sub_cancel] at h2
    refine ⟨selfOk_inst nS t k e hk h.1, ?_⟩
    have : e - 1 + 1 = e := by omega
    rw [this]; exact h2
  | .lt _ t v b, k, e, hk, h => by
    simp only [selfOk, Bool.and_eq_true] at h
    simp only [X.inst, selfOk, Bool.and_eq_true]
    have h2 := selfOk_inst nS b (k+1) (e+1) (by omega) h.2
    simp only [Nat.add_sub_cancel] at h2
    refine ⟨⟨selfOk_inst nS t k e hk h.1.1, selfOk_inst nS v k e hk h.1.2⟩, ?_⟩
    have : e - 1 + 1 = e := by omega
    rw [this]; exact h2

/-- no `.call` of the body is to a def named like the loop itself -/
def ncall (cx : ExprSpec.Cx) (i : Nat) : Bool :=
  match cx.defs[i]? with
  | none => true
  | some d => nameS d.name != cx.self.1

mutual
def nsc (cx : ExprSpec.Cx) : Na → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => nsc cx a && nsc cx b
  | .ite _ a b t e => nsc cx a && nsc cx b && nsc cx t && nsc cx e
  | .letE _ _ _ v b => nsc cx v && nsc cx b
  | .pair cs => nscL cx cs
  | .call i as => ncall cx i && nscL cx as
  | .prim _ as => nscL cx as
  | .nil _ => true
  | .loop z s => nsc cx z && nsc cx s
  | .cont e => nsc cx e
def nscL (cx : ExprSpec.Cx) : List Na → Bool
  | [] => true
  | a :: as => nsc cx a && nscL cx as
end

/-- the binder context at self-call depth `d`: `d` non-fuel binders pushed over the fuel binder -/
def BsD (bs : Bs) (d : Nat) : Prop :=
  ∃ pushed rest, bs = pushed ++ (0, Ps.fuel) :: rest ∧ (∀ b ∈ pushed, ∃ s, b.2 = Ps.sh s) ∧ pushed.length = d

theorem BsD_cons {bs : Bs} {d : Nat} (h : BsD bs d) (s : Nat) (sh : Sh) : BsD ((s, Ps.sh sh) :: bs) (d + 1) := by
  obtain ⟨pu, re, rfl, hp, rfl⟩ := h
  refine ⟨(s, Ps.sh sh) :: pu, re, rfl, ?_, by simp⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨_, rfl⟩
  · exact hp b hb

theorem findB_fuel {bs : Bs} {d : Nat} (h : BsD bs d) : findB (fun b => b.2 == .fuel) bs = some d := by
  obtain ⟨pu, re, rfl, hp, rfl⟩ := h
  induction pu with
  | nil => simp [findB]
  | cons b pu ih =>
    obtain ⟨s, hs⟩ := hp b List.mem_cons_self
    have := ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb'))
    simp [findB, hs, this]

theorem selfOk_dropHead (nS : String) : ∀ (y : X) (e : Nat), selfOk nS y e = true → selfOk nS y.dropHead e = true
  | .lt nd t v c, e, h => by
    unfold X.dropHead
    split
    · exact h
    · simp only [selfOk, Bool.and_eq_true] at h
      have := selfOk_inst nS _ 0 (e + 1) (by omega) (selfOk_dropHead nS c (e + 1) h.2)
      simpa using this
  | .bv _, _, h | .c _ _, _, h | .nat _, _, h | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simpa [X.dropHead] using h

section selfInd
variable {nS : String} (hN : ∀ c ∈ emitConsts, (c != nS) = true)
include hN

theorem sk_U (d : Nat) : selfOk nS U d = true := selfOk_free nS _ _ (allC_U (P := fun c => c != nS) hN)
theorem sk_shTy (s : Sh) (d : Nat) : selfOk nS (shTy s) d = true :=
  selfOk_free nS _ _ (allC_shTy (P := fun c => c != nS) hN s)
theorem sk_lit (s : Sh) (n d : Nat) : selfOk nS (lit s n) d = true :=
  selfOk_free nS _ _ (allC_lit (P := fun c => c != nS) hN s n)

theorem sk_binX (op : Nat) {a b : X} {d : Nat} (ha : selfOk nS a d = true) (hb : selfOk nS b d = true) :
    selfOk nS (binX op a b) d = true := by
  have hU := sk_U hN d
  have hh_ite : ("ite" != nS) = true := hN "ite" (by decide)
  have hh_Eq : ("Eq" != nS) = true := hN "Eq" (by decide)
  have hh_Bool : ("Bool" != nS) = true := hN "Bool" (by decide)
  have hh_Bool_true : ("Bool.true" != nS) = true := hN "Bool.true" (by decide)
  have hh_BEq_beq : ("BEq.beq" != nS) = true := hN "BEq.beq" (by decide)
  have hh_instBEqOfDecidableEq : ("instBEqOfDecidableEq" != nS) = true := hN "instBEqOfDecidableEq" (by decide)
  have hh_instDecidableEqNat : ("instDecidableEqNat" != nS) = true := hN "instDecidableEqNat" (by decide)
  have hh_instDecidableEqUInt64 : ("instDecidableEqUInt64" != nS) = true := hN "instDecidableEqUInt64" (by decide)
  have hh_instDecidableEqBool : ("instDecidableEqBool" != nS) = true := hN "instDecidableEqBool" (by decide)
  have hh_LT_lt : ("LT.lt" != nS) = true := hN "LT.lt" (by decide)
  have hh_instLTNat : ("instLTNat" != nS) = true := hN "instLTNat" (by decide)
  have hh_instLTUInt64 : ("instLTUInt64" != nS) = true := hN "instLTUInt64" (by decide)
  have hh_Nat_decLt : ("Nat.decLt" != nS) = true := hN "Nat.decLt" (by decide)
  have hh_UInt64_decLt : ("UInt64.decLt" != nS) = true := hN "UInt64.decLt" (by decide)
  have hh_HAdd_hAdd : ("HAdd.hAdd" != nS) = true := hN "HAdd.hAdd" (by decide)
  have hh_instHAdd : ("instHAdd" != nS) = true := hN "instHAdd" (by decide)
  have hh_instAddUInt64 : ("instAddUInt64" != nS) = true := hN "instAddUInt64" (by decide)
  have hh_HSub_hSub : ("HSub.hSub" != nS) = true := hN "HSub.hSub" (by decide)
  have hh_instHSub : ("instHSub" != nS) = true := hN "instHSub" (by decide)
  have hh_instSubUInt64 : ("instSubUInt64" != nS) = true := hN "instSubUInt64" (by decide)
  have hh_HMul_hMul : ("HMul.hMul" != nS) = true := hN "HMul.hMul" (by decide)
  have hh_instHMul : ("instHMul" != nS) = true := hN "instHMul" (by decide)
  have hh_instMulUInt64 : ("instMulUInt64" != nS) = true := hN "instMulUInt64" (by decide)
  have hh_HAnd_hAnd : ("HAnd.hAnd" != nS) = true := hN "HAnd.hAnd" (by decide)
  have hh_instHAndOfAndOp : ("instHAndOfAndOp" != nS) = true := hN "instHAndOfAndOp" (by decide)
  have hh_instAndOpUInt64 : ("instAndOpUInt64" != nS) = true := hN "instAndOpUInt64" (by decide)
  have hh_HOr_hOr : ("HOr.hOr" != nS) = true := hN "HOr.hOr" (by decide)
  have hh_instHOrOfOrOp : ("instHOrOfOrOp" != nS) = true := hN "instHOrOfOrOp" (by decide)
  have hh_instOrOpUInt64 : ("instOrOpUInt64" != nS) = true := hN "instOrOpUInt64" (by decide)
  have hh_HShiftLeft_hShiftLeft : ("HShiftLeft.hShiftLeft" != nS) = true := hN "HShiftLeft.hShiftLeft" (by decide)
  have hh_instHShiftLeftOfShiftLeft : ("instHShiftLeftOfShiftLeft" != nS) = true := hN "instHShiftLeftOfShiftLeft" (by decide)
  have hh_instShiftLeftUInt64 : ("instShiftLeftUInt64" != nS) = true := hN "instShiftLeftUInt64" (by decide)
  have hh_HShiftRight_hShiftRight : ("HShiftRight.hShiftRight" != nS) = true := hN "HShiftRight.hShiftRight" (by decide)
  have hh_instHShiftRightOfShiftRight : ("instHShiftRightOfShiftRight" != nS) = true := hN "instHShiftRightOfShiftRight" (by decide)
  have hh_instShiftRightUInt64 : ("instShiftRightUInt64" != nS) = true := hN "instShiftRightUInt64" (by decide)
  have hh_Prod_casesOn : ("Prod.casesOn" != nS) = true := hN "Prod.casesOn" (by decide)
  have hh_Prod_mk : ("Prod.mk" != nS) = true := hN "Prod.mk" (by decide)
  have hh_List_nil : ("List.nil" != nS) = true := hN "List.nil" (by decide)
  have hh_bnew : ("bnew" != nS) = true := hN "bnew" (by decide)
  have hh_Nat_casesOn : ("Nat.casesOn" != nS) = true := hN "Nat.casesOn" (by decide)
  have hh_len_ : ("len'" != nS) = true := hN "len'" (by decide)
  have hh_rd : ("rd" != nS) = true := hN "rd" (by decide)
  have hh_len : ("len" != nS) = true := hN "len" (by decide)
  have hh_put : ("put" != nS) = true := hN "put" (by decide)
  have hh_bsize : ("bsize" != nS) = true := hN "bsize" (by decide)
  have hh_bget : ("bget" != nS) = true := hN "bget" (by decide)
  have hh_bset : ("bset" != nS) = true := hN "bset" (by decide)
  have hh_bpush : ("bpush" != nS) = true := hN "bpush" (by decide)
  have hh_UInt8 : ("UInt8" != nS) = true := hN "UInt8" (by decide)
  have hh_List : ("List" != nS) = true := hN "List" (by decide)
  have hh_Nat : ("Nat" != nS) = true := hN "Nat" (by decide)
  have hh_Buf : ("Buf" != nS) = true := hN "Buf" (by decide)
  have hh_Prod : ("Prod" != nS) = true := hN "Prod" (by decide)
  have hh_UInt64 : ("UInt64" != nS) = true := hN "UInt64" (by decide)
  have hh_OfNat_ofNat : ("OfNat.ofNat" != nS) = true := hN "OfNat.ofNat" (by decide)
  have hh_instOfNatNat : ("instOfNatNat" != nS) = true := hN "instOfNatNat" (by decide)
  have hh_UInt64_instOfNat : ("UInt64.instOfNat" != nS) = true := hN "UInt64.instOfNat" (by decide)
  rcases op with _|_|_|_|_|_|_|op <;> simp [binX, ExprSpec.apps, selfOk, hU, ha, hb, Gen.isSelf, *]

theorem sk_iteX (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} {d : Nat} (ha : selfOk nS a d = true)
    (hb : selfOk nS b d = true) (ht : selfOk nS t d = true) (he : selfOk nS e d = true) :
    selfOk nS (iteX r n cmp a b t e) d = true := by
  have hU := sk_U hN d
  have hr := sk_shTy hN r d
  have h1 := selfOk_dropHead nS a d ha; have h2 := selfOk_dropHead nS b d hb
  have hh_ite : ("ite" != nS) = true := hN "ite" (by decide)
  have hh_Eq : ("Eq" != nS) = true := hN "Eq" (by decide)
  have hh_Bool : ("Bool" != nS) = true := hN "Bool" (by decide)
  have hh_Bool_true : ("Bool.true" != nS) = true := hN "Bool.true" (by decide)
  have hh_BEq_beq : ("BEq.beq" != nS) = true := hN "BEq.beq" (by decide)
  have hh_instBEqOfDecidableEq : ("instBEqOfDecidableEq" != nS) = true := hN "instBEqOfDecidableEq" (by decide)
  have hh_instDecidableEqNat : ("instDecidableEqNat" != nS) = true := hN "instDecidableEqNat" (by decide)
  have hh_instDecidableEqUInt64 : ("instDecidableEqUInt64" != nS) = true := hN "instDecidableEqUInt64" (by decide)
  have hh_instDecidableEqBool : ("instDecidableEqBool" != nS) = true := hN "instDecidableEqBool" (by decide)
  have hh_LT_lt : ("LT.lt" != nS) = true := hN "LT.lt" (by decide)
  have hh_instLTNat : ("instLTNat" != nS) = true := hN "instLTNat" (by decide)
  have hh_instLTUInt64 : ("instLTUInt64" != nS) = true := hN "instLTUInt64" (by decide)
  have hh_Nat_decLt : ("Nat.decLt" != nS) = true := hN "Nat.decLt" (by decide)
  have hh_UInt64_decLt : ("UInt64.decLt" != nS) = true := hN "UInt64.decLt" (by decide)
  have hh_HAdd_hAdd : ("HAdd.hAdd" != nS) = true := hN "HAdd.hAdd" (by decide)
  have hh_instHAdd : ("instHAdd" != nS) = true := hN "instHAdd" (by decide)
  have hh_instAddUInt64 : ("instAddUInt64" != nS) = true := hN "instAddUInt64" (by decide)
  have hh_HSub_hSub : ("HSub.hSub" != nS) = true := hN "HSub.hSub" (by decide)
  have hh_instHSub : ("instHSub" != nS) = true := hN "instHSub" (by decide)
  have hh_instSubUInt64 : ("instSubUInt64" != nS) = true := hN "instSubUInt64" (by decide)
  have hh_HMul_hMul : ("HMul.hMul" != nS) = true := hN "HMul.hMul" (by decide)
  have hh_instHMul : ("instHMul" != nS) = true := hN "instHMul" (by decide)
  have hh_instMulUInt64 : ("instMulUInt64" != nS) = true := hN "instMulUInt64" (by decide)
  have hh_HAnd_hAnd : ("HAnd.hAnd" != nS) = true := hN "HAnd.hAnd" (by decide)
  have hh_instHAndOfAndOp : ("instHAndOfAndOp" != nS) = true := hN "instHAndOfAndOp" (by decide)
  have hh_instAndOpUInt64 : ("instAndOpUInt64" != nS) = true := hN "instAndOpUInt64" (by decide)
  have hh_HOr_hOr : ("HOr.hOr" != nS) = true := hN "HOr.hOr" (by decide)
  have hh_instHOrOfOrOp : ("instHOrOfOrOp" != nS) = true := hN "instHOrOfOrOp" (by decide)
  have hh_instOrOpUInt64 : ("instOrOpUInt64" != nS) = true := hN "instOrOpUInt64" (by decide)
  have hh_HShiftLeft_hShiftLeft : ("HShiftLeft.hShiftLeft" != nS) = true := hN "HShiftLeft.hShiftLeft" (by decide)
  have hh_instHShiftLeftOfShiftLeft : ("instHShiftLeftOfShiftLeft" != nS) = true := hN "instHShiftLeftOfShiftLeft" (by decide)
  have hh_instShiftLeftUInt64 : ("instShiftLeftUInt64" != nS) = true := hN "instShiftLeftUInt64" (by decide)
  have hh_HShiftRight_hShiftRight : ("HShiftRight.hShiftRight" != nS) = true := hN "HShiftRight.hShiftRight" (by decide)
  have hh_instHShiftRightOfShiftRight : ("instHShiftRightOfShiftRight" != nS) = true := hN "instHShiftRightOfShiftRight" (by decide)
  have hh_instShiftRightUInt64 : ("instShiftRightUInt64" != nS) = true := hN "instShiftRightUInt64" (by decide)
  have hh_Prod_casesOn : ("Prod.casesOn" != nS) = true := hN "Prod.casesOn" (by decide)
  have hh_Prod_mk : ("Prod.mk" != nS) = true := hN "Prod.mk" (by decide)
  have hh_List_nil : ("List.nil" != nS) = true := hN "List.nil" (by decide)
  have hh_bnew : ("bnew" != nS) = true := hN "bnew" (by decide)
  have hh_Nat_casesOn : ("Nat.casesOn" != nS) = true := hN "Nat.casesOn" (by decide)
  have hh_len_ : ("len'" != nS) = true := hN "len'" (by decide)
  have hh_rd : ("rd" != nS) = true := hN "rd" (by decide)
  have hh_len : ("len" != nS) = true := hN "len" (by decide)
  have hh_put : ("put" != nS) = true := hN "put" (by decide)
  have hh_bsize : ("bsize" != nS) = true := hN "bsize" (by decide)
  have hh_bget : ("bget" != nS) = true := hN "bget" (by decide)
  have hh_bset : ("bset" != nS) = true := hN "bset" (by decide)
  have hh_bpush : ("bpush" != nS) = true := hN "bpush" (by decide)
  have hh_UInt8 : ("UInt8" != nS) = true := hN "UInt8" (by decide)
  have hh_List : ("List" != nS) = true := hN "List" (by decide)
  have hh_Nat : ("Nat" != nS) = true := hN "Nat" (by decide)
  have hh_Buf : ("Buf" != nS) = true := hN "Buf" (by decide)
  have hh_Prod : ("Prod" != nS) = true := hN "Prod" (by decide)
  have hh_UInt64 : ("UInt64" != nS) = true := hN "UInt64" (by decide)
  have hh_OfNat_ofNat : ("OfNat.ofNat" != nS) = true := hN "OfNat.ofNat" (by decide)
  have hh_instOfNatNat : ("instOfNatNat" != nS) = true := hN "instOfNatNat" (by decide)
  have hh_UInt64_instOfNat : ("UInt64.instOfNat" != nS) = true := hN "UInt64.instOfNat" (by decide)
  unfold iteX
  by_cases hcm : cmp = 1 <;> cases n <;>
    simp [hcm, ExprSpec.apps, selfOk, hU, hr, ha, hb, ht, he, h1, h2, Gen.isSelf, *]
end selfInd
