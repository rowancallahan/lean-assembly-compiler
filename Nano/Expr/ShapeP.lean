/- Nano/Expr/ShapeP: **the shape of every node the parser builds** (`pExpr_shape`, `pDefs_shape`).

`STy C bs tl nx a ty nx'`: the annotated node `a` (the IR node with its `let` and `[]` forms, ExprSpec.Na) has type `ty` where the binders in scope are `bs`
(slot and kind, innermost first), takes slots from `nx` up to `nx'`, and stands in tail position if `tl`.  `C`: the defs that can be called, the loop
being defined and its result.  One constructor per grammar clause that builds a node; what the parser checks is a premise.  A plain number has type `lit`: which
numbers are Nat is the number rule's business (NumSpec).

Used by EmitSome (a parsed program that passes the number rule has a Lean term).  Also meant for later work on structs and Nat, which needs the same facts. -/
import Nano.Expr.ExprSpec
import Nano.Parser.SelfOKP
namespace ExprSpec
open ParSpec

structure SC where
  defs : List DefI
  self : Option (List Nat × List Ps)
  res : Sh

/-- the state of a CONTINUE: a tuple, or the single value itself -/
def mkFlatA : List Na → Na | [c] => c | cs => .pair cs

def hasInp (bs : Bs) : Prop := ∃ i, findB (fun b => b.2 == .inp) bs = some i
/-- the counter of the loop is in scope, at slot 0 -/
def hasFuel (bs : Bs) : Prop := ∃ i b, findB (fun b => b.2 == .fuel) bs = some i ∧ bs[i]? = some b ∧ b.1 = 0

mutual
inductive STy (C : SC) : Bs → Bool → Nat → Na → Ty → Nat → Prop
  | const {bs tl nx} (v : UInt64) : STy C bs tl nx (.const v) .lit nx
  | loc {bs tl nx s i sh} (h : findSlot s bs = some (i, sh)) : STy C bs tl nx (.loc s sh.width) (.s sh) nx
  | inp {bs tl nx s} (h : hasInp bs) : STy C bs tl nx (.loc s 0) .inp nx
  | bin {bs tl nx op a ta n1 b tb n2} (hop : OpTab.OpOk op) (ha : STy C bs false nx a ta n1) (hua : isU ta = true)
      (hb : STy C bs false n1 b tb n2) (hub : isU tb = true) : STy C bs tl nx (.bin op a b) (.s .uw) n2
  | ite {bs tl nx c a ta n1 b tb n2 t tt n3 e te n4 ty} (hc : CmpTab.CmpOk c) (ha : STy C bs false nx a ta n1) (hua : isU ta = true)
      (hb : STy C bs false n1 b tb n2) (hub : isU tb = true) (ht : STy C bs tl n2 t tt n3) (he : STy C bs tl n3 e te n4)
      (hj : tt.join te = some ty) : STy C bs tl nx (.ite c a b t e) ty n4
  | letE {bs tl nx v tv n1 s b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyShape tv = some s)
      (hb : STy C ((n1, .sh s) :: bs) tl (n1 + s.width) b tb n2) (hi : tb ≠ .inp) : STy C bs tl nx (.letE false n1 s.width v b) tb n2
  | letP {bs tl nx v tv n1 l r b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyShape tv = some (.p l r))
      (hb : STy C ((n1 + l.width, .sh r) :: (n1, .sh l) :: bs) tl (n1 + l.width + r.width) b tb n2) (hi : tb ≠ .inp) :
      STy C bs tl nx (.letE true n1 (l.width + r.width) v b) tb n2
  | pair {bs tl nx a ta n1 sa b tb n2 sb} (ha : STy C bs false nx a ta n1) (hsa : tyShape ta = some sa)
      (hb : STy C bs false n1 b tb n2) (hsb : tyShape tb = some sb) : STy C bs tl nx (.pair [a, b]) (.s (.p sa sb)) n2
  | call {bs tl nx i d as n1} (hd : C.defs[i]? = some d) (ha : SArgs C bs nx d.params as n1) : STy C bs tl nx (.call i as) (.s d.res) n1
  /-- a self-call that is no tail call -/
  | self {bs tl nx sn sps as n1} (hs : C.self = some (sn, sps)) (hf : hasFuel bs) (ha : SArgs C bs nx sps as n1) :
      STy C bs tl nx (.call C.defs.length (.loc 0 1 :: as)) (.s C.res) n1
  | prim {bs tl nx t p ps rs as n1} (hp : primSig t = some (p, ps, rs)) (h5 : p ≠ 5) (ha : SArgs C bs nx ps as n1) :
      STy C bs tl nx (.prim p as) (.s rs) n1
  | nil {bs tl nx} (lst : Bool) : STy C bs tl nx (.nil lst) (.s (if lst then .ls else .bf)) nx
  | cont {bs nx sn sps as n1} (hs : C.self = some (sn, sps)) (hf : hasFuel bs) (ha : SArgs C bs nx sps as n1) (hne : as ≠ []) :
      STy C bs true nx (.cont (mkFlatA as)) .bot n1
/-- arguments for the parameters `ps`; the input's are left out -/
inductive SArgs (C : SC) : Bs → Nat → List Ps → List Na → Nat → Prop
  | nil {bs nx} : SArgs C bs nx [] [] nx
  | inp {bs nx ps as n1} (h : hasInp bs) (ha : SArgs C bs nx ps as n1) : SArgs C bs nx (.inp :: ps) as n1
  | cons {bs nx p ps a ta n1 as n2} (hp : p ≠ .inp) (h : STy C bs false nx a ta n1) (hm : tyMatch p ta = true) (ha : SArgs C bs n1 ps as n2) :
      SArgs C bs nx (p :: ps) (a :: as) n2
end

/-! ## the parser's environment and the binder stack -/
theorem width_pos (s : Sh) : 0 < s.width := by
  cases s <;> simp [Sh.width]
  rename_i a b; have := width_pos a; omega

def BindOk (bs : Bs) (s : Nat) : Ps → Prop
  | .sh sh => ∃ i, findSlot s bs = some (i, sh)
  | .inp => hasInp bs
  | .fuel => hasFuel bs

/-- what a name stands for is in the binder stack, and all binders lie below `nx` -/
def EB (cx : ParSpec.Cx) (bs : Bs) (nx : Nat) : Prop :=
  (∀ n s p, findEnv cx.env n = some (s, p) → BindOk bs s p) ∧ ∀ b ∈ bs, b.1 + b.2.width ≤ nx

theorem EB.mono {cx bs nx nx'} (h : EB cx bs nx) (hle : nx ≤ nx') : EB cx bs nx' := ⟨h.1, fun b hb => Nat.le_trans (h.2 b hb) hle⟩

theorem findSlot_mem : ∀ {bs : Bs} {s i sh}, findSlot s bs = some (i, sh) → (s, .sh sh) ∈ bs
  | (s', p) :: bs, s, i, sh, h => by
    cases p with
    | sh sh' =>
      simp only [findSlot] at h
      split at h
      · rename_i e; cases h; subst e; simp
      · obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact List.mem_cons_of_mem _ (findSlot_mem h1)
    | _ => simp only [findSlot] at h; obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact List.mem_cons_of_mem _ (findSlot_mem h1)

/-- a new binder hides none of the old ones (`s1 ≠ s`: slots are never used twice; one loop counter only) -/
theorem BindOk.push {bs : Bs} {s p s1 p1} (h : BindOk bs s p) (hs : ∀ sh, p = .sh sh → s1 ≠ s) (hf : p1 ≠ .fuel) : BindOk ((s1, p1) :: bs) s p := by
  cases p with
  | sh sh =>
    obtain ⟨i, hi⟩ := h
    refine ⟨i + 1, ?_⟩
    cases p1 <;> simp [findSlot, hs sh rfl, hi]
  | inp =>
    obtain ⟨i, hi⟩ := h
    show ∃ _, _
    by_cases h1 : p1 = .inp
    · subst h1; exact ⟨0, by simp [findB]⟩
    · exact ⟨i + 1, by simp [findB, hi, h1]⟩
  | fuel => obtain ⟨i, b, hi, hb, h0⟩ := h; exact ⟨i + 1, b, by simp [findB, hi, hf], by simpa using hb, h0⟩

theorem BindOk.below {bs : Bs} {s sh nx} (h : BindOk bs s (.sh sh)) (hb : ∀ b ∈ bs, b.1 + b.2.width ≤ nx) : s < nx := by
  obtain ⟨i, hi⟩ := h
  have h1 := hb _ (findSlot_mem hi); have := width_pos sh; simp only [Ps.width] at h1; omega

theorem findEnv_cons {x : List Nat} {s p env n} : findEnv ((x, s, p) :: env) n = if x == n then some (s, p) else findEnv env n := by
  unfold findEnv; rw [List.find?_cons]; cases (x == n) <;> simp

theorem EB.push {cx : ParSpec.Cx} {bs nx} (x : List Nat) (sh : Sh) (h : EB cx bs nx) :
    EB { cx with env := (x, nx, .sh sh) :: cx.env } ((nx, .sh sh) :: bs) (nx + sh.width) := by
  refine ⟨fun n s p hn => ?_, fun b hb => ?_⟩
  · simp only [findEnv_cons] at hn
    split at hn
    · cases hn; exact ⟨0, by simp [findSlot]⟩
    · exact (h.1 n s p hn).push (fun sh' e => by subst e; have := (h.1 n s _ hn).below h.2; omega) (by simp)
  · rcases List.mem_cons.1 hb with rfl | hb
    · simp [Ps.width]
    · have := h.2 b hb; omega

/-! ## the side flags -/
abbrev sd (ts : List Tok) : Sd := (sideLets ts, sideNils ts)

theorem op_tag {t op p : Nat} (h : opInfo t = some (op, p)) : t ≠ 2 ∧ t ≠ 30 ∧ t ≠ 43 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases h

theorem sd_k {t : Nat} (r : List Tok) (h2 : t ≠ 2) (h30 : t ≠ 30) (h43 : t ≠ 43) : sd (.k t :: r) = sd r := by
  refine Prod.ext ?_ ?_
  · show sideLets _ = _; rw [sideLets.eq_def]; split <;> simp_all
  · show sideNils _ = _; rw [sideNils.eq_def]; split <;> simp_all
@[simp] theorem sd_id (n : List Nat) (r : List Tok) : sd (.id n :: r) = sd r := by simp [sd, sideLets, sideNils]
@[simp] theorem sd_num (v : Nat) (r : List Tok) : sd (.num v :: r) = sd r := by simp [sd, sideLets, sideNils]

theorem annot_prim {p : Nat} (h : p ≠ 5) (as : List Nd) (st : Sd) :
    annot (.prim p as) st = (annotL as st).map fun x => (.prim p x.1, x.2) := by
  rw [annot.eq_def]; split <;> simp_all; cases annotL _ _ <;> rfl

theorem annot_loc {e : Nd} {st st' : Sd} {s w : Nat} (h : annot e st = some (.loc s w, st')) : st' = st := by
  cases e with
  | loc => simp [annot] at h; exact h.2.symm
  | letE s w v b => obtain ⟨ls, ns⟩ := st; cases ls <;> simp [annot, bind, Option.bind_eq_some_iff] at h
  | prim p as => rw [annot.eq_def] at h; split at h <;> simp_all [bind, Option.bind_eq_some_iff]
  | _ => simp [annot, bind, Option.bind_eq_some_iff] at h

theorem join_ne_inp {a b t : Ty} (h : a.join b = some t) : t ≠ .inp := by
  rintro rfl; unfold Ty.join at h; split at h <;> simp_all

/-- the input as a value is the input's name -/
theorem STy.inp_inv {C bs tl nx a nx'} (h : STy C bs tl nx a .inp nx') : (∃ s, a = .loc s 0) ∧ nx' = nx ∧ hasInp bs := by
  cases h with
  | inp h => exact ⟨⟨_, rfl⟩, rfl, h⟩
  | ite _ _ _ _ _ _ _ hj => exact absurd rfl (join_ne_inp hj)
  | letE _ _ _ hi => exact absurd rfl hi
  | letP _ _ _ hi => exact absurd rfl hi

theorem tyShape_hasN {t : Ty} {s : Sh} (h : tyShape t = some s) : tyShape (.s s) = some s := by
  cases t with
  | s s' => simp only [tyShape] at h; split at h <;> cases h; rename_i hn; simp [tyShape, hn]
  | lit => cases h; rfl
  | _ => cases h
theorem tyShape_pair {a b : Sh} {ta tb : Ty} (ha : tyShape ta = some a) (hb : tyShape tb = some b) : tyShape (.s (.p a b)) = some (.p a b) := by
  have h1 := tyShape_hasN ha; have h2 := tyShape_hasN hb
  simp only [tyShape] at h1 h2 ⊢
  cases h3 : a.hasN <;> cases h4 : b.hasN <;> simp_all [Sh.hasN]

def scOf (cx : ParSpec.Cx) : SC := ⟨cx.defs, cx.self, cx.sres⟩

/-- `e`, parsed from `ts` to `r`, has an annotation and its shape; `tl' `: a node that is no tail call may stand in tail position -/
def ShE (cx : ParSpec.Cx) (tl : Bool) (ts : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r : List Tok) (nx' : Nat) : Prop :=
  ∀ bs, EB cx bs nx → ∃ a, annot e (sd ts) = some (a, sd r) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' nx a ty nx'

theorem mkFlat_annot : ∀ (cs : List Nd) (st : Sd) (as : List Na) (st' : Sd), annotL cs st = some (as, st') → cs ≠ [] →
    annot (mkPairFlat cs) st = some (mkFlatA as, st') ∧ as ≠ []
  | [], _, _, _, _, h => absurd rfl h
  | [c], st, as, st', h, _ => by
    simp only [annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨a, s1⟩, h1, ⟨as1, s2⟩, h2, h3⟩ := h
    cases h2; cases h3; exact ⟨by simpa [mkPairFlat, mkFlatA] using h1, by simp⟩
  | c :: d :: cs, st, as, st', h, _ => by
    have h' := h
    simp only [annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨a, s1⟩, h1, ⟨as1, s2⟩, ⟨⟨a2, s3⟩, h4, ⟨as2, s4⟩, h5, h6⟩, h3⟩ := h
    cases h6; cases h3
    refine ⟨?_, by simp⟩
    show annot (.pair (c :: d :: cs)) st = _
    simp only [annot, h', bind, Option.bind_some, pure]; rfl

theorem sh_all (f : Nat) :
    (HE (fun _ => ShE) f) ∧ (HB (fun _ cx tl _ ts nx e ty r nx' => ShE cx tl ts nx e ty r nx') f) ∧
    (HL (fun _ cx _ a ta ts nx e ty r nx' => ∀ bs st n0 a0 tl, EB cx bs nx → annot a st = some (a0, sd ts) →
      (∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' n0 a0 ta nx) → (tl = true → ∀ t r0, ts = .k t :: r0 → opInfo t = none) →
      ∃ a1, annot e st = some (a1, sd r) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' n0 a1 ty nx') f) ∧
    (HA (fun _ => ShE) f) ∧ (HC (fun _ cx _ ts nx e ty r nx' => ShE cx false ts nx e ty r nx') f) ∧
    (HG (fun _ cx ps ts nx as r nx' => ∀ bs, EB cx bs nx → ∃ as', annotL (dropInp ps (as.map (·.1))) (sd ts) = some (as', sd r) ∧
      SArgs (scOf cx) bs nx ps as' nx') f) ∧
    (HT (fun _ => ShE) f) ∧
    (HU (fun _ cx ts nx e sh r nx' => ∃ ty, (tyShape ty = some sh) ∧ (ShE cx false ts nx e ty r nx')) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw hs hb hni nw nb bs hE
    obtain ⟨a, h1, h2⟩ := nw bs hE
    obtain ⟨a', h3, h4⟩ := nb _ ((hE.mono (mE hw)).push x s)
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    refine ⟨.letE false nx1 s.width a a', ?_, fun tl' ht => .letE (h2 false (by simp)) hs (h4 tl' ht) hni⟩
    have : sd (.k 2 :: .id x :: .k 9 :: r) = (false :: (sd r).1, (sd r).2) := by simp [sd, sideLets, sideNils]
    simp only [this, annot, bind, h1, h3, Option.bind_some, pure]
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw hs hb hni nw nb bs hE
    obtain ⟨a, h1, h2⟩ := nw bs hE
    obtain ⟨a', h3, h4⟩ := nb _ (((hE.mono (mE hw)).push x l).push y rr)
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    refine ⟨.letE true nx1 (l.width + rr.width) a a', ?_, fun tl' ht => .letP (h2 false (by simp)) hs (h4 tl' ht) hni⟩
    have : sd (.k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) = (true :: (sd r).1, (sd r).2) := by simp [sd, sideLets, sideNils]
    simp only [this, annot, bind, h1, h3, Option.bind_some, pure]
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha hua hc hb hub ht he hj na nb nt ne bs hE
    have hE1 := hE.mono (mB ha); have hE2 := hE1.mono (mB hb); have hE3 := hE2.mono (mE ht)
    obtain ⟨a1, h1, k1⟩ := na bs hE; obtain ⟨a2, h2, k2⟩ := nb bs hE1
    obtain ⟨a3, h3, k3⟩ := nt bs hE2; obtain ⟨a4, h4, k4⟩ := ne bs hE3
    rw [sd_k _ (by omega) (by omega) (by omega)] at h1
    rw [sd_k _ (by decide) (by decide) (by decide)] at h2 h3
    refine ⟨.ite (if c = 23 then 1 else if c = 20 then 2 else 4) a1 a2 a3 a4, ?_,
      fun tl' h => .ite (by (repeat' split) <;> decide) (k1 false (by simp)) hua (k2 false (by simp)) hub (k3 tl' h) (k4 tl' h) hj⟩
    rw [sd_k _ (by decide) (by decide) (by decide)]
    simp only [annot, bind, h1, h2, h3, h4, Option.bind_some, pure]
  case E.bin => intro cx tl ts nx e ty r nx' _ _ h; exact h
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ ha' _ _ na' nl bs hE
    obtain ⟨a1, h1, k1⟩ := na' bs hE
    obtain ⟨a2, h2, k2⟩ := nl bs _ nx a1 false (hE.mono (mA ha')) h1 k1 (by simp)
    exact ⟨a2, h2, fun tl' _ => k2 tl' (by simp)⟩
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr ha hno _ na nl bs hE
    obtain ⟨a1, h1, k1⟩ := na bs hE
    exact nl bs _ nx a1 tl (hE.mono (mA ha)) h1 k1 fun h t r0 he => by simpa using hno t r0 h he
  case L.ret => intro cx minp a ta ts nx bs st n0 a0 tl _ h1 h2 _; exact ⟨a0, h1, h2⟩
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr hop _ hu hb hub _ nb nl bs st n0 a0 tl hE h1 h2 h3
    cases tl with
    | true => have := h3 rfl t r rfl; rw [this] at hop; cases hop
    | false =>
      obtain ⟨t2, t30, t43⟩ := op_tag hop
      rw [sd_k _ t2 t30 t43] at h1
      obtain ⟨b1, h4, h5⟩ := nb bs hE
      exact nl bs st n0 (.bin op a0 b1) false (hE.mono (mB hb)) (by simp only [annot, bind, h1, h4, Option.bind_some, pure])
        (fun tl' _ => .bin (NanoMain.opInfo_rng hop) (h2 false (by simp)) hu (h5 false (by simp)) hub) (by simp)
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp hg ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    by_cases h5 : pid = 5
    · have : t = 43 ∧ ps = [] ∧ rs = .bf := by
        unfold primSig at hp; split at hp <;> simp_all <;> omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      subst h5
      cases h2
      simp only [dropInp, List.zip_nil_left, List.filterMap_nil, annotL, Option.some.injEq, Prod.mk.injEq, true_and] at h1 ⊢
      refine ⟨.nil false, ?_, fun _ _ => .nil false⟩
      have : sd (.k 43 :: r) = ((sd r).1, false :: (sd r).2) := by simp [sd, sideLets, sideNils]
      rw [this]; show some (Na.nil false, sd r) = _; rw [show sd r = sd r1 from Prod.ext h1.1 h1.2]
    · have ht : t ≠ 2 ∧ t ≠ 30 ∧ t ≠ 43 := by refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [primSig] at hp; exact h5 hp.1.symm
      refine ⟨.prim pid as', ?_, fun _ _ => .prim hp h5 h2⟩
      rw [sd_k _ ht.1 ht.2.1 ht.2.2, annot_prim h5, h1]; rfl
  case A.atom => intro cx tl ts nx e ty r nx' _ _ h; exact h
  case A.cont =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ hself _ hfn _ hne ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    obtain ⟨h3, h4⟩ := mkFlat_annot _ _ _ _ h1 hne
    refine ⟨.cont (mkFlatA as'), ?_, fun tl' h => by rw [h rfl]; exact .cont hself (hE.1 _ _ _ hfn) h2 h4⟩
    simp only [sd_id, annot, bind, h3, Option.bind_some, pure]
  case A.self =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ hself _ hfn _ ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    refine ⟨.call cx.defs.length (.loc 0 1 :: as'), ?_, fun _ _ => .self (C := scOf cx) hself (hE.1 _ _ _ hfn) h2⟩
    simp only [sd_id, annot, annotL, bind, h1, Option.bind_some, pure]
  case A.call =>
    intro cx tl n r nx e ty r' nx' _ _ _ h bs hE
    obtain ⟨a, h1, h2⟩ := h bs hE
    exact ⟨a, by simpa using h1, fun tl' _ => h2 tl' (by simp)⟩
  case C =>
    intro cx n r nx id d as r1 nx1 hd _ ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    exact ⟨.call id as', by simp only [annot, bind, h1, Option.bind_some, pure], fun _ _ => .call (NanoMain.findDef_get hd) h2⟩
  case G.nil => intro cx ts nx bs _; exact ⟨[], rfl, .nil⟩
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 ha hm _ na ng bs hE
    obtain ⟨a', h1, h2⟩ := na bs hE
    obtain ⟨as', h3, h4⟩ := ng bs (hE.mono (mT ha))
    by_cases hp : p = .inp
    · subst hp
      have : ta = .inp := by cases ta <;> simp_all [tyMatch]
      subst this
      obtain ⟨⟨s, rfl⟩, rfl, hi⟩ := (h2 false (by simp)).inp_inv
      have e := annot_loc h1
      refine ⟨as', ?_, .inp hi h4⟩
      rw [← e, ← h3]; simp [dropInp]
    · refine ⟨a' :: as', ?_, .cons hp (h2 false (by simp)) hm h4⟩
      have : dropInp (p :: ps) (((a, ta) :: as).map (·.1)) = a :: dropInp ps (as.map (·.1)) := by
        cases p <;> simp_all [dropInp]
      rw [this]; simp only [annotL, bind, h1, h3, Option.bind_some, pure]
  case T.num => intro cx tl k r nx bs _; exact ⟨.const (UInt64.ofNat k), by simp [annot], fun _ _ => .const _⟩
  case T.lnil =>
    intro cx tl r nx bs _
    exact ⟨.nil true, by simp [sd, sideLets, sideNils, annot], fun _ _ => .nil true⟩
  case T.bnew =>
    intro cx tl r nx bs _
    exact ⟨.nil false, by simp [sd, sideLets, sideNils, annot], fun _ _ => .nil false⟩
  case T.var =>
    intro cx tl n r nx slot s hn bs hE
    obtain ⟨i, hi⟩ := hE.1 _ _ _ hn
    exact ⟨.loc slot s.width, by simp [annot], fun _ _ => .loc hi⟩
  case T.inp => intro cx tl n r nx slot hn bs hE; exact ⟨.loc slot 0, by simp [annot], fun _ _ => .inp (hE.1 _ _ _ hn)⟩
  case T.const =>
    intro cx tl n r nx id d _ hd hp bs hE
    refine ⟨.call id [], by simp [annot, annotL], fun _ _ => .call (NanoMain.findDef_get hd) ?_⟩
    rw [List.isEmpty_iff.1 hp]; exact .nil
  case T.paren =>
    intro cx tl r nx e t r2 nx1 _ h bs hE
    obtain ⟨a, h1, h2⟩ := h bs hE
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    exact ⟨a, by rw [sd_k _ (by decide) (by decide) (by decide)]; exact h1, h2⟩
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ he1 hs _ _ n1 ⟨t2, hs2, n2⟩ bs hE
    obtain ⟨a, h1, h2⟩ := n1 bs hE
    obtain ⟨b, h3, h4⟩ := n2 bs (hE.mono (mE he1))
    refine ⟨.pair [a, b], ?_, fun _ _ => .pair (h2 false (by simp)) hs (h4 false (by simp)) hs2⟩
    rw [sd_k _ (by decide) (by decide) (by decide)]
    simp only [annot, annotL, bind, h1, h3, Option.bind_some, pure]
  case U.last =>
    intro cx r nx e t r2 nx1 s _ hs n1
    refine ⟨t, hs, fun bs hE => ?_⟩
    obtain ⟨a, h1, h2⟩ := n1 bs hE
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    exact ⟨a, by rw [sd_k _ (by decide) (by decide) (by decide)]; exact h1, h2⟩
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 he hs _ n1 ⟨t2, hs2, n2⟩
    refine ⟨_, tyShape_pair hs hs2, fun bs hE => ?_⟩
    obtain ⟨a, h1, h2⟩ := n1 bs hE
    obtain ⟨b, h3, h4⟩ := n2 bs (hE.mono (mE he))
    refine ⟨.pair [a, b], ?_, fun _ _ => .pair (h2 false (by simp)) hs (h4 false (by simp)) hs2⟩
    rw [sd_k _ (by decide) (by decide) (by decide)]
    simp only [annot, annotL, bind, h1, h3, Option.bind_some, pure]

/-- **every expression the parser accepts has its annotation and its shape** -/
theorem pExpr_shape {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : ShE cx tl ts nx e ty r nx' :=
  (sh_all f).1 _ _ _ _ _ _ _ _ h

/-! ## the header of a def holds no flags -/
theorem pTy_sd : ∀ (f : Nat), (∀ ts t r, pTyAtom f ts = some (t, r) → sd ts = sd r) ∧ (∀ ts t r, pTy f ts = some (t, r) → sd ts = sd r)
  | 0 => by constructor <;> intro ts t r h <;> simp [pTyAtom, pTy] at h
  | f + 1 => by
    obtain ⟨ia, it⟩ := pTy_sd f
    constructor
    · intro ts t r h
      unfold pTyAtom at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact sd_k _ (by decide) (by decide) (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact sd_k _ (by decide) (by decide) (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact sd_k _ (by decide) (by decide) (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rw [sd_k _ (by decide) (by decide) (by decide), sd_k _ (by decide) (by decide) (by decide)]
      · rename_i hf; cases hf
        obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rw [sd_k _ (by decide) (by decide) (by decide), it _ _ _ h1, sd_k _ (by decide) (by decide) (by decide)]
        · cases h
      · cases h
    · intro ts t r h
      simp only [pTy] at h
      obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rw [ia _ _ _ h1, sd_k _ (by decide) (by decide) (by decide), it _ _ _ h2]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ia _ _ _ h1

theorem pArrows_sd : ∀ (f : Nat) (ts : List Tok) l r, pArrows f ts = some (l, r) → sd ts = sd r
  | 0, _, _, _, h => by simp [pArrows] at h
  | f + 1, ts, l, r, h => by
    simp only [pArrows] at h
    obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      rw [(pTy_sd f).2 _ _ _ h1, sd_k _ (by decide) (by decide) (by decide), pArrows_sd f _ _ _ h2]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact (pTy_sd f).2 _ _ _ h1

theorem armPat_sd (n : Nat) : ∀ (k : Nat) (ts : List Tok) l r, ts.length ≤ k → armPat n ts = some (l, r) → sd ts = sd r
  | 0, [], _, _, _, h => by simp [armPat] at h
  | k + 1, ts, l, r, hk, h => by
    unfold armPat at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact sd_k _ (by decide) (by decide) (by decide)
    · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      rw [sd_k _ (by decide) (by decide) (by decide), sd_id, armPat_sd n k _ _ _ (by simp at hk; omega) h2]
    · cases h

theorem ids_sd : ∀ (ts : List Tok) l r, pBinders.ids ts = some (l, r) → sd ts = sd r
  | .id a :: ts, l, r, h => by
    simp only [pBinders.ids] at h
    obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    rw [sd_id, ids_sd _ _ _ h2]
  | [], _, _, h => by simp [pBinders.ids] at h; rw [h.2]
  | .k _ :: _, _, _, h => by simp [pBinders.ids] at h; rw [h.2]
  | .num _ :: _, _, _, h => by simp [pBinders.ids] at h; rw [h.2]

theorem pBinders_sd : ∀ (f : Nat) (b : Bool) (ts : List Tok) l r, pBinders f b ts = some (l, r) → sd ts = sd r
  | 0, _, _, _, _, h => by simp [pBinders] at h
  | f + 1, b, ts, l, r, h => by
    unfold pBinders at h
    split at h
    · cases h
    · rename_i hf; cases hf
      obtain ⟨⟨ns, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · obtain ⟨⟨t, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · obtain ⟨⟨g, r5⟩, h5, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rw [sd_k _ (by decide) (by decide) (by decide), ids_sd _ _ _ h1, sd_k _ (by decide) (by decide) (by decide), (pTy_sd _).2 _ _ _ h3,
            sd_k _ (by decide) (by decide) (by decide), pBinders_sd f _ _ _ _ h5]
        · obtain ⟨⟨g, r5⟩, h5, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rw [sd_k _ (by decide) (by decide) (by decide), ids_sd _ _ _ h1, sd_k _ (by decide) (by decide) (by decide), (pTy_sd _).2 _ _ _ h3,
            sd_k _ (by decide) (by decide) (by decide), pBinders_sd f _ _ _ _ h5]
        · cases h
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl

/-! ## the parameters as binders -/
theorem binders_keep : ∀ (ps : List Ps) (start : Nat) (bs : Bs) (s : Nat) (p : Ps), BindOk bs s p → (∀ b ∈ bs, b.1 + b.2.width ≤ start) → .fuel ∉ ps →
    BindOk (binders start ps bs) s p
  | [], _, _, _, _, h, _, _ => h
  | q :: ps, start, bs, s, p, h, hb, hf => by
    simp only [List.mem_cons, not_or] at hf
    refine binders_keep ps _ _ _ _ (h.push (fun sh e => by subst e; have := h.below hb; omega) (fun e => hf.1 e.symm)) (fun b hm => ?_) hf.2
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Nat.le_refl _
    · have := hb b hm; omega

theorem binders_ok : ∀ (ps : List Ps) (start : Nat) (bs : Bs) (i : Nat) (h : i < ps.length), (∀ b ∈ bs, b.1 + b.2.width ≤ start) → .fuel ∉ ps →
    BindOk (binders start ps bs) (start + ((ps.take i).flatMap Ps.kinds).length) ps[i]
  | q :: ps, start, bs, 0, _, hb, hf => by
    simp only [List.mem_cons, not_or] at hf
    refine binders_keep ps _ _ _ _ ?_ (fun b hm => ?_) hf.2
    · simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero, List.getElem_cons_zero]
      cases q with
      | inp => exact ⟨0, by simp [findB]⟩
      | sh sh => exact ⟨0, by simp [findSlot]⟩
      | fuel => exact absurd rfl hf.1
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · have := hb b hm; omega
  | q :: ps, start, bs, i + 1, h, hb, hf => by
    simp only [List.mem_cons, not_or] at hf
    have := binders_ok ps (start + q.width) ((start, q) :: bs) i (by simpa using h) (fun b hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · have := hb b hm; omega) hf.2
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Ps.kinds_length, List.getElem_cons_succ, ← Nat.add_assoc] at this ⊢
    exact this

theorem binders_below : ∀ (ps : List Ps) (start : Nat) (bs : Bs), (∀ b ∈ bs, b.1 + b.2.width ≤ start) →
    ∀ b ∈ binders start ps bs, b.1 + b.2.width ≤ start + (ps.flatMap Ps.kinds).length
  | [], _, _, h => by simpa [binders] using h
  | q :: ps, start, bs, h => by
    have := binders_below ps (start + q.width) ((start, q) :: bs) (fun b hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · have := h b hm; omega)
    simpa [binders, Ps.kinds_length, Nat.add_assoc] using this

theorem lay_EB {cx : ParSpec.Cx} {ps : List Ps} {start : Nat} {env} {bs : Bs} (hL : NanoMain.Lay ps start env) (hF : Ps.fuel ∉ ps)
    (hb : ∀ b ∈ bs, b.1 + b.2.width ≤ start) (hcx : cx.env = env.reverse) : EB cx (binders start ps bs) (start + (ps.flatMap Ps.kinds).length) := by
  refine ⟨fun n s p hn => ?_, binders_below ps start bs hb⟩
  have := NanoMain.findEnv_mem hn
  rw [hcx, List.mem_reverse] at this
  obtain ⟨i, hi, h1, h2⟩ := hL _ this
  simp only at h1 h2
  subst h1 h2; exact binders_ok ps start bs i hi hb hF

/-- the counter of a loop's step -/
theorem EB.fuel {cx : ParSpec.Cx} {bs nx} (n : List Nat) (h : EB cx bs nx) (h1 : 1 ≤ nx) (cx' : ParSpec.Cx) (he : cx'.env = (n, 0, .fuel) :: cx.env) :
    EB cx' ((0, .fuel) :: bs) nx := by
  refine ⟨fun m s p hn => ?_, fun b hb => ?_⟩
  · rw [he, findEnv_cons] at hn
    split at hn
    · cases hn; exact ⟨0, _, by simp [findB], rfl, rfl⟩
    · have := h.1 m s p hn
      cases p with
      | sh sh => obtain ⟨i, hi⟩ := this; exact ⟨i + 1, by simp [findSlot, hi]⟩
      | inp => obtain ⟨i, hi⟩ := this; exact ⟨i + 1, by simp [findB, hi]⟩
      | fuel => exact ⟨0, _, by simp [findB], rfl, rfl⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · simpa [Ps.width] using h1
    · exact h.2 b hb

/-! ## defs -/
/-- the annotated body `b` of a def with header `di`; `defs`: the earlier defs -/
inductive DSh (defs : List DefI) (di : DefI) (da : DefA) : Na → Prop
  | plain {b ty} (hk : da.kind = 0) (hF : Ps.fuel ∉ di.params)
      (hb : STy ⟨defs, none, .uw⟩ (binders 0 di.params []) false da.npw b ty da.nslots) (ht : tyOk di.res ty = true) : DSh defs di da b
  | loop {ps z tz n1 s ts x} (hk : da.kind = 1) (hp : di.params = .fuel :: ps) (hF : Ps.fuel ∉ ps)
      (hz : STy ⟨defs, none, .uw⟩ (binders 0 di.params []) false da.npw z tz n1) (htz : tyOk di.res tz = true)
      (hs : STy ⟨defs, some (di.name, ps), di.res⟩ ((0, .fuel) :: binders 0 di.params []) true n1 s ts da.nslots)
      (hts : ts.join (.s di.res) = some (.s x)) : DSh defs di da (.loop z s)

theorem noNt {r : Bool} {ps : List Ps} (h : ¬ (r || ps.any fun p => match p with | .sh s => s.hasN | _ => false) = true) : .sh .nt ∉ ps := by
  intro hm; apply h; rw [Bool.or_eq_true]; exact .inr (List.any_eq_true.2 ⟨_, hm, rfl⟩)

theorem pDef_shape (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) :
    (∃ b, annot da.body (sd ts) = some (b, sd r) ∧ DSh defs di da b) ∧ (di.params.flatMap Ps.kinds).length = da.npw ∧ findDef defs di.name = none ∧
      .sh .nt ∉ di.params := by
  unfold pDef at h
  split at h
  · rename_i name ts0
    split at h
    · cases h
    rename_i hfd
    have hfd : findDef defs name = none := by simpa using hfd
    split at h
    · rename_i r0
      obtain ⟨⟨tys, r1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · rename_i resT revSt hrev
        split at h
        · cases h
        · rename_i hnn
          split at h
          · rename_i r2
            obtain ⟨⟨zn, r3⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h
            simp only at h
            split at h
            · cases h
            · obtain ⟨envZ, hZ, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨⟨z, tz, r4, nx1⟩, hpz, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · rename_i hokz
                split at h
                · rename_i nb r5
                  obtain ⟨⟨sn, r6⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
                  simp only at h
                  split at h
                  · cases h
                  · obtain ⟨envS, hS, h⟩ := Option.bind_eq_some_iff.1 h
                    obtain ⟨⟨sb, ts', r7, nx2⟩, hps, h⟩ := Option.bind_eq_some_iff.1 h
                    simp only at h
                    split at h
                    · rename_i x hj
                      split at h
                      · cases h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      have hF := NanoMain.stateKinds_nf false revSt.reverse
                      generalize stateKinds false revSt.reverse = ps at hZ hS hpz hps hF hnn ⊢
                      simp only [NanoMain.width_sum] at hpz hps ⊢
                      have hb0 : ∀ b ∈ [((0 : Nat), Ps.fuel)], b.1 + b.2.width ≤ 1 := by simp [Ps.width]
                      have eZ := pExpr_shape hpz (binders 1 ps [(0, .fuel)]) (lay_EB (NanoMain.mkEnv_lay 1 ps zn envZ hZ) hF hb0 rfl)
                      have eS := pExpr_shape hps ((0, .fuel) :: binders 1 ps [(0, .fuel)])
                        ((((lay_EB (cx := ⟨defs, envS.reverse, none, .uw⟩) (NanoMain.mkEnv_lay 1 ps sn envS hS) hF hb0 rfl)).mono (mE hpz)).fuel nb
                          (Nat.le_trans (Nat.le_add_right 1 _) (mE hpz)) _ rfl)
                      obtain ⟨az, a1, a2⟩ := eZ
                      obtain ⟨as, a3, a4⟩ := eS
                      refine ⟨⟨.loop az as, ?_, .loop rfl rfl hF (a2 false (by simp)) (by simpa using hokz) (a4 true (by simp)) hj⟩,
                        by simp [Ps.kinds]; omega, hfd, by simpa using noNt hnn⟩
                      have e1 : sd (.k 1 :: .id name :: .k 8 :: .k 35 :: .k 17 :: r0) = sd r3 := by
                        rw [sd_k _ (by decide) (by decide) (by decide), sd_id, sd_k _ (by decide) (by decide) (by decide),
                          sd_k _ (by decide) (by decide) (by decide), sd_k _ (by decide) (by decide) (by decide), pArrows_sd _ _ _ _ ha,
                          sd_k _ (by decide) (by decide) (by decide), sd_num, armPat_sd _ _ _ _ _ (Nat.le_refl _) hz]
                      have e2 : sd (.k 18 :: .id nb :: .k 10 :: .num 1 :: r5) = sd r6 := by
                        rw [sd_k _ (by decide) (by decide) (by decide), sd_id, sd_k _ (by decide) (by decide) (by decide), sd_num,
                          armPat_sd _ _ _ _ _ (Nat.le_refl _) hs]
                      rw [e1]; rw [e2] at a1
                      simp only [annot, bind, a1, a3, Option.bind_some, pure]
                    · cases h
                · cases h
          · cases h
      · cases h
    · obtain ⟨⟨groups, r1⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · rename_i r2
        obtain ⟨⟨resT, r3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i r4
          rcases hbs : bindSlots 0 false groups with ⟨env, ps, npw⟩
          obtain ⟨hlay, hnpw⟩ := NanoMain.bindSlots_lay groups 0 false env ps npw hbs
          have hF : Ps.fuel ∉ ps := by have := NanoMain.bindSlots_nf groups 0 false; rw [hbs] at this; exact this
          simp only [hbs] at h
          split at h
          · cases h
          · rename_i hnn
            obtain ⟨⟨b, tb, r5, nx⟩, hpe, h⟩ := Option.bind_eq_some_iff.1 h
            simp only at h
            split at h
            · cases h
            · rename_i hok
              split at h
              · cases h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              subst hnpw
              obtain ⟨a, a1, a2⟩ := pExpr_shape hpe (binders 0 ps []) (lay_EB hlay hF (by simp) rfl)
              refine ⟨⟨a, ?_, .plain rfl hF (a2 false (by simp)) (by simpa using hok)⟩, by simp, hfd, noNt hnn⟩
              rw [sd_k _ (by decide) (by decide) (by decide), sd_id, pBinders_sd _ _ _ _ _ hb, sd_k _ (by decide) (by decide) (by decide),
                (pTy_sd _).2 _ _ _ ht, sd_k _ (by decide) (by decide) (by decide)]
              exact a1
        · cases h
      · cases h
  · cases h

/-- the defs `as`, from position `i` of the headers `ds`, with their annotated bodies `bs` -/
inductive PSh (ds : List DefI) : Nat → List DefA → Sd → List Na → Prop
  | nil {i} : PSh ds i [] ([], []) []
  | cons {i da as st b st' bs di} (hi : ds[i]? = some di) (hid : da.id = i) (ha : annot da.body st = some (b, st')) (hs : DSh (ds.take i) di da b)
      (hw : (di.params.flatMap Ps.kinds).length = da.npw) (hn : findDef (ds.take i) di.name = none) (hnt : .sh .nt ∉ di.params) (h : PSh ds (i + 1) as st' bs) :
      PSh ds i (da :: as) st (b :: bs)

theorem pDefs_shape (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∃ bs, (∃ nw, ds = defs ++ nw ∧ nw.length = as.length) ∧ PSh ds defs.length as (sd ts) bs
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, h => by
    simp only [pDefs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], ⟨[], by simp⟩, .nil⟩
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨b, h1, h2⟩, h3, h4, h5⟩ := pDef_shape fuel defs _ di da r hd
    have hid := (NanoMain.pDef_ok fuel defs _ di da r hd).2.1
    obtain ⟨bs, ⟨nw, rfl, hl⟩, hP⟩ := pDefs_shape fuel f (defs ++ [di]) r ds' as' hr
    refine ⟨b :: bs, ⟨di :: nw, by simp, by simp [hl]⟩, ?_⟩
    have ht : (defs ++ [di] ++ nw).take defs.length = defs := by rw [List.append_assoc, List.take_left']; rfl
    refine .cons (di := di) (by simp) hid h1 (by rw [ht]; exact h2) h3 (by rw [ht]; exact h4) h5 (by simpa using hP)

end ExprSpec
