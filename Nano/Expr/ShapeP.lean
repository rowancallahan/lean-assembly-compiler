/- Nano/Expr/ShapeP: **the shape of every node the parser builds** (`pExpr_shape`, `pDefs_shape`).

`STy C bs tl nx a ty nx'`: the annotated node `a` (the IR node with its `let` and `[]` forms, ExprSpec.Na) has type `ty` where the binders in scope are `bs`
(slot and kind, innermost first), takes slots from `nx` up to `nx'`, and stands in tail position if `tl`.  `C`: the defs that can be called, the loop
being defined and its result.  One constructor per grammar clause that builds a node; what the parser checks is a premise.  A plain number has type `lit`: a
`let` makes it a Nat (`tyLet`), everywhere else the place decides.

Used by EmitSome (a parsed program that passes the number rule has a Lean term).  Also meant for later work on structs and Nat, which needs the same facts. -/
import Nano.Expr.ExprSpec
import Nano.Expr.SrcOrder
import Nano.Expr.Annot
import Nano.Parser.SelfOKP
import Nano.Expr.NoBig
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

/-- a type of the emitter: a byte is a word there, a number a number -/
def Cl (s : Sh) : Prop := s ≠ .big ∧ s ≠ .b8 ∧ s ≠ .w32 ∧ s ≠ .huge ∧ s ≠ .any
def ClT (t : Ty) : Prop := ∀ s, t = .s s → Cl s

mutual
inductive STy (C : SC) : Bs → Bool → Nat → Na → Ty → Nat → Prop
  | const {bs tl nx} (v : UInt64) : STy C bs tl nx (.const v) .lit nx
  | loc {bs tl nx s i sh} (h : findSlot s bs = some (i, sh)) (hc : Cl sh) : STy C bs tl nx (.loc s sh.width) (.s sh) nx
  | inp {bs tl nx s} (h : hasInp bs) : STy C bs tl nx (.loc s 0) .inp nx
  | bin {bs tl nx op a ta n1 b tb n2} (hop : OpTab.OpOk op) (ha : STy C bs false nx a ta n1) (hua : isU ta = true)
      (hb : STy C bs false n1 b tb n2) (hub : isU tb = true) : STy C bs tl nx (.bin op a b) (.s .uw) n2
  /-- an operator between two Nats -/
  | nat {bs tl nx op a ta n1 b tb n2} (hop : NatOp op) (ha : STy C bs false nx a ta n1) (hb : STy C bs false n1 b tb n2) (hj : ta.join tb = some (.s .nt)) :
      STy C bs tl nx (.nat op a b) (.s .nt) n2
  | ite {bs tl nx c a ta n1 b tb n2 t tt n3 e te n4 ty} (hc : CmpTab.CmpOk c) (ha : STy C bs false nx a ta n1) (hua : isNum ta = true)
      (hb : STy C bs false n1 b tb n2) (hub : (isNum tb && (ta.join tb).isSome) = true) (ht : STy C bs tl n2 t tt n3) (he : STy C bs tl n3 e te n4)
      (hj : tt.join te = some ty) : STy C bs tl nx (.ite c a b t e) ty n4
  | letE {bs tl nx v tv n1 s b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyLet tv = some s)
      (hb : STy C ((n1, .sh s) :: bs) tl (n1 + s.width) b tb n2) (hi : tb ≠ .inp) : STy C bs tl nx (.letE false n1 s.width v b) tb n2
  | letP {bs tl nx v tv n1 l r b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyShape tv = some (.p l r))
      (hb : STy C ((n1 + l.width, .sh r) :: (n1, .sh l) :: bs) tl (n1 + l.width + r.width) b tb n2) (hi : tb ≠ .inp) :
      STy C bs tl nx (.letE true n1 (l.width + r.width) v b) tb n2
  | pair {bs tl nx a ta n1 sa b tb n2 sb} (ha : STy C bs false nx a ta n1) (hsa : tyShape ta = some sa)
      (hb : STy C bs false n1 b tb n2) (hsb : tyShape tb = some sb) : STy C bs tl nx (.pair [a, b]) (.s (.p sa sb)) n2
  | call {bs tl nx i d as n1} (hd : C.defs[i]? = some d) (ha : SArgs C bs nx d.params as n1) (hc : Cl d.res) : STy C bs tl nx (.call i as) (.s d.res) n1
  /-- a self-call that is no tail call -/
  | self {bs tl nx sn sps as n1} (hs : C.self = some (sn, sps)) (hf : hasFuel bs) (ha : SArgs C bs nx sps as n1) (hc : Cl C.res) :
      STy C bs tl nx (.call C.defs.length (.loc 0 1 :: as)) (.s C.res) n1
  | prim {bs tl nx t p ps rs as n1} (hp : primSig t = some (p, ps, rs)) (h5 : p ≠ 5) (ha : SArgs C bs nx ps as n1) :
      STy C bs tl nx (.prim p as) (.s rs) n1
  | blt {bs tl nx t p ps rs as n1} (hp : primSig t = some (p, ps, rs)) (ht : 38 < t ∧ t < 42) (ha : SArgs C bs nx (bltSig t) as n1) :
      STy C bs tl nx (.blt p as) (.s rs) n1
  /-- a conversion between bytes and words: here both are words -/
  | con {bs tl nx h a ta n1} (ha : STy C bs false nx a ta n1) (hu : isU ta = true) : STy C bs tl nx (.con h a) (.s .uw) n1
  | nil {bs tl nx} (lst : Bool) : STy C bs tl nx (.nil lst) (.s (if lst then .ls else .bf)) nx
  | cont {bs nx sn sps as n1} (hs : C.self = some (sn, sps)) (hf : hasFuel bs) (ha : SArgs C bs nx sps as n1) (hne : as ≠ []) :
      STy C bs true nx (.cont (mkFlatA as)) .bot n1
/-- arguments for the parameters `ps`; the input's are left out -/
inductive SArgs (C : SC) : Bs → Nat → List Ps → List Na → Nat → Prop
  | nil {bs nx} : SArgs C bs nx [] [] nx
  | inp {bs nx ps as n1} (h : hasInp bs) (ha : SArgs C bs nx ps as n1) : SArgs C bs nx (.inp :: ps) as n1
  | cons {bs nx p ps a ta n1 as n2} (hp : p ≠ .inp) (h : STy C bs false nx a ta n1) (hm : tyMatch p ta = true) (ha : SArgs C bs n1 ps as n2) (hc : Cl (psSh p)) :
      SArgs C bs nx (p :: ps) (a :: as) n2
end

theorem STy.letE' {C bs tl nx v tv n1 s w b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyLet tv = some s) (hw : s.width = w)
    (hb : STy C ((n1, .sh s) :: bs) tl (n1 + w) b tb n2) (hi : tb ≠ .inp) : STy C bs tl nx (.letE false n1 w v b) tb n2 := by subst hw; exact .letE hv hs hb hi
theorem STy.letP' {C bs tl nx v tv n1 l r w1 w2 b tb n2} (hv : STy C bs false nx v tv n1) (hs : tyShape tv = some (.p l r)) (h1 : l.width = w1) (h2 : r.width = w2)
    (hb : STy C ((n1 + w1, .sh r) :: (n1, .sh l) :: bs) tl (n1 + w1 + w2) b tb n2) (hi : tb ≠ .inp) : STy C bs tl nx (.letE true n1 (w1 + w2) v b) tb n2 := by
  subst h1 h2; exact .letP hv hs hb hi

/-! ## a byte is a word: the shapes, types, headers with `UInt64` for `UInt8` -/
/-- a number from 256 on is a plain number here -/
def wTy : Ty → Ty | .s .big | .s .huge => .lit | .s s => .s (wSh s) | t => t

theorem wSh_width : ∀ s : Sh, (wSh s).width = s.width
  | .uw | .bf | .ls | .nt | .b8 | .big | .w32 | .huge | .any => rfl
  | .p a b => by simp [wSh, Sh.width, wSh_width a, wSh_width b]
theorem wPs_width (p : Ps) : (wPs p).width = p.width := by cases p <;> simp [wPs, Ps.width, wSh_width]
theorem wPs_inp {p : Ps} : wPs p = .inp ↔ p = .inp := by cases p <;> simp [wPs]
theorem wPs_fuel {p : Ps} : wPs p = .fuel ↔ p = .fuel := by cases p <;> simp [wPs]
theorem wSh_cl (s : Sh) : Cl (wSh s) := by cases s <;> simp [wSh, Cl]
theorem wPs_cl (p : Ps) : Cl (psSh (wPs p)) := by cases p <;> first | exact wSh_cl _ | simp [psSh, wPs, Cl]
theorem wTy_s {s : Sh} (h : s ≠ .big ∧ s ≠ .huge) : wTy (.s s) = .s (wSh s) := by cases s <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2
theorem tyShape_w (s : Sh) : tyShape (.s (wSh s)) = some (wSh s) := by cases s <;> rfl

theorem wTy_shape {t : Ty} {s : Sh} (h : tyShape t = some s) : tyShape (wTy t) = some (wSh s) := by
  cases t with
  | s x => cases x <;> cases h <;> rfl
  | lit => cases h; rfl
  | _ => cases h
theorem wTy_let {t : Ty} {s : Sh} (h : tyLet t = some s) : tyLet (wTy t) = some (wSh s) := by
  cases t with
  | s x => cases x <;> cases h <;> rfl
  | lit => cases h; rfl
  | _ => cases h
theorem wTy_isU {t : Ty} (h : isU t = true) : isU (wTy t) = true := by
  cases t with
  | s x => cases x <;> first | rfl | cases h
  | _ => exact h
theorem wTy_isNum {t : Ty} (h : isNum t = true) : isNum (wTy t) = true := by
  cases t with
  | s x => cases x <;> first | rfl | cases h
  | _ => exact h
theorem wTy_inp {t : Ty} : wTy t = .inp ↔ t = .inp := by
  cases t with
  | s x => cases x <;> simp [wTy]
  | _ => simp [wTy]
theorem wTy_self (s : Sh) : (Ty.s (wSh s)).join (.s (wSh s)) = some (.s (wSh s)) := by cases s <;> simp [wSh, Ty.join]
theorem wTy_join {a b t : Ty} (h : a.join b = some t) : (wTy a).join (wTy b) = some (wTy t) := by
  cases a with
  | inp => cases h
  | bot => cases b with
    | inp => cases h
    | s y => cases h; cases y <;> rfl
    | _ => cases h; rfl
  | lit => cases b with
    | inp => cases h
    | s y => cases y <;> cases h <;> rfl
    | _ => cases h; rfl
  | s x => cases b with
    | inp => cases x <;> cases h
    | s y => cases x <;> cases y <;> first | (cases h; done) | (cases h; rfl) | (simp [Ty.join] at h; done) | (simp [Ty.join] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact wTy_self (.p _ _))
    | _ => cases x <;> cases h <;> rfl
theorem wTy_match {p : Ps} {t : Ty} (h : tyMatch p t = true) : tyMatch (wPs p) (wTy t) = true := by
  cases p with
  | inp => cases t with
    | s x => cases h
    | _ => exact h
  | fuel => cases t with
    | s x => cases x <;> first | rfl | cases h
    | _ => exact h
  | sh s => cases t with
    | s x => cases s <;> cases x <;> first | rfl | (cases h; done) | (simp [tyMatch] at h; obtain ⟨rfl, rfl⟩ := h; simp [wPs, wSh, wTy, tyMatch])
    | lit => cases s <;> first | rfl | cases h
    | _ => cases s <;> cases h
theorem wTy_ok {s : Sh} {t : Ty} (h : tyOk s t = true) : tyOk (wSh s) (wTy t) = true := wTy_match (p := .sh s) h

theorem primSig_w {t p : Nat} {ps : List Ps} {rs : Sh} (h : primSig t = some (p, ps, rs)) : ps.map wPs = ps ∧ wSh rs = rs ∧ rs ≠ .big ∧ rs ≠ .huge := by
  unfold primSig at h; split at h <;> cases h <;> decide
theorem bltSig_w (t : Nat) : (bltSig t).map wPs = bltSig t := by unfold bltSig; split <;> rfl
theorem dropInp_w : ∀ (ps : List Ps) (as : List Nd), dropInp (ps.map wPs) as = dropInp ps as
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, a :: as => by have ih := dropInp_w ps as; unfold dropInp at *; cases p <;> simp_all [wPs]
theorem mv_w (j : Nat) (ps : List Ps) : mv j (ps.map wPs) = (mv j ps).map wPs := by cases ps <;> simp [mv, List.map_take, List.map_drop]
theorem kinds_w (s : Sh) : (wSh s).kinds = s.kinds := by
  induction s with
  | p a b iha ihb => simp [wSh, Sh.kinds, iha, ihb]
  | _ => rfl
theorem kindsPs_w (p : Ps) : (wPs p).kinds = p.kinds := by cases p <;> simp [wPs, Ps.kinds, kinds_w]

/-! ## the parser's environment and the binder stack -/
theorem width_pos (s : Sh) : 0 < s.width := by
  cases s <;> simp [Sh.width]
  rename_i a b; have := width_pos a; omega

def BindOk (bs : Bs) (s : Nat) : Ps → Prop
  | .sh sh => ∃ i, findSlot s bs = some (i, sh)
  | .inp => hasInp bs
  | .fuel => s = 0 ∧ hasFuel bs ∧ ∃ i, findSlot 0 bs = some (i, .nt)

/-- what a name stands for is in the binder stack, and all binders lie below `nx`; no `big` (NoBig) -/
def EB (cx : ParSpec.Cx) (bs : Bs) (nx : Nat) : Prop :=
  (∀ n s p, findEnv cx.env n = some (s, p) → BindOk bs s (wPs p)) ∧ (∀ b ∈ bs, b.1 + b.2.width ≤ nx) ∧ NB cx

theorem EB.mono {cx bs nx nx'} (h : EB cx bs nx) (hle : nx ≤ nx') : EB cx bs nx' := ⟨h.1, fun b hb => Nat.le_trans (h.2.1 b hb) hle, h.2.2⟩

theorem findSlot_mem : ∀ {bs : Bs} {s i sh}, findSlot s bs = some (i, sh) → ∃ p, (s, p) ∈ bs ∧ p ≠ .inp ∧ psSh p = sh
  | (s', p) :: bs, s, i, sh, h => by
    have tl : ∀ {j sh}, findSlot s bs = some (j, sh) → ∃ q, (s, q) ∈ (s', p) :: bs ∧ q ≠ .inp ∧ psSh q = sh := fun h1 => by
      obtain ⟨q, h2, h3⟩ := findSlot_mem h1; exact ⟨q, List.mem_cons_of_mem _ h2, h3⟩
    cases p with
    | sh sh' =>
      simp only [findSlot] at h
      split at h
      · rename_i e; cases h; subst e; exact ⟨.sh sh, by simp, by simp, rfl⟩
      · obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact tl h1
    | fuel =>
      simp only [findSlot] at h
      split at h
      · rename_i e; cases h; subst e; exact ⟨.fuel, by simp, by simp, rfl⟩
      · obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact tl h1
    | inp => simp only [findSlot] at h; obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact tl h1

theorem findSlot_push {bs : Bs} {s s1 p1 i sh} (h : findSlot s bs = some (i, sh)) (hs : s1 ≠ s) : findSlot s ((s1, p1) :: bs) = some (i + 1, sh) := by
  cases p1 <;> simp [findSlot, hs, h]

theorem ps_pos {p : Ps} (h : p ≠ .inp) : 0 < p.width := by
  cases p with
  | inp => exact absurd rfl h
  | fuel => exact Nat.one_pos
  | sh s => exact width_pos s

/-- a new binder hides none of the old ones (`s1 ≠ s`: slots are never used twice; one loop counter only) -/
theorem BindOk.push {bs : Bs} {s p s1 p1} (h : BindOk bs s p) (hs : p ≠ .inp → s1 ≠ s) (hf : p1 ≠ .fuel) : BindOk ((s1, p1) :: bs) s p := by
  cases p with
  | sh sh => obtain ⟨i, hi⟩ := h; exact ⟨i + 1, findSlot_push hi (hs (by simp))⟩
  | inp =>
    obtain ⟨i, hi⟩ := h
    show ∃ _, _
    by_cases h1 : p1 = .inp
    · subst h1; exact ⟨0, by simp [findB]⟩
    · exact ⟨i + 1, by simp [findB, hi, h1]⟩
  | fuel =>
    obtain ⟨rfl, ⟨i, b, hi, hb, h0⟩, k, hk⟩ := h
    exact ⟨rfl, ⟨i + 1, b, by simp [findB, hi, hf], by simpa using hb, h0⟩, k + 1, findSlot_push hk (hs (by simp))⟩

theorem BindOk.below {bs : Bs} {s p nx} (h : BindOk bs s p) (hp : p ≠ .inp) (hb : ∀ b ∈ bs, b.1 + b.2.width ≤ nx) : s < nx := by
  obtain ⟨i, sh, hi⟩ : ∃ i sh, findSlot s bs = some (i, sh) := by
    cases p with
    | inp => exact absurd rfl hp
    | sh sh => obtain ⟨i, hi⟩ := h; exact ⟨i, sh, hi⟩
    | fuel => obtain ⟨rfl, -, i, hi⟩ := h; exact ⟨i, .nt, hi⟩
  obtain ⟨q, h1, h2, -⟩ := findSlot_mem hi
  have h3 := hb _ h1; have := ps_pos h2; simp only at h3; omega

theorem findEnv_cons {x : List Nat} {s p env n} : findEnv ((x, s, p) :: env) n = if x == n then some (s, p) else findEnv env n := by
  unfold findEnv; rw [List.find?_cons]; cases (x == n) <;> simp

theorem EB.push {cx : ParSpec.Cx} {bs nx} (x : List Nat) (sh : Sh) (h : EB cx bs nx) (hs : sh.ok = true) :
    EB { cx with env := (x, nx, .sh sh) :: cx.env } ((nx, .sh (wSh sh)) :: bs) (nx + sh.width) := by
  refine ⟨fun n s p hn => ?_, fun b hb => ?_, h.2.2.push x nx hs⟩
  · simp only [findEnv_cons] at hn
    split at hn
    · cases hn; exact ⟨0, by simp [findSlot]⟩
    · exact (h.1 n s p hn).push (fun e => by have := (h.1 n s _ hn).below e h.2.1; omega) (by simp)
  · rcases List.mem_cons.1 hb with rfl | hb
    · simp [Ps.width, wSh_width]
    · have := h.2.1 b hb; omega

/-! ## the side flags -/
abbrev sd (ts : List Tok) : Sd := (sideLets ts, sideNils ts)

theorem op_tag {t op p : Nat} (h : opInfo t = some (op, p)) : t ≠ 2 ∧ t ≠ 30 ∧ t ≠ 43 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases h

theorem sd_k {t : Nat} (r : List Tok) (h2 : t ≠ 2) (h30 : t ≠ 30) (h43 : t ≠ 43) : sd (.k t :: r) = sd r := by
  refine Prod.ext ?_ ?_
  · show sideLets _ = _; rw [sideLets.eq_def]; split <;> simp_all
  · show sideNils _ = _; rw [sideNils.eq_def]; split <;> simp_all
theorem sd_def (u : Bool) (r : List Tok) : sd (.k (if u then 21 else 1) :: r) = sd r := by cases u <;> exact sd_k _ (by decide) (by decide) (by decide)
@[simp] theorem sd_id (n : List Nat) (r : List Tok) : sd (.id n :: r) = sd r := by simp [sd, sideLets, sideNils]
@[simp] theorem sd_num (v : Nat) (r : List Tok) : sd (.num v :: r) = sd r := by simp [sd, sideLets, sideNils]

theorem annot_blt {t p : Nat} {ps : List Ps} {rs : Sh} (hp : primSig t = some (p, ps, rs)) (ht : 38 < t ∧ t < 42) (as : List Nd) (st : Sd) :
    annot (bltNd p as) st = (annotL as st).map fun x => (.blt p x.1, x.2) := by
  rcases bltSig_split hp ht with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
    simp [bltNd, annot, bind, pure] <;> cases annotL as st <;> rfl
/-- no expression of the source is `(255)` as a pair with one field, so `a &&& b` is not taken for a `rd` -/
theorem annot_bin {op : Nat} {a b : Nd} {st : Sd} (h : b ≠ .pair [.const 255]) :
    annot (.bin op a b) st = (annot a st).bind fun x => (annot b x.2).map fun y => (.bin op x.1 y.1, y.2) := by
  rw [annot.eq_def]; split <;> simp_all
  exact congrArg (Option.bind _) (funext fun x => by cases annot _ x.2 <;> rfl)
theorem no255 (f : Nat) : HB (fun _ _ _ _ _ _ e _ _ _ => e ≠ .pair [.const 255]) f :=
  (nd_all (P := fun e => e ≠ .pair [.const 255]) (by
    constructor
    case pair => intro cs h1 _ e; cases e; exact h1 rfl
    case blt => intro t p ps rs xs hp ht _ _; rcases bltSig_split hp ht with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [bltNd]
    case hid => intro a _; simp [hide]
    case nat => intro op a b c hc _ _; rcases natNd_cases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    all_goals (intros; simp)) f).2.1

/-- the parts of an operator on two bytes -/
theorem annot_byteOp {m n : UInt64} {op : Nat} {a b : Nd} {a' b' : Na} {st s1 s2 : Sd} (h1 : annot a st = some (a', s1)) (h2 : annot b s1 = some (b', s2)) (hb : b ≠ .pair [.const 255]) :
    annot (byteOp m n op a b) st = some ((let r := Na.bin op a' (if op = 6 ∨ op = 7 then .bin 4 b' (.const m) else b'); if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r (.const n) else r), s2) := by
  have k : ∀ {x : Nd} {x' : Na} {u v : Sd} (c : UInt64), annot x u = some (x', v) → annot (.bin 4 x (.const c)) u = some (.bin 4 x' (.const c), v) := fun c h => by
    rw [annot_bin (by simp), h]; simp [annot]
  have h3 : annot (if op = 6 ∨ op = 7 then .bin 4 b (.const m) else b) s1 = some (if op = 6 ∨ op = 7 then .bin 4 b' (.const m) else b', s2) := by
    split
    · exact k _ h2
    · exact h2
  have h4 : annot (.bin op a (if op = 6 ∨ op = 7 then .bin 4 b (.const m) else b)) st = some (.bin op a' (if op = 6 ∨ op = 7 then .bin 4 b' (.const m) else b'), s2) := by
    rw [annot_bin (by split <;> first | exact hb | simp), h1]; simp only [Option.bind_some, h3]; rfl
  unfold byteOp; simp only
  split
  · exact k _ h4
  · exact h4

theorem annot_loc {e : Nd} {st st' : Sd} {s w : Nat} (h : annot e st = some (.loc s w, st')) : st' = st := by
  cases e with
  | loc => simp [annot] at h; exact h.2.symm
  | letE s w v b => obtain ⟨ls, ns⟩ := st; cases ls <;> simp [annot, bind, Option.bind_eq_some_iff] at h
  | prim p as => rw [annot.eq_def] at h; split at h <;> simp_all [bind, Option.bind_eq_some_iff]
  | bin | pair => rw [annot.eq_def] at h; split at h <;> simp_all [bind, Option.bind_eq_some_iff]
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

theorem tyShape_pair {a b : Sh} {ta tb : Ty} (ha : tyShape ta = some a) (hb : tyShape tb = some b) : tyShape (.s (.p a b)) = some (.p a b) := by
  rfl

theorem join_bot {a b : Ty} (h : a.join b = some .bot) : a = .bot := by
  unfold Ty.join at h; split at h <;> simp_all
/-- a CONTINUE stands in tail position only -/
theorem STy.nbot {C : SC} {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') : y = .bot → tl = true := by
  refine STy.rec (C := C) (motive_1 := fun _ tl _ _ y _ _ => y = .bot → tl = true) (motive_2 := fun _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> first | rfl | trivial | (rename_i e; cases e; done) | skip
  · rename_i hj _ _ ih _ e; subst e; exact ih (join_bot hj)
  · rename_i ih e; exact ih e
  · rename_i ih e; exact ih e
/-- the operands of an operator on bytes -/
theorem join_b8 {a b : Ty} {w : Sh} (hw : w = .b8 ∨ w = .w32) (h : a.join b = some (.s w)) (ha : a ≠ .bot) (hb : b ≠ .bot) : isU (wTy a) = true ∧ isU (wTy b) = true := by
  rcases hw with rfl | rfl
  all_goals
    cases a with
    | inp => cases h
    | bot => exact absurd rfl ha
    | lit => cases b with
      | bot => exact absurd rfl hb
      | s y => cases y <;> cases h <;> exact ⟨rfl, rfl⟩
      | _ => cases h
    | s x => cases b with
      | bot => exact absurd rfl hb
      | s y => cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | (cases h; done) | (simp [Ty.join] at h; done)
      | inp => cases x <;> cases h
      | lit => cases x <;> cases h <;> exact ⟨rfl, rfl⟩

/-- every type here is one of the emitter's -/
theorem STy.cl {C : SC} {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') : ClT y := by
  have k : ∀ {s : Sh}, Cl s → ClT (.s s) := fun h x e => by cases e; exact h
  have k0 : ∀ {t : Ty}, (∀ s, t ≠ .s s) → ClT t := fun h x e => absurd e (h x)
  refine STy.rec (C := C) (motive_1 := fun _ _ _ _ y _ _ => ClT y) (motive_2 := fun _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> first
    | trivial
    | (refine k0 ?_; intro s e; cases e; done)
    | (refine k ?_; simp [Cl]; done)
    | (refine k ?_; split <;> simp [Cl]; done)
    | (rename_i h _; exact k h)
    | (rename_i h; exact h)
    | (rename_i h; exact k h)
    | skip
  · rename_i hj _ _ h1 h2; intro s e; subst e
    unfold Ty.join at hj; split at hj <;> first | (cases hj; done) | skip
    all_goals first | (cases hj; simp [Cl]; done) | (cases hj; exact h1 _ rfl) | (cases hj; exact h2 _ rfl) | skip
    split at hj
    · cases hj; exact h1 _ rfl
    · cases hj
  all_goals (rename_i hp _ _ _; unfold primSig at hp; split at hp <;> cases hp <;> exact k (by simp [Cl]))

def scOf (cx : ParSpec.Cx) : SC := ⟨cx.defs.map DefI.words, cx.self.map fun q => (q.1, q.2.map wPs), wSh cx.sres⟩

/-- `e`, parsed from `ts` to `r`, has an annotation and its shape; `tl' `: a node that is no tail call may stand in tail position -/
def ShE (cx : ParSpec.Cx) (tl : Bool) (ts : List Tok) (nx : Nat) (e : Nd) (ty : Ty) (r : List Tok) (nx' : Nat) : Prop :=
  ∀ bs, EB cx bs nx → ∃ a, annot e (sd ts) = some (a, sd r) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' nx a (wTy ty) nx'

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

/-! ## the arguments of a call: from the source order to the inside order -/
theorem annotL_append : ∀ (x y : List Nd) (st : Sd),
    annotL (x ++ y) st = (annotL x st).bind fun p => (annotL y p.2).map fun q => (p.1 ++ q.1, q.2)
  | [], y, st => by simp only [List.nil_append, annotL, Option.bind_some]; cases annotL y st <;> rfl
  | a :: x, y, st => by
    simp only [List.cons_append, annotL, bind, pure]
    cases annot a st with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, annotL_append x y]
      cases annotL x p.2 with
      | none => rfl
      | some q => simp only [Option.bind_some]; cases annotL y q.2 <;> rfl

theorem annotL_length : ∀ (x : List Nd) (st : Sd) (x' : List Na) (st' : Sd), annotL x st = some (x', st') → x'.length = x.length
  | [], _, _, _, h => by simp only [annotL, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | a :: x, st, x', st', h => by
    simp only [annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨b, s1⟩, _, ⟨y, s2⟩, h2, h3⟩ := h
    cases h3; simp [annotL_length x _ _ _ h2]

/-- the number of arguments that are not the input -/
def nIn (ps : List Ps) : Nat := (ps.filter (· != .inp)).length

theorem dropInp_len : ∀ {ps : List Ps} {as : List Nd}, as.length = ps.length → (dropInp ps as).length = nIn ps
  | [], [], _ => rfl
  | p :: ps, a :: as, h => by
    have ih := dropInp_len (ps := ps) (as := as) (by simpa using h)
    unfold nIn at *
    cases p <;> simp_all [dropInp]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem SArgs.len {C bs} : ∀ {ps nx as n1}, SArgs C bs nx ps as n1 → as.length = nIn ps
  | [], _, _, _, h => by cases h; rfl
  | p :: ps, _, _, _, h => by
    cases h with
    | inp _ h => rw [h.len]; rfl
    | cons hp _ _ h => rw [List.length_cons, h.len]; unfold nIn; rw [List.filter_cons, ite_eq_left (by simpa using hp)]; rfl

theorem SArgs.append {C bs} : ∀ {p1 nx a1 n1 p2 a2 n2}, SArgs C bs nx p1 a1 n1 → SArgs C bs n1 p2 a2 n2 → SArgs C bs nx (p1 ++ p2) (a1 ++ a2) n2
  | [], _, _, _, _, _, _, h, h2 => by cases h; exact h2
  | p :: p1, _, _, _, _, _, _, h, h2 => by
    cases h with
    | inp h0 h => exact .inp h0 (h.append h2)
    | cons hp h0 hm h hc => exact .cons hp h0 hm (h.append h2) hc

theorem SArgs.split {C bs} : ∀ {p1 nx p2 a n2}, SArgs C bs nx (p1 ++ p2) a n2 → ∃ a1 a2 n1, a = a1 ++ a2 ∧ SArgs C bs nx p1 a1 n1 ∧ SArgs C bs n1 p2 a2 n2
  | [], nx, _, a, _, h => ⟨[], a, nx, rfl, .nil, h⟩
  | p :: p1, nx, p2, a, n2, h => by
    cases h with
    | inp h0 h => obtain ⟨a1, a2, n1, rfl, h1, h2⟩ := h.split; exact ⟨a1, a2, n1, rfl, .inp h0 h1, h2⟩
    | cons hp h0 hm h hc => obtain ⟨a1, a2, n1, rfl, h1, h2⟩ := h.split; exact ⟨_ :: a1, a2, n1, rfl, .cons hp h0 hm h1 hc, h2⟩

/-- a counter's argument after another argument (a number, a variable or `len' x`) takes no slot and has no side flag, so it can stand first -/
theorem ctr_arg {C bs m a c t m' s s'} (hc : (∃ v, c = .const v) ∨ (∃ x, c = .prim 1 x) ∨ (∃ s w, c = .loc s w) ∨ ∃ s w, c = .pair [.pair [.prim 6 [.loc s w]]]) (h1 : annot c s = some (a, s')) (h2 : STy C bs false m a t m') :
    s' = s ∧ m' = m ∧ ∀ (z : Sd) n, annot c z = some (a, z) ∧ STy C bs false n a t n := by
  rcases hc with ⟨v, rfl⟩ | ⟨x, rfl⟩ | ⟨q, w, rfl⟩ | ⟨q, w, rfl⟩
  · simp only [annot, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases h2; exact ⟨rfl, rfl, fun z n => ⟨by simp [annot], .const _⟩⟩
  · rw [annot_prim (p := 1) (by decide)] at h1
    obtain ⟨⟨x', s1⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h1
    cases h4
    cases h2 with
    | prim hp h5 ha =>
      rename_i t0 ps rs
      have hps : ps = [.inp] := by unfold primSig at hp; split at hp <;> simp_all
      subst hps
      have hl := ha.len
      have hx : x = [] := by have := annotL_length _ _ _ _ h3; exact List.length_eq_zero_iff.1 (by rw [← this, hl]; rfl)
      subst hx
      simp only [annotL, Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
      cases ha with
      | inp hi ha =>
        cases ha
        exact ⟨rfl, rfl, fun z n => ⟨by rw [annot_prim (p := 1) (by decide)]; rfl, .prim hp h5 (.inp hi .nil)⟩⟩
  · simp only [annot, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases h2 with
    | loc h hc => exact ⟨rfl, rfl, fun z n => ⟨by simp [annot], .loc h hc⟩⟩
    | inp h => exact ⟨rfl, rfl, fun z n => ⟨by simp [annot], .inp h⟩⟩
  · have e : ∀ z : Sd, annot (.pair [.pair [.prim 6 [.loc q w]]]) z = some (.blt 1 [.loc q w], z) := fun z => by simp [annot, annotL]
    rw [e] at h1; cases h1
    cases h2 with
    | blt hp ht ha =>
      rename_i t1 _ _
      have hs : bltSig t1 = [.sh .ls] := by rcases bltSig_split hp ht with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> first | (rw [h]; rfl) | cases h
      rw [hs] at ha
      cases ha with
      | cons hn h hm h' hc =>
        cases h'
        cases h with
        | loc hl hc' => exact ⟨rfl, rfl, fun z n => ⟨e z, .blt hp ht (by rw [hs]; exact .cons hn (.loc hl hc') hm .nil hc)⟩⟩
        | inp hi => simp [tyMatch] at hm

theorem dropInp_cons {p : Ps} {ps : List Ps} {a : Nd} {as : List Nd} (hp : p ≠ .inp) : dropInp (p :: ps) (a :: as) = a :: dropInp ps as := by
  cases p <;> simp_all [dropInp]

/-- the arguments of a call, read in the order of the source, fit the parameters in the inside order -/
theorem call_args {C bs nx nx1 st st'} {j : Nat} {ps : List Ps} {as : List (Nd × Ty)} {as' : List Na} (hl : as.length = (mv j ps).length)
    (hc : cntOk j (fr j as) = true)
    (h1 : annotL (dropInp (mv j ps) (as.map (·.1))) st = some (as', st')) (h2 : SArgs C bs nx (mv j ps) as' nx1) :
    ∃ as'', annotL (dropInp ps (fr j (as.map (·.1)))) st = some (as'', st') ∧ SArgs C bs nx ps as'' nx1 := by
  by_cases hj : j = 0
  · subst hj
    have e : mv 0 ps = ps := by cases ps <;> simp [mv]
    rw [e] at h1 h2; rw [fr_zero]; exact ⟨as', h1, h2⟩
  rw [fr_map]
  have hlf : (fr j as).length = ps.length := by rw [fr_length, hl, mv_length]
  rw [← mv_fr j as] at h1
  generalize fr j as = bs' at hc hlf h1 ⊢
  cases bs' with
  | nil => simp [cntOk, hj] at hc
  | cons c rest =>
  cases ps with
  | nil => cases hlf
  | cons p qs =>
  have hlr : rest.length = qs.length := by simpa using hlf
  have hcc : (∃ v, c.1 = .const v) ∨ (∃ x, c.1 = .prim 1 x) ∨ (∃ s w, c.1 = .loc s w) ∨ ∃ s w, c.1 = .pair [.pair [.prim 6 [.loc s w]]] := by
    simp only [cntOk, beq_eq_false_iff_ne.2 hj, Bool.false_or] at hc
    split at hc
    · rename_i e; cases e; exact .inl ⟨_, rfl⟩
    · rename_i e; cases e; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
    · rename_i e; cases e; exact .inr (.inl ⟨_, rfl⟩)
    · rename_i e; cases e; exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · cases hc
  have lt : ((rest.take j).map (·.1)).length = (qs.take j).length := by simp [hlr]
  have ld : ((rest.drop j).map (·.1)).length = (qs.drop j).length := by simp [hlr]
  have eq : dropInp qs (rest.map (·.1)) = dropInp (qs.take j) ((rest.take j).map (·.1)) ++ dropInp (qs.drop j) ((rest.drop j).map (·.1)) := by
    conv => lhs; rw [← List.take_append_drop j qs, ← List.take_append_drop j rest, List.map_append]
    exact dropInp_append lt
  simp only [mv, List.map_append, List.map_cons] at h1 h2
  rw [dropInp_append lt, annotL_append] at h1
  obtain ⟨⟨u, s1⟩, k1, h1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨⟨w, s2⟩, k2, h1⟩ := Option.map_eq_some_iff.1 h1
  cases h1
  obtain ⟨u', w', n1, e, g1, g2⟩ := h2.split
  obtain ⟨rfl, rfl⟩ := List.append_inj e (by rw [annotL_length _ _ _ _ k1, dropInp_len lt, g1.len])
  simp only at k2
  by_cases hp : p = .inp
  · subst hp
    cases g2 with
    | cons hp => exact absurd rfl hp
    | inp hi g2 =>
      have e1 : ∀ (l : List Ps) (z : List Nd), dropInp (.inp :: l) (c.1 :: z) = dropInp l z := fun l z => by simp [dropInp]
      rw [e1] at k2
      refine ⟨u ++ w, ?_, .inp hi ?_⟩
      · rw [List.map_cons, e1, eq, annotL_append, k1]; simp only [Option.bind_some, k2, Option.map_some]
      · have := g1.append g2; rwa [List.take_append_drop] at this
  · cases g2 with
    | inp => exact absurd rfl hp
    | cons _ h0 hm g2 hcl =>
      rename_i a ta n2 as2
      rw [dropInp_cons hp] at k2
      simp only [annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at k2
      obtain ⟨⟨a', s3⟩, k3, ⟨w2, s4⟩, k4, k5⟩ := k2
      simp only [Prod.mk.injEq, List.cons.injEq] at k5
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := k5
      obtain ⟨rfl, rfl, k6⟩ := ctr_arg hcc k3 h0
      refine ⟨a' :: (u ++ w2), ?_, .cons hp (k6 st nx).2 hm ?_ hcl⟩
      · rw [List.map_cons, dropInp_cons hp, eq]
        simp only [annotL, bind, (k6 st nx).1, Option.bind_some, pure, annotL_append, k1, k4, Option.map_some]
      · have := g1.append g2; rwa [List.take_append_drop] at this

/-- the arguments of a self-call, read before and after the counter's name -/
theorem self_args {C bs f cx} {sps : List Ps} {ts nx as0 fn r1 nx0 as r2 nx2} (j : Nat) (hg0 : pArgs f cx (sps.take j) ts nx = some (as0, .id fn :: r1, nx0))
    (h0 : ∃ as', annotL (dropInp (sps.take j) (as0.map (·.1))) (sd ts) = some (as', sd (.id fn :: r1)) ∧ SArgs C bs nx ((sps.take j).map wPs) as' nx0)
    (h1 : ∃ as', annotL (dropInp (sps.drop j) (as.map (·.1))) (sd r1) = some (as', sd r2) ∧ SArgs C bs nx0 ((sps.drop j).map wPs) as' nx2) :
    ∃ as', annotL (dropInp sps ((as0 ++ as).map (·.1))) (sd ts) = some (as', sd r2) ∧ SArgs C bs nx (sps.map wPs) as' nx2 := by
  obtain ⟨a, k1, k2⟩ := h0; obtain ⟨b, k3, k4⟩ := h1
  rw [sd_id] at k1
  refine ⟨a ++ b, ?_, ?_⟩
  · rw [dropInp_split j (pArgs_len hg0), annotL_append, k1]; simp only [Option.bind_some, k3, Option.map_some]
  · have := k2.append k4; rwa [← List.map_append, List.take_append_drop] at this

theorem sh_all (f : Nat) :
    (HE (fun _ => ShE) f) ∧ (HB (fun _ cx tl _ ts nx e ty r nx' => ShE cx tl ts nx e ty r nx') f) ∧
    (HL (fun _ cx _ a ta ts nx e ty r nx' => ∀ bs st n0 a0 tl, EB cx bs nx → annot a st = some (a0, sd ts) →
      (∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' n0 a0 (wTy ta) nx) → (tl = true → ∀ t r0, ts = .k t :: r0 → opInfo t = none) →
      ∃ a1, annot e st = some (a1, sd r) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' n0 a1 (wTy ty) nx') f) ∧
    (HA (fun _ => ShE) f) ∧ (HC (fun _ cx _ ts nx e ty r nx' => ShE cx false ts nx e ty r nx') f) ∧
    (HG (fun _ cx ps ts nx as r nx' => ∀ bs, EB cx bs nx → ∃ as', annotL (dropInp ps (as.map (·.1))) (sd ts) = some (as', sd r) ∧
      SArgs (scOf cx) bs nx (ps.map wPs) as' nx') f) ∧
    (HT (fun _ => ShE) f) ∧
    (HU (fun _ cx ts nx e sh r nx' => ∃ ty, (tyShape ty = some sh) ∧ (ShE cx false ts nx e ty r nx')) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw hs hb hni nw nb bs hE
    obtain ⟨a, h1, h2⟩ := nw bs hE
    obtain ⟨a', h3, h4⟩ := nb _ ((hE.mono (mE hw)).push x s (((gt_all _).1 _ _ _ _ _ _ _ _ hw hE.2.2).let_ hs))
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    refine ⟨.letE false nx1 s.width a a', ?_, fun tl' ht => .letE' (h2 false (by simp)) (wTy_let hs) (wSh_width s) (h4 tl' ht) (fun e => hni (wTy_inp.1 e))⟩
    have : sd (.k 2 :: .id x :: .k 9 :: r) = (false :: (sd r).1, (sd r).2) := by simp [sd, sideLets, sideNils]
    simp only [this, annot, bind, h1, h3, Option.bind_some, pure]
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw hs hb hni nw nb bs hE
    obtain ⟨a, h1, h2⟩ := nw bs hE
    have hk := ((gt_all _).1 _ _ _ _ _ _ _ _ hw hE.2.2).shape hs; simp only [Sh.ok, Bool.and_eq_true] at hk
    obtain ⟨a', h3, h4⟩ := nb _ (((hE.mono (mE hw)).push x l hk.1).push y rr hk.2)
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    refine ⟨.letE true nx1 (l.width + rr.width) a a', ?_, fun tl' ht => .letP' (h2 false (by simp)) (wTy_shape hs) (wSh_width l) (wSh_width rr) (h4 tl' ht) (fun e => hni (wTy_inp.1 e))⟩
    have : sd (.k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) = (true :: (sd r).1, (sd r).2) := by simp [sd, sideLets, sideNils]
    simp only [this, annot, bind, h1, h3, Option.bind_some, pure]
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha hua hc hb hub huj ht he hj na nb nt ne bs hE
    have hE1 := hE.mono (mB ha); have hE2 := hE1.mono (mB hb); have hE3 := hE2.mono (mE ht)
    obtain ⟨a1, h1, k1⟩ := na bs hE; obtain ⟨a2, h2, k2⟩ := nb bs hE1
    obtain ⟨a3, h3, k3⟩ := nt bs hE2; obtain ⟨a4, h4, k4⟩ := ne bs hE3
    rw [sd_k _ (by omega) (by omega) (by omega)] at h1
    rw [sd_k _ (by decide) (by decide) (by decide)] at h2 h3
    refine ⟨.ite (if c = 23 then 1 else if c = 20 then 2 else 4) a1 a2 a3 a4, ?_,
      fun tl' h => .ite (by (repeat' split) <;> decide) (k1 false (by simp)) (wTy_isNum hua) (k2 false (by simp)) (by obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 huj; rw [wTy_isNum hub, wTy_join hu]; rfl) (k3 tl' h) (k4 tl' h) (wTy_join hj)⟩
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
      exact nl bs st n0 (.bin op a0 b1) false (hE.mono (mB hb)) (by rw [annot_bin (no255 _ _ _ _ _ _ _ _ _ _ hb), h1]; simp only [Option.bind_some, h4]; rfl)
        (fun tl' _ => .bin (NanoMain.opInfo_rng hop) (h2 false (by simp)) (wTy_isU hu) (h5 false (by simp)) (wTy_isU hub)) (by simp)
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr hop _ hj hb _ nb nl bs st n0 a0 tl hE h1 h2 h3
    cases tl with
    | true => have := h3 rfl t r rfl; rw [this] at hop; cases hop
    | false =>
      obtain ⟨t2, t30, t43⟩ := op_tag hop
      rw [sd_k _ t2 t30 t43] at h1
      obtain ⟨b1, h4, h5⟩ := nb bs hE
      have k1 := h2 false (by simp); have k2 := h5 false (by simp)
      have hu := join_b8 (by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) hj (by rintro rfl; cases k1.nbot rfl) (by rintro rfl; cases k2.nbot rfl)
      have rng := NanoMain.opInfo_rng hop
      refine nl bs st n0 _ false (hE.mono (mB hb)) (annot_byteOp h1 h4 (no255 _ _ _ _ _ _ _ _ _ _ hb)) (fun tl' _ => ?_) (by simp)
      have c : ∀ {tl a n m} (v : UInt64), STy (scOf cx) bs false n a (.s .uw) m → STy (scOf cx) bs tl n (.bin 4 a (.const v)) (.s .uw) m := fun v h =>
        .bin (by decide) h rfl (.const v) rfl
      have k3 : ∃ u, isU u = true ∧ STy (scOf cx) bs false nx (if op = 6 ∨ op = 7 then .bin 4 b1 (.const m) else b1) u nx2 := by
        split
        · exact ⟨_, rfl, .bin (by decide) k2 hu.2 (.const m) rfl⟩
        · exact ⟨_, hu.2, k2⟩
      obtain ⟨u, hu3, k3⟩ := k3
      have k4 : ∀ tl, STy (scOf cx) bs tl n0 (.bin op a0 (if op = 6 ∨ op = 7 then .bin 4 b1 (.const m) else b1)) (.s .uw) nx2 := fun tl => .bin rng k1 hu.1 k3 hu3
      rw [show wTy (.s w) = .s .uw by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl]
      simp only; split
      · exact c _ (k4 false)
      · exact k4 _
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr hop _ hu hb hub hj hc _ nb nl bs st n0 a0 tl hE h1 h2 h3
    cases tl with
    | true => have := h3 rfl t r rfl; rw [this] at hop; cases hop
    | false =>
      obtain ⟨t2, t30, t43⟩ := op_tag hop
      rw [sd_k _ t2 t30 t43] at h1
      obtain ⟨b1, h4, h5⟩ := nb bs hE
      have key : NatOp op ∧ c = if op = 9 ∨ op = 10 then .pair [.bin op a b] else .prim (10 + op) [a, b] := by
        rcases natNd_cases hc with ⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
      obtain ⟨hop', rfl⟩ := key
      exact nl bs st n0 (.nat op a0 b1) false (hE.mono (mB hb)) (by rw [annot_nat hop', h1]; simp only [Option.bind_some, h4]; rfl)
        (fun tl' _ => .nat hop' (h2 false (by simp)) (h5 false (by simp)) (wTy_join hj)) (by simp)
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty ht ha hm na bs hE
    obtain ⟨a1, h1, h2⟩ := na bs hE
    have k := h2 false (by simp)
    rw [sd_k _ (by omega) (by omega) (by omega)]
    have hid : isU (wTy ta) = true → ∃ a', annot (hide a) (sd r) = some (a', sd r1) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' nx a' (.s .uw) nx1 := fun h => by
      exact ⟨.con true a1, by simp [hide, annot, h1, bind, pure], fun _ _ => .con k h⟩
    have cut : ∀ v, isU (wTy ta) = true → ∃ a', annot (.pair [.bin 4 a (.const v)]) (sd r) = some (a', sd r1) ∧ ∀ tl', (tl = true → tl' = true) → STy (scOf cx) bs tl' nx a' (.s .uw) nx1 := fun v h => by
      refine ⟨.con false (.bin 4 a1 (.const v)), ?_, fun _ _ => .con (.bin (by decide) k h (.const v) rfl) rfl⟩
      have : annot (.bin 4 a (.const v)) (sd r) = some (.bin 4 a1 (.const v), sd r1) := by rw [annot_bin (by simp), h1]; simp [annot]
      simp only [annot, this, bind, Option.bind_some, pure]
    unfold mark at hm
    split at hm
    · rename_i c; cases hm; exact hid (by rw [c.2]; rfl)
    split at hm
    · rename_i c; cases hm; exact cut _ (by rcases c.2 with e | e <;> rw [e] <;> rfl)
    split at hm
    · rename_i c; cases hm
      have e : wTy ta = .s .uw := by rcases c with ⟨-, e⟩ | ⟨-, e | e⟩ <;> rw [e] <;> rfl
      exact hid (by rw [e]; rfl)
    split at hm
    · rename_i c; cases hm; exact cut _ (by rw [c.2]; rfl)
    split at hm
    · rename_i c; cases hm; exact hid (by rw [c.2]; rfl)
    · cases hm
  case A.pte =>
    intro cx tl r nx as r1 nx1 hg _ ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    refine ⟨.prim 4 as', ?_, fun _ _ => .prim (t := 42) rfl (by decide) h2⟩
    rw [sd_k _ (by decide) (by decide) (by decide), annot_prim ⟨by decide, by decide⟩, h1]; rfl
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
      rw [(primSig_w hp).1] at h2
      refine ⟨.prim pid as', ?_, fun _ _ => by rw [wTy_s (primSig_w hp).2.2, (primSig_w hp).2.1]; exact .prim hp h5 h2⟩
      rw [sd_k _ ht.1 ht.2.1 ht.2.2, annot_prim ⟨h5, by unfold primSig at hp; split at hp <;> first | (cases hp; decide) | cases hp⟩, h1]; rfl
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ht hg ng bs hE
    obtain ⟨as', h1, h2⟩ := ng bs hE
    rw [NanoMain.dropInp_blt (by simp [pArgs_len hg])] at h1
    rw [bltSig_w] at h2
    refine ⟨.blt pid as', ?_, fun _ _ => by rw [wTy_s (primSig_w hp).2.2, (primSig_w hp).2.1]; exact .blt hp ht h2⟩
    rw [sd_k _ (by omega) (by omega) (by omega), annot_blt hp ht, h1]; rfl
  case A.atom => intro cx tl ts nx e ty r nx' _ _ h; exact h
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ hg0 hfn _ hne ng0 ng bs hE
    obtain ⟨as', h1, h2⟩ := self_args cx.sj hg0 (ng0 bs hE) (ng bs (hE.mono (mG hg0)))
    obtain ⟨h3, h4⟩ := mkFlat_annot _ _ _ _ h1 hne
    refine ⟨.cont (mkFlatA as'), ?_, fun tl' h => by rw [h rfl]; exact .cont (C := scOf cx) (sn := sn) (by simp only [scOf, hself, Option.map_some]) (hE.1 _ _ _ hfn).2.1 h2 h4⟩
    simp only [sd_id, annot, bind, h3, Option.bind_some, pure]
  case A.self =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ hg0 hfn _ ng0 ng bs hE
    obtain ⟨as', h1, h2⟩ := self_args cx.sj hg0 (ng0 bs hE) (ng bs (hE.mono (mG hg0)))
    refine ⟨.call cx.defs.length (.loc 0 1 :: as'), ?_, fun tl' _ => ?_⟩
    rotate_left
    · have k : ∀ {n}, n = (scOf cx).defs.length → STy (scOf cx) bs tl' nx (.call n (.loc 0 1 :: as')) (.s (scOf cx).res) nx2 := fun e => by
        subst e; exact .self (C := scOf cx) (sn := sn) (by simp only [scOf, hself, Option.map_some]) (hE.1 _ _ _ hfn).2.1 h2 (wSh_cl _)
      have w : wTy (.s cx.sres) = .s (wSh cx.sres) := wTy_s (Sh.ok_ne hE.2.2.1)
      rw [w]; exact k (by simp [scOf])
    simp only [sd_id, annot, annotL, bind, h1, Option.bind_some, pure]
  case A.call =>
    intro cx tl n r nx e ty r' nx' _ _ _ h bs hE
    obtain ⟨a, h1, h2⟩ := h bs hE
    exact ⟨a, by simpa using h1, fun tl' _ => h2 tl' (by simp)⟩
  case C =>
    intro cx n r nx id d as r1 nx1 hd hg hc ng bs hE
    obtain ⟨as0, h3, h4⟩ := ng bs hE
    rw [← mv_w] at h4; rw [← dropInp_w, ← mv_w] at h3
    obtain ⟨as', h1, h2⟩ := call_args (ps := d.params.map wPs) (by rw [mv_w, List.length_map]; exact pArgs_len hg) hc h3 h4
    rw [dropInp_w] at h1
    exact ⟨.call id as', by simp only [annot, bind, h1, Option.bind_some, pure], fun _ _ => by rw [wTy_s (Sh.ok_ne (hE.2.2.2.1 d (List.mem_of_getElem? (NanoMain.findDef_get hd))))]; exact .call (d := (DefI.words d)) (by simp [scOf, NanoMain.findDef_get hd]) h2 (wSh_cl _)⟩
  case G.nil => intro cx ts nx bs _; exact ⟨[], rfl, .nil⟩
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 ha hm _ na ng bs hE
    obtain ⟨a', h1, h2⟩ := na bs hE
    obtain ⟨as', h3, h4⟩ := ng bs (hE.mono (mT ha))
    by_cases hp : p = .inp
    · subst hp
      have : ta = .inp := by cases ta <;> simp_all [tyMatch]
      subst this
      obtain ⟨⟨s, rfl⟩, rfl, hi⟩ := STy.inp_inv (h2 false (by simp))
      have e := annot_loc h1
      refine ⟨as', ?_, .inp hi h4⟩
      rw [← e, ← h3]; simp [dropInp]
    · refine ⟨a' :: as', ?_, .cons (fun e => hp (wPs_inp.1 e)) (h2 false (by simp)) (wTy_match hm) h4 (wPs_cl _)⟩
      have : dropInp (p :: ps) (((a, ta) :: as).map (·.1)) = a :: dropInp ps (as.map (·.1)) := by
        cases p <;> simp_all [dropInp]
      rw [this]; simp only [annotL, bind, h1, h3, Option.bind_some, pure]
  case T.num => intro cx tl k r nx bs _; exact ⟨.const (UInt64.ofNat k), by simp [annot], fun _ _ => by rw [show wTy (numTy k) = .lit by unfold numTy; split <;> (try split) <;> rfl]; exact .const _⟩
  case T.lnil =>
    intro cx tl r nx bs _
    exact ⟨.nil true, by simp [sd, sideLets, sideNils, annot], fun _ _ => .nil true⟩
  case T.bnew =>
    intro cx tl r nx bs _
    exact ⟨.nil false, by simp [sd, sideLets, sideNils, annot], fun _ _ => .nil false⟩
  case T.var =>
    intro cx tl n r nx slot s hn bs hE
    obtain ⟨i, hi⟩ := hE.1 _ _ _ hn
    exact ⟨.loc slot s.width, by simp [annot], fun _ _ => by rw [wTy_s (Sh.ok_ne (hE.2.2.2.2 _ _ _ hn)), ← wSh_width s]; exact .loc hi (wSh_cl _)⟩
  case T.inp => intro cx tl n r nx slot hn bs hE; exact ⟨.loc slot 0, by simp [annot], fun _ _ => .inp (hE.1 _ _ _ hn)⟩
  case T.ctr =>
    intro cx tl n r nx slot hn bs hE
    obtain ⟨rfl, -, i, hi⟩ := hE.1 _ _ _ hn
    exact ⟨.loc 0 1, by simp [annot], fun _ _ => .loc (sh := .nt) hi (by simp [Cl])⟩
  case T.const =>
    intro cx tl n r nx id d _ hd hp bs hE
    refine ⟨.call id [], by simp [annot, annotL], fun _ _ => by rw [wTy_s (Sh.ok_ne (hE.2.2.2.1 d (List.mem_of_getElem? (NanoMain.findDef_get hd))))]; exact .call (d := (DefI.words d)) (by simp [scOf, NanoMain.findDef_get hd]) (by rw [show (DefI.words d).params = [] by simp [DefI.words, List.isEmpty_iff.1 hp]]; exact .nil) (wSh_cl _)⟩
  case T.paren =>
    intro cx tl r nx e t r2 nx1 _ h bs hE
    obtain ⟨a, h1, h2⟩ := h bs hE
    rw [sd_k _ (by decide) (by decide) (by decide)] at h1
    exact ⟨a, by rw [sd_k _ (by decide) (by decide) (by decide)]; exact h1, h2⟩
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ he1 hs _ _ n1 ⟨t2, hs2, n2⟩ bs hE
    obtain ⟨a, h1, h2⟩ := n1 bs hE
    obtain ⟨b, h3, h4⟩ := n2 bs (hE.mono (mE he1))
    refine ⟨.pair [a, b], ?_, fun _ _ => .pair (h2 false (by simp)) (wTy_shape hs) (h4 false (by simp)) (wTy_shape hs2)⟩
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
    refine ⟨.pair [a, b], ?_, fun _ _ => .pair (h2 false (by simp)) (wTy_shape hs) (h4 false (by simp)) (wTy_shape hs2)⟩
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
      iterate 5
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

theorem armPre_sd : ∀ (j : Nat) (ts : List Tok) l r, armPre j ts = some (l, r) → sd ts = sd r
  | 0, _, _, _, h => by simp only [armPre, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]
  | j + 1, ts, l, r, h => by
    unfold armPre at h
    split at h
    · rename_i e; cases e
    · rename_i hf; cases hf
      obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      rw [sd_id, sd_k _ (by decide) (by decide) (by decide), armPre_sd _ _ _ _ h2]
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
    refine binders_keep ps _ _ _ _ (h.push (fun e => by have := h.below e hb; omega) (fun e => hf.1 e.symm)) (fun b hm => ?_) hf.2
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

theorem flat_w (ps : List Ps) : (ps.map wPs).flatMap Ps.kinds = ps.flatMap Ps.kinds := by
  rw [List.flatMap_map]; exact congrArg (fun f => ps.flatMap f) (funext kindsPs_w)

theorem lay_EB {cx : ParSpec.Cx} {ps : List Ps} {start : Nat} {env} {bs : Bs} (hL : NanoMain.Lay ps start env) (hF : Ps.fuel ∉ ps)
    (hb : ∀ b ∈ bs, b.1 + b.2.width ≤ start) (hcx : cx.env = env.reverse) (hnb : NB cx) : EB cx (binders start (ps.map wPs) bs) (start + (ps.flatMap Ps.kinds).length) := by
  refine ⟨fun n s p hn => ?_, by have := binders_below (ps.map wPs) start bs hb; rwa [flat_w] at this, hnb⟩
  have := NanoMain.findEnv_mem hn
  rw [hcx, List.mem_reverse] at this
  obtain ⟨i, hi, h1, h2⟩ := hL _ this
  simp only at h1 h2
  subst h1 h2
  have h3 := binders_ok (ps.map wPs) start bs i (by simpa using hi) hb (by simpa [wPs_fuel] using hF)
  have h4 : ((ps.map wPs).take i).flatMap Ps.kinds = (ps.take i).flatMap Ps.kinds := by
    rw [← List.map_take, List.flatMap_map]; exact congrArg (fun f => (ps.take i).flatMap f) (funext kindsPs_w)
  rw [h4, List.getElem_map] at h3; exact h3

/-- a slot has one shape, and a counter is at slot 0: then the order of the binders does not matter -/
def Det (bs : Bs) : Prop := (∀ s p q, (s, p) ∈ bs → (s, q) ∈ bs → p ≠ .inp → q ≠ .inp → p = q) ∧ ∀ b ∈ bs, b.2 = .fuel → b.1 = 0

theorem binders_det : ∀ (ps : List Ps) (start : Nat) (bs : Bs), Det bs → (∀ b ∈ bs, b.1 + b.2.width ≤ start) → .fuel ∉ ps → Det (binders start ps bs)
  | [], _, _, h, _, _ => h
  | q :: ps, start, bs, h, hb, hf => by
    simp only [List.mem_cons, not_or] at hf
    refine binders_det ps _ _ ⟨fun s a b h1 h2 ha hb' => ?_, fun b hm he => ?_⟩ (fun b hm => ?_) hf.2
    · have old : ∀ c, c ≠ .inp → (start, c) ∉ bs := fun c n hc => by have := hb _ hc; have := ps_pos n; simp only at *; omega
      rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
      · simp only [Prod.mk.injEq] at e1 e2; rw [e1.2, e2.2]
      · simp only [Prod.mk.injEq] at e1; rw [e1.1] at h2; exact absurd h2 (old _ hb')
      · simp only [Prod.mk.injEq] at e2; rw [e2.1] at h1; exact absurd h1 (old _ ha)
      · exact h.1 s a b h1 h2 ha hb'
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd he.symm hf.1
      · exact h.2 b hm he
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · have := hb b hm; omega

theorem findSlot_some : ∀ {bs : Bs} {s p}, (s, p) ∈ bs → p ≠ .inp → ∃ i sh', findSlot s bs = some (i, sh')
  | (s', q) :: bs, s, p, h, hp => by
    by_cases e : s' = s ∧ q ≠ .inp
    · obtain ⟨rfl, hq⟩ := e
      cases q with
      | inp => exact absurd rfl hq
      | sh x => exact ⟨0, x, by simp [findSlot]⟩
      | fuel => exact ⟨0, .nt, by simp [findSlot]⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd ⟨rfl, hp⟩ e
      · obtain ⟨i, x, h1⟩ := findSlot_some h hp
        cases q with
        | inp => exact ⟨i + 1, x, by simp [findSlot, h1]⟩
        | _ => exact ⟨i + 1, x, findSlot_push h1 (fun e1 => e ⟨e1, by simp⟩)⟩

theorem findB_some {q : Nat × Ps → Bool} : ∀ {bs : Bs} {b}, b ∈ bs → q b = true → ∃ i, findB q bs = some i
  | c :: bs, b, h, hq => by
    simp only [findB]
    by_cases hc : q c = true
    · exact ⟨0, by simp [hc]⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd hq hc
      · obtain ⟨i, h1⟩ := findB_some h hq; exact ⟨i + 1, by simp [hc, h1]⟩
theorem findB_get {q : Nat × Ps → Bool} : ∀ {bs : Bs} {i}, findB q bs = some i → ∃ b, bs[i]? = some b ∧ q b = true
  | c :: bs, i, h => by
    simp only [findB] at h
    split at h
    · rename_i hq; cases h; exact ⟨c, rfl, hq⟩
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h; simpa using findB_get hk

/-- the binders in another order -/
theorem findSlot_perm {bs bs' : Bs} {s i sh} (hi : findSlot s bs = some (i, sh)) (hd : Det bs) (hm : ∀ b, b ∈ bs' ↔ b ∈ bs) : ∃ k, findSlot s bs' = some (k, sh) := by
  obtain ⟨p, h1, hp, rfl⟩ := findSlot_mem hi
  obtain ⟨k, sh', h2⟩ := findSlot_some ((hm _).2 h1) hp
  obtain ⟨q, h3, hq, rfl⟩ := findSlot_mem h2
  rw [hd.1 _ _ _ ((hm _).1 h3) h1 hq hp] at h2; exact ⟨k, h2⟩

theorem BindOk.perm {bs bs' : Bs} {s p} (h : BindOk bs s p) (hd : Det bs) (hm : ∀ b, b ∈ bs' ↔ b ∈ bs) : BindOk bs' s p := by
  cases p with
  | sh sh => obtain ⟨i, hi⟩ := h; exact findSlot_perm hi hd hm
  | inp =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨b, h1, h2⟩ := findB_get hi
    exact findB_some ((hm _).2 (List.mem_of_getElem? h1)) h2
  | fuel =>
    obtain ⟨rfl, ⟨i, b, hi, hb, -⟩, j, hj⟩ := h
    obtain ⟨b, h1, h2⟩ := findB_get hi
    obtain ⟨k, h3⟩ := findB_some (q := fun b => b.2 == .fuel) ((hm _).2 (List.mem_of_getElem? h1)) h2
    obtain ⟨c, h4, h5⟩ := findB_get h3
    exact ⟨rfl, ⟨k, c, h3, h4, hd.2 _ ((hm _).1 (List.mem_of_getElem? h4)) (by simpa using h5)⟩, findSlot_perm hj hd hm⟩

theorem EB.src {cx : ParSpec.Cx} {bs nx} (j : Nat) (h : EB cx bs nx) (hd : Det bs) : EB cx (srcV j bs) nx :=
  ⟨fun n s p hn => (h.1 n s p hn).perm hd fun _ => srcV_mem, fun b hb => h.2.1 b (srcV_mem.1 hb), h.2.2⟩

/-- the counter of a loop's step; no other name is at slot 0 -/
theorem EB.fuel {cx : ParSpec.Cx} {bs nx} (n : List Nat) (h : EB cx bs nx) (h1 : 1 ≤ nx) (cx' : ParSpec.Cx) (he : cx'.env = (n, 0, .fuel) :: cx.env)
    (h0 : ∀ n s sh, findEnv cx.env n = some (s, .sh sh) → 0 < s) (hd : cx'.defs = cx.defs) (hr : cx'.sres.ok = true) : EB cx' ((0, .fuel) :: bs) nx := by
  have hF : BindOk ((0, .fuel) :: bs) 0 .fuel := ⟨rfl, ⟨0, _, by simp [findB], rfl, rfl⟩, 0, by simp [findSlot]⟩
  refine ⟨fun m s p hn => ?_, fun b hb => ?_, hr, hd ▸ h.2.2.2.1, fun m s p hn => ?_⟩
  rotate_left 2
  · rw [he, findEnv_cons] at hn; split at hn
    · cases hn; rfl
    · exact h.2.2.2.2 _ _ _ hn
  · rw [he, findEnv_cons] at hn
    split at hn
    · cases hn; exact hF
    · have := h.1 m s p hn
      cases p with
      | sh sh => obtain ⟨i, hi⟩ := this; exact ⟨i + 1, findSlot_push hi (by have := h0 _ _ _ hn; omega)⟩
      | inp => obtain ⟨i, hi⟩ := this; exact ⟨i + 1, by simp [findB, hi]⟩
      | fuel => obtain ⟨rfl, -⟩ := this; exact hF
  · rcases List.mem_cons.1 hb with rfl | hb
    · simpa [Ps.width] using h1
    · exact h.2.1 b hb

/-! ## defs -/
/-- the annotated body `b` of a def with header `di`; `defs`: the earlier defs.  The headers are those with words for bytes (`DefI.words`) -/
inductive DSh (defs : List DefI) (di : DefI) (da : DefA) : Na → Prop
  | plain {b ty} (hk : da.kind ≠ 1) (hF : Ps.fuel ∉ di.params)
      (hb : STy ⟨defs, none, .uw⟩ (srcV di.cj (binders 0 di.params [])) false da.npw b ty da.nslots) (ht : tyOk di.res ty = true) (hc : Cl di.res) : DSh defs di da b
  | loop {ps z tz n1 s ts x} (hk : da.kind = 1) (hp : di.params = .fuel :: ps) (hF : Ps.fuel ∉ ps)
      (hz : STy ⟨defs, none, .uw⟩ (srcV di.cj (binders 0 di.params [])) false da.npw z tz n1) (htz : tyOk di.res tz = true)
      (hs : STy ⟨defs, some (di.name, ps), di.res⟩ ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) true n1 s ts da.nslots)
      (hts : x = di.res ∧ ts.join (.s di.res) = some (.s x)) (hc : Cl di.res) : DSh defs di da (.loop z s)

theorem pDef_shape (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (hdo : ∀ d ∈ defs, d.res.ok = true) (h : pDef fuel defs ts = some (di, da, r)) :
    (∃ b, annot da.body (sd ts) = some (b, sd r) ∧ DSh (defs.map DefI.words) (DefI.words di) da b) ∧ di.res.ok = true ∧ (di.params.flatMap Ps.kinds).length = da.npw ∧ findDef defs di.name = none := by
  obtain ⟨hpd_u, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 =>
    have hF : Ps.fuel ∉ ps := by rw [hps]; exact NanoMain.stateKinds_nf hpd_u _
    have hty' := arrows_ok _ _ _ _ hty
    have hro : res.ok = true := by rw [hres]; exact hty' _ (List.mem_reverse.1 (by rw [hrev]; exact List.mem_cons_self ..))
    have hpo : ∀ p ∈ ps, p.ok = true := by
      rw [hps]; exact state_ok _ _ fun t ht => hty' _ (List.mem_reverse.1 (by rw [hrev]; exact List.mem_cons_of_mem _ (List.mem_reverse.1 (List.mem_of_mem_eraseIdx ht))))
    have hF' : Ps.fuel ∉ ps.map wPs := by simpa [wPs_fuel] using hF
    simp only [NanoMain.width_sum] at hnpw
    subst hnpw
    have hb0 : ∀ b ∈ [((0 : Nat), Ps.fuel)], b.1 + b.2.width ≤ 1 := by simp [Ps.width]
    have hd : Det (binders 1 (ps.map wPs) [(0, .fuel)]) := binders_det _ 1 _ ⟨by simp +contextual, by simp⟩ hb0 hF'
    have eZ := pExpr_shape hz (srcV j (binders 1 (ps.map wPs) [(0, .fuel)])) ((lay_EB (NanoMain.mkEnv_lay 1 ps _ envZ heZ) hF hb0 rfl (lay_NB (NanoMain.mkEnv_lay 1 ps _ envZ heZ) rfl hpo hdo rfl)).src j hd)
    have eS := pExpr_shape hs ((0, .fuel) :: srcV j (binders 1 (ps.map wPs) [(0, .fuel)]))
      (((lay_EB (cx := { defs, env := envS.reverse, self := none }) (NanoMain.mkEnv_lay 1 ps _ envS heS) hF hb0 rfl (lay_NB (NanoMain.mkEnv_lay 1 ps _ envS heS) rfl hpo hdo rfl)).src j hd |>.mono (mE hz)).fuel nb
        (Nat.le_trans (Nat.le_add_right 1 _) (mE hz)) _ rfl (fun n s sh hn => by
          obtain ⟨i, _, _, e1⟩ := NanoMain.mkEnv_lay 1 ps _ envS heS _ (List.mem_reverse.1 (NanoMain.findEnv_mem hn)); have e2 : s = 1 + _ := e1; omega) rfl hro)
    obtain ⟨az, a1, a2⟩ := eZ
    obtain ⟨as, a3, a4⟩ := eS
    refine ⟨⟨.loop az as, ?_, ?_⟩, hro, by simp [Ps.kinds]; omega, by simpa using hfr⟩
    rotate_left
    · have hts' : (wTy ts').join (.s (wSh res)) = some (.s (wSh sh)) := by
        have := wTy_join hts.2; rw [hts.1, wTy_s (Sh.ok_ne hro)] at this; rw [hts.1]; exact this
      exact .loop (ps := ps.map wPs) (x := wSh sh) rfl (by simp [DefI.words, wPs]) hF' (a2 false (by simp)) (wTy_ok htz) (a4 true (by simp)) ⟨by rw [hts.1]; rfl, hts'⟩ (wSh_cl _)
    have e1 : sd (.k (if hpd_u then 21 else 1) :: .id name :: .k 8 :: r) = sd r3 := by
      rw [sd_def, sd_id, sd_k _ (by decide) (by decide) (by decide), pArrows_sd _ _ _ _ hty,
        sd_k _ (by decide) (by decide) (by decide), armPre_sd _ _ _ _ hz0, sd_num, armPat_sd _ _ _ _ _ (Nat.le_refl _) hz1]
    have e2 : sd (.k 18 :: r4) = sd r6 := by
      rw [sd_k _ (by decide) (by decide) (by decide), armPre_sd _ _ _ _ hs0, sd_id, sd_k _ (by decide) (by decide) (by decide), sd_num,
        armPat_sd _ _ _ _ _ (Nat.le_refl _) hs1]
    rw [e1]; rw [e2] at a1
    simp only [annot, bind, a1, a3, Option.bind_some, pure]
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 =>
    obtain ⟨hlay, hnpw⟩ := NanoMain.bindSlots_lay groups 0 _ env ps npw hsl
    have hF : Ps.fuel ∉ ps := by have := NanoMain.bindSlots_nf groups 0 hpd_u; rw [hsl] at this; exact this
    subst hnpw
    have hF' : Ps.fuel ∉ ps.map wPs := by simpa [wPs_fuel] using hF
    have hpo : ∀ p ∈ ps, p.ok = true := by have := slots_ok groups 0 hpd_u (binders_ty _ _ _ _ _ hbi); rw [hsl] at this; exact this
    obtain ⟨a, a1, a2⟩ := pExpr_shape hb (binders 0 (ps.map wPs) []) (lay_EB hlay hF (by simp) rfl (lay_NB hlay rfl hpo hdo rfl))
    refine ⟨⟨a, ?_, .plain (ParSpec.kindOf_ne _) hF' (by have := a2 false (by simp); rwa [← srcV_zero (binders 0 (ps.map wPs) [])] at this) (wTy_ok htb) (wSh_cl _)⟩, (ty_ok _).2 _ _ _ hty, by simp, by simpa using hfr⟩
    rw [sd_def, sd_id, pBinders_sd _ _ _ _ _ hbi, sd_k _ (by decide) (by decide) (by decide),
      (pTy_sd _).2 _ _ _ hty, sd_k _ (by decide) (by decide) (by decide)]
    exact a1

/-- the defs `as`, from position `i` of the headers `ds`, with their annotated bodies `bs` -/
inductive PSh (ds : List DefI) : Nat → List DefA → Sd → List Na → Prop
  | nil {i} : PSh ds i [] ([], []) []
  | cons {i da as st b st' bs di} (hi : ds[i]? = some di) (hid : da.id = i) (ha : annot da.body st = some (b, st')) (hs : DSh ((ds.take i).map DefI.words) (DefI.words di) da b)
      (hw : (di.params.flatMap Ps.kinds).length = da.npw) (hn : findDef (ds.take i) di.name = none) (h : PSh ds (i + 1) as st' bs) :
      PSh ds i (da :: as) st (b :: bs)

theorem pDefs_shape (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    (∀ d ∈ defs, d.res.ok = true) → pDefs fuel f defs ts = some (ds, as) → ∃ bs, (∃ nw, ds = defs ++ nw ∧ nw.length = as.length) ∧ PSh ds defs.length as (sd ts) bs
  | 0, _, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, _, h => by
    simp only [pDefs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], ⟨[], by simp⟩, .nil⟩
  | f + 1, defs, t :: ts, ds, as, hdo, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨b, h1, h2⟩, h0, h3, h4⟩ := pDef_shape fuel defs _ di da r hdo hd
    have hid := (NanoMain.pDef_ok fuel defs _ di da r hd).2.1
    obtain ⟨bs, ⟨nw, rfl, hl⟩, hP⟩ := pDefs_shape fuel f (defs ++ [di]) r ds' as' (fun d hd => (List.mem_append.1 hd).elim (hdo d) (fun h => by rw [List.mem_singleton.1 h]; exact h0)) hr
    refine ⟨b :: bs, ⟨di :: nw, by simp, by simp [hl]⟩, ?_⟩
    have ht : (defs ++ [di] ++ nw).take defs.length = defs := by rw [List.append_assoc, List.take_left']; rfl
    refine .cons (di := di) (by simp) hid h1 (by rw [ht]; exact h2) h3 (by rw [ht]; exact h4) (by simpa using hP)

end ExprSpec
