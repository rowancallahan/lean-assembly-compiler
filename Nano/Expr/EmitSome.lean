/- Nano/Expr/EmitSome: **a parsed program that passes the number rule has a Lean term**: `emitAll` is `some` (`emitAll_some`).

`STy` (ShapeP) gives the shape of every node, `NumSpec.ty` says which plain numbers are Nat.  The emitter checks both again while it writes the term; here is the
proof that no check fails.  The emitter's binder stack is the parser's with the kind `nt` for the slots that hold a Nat (`natBs`). -/
import Nano.Expr.ShapeP
import Nano.Expr.Correct
set_option linter.constructorNameAsVariable false
namespace ExprSpec
open ParSpec NumSpec

/-! ## the number rule, one step at a time -/
section rule
variable {ks N N' : List Nat} {x t : T}

theorem ty_const {v} (h : ty ks N x (.const v) = some (t, N')) : fit x .num = some t ∧ N' = N := by
  obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact ⟨h1, rfl⟩
theorem ty_loc {s w} (h : ty ks N x (.loc s w) = some (t, N')) : fit x (if s ∈ N then .nat else .u) = some t ∧ N' = N := by
  obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact ⟨h1, rfl⟩

theorem ty_bin {op a b} (h : ty ks N x (.bin op a b) = some (t, N')) : ∃ p N1 q r, ty ks N .num a = some (p, N1) ∧ ty ks N1 .num b = some (q, N') ∧
    p ≠ .nat ∧ q ≠ .nat ∧ r ≠ .num ∧ r ≠ .nat ∧ fit x r = some t := by
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, N1⟩, h1, ⟨q, N2⟩, h2, h3⟩ := h
  simp only at h2 h3
  split at h3
  · obtain ⟨r, h3, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨t', h5, h6⟩ := Option.map_eq_some_iff.1 h4
    cases h6
    split at h3
    · rename_i h7; cases h3; refine ⟨p, N1, q, _, h1, h2, ?_, h7.2, by decide, by decide, h5⟩; rcases h7.1 with rfl | rfl <;> decide
    · cases h3
  · obtain ⟨r, k3, k4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨t', h5, h6⟩ := Option.map_eq_some_iff.1 k4
    obtain ⟨j, h7, h8⟩ := Option.bind_eq_some_iff.1 k3
    cases h6
    clear h3 k3 k4
    refine ⟨p, N1, q, r, h1, h2, ?_, ?_, ?_, ?_, h5⟩ <;> clear h1 h2 h5 <;> rintro rfl <;> revert h7 h8
    · cases q <;> cases ev b <;> cases j <;> simp [join, opT]
    · cases p <;> cases ev b <;> cases j <;> simp [join, opT]
    · cases j <;> simp [opT]
    · cases j <;> simp [opT]

theorem ty_ite {c a b t1 e1} (h : ty ks N x (.ite c a b t1 e1) = some (t, N')) : ∃ p N1 q N2 p' N3 q' j, ty ks N .num a = some (p, N1) ∧
    ty ks N1 .num b = some (q, N2) ∧ (join (ev b) p q = some j ∧ j ≠ .ar) ∧ ty ks N2 x t1 = some (p', N3) ∧ ty ks N3 x e1 = some (q', N') ∧
    (if x = .num then branch (ev e1) p' q' = some t else q' = t) := by
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, N1⟩, h1, ⟨q, N2⟩, h2, h3⟩ := h
  simp only at h3
  split at h3
  · cases h3
  · rename_i hj
    simp only [Option.bind_eq_some_iff] at h3
    obtain ⟨⟨p', N3⟩, h4, ⟨q', N4⟩, h5, h6⟩ := h3
    cases hj' : join (ev b) p q with
    | none => simp [hj'] at hj
    | some j =>
      refine ⟨p, N1, q, N2, p', N3, q', j, h1, h2, ⟨hj', by rintro rfl; simp [hj'] at hj⟩, h4, ?_⟩
      simp only at h6
      split at h6
      · rename_i hx; obtain ⟨t', h7, h8⟩ := Option.map_eq_some_iff.1 h6; cases h8; exact ⟨h5, by simp only [hx, ite_true] at h7 ⊢; exact h7⟩
      · rename_i hx; cases h6; exact ⟨h5, by simp only [hx, ite_false]⟩

theorem ty_let {s w v b} (h : ty ks N x (.letE s w v b) = some (t, N')) : ∃ p N1, ty ks N .num v = some (p, N1) ∧ x ≠ .num ∧ p ≠ .ar ∧
    ty ks (if p = .num ∨ p = .nat then N1 ++ [s] else N1) x b = some (t, N') := by
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, N1⟩, h1, h2⟩ := h
  simp only at h2
  split at h2
  · cases h2
  · rename_i hx; rw [not_or] at hx; exact ⟨p, N1, h1, hx.1, hx.2, h2⟩

theorem ty_pair {cs} (h : ty ks N x (.pair cs) = some (t, N')) : x ≠ .nat ∧ t = .u ∧ tys ks N x false cs = some N' := by
  simp only [ty] at h
  split at h
  · cases h
  · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact ⟨‹_›, rfl, h1⟩
theorem ty_call {i as} (h : ty ks N x (.call i as) = some (t, N')) : x ≠ .nat ∧ t = .u ∧ tys ks N .u (ks.getD i 0 == 1) as = some N' := by
  simp only [ty] at h
  split at h
  · cases h
  · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact ⟨‹_›, rfl, h1⟩
theorem ty_prim {p as} (h : ty ks N x (.prim p as) = some (t, N')) : fit x (if p = 1 then .nat else .u) = some t ∧ tys ks N .u false as = some N' := by
  simp only [ty, Option.bind_eq_some_iff] at h
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨n, h3, h4⟩ := Option.map_eq_some_iff.1 h2; cases h4; exact ⟨h1, h3⟩
theorem ty_cont {e} (h : ty ks N x (.cont e) = some (t, N')) : ∃ p, ty ks N .u e = some (p, N') := by
  simp only [ty] at h
  split at h
  · cases h
  · obtain ⟨⟨p, n⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact ⟨p, h1⟩
theorem tys_cons {f c cs} (h : tys ks N x f (c :: cs) = some N') : ∃ p N1, ty ks N (if f then .nat else x) c = some (p, N1) ∧ (f = true ∨ p = .u ∨ p = .um) ∧
    tys ks N1 x false cs = some N' := by
  simp only [tys, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, N1⟩, h1, h2⟩ := h
  simp only at h2
  split at h2
  · exact ⟨p, N1, h1, ‹_›, h2⟩
  · cases h2
end rule

theorem erase_flat (as : List Na) : (mkFlatA as).erase = mkPairFlat (Na.eraseL as) := by
  match as with
  | [c] => rfl
  | [] => rfl
  | _ :: _ :: _ => rfl

/-- the rule adds only slots of the expression's own variables -/
def Grow (N : List Nat) (nx : Nat) (N' : List Nat) (nx' : Nat) : Prop := nx ≤ nx' ∧ (∀ s ∈ N, s ∈ N') ∧ ∀ s ∈ N', s ∈ N ∨ (nx ≤ s ∧ s < nx')
theorem Grow.refl (N nx) : Grow N nx N nx := ⟨Nat.le_refl _, fun _ h => h, fun _ h => .inl h⟩
theorem Grow.trans {N a N1 b N2 c} (h : Grow N a N1 b) (h' : Grow N1 b N2 c) : Grow N a N2 c := by
  refine ⟨Nat.le_trans h.1 h'.1, fun s hs => h'.2.1 s (h.2.1 s hs), fun s hs => ?_⟩
  have := h.1; have := h'.1
  rcases h'.2.2 s hs with h1 | h1
  · rcases h.2.2 s h1 with h2 | h2
    · exact .inl h2
    · exact .inr ⟨h2.1, by omega⟩
  · exact .inr ⟨by omega, h1.2⟩

theorem grow_let {N1 : List Nat} {n1 w n2 : Nat} {N' : List Nat} {p : T} (hw : 0 < w) (h : Grow (if p = .num ∨ p = .nat then N1 ++ [n1] else N1) (n1 + w) N' n2) :
    Grow N1 n1 N' n2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun s hs => h2 s (by split <;> simp [hs]), fun s hs => ?_⟩
  rcases h3 s hs with h4 | h4
  · split at h4
    · rcases List.mem_append.1 h4 with h5 | h5
      · exact .inl h5
      · simp at h5; exact .inr ⟨by omega, by omega⟩
    · exact .inl h4
  · exact .inr ⟨by omega, h4.2⟩

theorem ty_grow {C : SC} {ks : List Nat} {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') :
    ∀ N x t N', ty ks N x a.erase = some (t, N') → Grow N nx N' nx' := by
  refine STy.rec (C := C) (motive_1 := fun _ _ nx a _ nx' _ => ∀ N x t N', ty ks N x a.erase = some (t, N') → Grow N nx N' nx')
    (motive_2 := fun _ nx _ as nx' _ => (∀ N x f N', tys ks N x f (Na.eraseL as) = some N' → Grow N nx N' nx') ∧ (as = [] → nx' = nx) ∧
      ∀ c, as = [c] → ∀ N x t N', ty ks N x c.erase = some (t, N') → Grow N nx N' nx')
    ?const ?loc ?inp ?bin ?ite ?letE ?letP ?pair ?call ?self ?prim ?nil ?cont ?anil ?ainp ?acons h
  case const => intro bs tl nx v N x t N' h; rw [(ty_const h).2]; exact .refl _ _
  case loc => intro bs tl nx s i sh _ N x t N' h; rw [(ty_loc h).2]; exact .refl _ _
  case inp => intro bs tl nx s _ N x t N' h; rw [(ty_loc h).2]; exact .refl _ _
  case bin =>
    intro bs tl nx op a ta n1 b tb n2 _ _ _ _ _ ia ib N x t N' h
    obtain ⟨p, N1, q, u, h1, h2, _⟩ := ty_bin h
    exact (ia _ _ _ _ h1).trans (ib _ _ _ _ h2)
  case ite =>
    intro bs tl nx c a ta n1 b tb n2 t tt n3 e te n4 y _ _ _ _ _ _ _ _ ia ib it ie N x r N' h
    obtain ⟨p, N1, q, N2, p', N3, q', j, h1, h2, _, h4, h5, _⟩ := ty_ite h
    exact ((ia _ _ _ _ h1).trans (ib _ _ _ _ h2)).trans ((it _ _ _ _ h4).trans (ie _ _ _ _ h5))
  case letE =>
    intro bs tl nx v tv n1 s b tb n2 _ _ _ _ iv ib N x r N' h
    obtain ⟨p, N1, h1, _, _, h2⟩ := ty_let h
    exact (iv _ _ _ _ h1).trans (grow_let (width_pos s) (ib _ _ _ _ h2))
  case letP =>
    intro bs tl nx v tv n1 l rr b tb n2 _ _ _ _ iv ib N x r N' h
    obtain ⟨p, N1, h1, _, _, h2⟩ := ty_let h
    exact (iv _ _ _ _ h1).trans (grow_let (w := l.width + rr.width) (by have := width_pos l; omega) (by rw [← Nat.add_assoc]; exact ib _ _ _ _ h2))
  case pair =>
    intro bs tl nx a ta n1 sa b tb n2 sb _ _ _ _ ia ib N x r N' h
    obtain ⟨_, _, h⟩ := ty_pair h
    obtain ⟨p, N1, h1, _, h2⟩ := tys_cons h
    obtain ⟨p, N2, h3, _, h4⟩ := tys_cons h2
    simp [Na.eraseL, tys] at h4; subst h4
    exact (ia _ _ _ _ h1).trans (ib _ _ _ _ h3)
  case call => intro bs tl nx i d as n1 _ _ ia N x r N' h; exact ia.1 _ _ _ _ (ty_call h).2.2
  case self =>
    intro bs tl nx sn sps as n1 _ _ _ ia N x r N' h
    obtain ⟨p, N1, h1, _, h2⟩ := tys_cons (ty_call h).2.2
    rw [(ty_loc h1).2] at h2; exact ia.1 _ _ _ _ h2
  case prim => intro bs tl nx t p ps rs as n1 _ _ _ ia N x r N' h; exact ia.1 _ _ _ _ (ty_prim h).2
  case nil => intro bs tl nx lst N x r N' h; have := (ty_prim h).2; simp [tys] at this; subst this; exact .refl _ _
  case cont =>
    intro bs nx sn sps as n1 _ _ _ hne ia N x r N' h
    obtain ⟨p, h1⟩ := ty_cont h
    rw [erase_flat] at h1
    match as, ia, h1 with
    | [c], ia, h1 => exact ia.2.2 c rfl _ _ _ _ h1
    | c :: d :: as, ia, h1 => exact ia.1 N .u false N' (ty_pair h1).2.2
  case anil => intro bs nx; exact ⟨fun N x f N' h => by simp [Na.eraseL, tys] at h; subst h; exact .refl _ _, fun _ => rfl, fun c h => by cases h⟩
  case ainp => intro bs nx ps as n1 _ _ ia; exact ia
  case acons =>
    intro bs nx p ps a ta n1 as n2 _ _ _ _ i1 i2
    refine ⟨fun N x f N' h => ?_, fun h => (by cases h), fun c hc N x t N' h => ?_⟩
    · obtain ⟨p, N1, h1, _, h2⟩ := tys_cons h
      exact (i1 _ _ _ _ h1).trans (i2.1 _ _ _ _ h2)
    · cases hc; rw [i2.2.1 rfl]; exact i1 _ _ _ _ h

theorem args_nil_some {C : SC} {bs nx ps nx'} (h : SArgs C bs nx ps [] nx') : nx' = nx := by
  generalize he : ([] : List Na) = as at h
  induction ps generalizing nx with
  | nil => cases h; rfl
  | cons p ps ih =>
    cases h with
    | inp _ h => exact ih h
    | cons => cases he

theorem args_grow {C : SC} {ks : List Nat} {bs nx ps as nx'} (h : SArgs C bs nx ps as nx') :
    ∀ N f N', tys ks N .u f (Na.eraseL as) = some N' → Grow N nx N' nx' := by
  induction ps generalizing nx as with
  | nil => cases h; intro N f N' h; simp [Na.eraseL, tys] at h; subst h; exact .refl _ _
  | cons p ps ih =>
    cases h with
    | inp _ h => exact ih h
    | cons _ h1 _ h2 =>
      intro N f N' h
      obtain ⟨q, N1, h3, _, h4⟩ := tys_cons h
      exact (ty_grow h1 _ _ _ _ h3).trans (ih h2 _ _ _ h4)

/-! ## the emitter's binder stack -/
/-- the binder stack with the Nat slots `Nf` marked -/
def natBs (Nf : List Nat) (bs : Bs) : Bs := bs.map fun b => (b.1, if b.2 = .sh .uw ∧ b.1 ∈ Nf then .sh .nt else b.2)

theorem nb_slot {Nf : List Nat} : ∀ {bs : Bs} {s i sh}, findSlot s bs = some (i, sh) →
    findSlot s (natBs Nf bs) = some (i, if sh = .uw ∧ s ∈ Nf then .nt else sh)
  | (s', p) :: bs, s, i, sh, h => by
    have key : ∀ q, (findSlot s bs).map (fun x => (x.1 + 1, x.2)) = some (i, sh) → (match q with | .sh _ => s' ≠ s | _ => True) →
        findSlot s ((s', q) :: natBs Nf bs) = some (i, if sh = .uw ∧ s ∈ Nf then .nt else sh) := by
      intro q hq hne
      obtain ⟨⟨j, s1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hq; cases h2
      cases q <;> simp_all [findSlot, nb_slot h1]
    show findSlot s ((s', _) :: natBs Nf bs) = _
    cases p with
    | sh sh' =>
      simp only [findSlot] at h
      split at h
      · rename_i e; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst e
        by_cases h1 : sh' = .uw ∧ s' ∈ Nf
        · simp [h1, findSlot]
        · have h2 : ¬ ((s', Ps.sh sh').2 = .sh .uw ∧ (s', Ps.sh sh').1 ∈ Nf) := by simpa using h1
          rw [ite_eq_right h2, ite_eq_right h1]; simp [findSlot]
      · rename_i hne; exact key _ h (by split <;> first | exact hne | trivial)
    | inp => exact key _ h (by simp)
    | fuel => exact key _ h (by simp)

theorem nb_findB {Nf : List Nat} {q : Ps → Bool} (h1 : q (.sh .uw) = q (.sh .nt)) : ∀ bs : Bs, findB (fun b => q b.2) (natBs Nf bs) = findB (fun b => q b.2) bs
  | [] => rfl
  | b :: bs => by
    have : q (if b.2 = .sh .uw ∧ b.1 ∈ Nf then .sh .nt else b.2) = q b.2 := by split <;> simp_all
    show findB _ ((b.1, _) :: natBs Nf bs) = _
    simp only [findB, this, nb_findB h1 bs]

theorem nb_inp {Nf : List Nat} {bs : Bs} (h : hasInp bs) : ∃ i, inpX (natBs Nf bs) = some (.bv i) := by
  obtain ⟨i, h⟩ := h; exact ⟨i, by simp only [inpX, nb_findB (q := fun p => p == .inp) rfl, h, Option.map_some]⟩

theorem nb_fuel {Nf : List Nat} {bs : Bs} (h : hasFuel bs) :
    ∃ i b, findB (fun b => b.2 == .fuel) (natBs Nf bs) = some i ∧ (natBs Nf bs)[i]? = some b ∧ b.1 = 0 := by
  obtain ⟨i, b, h1, h2, h3⟩ := h
  exact ⟨i, (b.1, if b.2 = .sh .uw ∧ b.1 ∈ Nf then .sh .nt else b.2), by rw [nb_findB (q := fun p => p == .fuel) rfl, h1], by simp only [natBs, List.getElem?_map, h2, Option.map_some], h3⟩

theorem nb_fresh {Nf : List Nat} {bs : Bs} {nx : Nat} (h : ∀ b ∈ bs, b.1 + b.2.width ≤ nx) : fresh nx (natBs Nf bs) = true := by
  simp only [fresh, natBs, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq]
  intro b hb; have := h b hb
  split
  · rename_i e; rw [e.1] at this; exact this
  · exact this

theorem nb_nat {Nf : List Nat} {bs : Bs} {s : Nat} (h : s ∈ Nf) : (s, Ps.sh .nt) :: natBs Nf bs = natBs Nf ((s, .sh .uw) :: bs) := by simp [natBs, h]
theorem nb_u {Nf : List Nat} {bs : Bs} {s : Nat} {p : Ps} (h : s ∉ Nf) : (s, p) :: natBs Nf bs = natBs Nf ((s, p) :: bs) := by simp [natBs, h]

/-! ## types and shapes -/
def shOf : Ty → Sh | .s s => s | _ => .uw

/-- a value of type `y` where shape `s` is asked for -/
def Mt (s : Sh) (y : Ty) : Prop := y = .s s ∨ (y = .lit ∧ s = .uw) ∨ y = .bot

theorem join_inv {a b y : Ty} (h : a.join b = some y) : (a = .bot ∧ y = b) ∨ (b = .bot ∧ y = a) ∨ (a = .lit ∧ b = .s .uw ∧ y = .s .uw) ∨
    (a = .s .uw ∧ b = .lit ∧ y = .s .uw) ∨ (a = b ∧ y = b) := by
  unfold Ty.join at h; split at h
  · cases h
  · cases h
  · cases h; simp
  · cases h; simp
  · cases h; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · cases h; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · split at h
    · cases h; simp_all
    · cases h
theorem inp_join {a b y : Ty} (h : a.join b = some y) : a ≠ .inp ∧ b ≠ .inp := by
  unfold Ty.join at h; split at h <;> simp_all <;> subst h <;> simp
theorem mt_join {s : Sh} {a b y : Ty} (h : a.join b = some y) (hm : Mt s y) : Mt s a ∧ Mt s b := by
  unfold Mt at *
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> simp [← hm]
theorem nt_join {a b y : Ty} (h : a.join b = some y) (ha : a ≠ .bot) (hb : b ≠ .bot) (hm : y = .s .nt ∨ y = .lit) :
    (a = .s .nt ∨ a = .lit) ∧ (b = .s .nt ∨ b = .lit) := by
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
theorem shOf_join {a b y : Ty} (h : a.join b = some y) (ha : a ≠ .bot) (hb : b ≠ .bot) : shOf a = shOf y ∧ shOf b = shOf y := by
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [shOf]
theorem isU_join {a b y : Ty} (h : a.join b = some y) (ha : a ≠ .bot) (hb : b ≠ .bot) (hy : isU y = true) : isU a = true ∧ isU b = true := by
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [isU]
theorem U_join {a b y : Ty} (h : a.join b = some y) (ha : isU a = true ∨ a = .s .nt) (hb : isU b = true ∨ b = .s .nt) : isU y = true ∨ y = .s .nt := by
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [isU]
theorem bot_join {a b y : Ty} (h : a.join b = some y) (ha : a ≠ .bot) (hb : b ≠ .bot) : y ≠ .bot := by
  rcases join_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem shOf_U {y : Ty} (h : isU y = true) : shOf y = .uw := by cases y <;> simp_all [isU, shOf]; split at h <;> simp_all
theorem shOf_ty {y : Ty} {s : Sh} (h : tyShape y = some s) : shOf y = s := by
  cases y <;> simp only [tyShape] at h
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h
  · cases h
theorem mt_ty {y : Ty} {s : Sh} (h : tyShape y = some s) : Mt s y ∧ y ≠ .bot ∧ y ≠ .inp ∧ y ≠ .s .nt := by
  cases y <;> simp only [tyShape] at h
  · split at h <;> cases h; rename_i hn; exact ⟨.inl rfl, by simp, by simp, by rintro h; cases h; exact hn rfl⟩
  · cases h; exact ⟨.inr (.inl ⟨rfl, rfl⟩), by simp, by simp, by simp⟩
  · cases h
  · cases h
theorem U_ne {y : Ty} (h : isU y = true) : y ≠ .bot ∧ y ≠ .inp := by constructor <;> rintro rfl <;> cases h

theorem branch_num {e : Bool} {p q r : T} (h : branch e p q = some r) :
    ((r = .num ∨ r = .nat) → (p = .num ∨ p = .nat) ∧ (q = .num ∨ q = .nat)) ∧ (r ≠ .nat → p ≠ .nat ∧ q ≠ .nat) ∧
    (r ≠ .num → r ≠ .nat → (p ≠ .num ∧ p ≠ .nat) ∨ (q ≠ .num ∧ q ≠ .nat)) := by
  revert h; cases e <;> cases p <;> cases q <;> cases r <;> decide
theorem join_num {e : Bool} {p q r : T} (h : join e p q = some r) (hr : r ≠ .ar) :
    ((p = .num ∨ p = .nat) ∧ (q = .num ∨ q = .nat)) ∨ (p ≠ .nat ∧ q ≠ .nat ∧ ((p ≠ .num ∧ p ≠ .nat) ∨ (q ≠ .num ∧ q ≠ .nat))) := by
  revert h hr; cases e <;> cases p <;> cases q <;> cases r <;> decide

/-! ## what the emitter gets from its surroundings -/
structure Ctx (C : SC) (cx : Cx) (ks Nf : List Nat) : Prop where
  nat : ∀ s, cx.nat s = true ↔ s ∈ Nf
  call : ∀ i d, C.defs[i]? = some d → cx.defs[i]? = some d ∧ nameS d.name ≠ cx.self.1 ∧ (ks.getD i 0 == 1) = (d.params.head? == some .fuel) ∧
    .fuel ∉ d.params.tail
  self : ∀ sn sps, C.self = some (sn, sps) → cx.loop = true ∧ cx.self.2 = sps ∧ .fuel ∉ sps ∧ cx.res = C.res ∧ (ks.getD C.defs.length 0 == 1) = true ∧
    ∃ d, cx.defs[C.defs.length]? = some d ∧ nameS d.name = cx.self.1 ∧ d.params = .fuel :: sps ∧ d.res = C.res

/-- the emitter's result on `a`, by what the number rule was asked (`x`) and answered (`t`) -/
structure EOk (cx : Cx) (B : Bs) (tl : Bool) (a : Na) (y : Ty) (x t : T) : Prop where
  nb : tl = false → y ≠ .bot
  u : x = .u → ∀ s, Mt s y → (tl = true → s = cx.res) → ∃ X sh, emit cx B (some s) a = some (X, sh) ∧ agree s sh = true ∧ (y ≠ .bot → sh = some s)
  k : x = .nat → (y = .s .nt ∨ y = .lit) → ∃ X, emit cx B (some .nt) a = some (X, some .nt)
  n0 : x = .num → t ≠ .nat → ∀ exp, (exp = none ∨ exp = some (shOf y)) → ∃ X, emit cx B exp a = some (X, some (shOf y))
  n1 : x = .num → (t = .num ∨ t = .nat) → isU y = true → (∃ X, emit cx B (some .nt) a = some (X, some .nt)) ∧ natE cx.nat B a = true
  n2 : x = .num → t ≠ .num → t ≠ .nat → natE cx.nat B a = false
  n3 : x = .num → ∀ s, natPair cx.nat B s a = false
  n4 : x = .num → (t = .num ∨ t = .nat) → isU y = true ∨ y = .s .nt

/-- a node whose emitted shape does not depend on what is asked for -/
theorem EOk.fix {cx B tl a rs x t X} (h : ∀ exp, emit cx B exp a = some (X, some rs)) (hk : x = .nat → rs = .nt) (hn : x = .num → t ≠ .num)
    (hn' : x = .num → t = .nat → rs = .nt) (h1 : natE cx.nat B a = false) (h2 : ∀ s, natPair cx.nat B s a = false) : EOk cx B tl a (.s rs) x t where
  nb _ := by simp
  u _ s hm _ := by
    rcases hm with h3 | h3 | h3
    · cases h3; exact ⟨X, _, h _, by simp [agree], fun _ => rfl⟩
    · cases h3.1
    · cases h3
  k hx _ := by cases hk hx; exact ⟨X, h _⟩
  n0 _ _ exp _ := ⟨X, h exp⟩
  n1 hx ht hU := by
    rcases ht with ht | ht
    · exact absurd ht (hn hx)
    · rw [hn' hx ht] at hU; cases hU
  n2 _ _ _ := h1
  n3 _ := h2
  n4 hx ht := by
    rcases ht with ht | ht
    · exact absurd ht (hn hx)
    · exact .inr (by rw [hn' hx ht])

theorem fit_u {x t : T} (h : fit x .u = some t) : x ≠ .nat ∧ t = .u := by cases x <;> cases h <;> simp
theorem fit_u' {x t : T} (h : fit x .u = some t) : t ≠ .num ∧ t ≠ .nat := by cases x <;> cases h <;> simp

/-- slots below `nx`: the final list `Nf` is the list so far -/
def HN (N : List Nat) (nx : Nat) (Nf : List Nat) : Prop := ∀ s, s < nx → (s ∈ Nf ↔ s ∈ N)
theorem HN.back {N1 n1 N2 n2 Nf} (h : HN N2 n2 Nf) (g : Grow N1 n1 N2 n2) : HN N1 n1 Nf := fun s hs => by
  have := g.1
  rw [h s (by omega)]
  exact ⟨fun h1 => (g.2.2 s h1).resolve_right (by omega), g.2.1 s⟩
theorem Grow.lt {N nx N' nx'} (g : Grow N nx N' nx') (h : ∀ s ∈ N, s < nx) : ∀ s ∈ N', s < nx' := fun s hs => by
  have := g.1; rcases g.2.2 s hs with h1 | h1
  · have := h s h1; omega
  · exact h1.2

/-- what holds of the binders in scope: they end below `nx`, none is a Nat for the parser, and only words are in `Nf` -/
structure BI (bs : Bs) (nx : Nat) (Nf : List Nat) : Prop where
  lo : ∀ b ∈ bs, b.1 + b.2.width ≤ nx
  nt : ∀ s, (s, Ps.sh .nt) ∉ bs
  uw : ∀ s sh, (s, Ps.sh sh) ∈ bs → s ∈ Nf → sh = .uw
theorem BI.mono {bs nx nx' Nf} (h : BI bs nx Nf) (hle : nx ≤ nx') : BI bs nx' Nf := ⟨fun b hb => Nat.le_trans (h.lo b hb) hle, h.nt, h.uw⟩
theorem BI.push {bs nx Nf sh} (h : BI bs nx Nf) (h1 : sh ≠ .nt) (h2 : nx ∈ Nf → sh = .uw) : BI ((nx, .sh sh) :: bs) (nx + sh.width) Nf := by
  refine ⟨fun b hb => ?_, fun s hs => ?_, fun s sh' hs hN => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_refl _
    · have := h.lo b hb; omega
  · rcases List.mem_cons.1 hs with e | hs
    · cases e; exact h1 rfl
    · exact h.nt s hs
  · rcases List.mem_cons.1 hs with e | hs
    · cases e; exact h2 hN
    · exact h.uw s sh' hs hN

theorem args_inp {cx : Cx} {B : Bs} {ps : List Ps} {as : List Na} {xs : List X} {i : Nat} (hi : inpX B = some (.bv i)) (h : args cx B ps as = some xs) :
    ∃ ys, args cx B (.inp :: ps) as = some ys := by
  cases as with
  | nil => simp only [args] at h ⊢; simp only [inps, hi, h, bind, Option.bind_some]; exact ⟨_, rfl⟩
  | cons a as =>
    simp only [args, leadInp] at h ⊢
    rcases hl : leadInp ps with ⟨n, qs⟩
    rw [hl] at h
    cases qs with
    | nil => cases h
    | cons p qs =>
      simp only [bind, hi, Option.bind_some] at h
      have key : ∃ ix, ((emit cx B (some (psSh p)) a).bind fun y => if y.2 ≠ some (psSh p) then none else
          (args cx B qs as).bind fun z => some (List.replicate n ix ++ y.1 :: z)) = some xs := by
        split at h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨ix, h⟩ := key
      obtain ⟨⟨X, sx⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      simp only at h2
      split at h2
      · cases h2
      · rename_i h3
        obtain ⟨r, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
        simp only [Nat.add_one_ne_zero, ite_false, hi, bind, Option.bind_some, h1, h3, h4]; exact ⟨_, rfl⟩

theorem args_cons_some {cx : Cx} {B : Bs} {p : Ps} {ps : List Ps} {a : Na} {as : List Na} {X : X} {xs : List ExprSpec.X} (hp : p ≠ .inp)
    (h1 : emit cx B (some (psSh p)) a = some (X, some (psSh p))) (h2 : args cx B ps as = some xs) : ∃ ys, args cx B (p :: ps) (a :: as) = some ys := by
  have hl : leadInp (p :: ps) = (0, p :: ps) := by cases p <;> first | exact absurd rfl hp | rfl
  simp only [args, hl, bind, ite_true, Option.bind_some, h1, ne_eq, not_true_eq_false, ite_false, h2]; exact ⟨_, rfl⟩

theorem mapM_some {α β : Type} {g : α → Option β} : ∀ (l : List α), (∀ q ∈ l, ∃ y, g q = some y) → ∃ ys, l.mapM g = some ys
  | [], _ => ⟨[], by simp⟩
  | q :: l, h => by
    obtain ⟨y, h1⟩ := h q (by simp); obtain ⟨ys, h2⟩ := mapM_some l fun q hq => h q (by simp [hq])
    exact ⟨y :: ys, by simp [List.mapM_cons, h1, h2]⟩

/-- the statement for the arguments of a call or a CONTINUE -/
structure AOk (cx : Cx) (ks Nf : List Nat) (bs : Bs) (nx : Nat) (ps : List Ps) (as : List Na) (nx' : Nat) : Prop where
  len : (ps.filter (· != .inp)).length = as.length
  inp : .inp ∈ ps → hasInp bs
  all : ∀ N f N', tys ks N .u f (Na.eraseL as) = some N' → HN N' nx' Nf → (∀ s ∈ N, s < nx) → BI bs nx Nf → f = (ps.head? == some .fuel) → .fuel ∉ ps.tail →
    ∃ xs, args cx (natBs Nf bs) ps as = some xs
  one : ∀ c, as = [c] → .fuel ∉ ps → ∀ N t N', ty ks N .u c.erase = some (t, N') → HN N' nx' Nf → (∀ s ∈ N, s < nx) → BI bs nx Nf →
    ∃ p X, ps.filter (· != .inp) = [p] ∧ emit cx (natBs Nf bs) (some (psSh p)) c = some (X, some (psSh p))

theorem mt_ps {p : Ps} {y : Ty} (hp : p ≠ .inp) (hf : p ≠ .fuel) (h : tyMatch p y = true) : Mt (psSh p) y ∧ y ≠ .bot ∧ y ≠ .inp := by
  cases p with
  | inp => exact absurd rfl hp
  | fuel => exact absurd rfl hf
  | sh s =>
    cases y with
    | s s' => simp only [tyMatch, beq_iff_eq] at h; subst h; exact ⟨.inl rfl, by simp, by simp⟩
    | lit => cases s <;> simp [tyMatch] at h; exact ⟨.inr (.inl ⟨rfl, rfl⟩), by simp, by simp⟩
    | _ => simp [tyMatch] at h
theorem nt_fuel {y : Ty} (h : tyMatch .fuel y = true) : (y = .s .nt ∨ y = .lit) ∧ y ≠ .inp := by
  cases y with
  | s s' => cases s' <;> simp [tyMatch] at h; simp
  | lit => simp
  | _ => simp [tyMatch] at h
theorem fuel_head {ps : List Ps} (h : Ps.fuel ∉ ps) : ((ps.head? == some .fuel) = false) := by
  cases ps with
  | nil => rfl
  | cons q ps => simp only [List.mem_cons, not_or] at h; simp only [List.head?_cons, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun e => h.1 e.symm

theorem prim_info {t p ps rs} (h : primSig t = some (p, ps, rs)) (h5 : p ≠ 5) :
    (∃ n, primInfo p = (n, ps, rs)) ∧ ¬ (p = 5 ∨ p = 0 ∨ 9 < p) ∧ .fuel ∉ ps ∧ (p = 1 ↔ rs = .nt) := by
  unfold primSig at h
  split at h
  case h_10 => cases h
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; first | exact absurd rfl h5 | exact ⟨⟨_, rfl⟩, by decide, by decide, by decide⟩)

theorem emit_cont_some {cx : Cx} {B : Bs} {i : Nat} (h1 : cx.loop = true) (h2 : findB (fun b => b.2 == .fuel) B = some i) (e : Na) :
    emit cx B (some cx.res) (.cont e) = if (cx.self.2.filter (· != .inp)).length = 1 then
        (cx.self.2.find? (· != .inp)).bind fun p => (emit cx B (some (psSh p)) e).bind fun y => if y.2 ≠ some (psSh p) then none else
          (cx.self.2.mapM fun q => if q == .inp then inpX B else some y.1).bind fun xs => some (apps (.c cx.self.1 []) (mv cx.j (.bv i :: xs)), none)
      else match e with
        | .pair cs => (args cx B cx.self.2 cs).bind fun xs => some (apps (.c cx.self.1 []) (mv cx.j (.bv i :: xs)), none)
        | _ => none := by
  rw [emit.eq_def]
  show (if _ then _ else _) = _
  rw [ite_eq_right (by simp [h1])]
  show (findB _ B).bind _ = _
  rw [h2]; rfl

theorem emit_ok {C : SC} {cx : Cx} {ks Nf : List Nat} (K : Ctx C cx ks Nf) {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') :
    ∀ N x t N', ty ks N x a.erase = some (t, N') → HN N' nx' Nf → (∀ s ∈ N, s < nx) → BI bs nx Nf → y ≠ .inp → (tl = true → x = .u) →
      EOk cx (natBs Nf bs) tl a y x t := by
  refine STy.rec (C := C) (motive_1 := fun bs tl nx a y nx' _ => ∀ N x t N', ty ks N x a.erase = some (t, N') → HN N' nx' Nf → (∀ s ∈ N, s < nx) →
      BI bs nx Nf → y ≠ .inp → (tl = true → x = .u) → EOk cx (natBs Nf bs) tl a y x t)
    (motive_2 := fun bs nx ps as nx' _ => AOk cx ks Nf bs nx ps as nx')
    ?const ?loc ?inp ?bin ?ite ?letE ?letP ?pair ?call ?self ?prim ?nil ?cont ?anil ?ainp ?acons h
  case const =>
    intro bs tl nx v N x t N' h _ _ _ _ _
    obtain ⟨h1, -⟩ := ty_const h
    refine ⟨fun _ => by simp, fun hx s hm _ => ?_, fun _ _ => ⟨_, rfl⟩, fun _ _ exp he => ?_, fun _ _ _ => ⟨⟨_, rfl⟩, rfl⟩, fun hx ht _ => ?_, fun _ _ => rfl,
      fun _ _ => .inl rfl⟩
    · rcases hm with h2 | h2 | h2
      · cases h2
      · obtain ⟨-, rfl⟩ := h2; exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
      · cases h2
    · rcases he with rfl | rfl <;> exact ⟨_, rfl⟩
    · subst hx; cases h1; exact absurd rfl ht
  case loc =>
    intro bs tl nx s i sh hs N x t N' h hN hlt hB _ _
    obtain ⟨h1, rfl⟩ := ty_loc h
    have hm := findSlot_mem hs
    have hsn : s < nx := by have := hB.lo _ hm; have := width_pos sh; simp only [Ps.width] at *; omega
    have hf := nb_slot (Nf := Nf) hs
    have hw := width_pos sh
    by_cases hsN : s ∈ Nf
    · have := hB.uw s sh hm hsN; subst this
      simp only [hsN, and_self, ite_true] at hf
      rw [ite_eq_left ((hN s hsn).1 hsN)] at h1
      have he : ∀ exp, emit cx (natBs Nf bs) exp (.loc s 1) = some (.bv i, some .nt) := fun exp => by
        simp only [emit, hf, bind, Option.bind_some, Sh.width]; rfl
      refine ⟨fun _ => by simp, fun hx => ?_, fun _ h2 => ?_, fun hx ht => ?_, fun _ _ _ => ⟨⟨_, he _⟩, by simp [natE, hf, Sh.width]⟩, fun hx _ ht => ?_, fun _ _ => rfl,
        fun _ _ => .inl rfl⟩
      · subst hx; cases h1
      · simp at h2
      · subst hx; cases h1; exact absurd rfl ht
      · subst hx; cases h1; exact absurd rfl ht
    · simp only [hsN, and_false, ite_false] at hf
      rw [ite_eq_right (fun h => hsN ((hN s hsn).2 h))] at h1
      have hnt : sh ≠ .nt := by rintro rfl; exact hB.nt s hm
      refine .fix (X := .bv i) (fun exp => ?_) (fun hx => absurd hx (fit_u h1).1) (fun _ => (fit_u' h1).1) (fun _ ht => absurd ht (fit_u' h1).2) ?_ (fun _ => rfl)
      · simp only [emit, hf, bind, Option.bind_some, hw, and_self, ite_true]
      · simp only [natE, hf]; cases sh <;> simp_all
  case inp => intro bs tl nx s _ N x t N' _ _ _ _ hi; exact absurd rfl hi
  case bin =>
    intro bs tl nx op a ta n1 b tb n2 hop sa hua sb hub ia ib N x t N' h hN hlt hB _ _
    obtain ⟨p, N1, q, r, h1, h2, hp, hq, hr, hr', h3⟩ := ty_bin h
    have ga := ty_grow sa _ _ _ _ h1; have gb := ty_grow sb _ _ _ _ h2
    have ea := ia _ _ _ _ h1 (hN.back gb) hlt hB (U_ne hua).2 (by simp)
    have eb := ib _ _ _ _ h2 hN (ga.lt hlt) (hB.mono ga.1) (U_ne hub).2 (by simp)
    obtain ⟨X, h4⟩ := ea.n0 rfl hp (some .uw) (.inr (by rw [shOf_U hua]))
    obtain ⟨Y, h5⟩ := eb.n0 rfl hq (some .uw) (.inr (by rw [shOf_U hub]))
    rw [shOf_U hua] at h4; rw [shOf_U hub] at h5
    refine .fix (X := binX op X Y) (fun exp => ?_) (fun hx => ?_) (fun hx ht => ?_) (fun hx ht => ?_) rfl (fun _ => rfl)
    · simp only [emit, h4, h5, bind, Option.bind_some]; exact ite_eq_left ⟨trivial, trivial, hop⟩
    · subst hx; cases r <;> simp_all [fit]
    · subst hx; cases h3; exact absurd ht hr
    · subst hx; cases h3; exact absurd ht hr'
  case ite =>
    intro bs tl nx c a ta n1 b tb n2 t1 tt n3 e1 te n4 y hc sa hua sb hub st se hj ia ib it ie N x t N' h hN hlt hB hi htl
    obtain ⟨p, N1, q, N2, p', N3, q', j, h1, h2, ⟨hj1, hj2⟩, h4, h5, h6⟩ := ty_ite h
    have ga := ty_grow sa _ _ _ _ h1; have gb := ty_grow sb _ _ _ _ h2; have gt := ty_grow st _ _ _ _ h4; have ge := ty_grow se _ _ _ _ h5
    have hN3 := hN.back ge; have hN2 := hN3.back gt; have hN1 := hN2.back gb
    have l1 := ga.lt hlt; have l2 := gb.lt l1; have l3 := gt.lt l2
    have B1 := hB.mono ga.1; have B2 := B1.mono gb.1; have B3 := B2.mono gt.1
    have ea := ia _ _ _ _ h1 hN1 hlt hB (U_ne hua).2 (by simp)
    have eb := ib _ _ _ _ h2 hN2 l1 B1 (U_ne hub).2 (by simp)
    have hni := inp_join hj
    have et := it _ _ _ _ h4 hN3 l2 B2 hni.1 htl
    have ee := ie _ _ _ _ h5 hN l3 B3 hni.2 htl
    -- the condition
    have hcond : ∃ n X Y, (natE cx.nat (natBs Nf bs) a && natE cx.nat (natBs Nf bs) b) = n ∧
        emit cx (natBs Nf bs) (some (if n = true then .nt else .uw)) a = some (X, some (if n = true then .nt else .uw)) ∧
        emit cx (natBs Nf bs) (some (if n = true then .nt else .uw)) b = some (Y, some (if n = true then .nt else .uw)) := by
      rcases join_num hj1 hj2 with ⟨hp, hq⟩ | ⟨hp, hq, hor⟩
      · obtain ⟨⟨X, h7⟩, h8⟩ := ea.n1 rfl hp hua
        obtain ⟨⟨Y, h9⟩, h10⟩ := eb.n1 rfl hq hub
        exact ⟨true, X, Y, by simp [h8, h10], h7, h9⟩
      · obtain ⟨X, h7⟩ := ea.n0 rfl hp (some .uw) (.inr (by rw [shOf_U hua]))
        obtain ⟨Y, h8⟩ := eb.n0 rfl hq (some .uw) (.inr (by rw [shOf_U hub]))
        rw [shOf_U hua] at h7; rw [shOf_U hub] at h8
        refine ⟨false, X, Y, ?_, h7, h8⟩
        rcases hor with h9 | h9
        · simp [ea.n2 rfl h9.1 h9.2]
        · simp [eb.n2 rfl h9.1 h9.2]
    obtain ⟨n, X, Y, hn, hX, hY⟩ := hcond
    -- the branches
    have fin : ∀ exp r Z W zs ws, emit cx (natBs Nf bs) exp t1 = some (Z, zs) → emit cx (natBs Nf bs) exp e1 = some (W, ws) → (exp <|> zs <|> ws) = some r →
        agree r zs = true → agree r ws = true → ∃ V, emit cx (natBs Nf bs) exp (.ite c a b t1 e1) = some (V, some r) := by
      intro exp r Z W zs ws k1 k2 k3 k4 k5
      simp only [emit, hn, hX, hY, k1, k2, k3, bind, Option.bind_some]; exact ⟨_, ite_eq_left ⟨trivial, trivial, hc, k4, k5⟩⟩
    refine ⟨fun h => bot_join hj (et.nb h) (ee.nb h), fun hx s hm hs => ?_, fun hx hy => ?_, fun hx ht exp he => ?_, fun hx ht hU => ?_, fun hx k1 k2 => ?_, fun _ _ => rfl, fun hx ht => ?_⟩
    · obtain ⟨m1, m2⟩ := mt_join hj hm
      obtain ⟨Z, zs, k1, k2, _⟩ := et.u hx s m1 hs
      obtain ⟨W, ws, k4, k5, _⟩ := ee.u hx s m2 hs
      obtain ⟨V, k7⟩ := fin _ s _ _ _ _ k1 k4 rfl k2 k5
      exact ⟨V, _, k7, by simp [agree], fun _ => rfl⟩
    · have ht : tl = false := by cases tl with | false => rfl | true => rw [htl rfl] at hx; cases hx
      obtain ⟨m1, m2⟩ := nt_join hj (et.nb ht) (ee.nb ht) hy
      obtain ⟨Z, k1⟩ := et.k hx m1; obtain ⟨W, k2⟩ := ee.k hx m2
      exact fin _ .nt _ _ _ _ k1 k2 rfl rfl rfl
    all_goals
      have htf : tl = false := by cases tl with | false => rfl | true => rw [htl rfl] at hx; cases hx
      have hbt := et.nb htf; have hbe := ee.nb htf
      rw [ite_eq_left hx] at h6
      obtain ⟨b1, b2, b3⟩ := branch_num h6
    · obtain ⟨o1, o2⟩ := shOf_join hj hbt hbe
      obtain ⟨Z, k1⟩ := et.n0 hx (b2 ht).1 exp (by rw [o1]; exact he)
      obtain ⟨W, k2⟩ := ee.n0 hx (b2 ht).2 exp (by rw [o2]; exact he)
      rw [o1] at k1; rw [o2] at k2
      exact fin _ _ _ _ _ _ k1 k2 (by rcases he with rfl | rfl <;> rfl) (by simp [agree]) (by simp [agree])
    · obtain ⟨u1, u2⟩ := isU_join hj hbt hbe hU
      obtain ⟨⟨Z, k1⟩, k2⟩ := et.n1 hx (b1 ht).1 u1
      obtain ⟨⟨W, k3⟩, k4⟩ := ee.n1 hx (b1 ht).2 u2
      exact ⟨fin _ _ _ _ _ _ k1 k3 rfl rfl rfl, by simp [natE, k2, k4]⟩
    · rcases b3 k1 k2 with h9 | h9
      · simp [natE, et.n2 hx h9.1 h9.2]
      · simp [natE, ee.n2 hx h9.1 h9.2]
    · exact U_join hj (et.n4 hx (b1 ht).1) (ee.n4 hx (b1 ht).2)
  case letE =>
    intro bs tl nx v tv n1 s b tb n2 sv hs sb hi iv ib N x t N' h hN hlt hB _ htl
    obtain ⟨p, N1, h1, hx0, hp, h2⟩ := ty_let h
    have gv := ty_grow sv _ _ _ _ h1; have gb := ty_grow sb _ _ _ _ h2
    have hws := width_pos s
    have hN1 : HN N1 n1 Nf := hN.back (grow_let hws gb)
    have l1 := gv.lt hlt; have B1 := hB.mono gv.1
    obtain ⟨mv, hvb, hvi, hvn⟩ := mt_ty hs
    have ev := iv _ _ _ _ h1 hN1 hlt hB hvi (by simp)
    have hn1 : n1 ∈ Nf ↔ (p = .num ∨ p = .nat) := by
      rw [hN n1 (by have := gb.1; omega)]
      constructor
      · intro h3; rcases gb.2.2 _ h3 with h4 | h4
        · split at h4
          · assumption
          · exact absurd (l1 _ h4) (by omega)
        · omega
      · intro h3; exact gb.2.1 _ (by simp [h3])
    have hnp : natPair cx.nat (natBs Nf bs) n1 v = false := ev.n3 rfl n1
    -- the body, for whatever the surroundings ask
    have key : ∃ V sh', (emit cx (natBs Nf bs) (if (cx.nat n1 && natE cx.nat (natBs Nf bs) v) = true then some .nt else none) v = some (V, some sh')) ∧ sh'.width = s.width ∧
        ((cx.nat n1 && natE cx.nat (natBs Nf bs) v) = true → sh' = .nt) ∧ (n1, Ps.sh sh') :: natBs Nf bs = natBs Nf ((n1, .sh s) :: bs) ∧ (n1 ∈ Nf → s = .uw) := by
      by_cases hpn : p = .num ∨ p = .nat
      · have hU := (ev.n4 rfl hpn).resolve_right hvn
        have hsu : s = .uw := by rw [← shOf_ty hs, shOf_U hU]
        subst hsu
        obtain ⟨⟨V, h3⟩, h4⟩ := ev.n1 rfl hpn hU
        have hin := hn1.2 hpn
        have hb : (cx.nat n1 && natE cx.nat (natBs Nf bs) v) = true := by rw [(K.nat n1).2 hin, h4]; rfl
        exact ⟨V, .nt, by rw [ite_eq_left hb]; exact h3, rfl, fun _ => rfl, nb_nat hin, fun _ => rfl⟩
      · have hin : n1 ∉ Nf := fun h3 => hpn (hn1.1 h3)
        have hb : ¬ (cx.nat n1 && natE cx.nat (natBs Nf bs) v) = true := by
          intro h3; exact hin ((K.nat n1).1 (Bool.and_eq_true_iff.1 h3).1)
        obtain ⟨V, h3⟩ := ev.n0 rfl (fun h => hpn (.inr h)) none (.inl rfl)
        rw [shOf_ty hs] at h3
        exact ⟨V, s, by rw [ite_eq_right hb]; exact h3, rfl, fun h => absurd h hb, nb_u hin, fun h => absurd h hin⟩
    obtain ⟨V, sh', k1, k2, k3, k4, k5⟩ := key
    have B2 := B1.push (sh := s) (fun e => (mt_ty (tyShape_hasN hs)).2.2.2 (by rw [e])) k5
    have l2 : ∀ q ∈ (if p = .num ∨ p = .nat then N1 ++ [n1] else N1), q < n1 + s.width := by
      intro q hq; split at hq
      · rcases List.mem_append.1 hq with h3 | h3
        · have := l1 q h3; omega
        · simp at h3; omega
      · have := l1 q hq; omega
    have eb := ib _ _ _ _ h2 hN l2 B2 hi htl
    have fin : ∀ exp Z zs, emit cx (natBs Nf ((n1, .sh s) :: bs)) exp b = some (Z, zs) → ∃ W, emit cx (natBs Nf bs) exp (.letE false n1 s.width v b) = some (W, zs) := by
      intro exp Z zs h3
      simp only [emit, Bool.not_false, Bool.true_and, hnp, Bool.false_eq_true, ite_false, bind]
      rw [k1]; simp only [Option.bind_some]
      rw [ite_eq_right (not_not_intro ⟨k2, nb_fresh B1.lo, k3⟩), k4, h3]; exact ⟨_, rfl⟩
    refine ⟨eb.nb, fun hx s' hm hr => ?_, fun hx hy => ?_, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0⟩
    · obtain ⟨Z, zs, h3, h4, h5⟩ := eb.u hx s' hm hr
      obtain ⟨W, h6⟩ := fin _ _ _ h3; exact ⟨W, zs, h6, h4, h5⟩
    · obtain ⟨Z, h3⟩ := eb.k hx hy; exact fin _ _ _ h3
  case letP =>
    intro bs tl nx v tv n1 l rr b tb n2 sv hs sb hi iv ib N x t N' h hN hlt hB _ htl
    obtain ⟨p, N1, h1, hx0, hp, h2⟩ := ty_let h
    have gv := ty_grow sv _ _ _ _ h1; have gb := ty_grow sb _ _ _ _ h2
    rw [Nat.add_assoc] at gb
    have hwl := width_pos l; have hwr := width_pos rr
    have hN1 : HN N1 n1 Nf := hN.back (grow_let (by omega) gb)
    have l1 := gv.lt hlt; have B1 := hB.mono gv.1
    obtain ⟨mv, hvb, hvi, hvn⟩ := mt_ty hs
    have ev := iv _ _ _ _ h1 hN1 hlt hB hvi (by simp)
    have hpn : ¬ (p = .num ∨ p = .nat) := by
      intro hpn; have hU := (ev.n4 rfl hpn).resolve_right hvn
      have := shOf_ty hs; rw [shOf_U hU] at this; cases this
    rw [ite_eq_right hpn] at gb h2
    have hin : ∀ q, n1 ≤ q → q < n1 + (l.width + rr.width) → q ∉ Nf := by
      intro q h3 h4 h5
      rw [hN q (by have := gb.1; omega)] at h5
      rcases gb.2.2 _ h5 with h6 | h6
      · have := l1 q h6; omega
      · omega
    have hnp : natPair cx.nat (natBs Nf bs) n1 v = false := ev.n3 rfl n1
    obtain ⟨V, k1⟩ := ev.n0 rfl (fun h => hpn (.inr h)) none (.inl rfl)
    rw [shOf_ty hs] at k1
    have hln : l ≠ .nt ∧ rr ≠ .nt := by
      have := tyShape_hasN hs; constructor <;> rintro rfl <;> simp [tyShape, Sh.hasN] at this
    have B2 := (B1.push (sh := l) hln.1 (fun h => absurd h (hin n1 (Nat.le_refl _) (by omega)))).push (sh := rr) hln.2
      (fun h => absurd h (hin _ (by omega) (by omega)))
    have eb := ib _ _ _ _ h2 hN (fun q hq => by have := l1 q hq; omega) B2 hi htl
    have k4 : (n1 + l.width, Ps.sh rr) :: (n1, .sh l) :: natBs Nf bs = natBs Nf ((n1 + l.width, .sh rr) :: (n1, .sh l) :: bs) := by
      rw [nb_u (hin n1 (Nat.le_refl _) (by omega)), nb_u (hin _ (by omega) (by omega))]
    have fin : ∀ s' Z zs, emit cx (natBs Nf ((n1 + l.width, .sh rr) :: (n1, .sh l) :: bs)) (some s') b = some (Z, zs) → agree s' zs = true →
        ∃ W, emit cx (natBs Nf bs) (some s') (.letE true n1 (l.width + rr.width) v b) = some (W, some s') := by
      intro s' Z zs h3 h4
      simp only [emit, Bool.not_true, Bool.false_and, hnp, Bool.false_eq_true, ite_false, bind, k1, Option.bind_some, ite_true]
      rw [ite_eq_right (not_not_intro ⟨rfl, nb_fresh B1.lo, fun h => by cases h⟩), k4, h3]
      simp only [Option.bind_some, show ((some s' : Option Sh) <|> zs) = some s' from rfl, h4, ite_true]; exact ⟨_, rfl⟩
    refine ⟨eb.nb, fun hx s' hm hr => ?_, fun hx hy => ?_, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0⟩
    · obtain ⟨Z, zs, h3, h4, _⟩ := eb.u hx s' hm hr
      obtain ⟨W, h6⟩ := fin _ _ _ h3 h4; exact ⟨W, _, h6, by simp [agree], fun _ => rfl⟩
    · obtain ⟨Z, h3⟩ := eb.k hx hy; exact fin _ _ _ h3 rfl
  case pair =>
    intro bs tl nx a ta n1 sa b tb n2 sb Sa ha Sb hb ia ib N x t N' h hN hlt hB _ _
    obtain ⟨hx, rfl, h0⟩ := ty_pair h
    obtain ⟨p, N1, h1, hp, h2⟩ := tys_cons h0
    obtain ⟨q, N2, h3, hq, h4⟩ := tys_cons h2
    simp only [Na.eraseL, tys, Option.some.injEq] at h4; subst h4
    have ga := ty_grow Sa _ _ _ _ h1; have gb := ty_grow Sb _ _ _ _ h3
    obtain ⟨ma, ab, ai, an⟩ := mt_ty ha; obtain ⟨mb, bb, bi, bn⟩ := mt_ty hb
    have ea := ia _ _ _ _ h1 (hN.back gb) hlt hB ai (by simp)
    have eb := ib _ _ _ _ h3 hN (ga.lt hlt) (hB.mono ga.1) bi (by simp)
    have hp' : p ≠ .num ∧ p ≠ .nat := by rcases hp with h | rfl | rfl <;> first | cases h | decide
    have hq' : q ≠ .num ∧ q ≠ .nat := by rcases hq with h | rfl | rfl <;> first | cases h | decide
    have fin : ∀ exp X Y, emit cx (natBs Nf bs) (expSplit exp).1 a = some (X, some sa) → emit cx (natBs Nf bs) (expSplit exp).2 b = some (Y, some sb) →
        agree sa (expSplit exp).1 = true → agree sb (expSplit exp).2 = true → ∃ V, emit cx (natBs Nf bs) exp (.pair [a, b]) = some (V, some (.p sa sb)) := by
      intro exp X Y k1 k2 k3 k4
      simp only [emit, k1, k2, k3, k4, bind, Option.bind_some, and_self, ite_true]; exact ⟨_, rfl⟩
    refine ⟨fun _ => by simp, fun hx' s hm _ => ?_, fun hx' => absurd hx' hx, fun hx' _ exp he => ?_, fun _ h5 => by simp at h5, fun _ _ _ => rfl, fun hx' s => ?_, fun _ h5 => by simp at h5⟩
    · rcases hm with h5 | h5 | h5
      · cases h5
        obtain ⟨X, sx, k1, _, k2⟩ := ea.u hx' sa ma (by simp)
        obtain ⟨Y, sy, k3, _, k4⟩ := eb.u hx' sb mb (by simp)
        rw [k2 ab] at k1; rw [k4 bb] at k3
        obtain ⟨V, k5⟩ := fin (some (.p sa sb)) X Y k1 k3 (by simp [agree, expSplit]) (by simp [agree, expSplit])
        exact ⟨V, _, k5, by simp [agree], fun _ => rfl⟩
      · cases h5.1
      · cases h5
    · have h6 := ea.n0 hx' hp'.2; have h7 := eb.n0 hx' hq'.2
      rw [shOf_ty ha] at h6; rw [shOf_ty hb] at h7
      rcases he with rfl | rfl
      · obtain ⟨X, k1⟩ := h6 none (.inl rfl); obtain ⟨Y, k2⟩ := h7 none (.inl rfl); exact fin none X Y k1 k2 rfl rfl
      · obtain ⟨X, k1⟩ := h6 (some sa) (.inr rfl); obtain ⟨Y, k2⟩ := h7 (some sb) (.inr rfl)
        exact fin (some (.p sa sb)) X Y k1 k2 (by simp [agree, expSplit]) (by simp [agree, expSplit])
    · simp [natPair, ea.n2 hx' hp'.1 hp'.2, eb.n2 hx' hq'.1 hq'.2]
  case call =>
    intro bs tl nx i d as n1 hd _ ia N x t N' h hN hlt hB _ _
    obtain ⟨hx, rfl, h0⟩ := ty_call h
    obtain ⟨k1, k2, k3, k4⟩ := K.call i d hd
    obtain ⟨xs, h1⟩ := ia.all _ _ _ h0 hN hlt hB k3 k4
    exact .fix (X := apps (.c (nameS d.name) []) (mv d.cj xs)) (fun exp => by simp only [emit, k1, bind, Option.bind_some, k2, ite_false, h1])
      (fun h => absurd h hx) (fun _ => by decide) (fun _ h => by cases h) rfl (fun _ => rfl)
  case self =>
    intro bs tl nx sn sps as n1 hs hf _ ia N x t N' h hN hlt hB _ _
    obtain ⟨hx, rfl, h0⟩ := ty_call h
    obtain ⟨k1, k2, k3, k4, k5, d, k6, k7, k8, k9⟩ := K.self sn sps hs
    obtain ⟨p, N1, h1, _, h2⟩ := tys_cons h0
    rw [(ty_loc h1).2] at h2
    obtain ⟨xs, h3⟩ := ia.all _ _ _ h2 hN hlt hB (fuel_head k3).symm (fun h => k3 (List.mem_of_mem_tail h))
    obtain ⟨i, bb, f1, f2, f3⟩ := nb_fuel (Nf := Nf) hf
    refine .fix (X := apps (.c (nameS d.name) []) (mv d.cj (.bv i :: xs))) (fun exp => ?_) (fun h => absurd h hx) (fun _ => by decide) (fun _ h => by cases h) rfl (fun _ => rfl)
    simp only [emit, k6, bind, Option.bind_some, k7, k1, ite_true, Bool.true_eq_false, ite_false, emitSelf, k8, List.head?_cons, ne_eq, not_true_eq_false, f1, f2, f3, isFuelAt,
      beq_self_eq_true, Bool.and_self, List.drop_succ_cons, List.drop_zero, h3, k9]
  case prim =>
    intro bs tl nx tg p ps rs as n1 hp h5 _ ia N x t N' h hN hlt hB _ _
    obtain ⟨h1, h⟩ := ty_prim h
    obtain ⟨⟨n, k1⟩, k2, k3, k4⟩ := prim_info hp h5
    obtain ⟨xs, h3⟩ := ia.all _ _ _ h hN hlt hB (fuel_head k3).symm (fun h => k3 (List.mem_of_mem_tail h))
    refine .fix (X := apps (.c n []) xs) (fun exp => ?_) (fun hx => ?_) (fun hx => ?_) (fun hx ht => ?_) rfl (fun _ => rfl)
    · simp only [emit, k2, ite_false, k1, h3, bind, Option.bind_some]
    · subst hx; split at h1
      · exact k4.1 ‹_›
      · cases h1
    · subst hx; split at h1 <;> cases h1 <;> decide
    · subst hx; split at h1
      · exact k4.1 ‹_›
      · cases h1; cases ht
  case nil =>
    intro bs tl nx lst N x t N' h _ _ _ _ _
    have h1 := (ty_prim h).1
    exact .fix (X := if lst then (.app (.c "List.nil" [0]) (.c "UInt8" [])) else (.c "bnew" [])) (fun exp => by cases lst <;> rfl) (fun hx => absurd hx (fit_u h1).1)
      (fun _ => (fit_u' h1).1) (fun _ ht => absurd ht (fit_u' h1).2) rfl (fun _ => rfl)
  case cont =>
    intro bs nx sn sps as n1 hs hf _ hne ia N x t N' h hN hlt hB _ htl
    obtain ⟨p, h1⟩ := ty_cont h
    rw [erase_flat] at h1
    obtain ⟨k1, k2, k3, k4, _⟩ := K.self sn sps hs
    have hx := htl rfl; subst hx
    obtain ⟨i, bb, f1, f2, f3⟩ := nb_fuel (Nf := Nf) hf
    refine ⟨fun h => by (cases h), fun _ s hm hr => ?_, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    have hr := hr rfl; subst hr
    suffices ∃ X, emit cx (natBs Nf bs) (some cx.res) (.cont (mkFlatA as)) = some (X, none) by
      obtain ⟨X, hX⟩ := this; exact ⟨X, none, hX, rfl, fun h => absurd rfl h⟩
    have hlen := ia.len
    have hself : cx.self.2 = sps := k2
    match as, ia, h1, hne, hlen with
    | [c], ia, h1, _, hlen =>
      obtain ⟨q, X, h2, h3⟩ := ia.one c rfl k3 _ _ _ h1 hN hlt hB
      have hfind : sps.find? (· != .inp) = some q := by rw [← List.head?_filter, h2]; rfl
      obtain ⟨xs, h4⟩ := mapM_some (g := fun q => if q == Ps.inp then inpX (natBs Nf bs) else some X) sps (fun q hq => by
        by_cases h5 : q = .inp
        · subst h5; obtain ⟨j, h6⟩ := nb_inp (Nf := Nf) (ia.inp hq); exact ⟨.bv j, by simp only [beq_self_eq_true, ite_true, h6]⟩
        · exact ⟨X, by simp [h5]⟩)
      rw [emit_cont_some k1 f1]
      simp only [hself, hlen, List.length_cons, List.length_nil, Nat.zero_add, ite_true, hfind, Option.bind_some, mkFlatA, h3, ne_eq, not_true_eq_false, ite_false, h4]; exact ⟨_, rfl⟩
    | c :: d :: as, ia, h1, _, hlen =>
      obtain ⟨xs, h4⟩ := ia.all _ _ _ (ty_pair h1).2.2 hN hlt hB (fuel_head k3).symm (fun h => k3 (List.mem_of_mem_tail h))
      rw [emit_cont_some k1 f1]
      simp only [hself, hlen, List.length_cons, Nat.add_eq_right, Nat.add_one_ne_zero, ite_false, mkFlatA, h4, Option.bind_some]; exact ⟨_, rfl⟩
  case anil =>
    intro bs nx
    exact ⟨rfl, fun h => by simp at h, fun N f N' _ _ _ _ _ _ => ⟨[], by simp [args, inps]⟩, fun c h => by cases h⟩
  case ainp =>
    intro bs nx ps as n1 hI _ ia
    obtain ⟨i, hi⟩ := nb_inp (Nf := Nf) hI
    refine ⟨by simpa using ia.len, fun _ => hI, fun N f N' h hN hlt hB hf hF => ?_, fun c hc hF N t N' h hN hlt hB => ?_⟩
    · simp only [List.tail_cons] at hF
      have : f = (ps.head? == some .fuel) := by rw [hf, fuel_head hF]; rfl
      obtain ⟨xs, h1⟩ := ia.all N f N' h hN hlt hB this (fun h => hF (List.mem_of_mem_tail h))
      exact args_inp hi h1
    · simp only [List.mem_cons, not_or] at hF
      obtain ⟨p, X, h1, h2⟩ := ia.one c hc hF.2 N t N' h hN hlt hB
      exact ⟨p, X, by simpa using h1, h2⟩
  case acons =>
    intro bs nx p ps a ta n1 as n2 hp Sa hm Ss ia is
    refine ⟨by simp [hp, is.len], fun h => ?_, fun N f N' h hN hlt hB hf hF => ?_, fun c hc hF N t N' h hN hlt hB => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hp
      · exact is.inp h
    · simp only [List.tail_cons] at hF
      obtain ⟨q, N1, h1, _, h2⟩ := tys_cons h
      have ga := ty_grow Sa _ _ _ _ h1
      have hgr : Grow N1 n1 N' n2 := by
        exact args_grow Ss _ _ _ h2
      obtain ⟨xs, h3⟩ := is.all _ _ _ h2 hN (ga.lt hlt) (hB.mono ga.1) (fuel_head hF).symm (fun h => hF (List.mem_of_mem_tail h))
      by_cases hpf : p = .fuel
      · subst hpf
        have hf : f = true := by rw [hf]; rfl
        subst hf
        obtain ⟨m1, m2⟩ := nt_fuel hm
        obtain ⟨X, h4⟩ := (ia _ _ _ _ h1 (hN.back hgr) hlt hB m2 (by simp)).k rfl m1
        exact args_cons_some hp h4 h3
      · have hf : f = false := by rw [hf]; simp [hpf]
        subst hf
        obtain ⟨m1, m2, m3⟩ := mt_ps hp hpf hm
        obtain ⟨X, sh, h4, _, h5⟩ := (ia _ _ _ _ h1 (hN.back hgr) hlt hB m3 (by simp)).u rfl _ m1 (by simp)
        rw [h5 m2] at h4; exact args_cons_some hp h4 h3
    · cases hc
      simp only [List.mem_cons, not_or] at hF
      obtain ⟨m1, m2, m3⟩ := mt_ps hp (fun e => hF.1 e.symm) hm
      have hn : n2 = n1 := args_nil_some Ss
      subst hn
      obtain ⟨X, sh, h4, _, h5⟩ := (ia _ _ _ _ h hN hlt hB m3 (by simp)).u rfl _ m1 (by simp)
      rw [h5 m2] at h4
      refine ⟨p, X, ?_, h4⟩
      have := is.len; simp only [List.length_nil, List.length_eq_zero_iff] at this
      simp [hp, this]

/-! ## a def -/
theorem binders_ge : ∀ (ps : List Ps) (start : Nat) (bs : Bs), ∀ b ∈ binders start ps bs, b ∈ bs ∨ (start ≤ b.1 ∧ b.2 ∈ ps)
  | [], _, _, _, h => .inl h
  | p :: ps, start, bs, b, h => by
    rcases binders_ge ps (start + p.width) ((start, p) :: bs) b h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨Nat.le_refl _, by simp⟩
      · exact .inl h
    · exact .inr ⟨by omega, List.mem_cons_of_mem _ h.2⟩

theorem nb_id {Nf : List Nat} : ∀ {bs : Bs}, (∀ s sh, (s, Ps.sh sh) ∈ bs → s ∉ Nf) → natBs Nf bs = bs
  | [], _ => rfl
  | (s, p) :: bs, h => by
    have h1 := nb_id (bs := bs) fun s sh hs => h s sh (List.mem_cons_of_mem _ hs)
    have : ¬ (p = .sh .uw ∧ s ∈ Nf) := by rintro ⟨rfl, h2⟩; exact h s .uw (by simp) h2
    show (s, _) :: natBs Nf bs = _
    rw [h1]; simp only [this, ite_false]

/-- the header table `ds` and the rule's table of def kinds `ks` agree -/
def KS (ds : List DefI) (ks : List Nat) : Prop :=
  ∀ (j : Nat) (d : DefI), ds[j]? = some d → (ks.getD j 0 == 1) = (d.params.head? == some .fuel) ∧ .fuel ∉ d.params.tail
/-- the emitter tells defs apart by their names as strings -/
def Inj (ds : List DefI) : Prop := ∀ (j k : Nat) (d e : DefI), ds[j]? = some d → ds[k]? = some e → nameS d.name = nameS e.name → d.name = e.name

theorem findDef_none {ds : List DefI} {n : List Nat} (h : findDef ds n = none) : ∀ d ∈ ds, d.name ≠ n := by
  intro d hd he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  unfold findDef at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h (ds[j], j) (by rw [List.mk_mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hj)
  simp [he] at this

theorem ctx_of {ds : List DefI} {ks Nf : List Nat} {i : Nat} {di : DefI} (hi : ds[i]? = some di) (hK : KS ds ks) (hI : Inj ds)
    (hn : findDef (ds.take i) di.name = none) (self : Option (List Nat × List Ps)) (res : Sh)
    (hself : ∀ sn sps, self = some (sn, sps) → di.params = .fuel :: sps ∧ res = di.res) :
    Ctx ⟨ds.take i, self, res⟩ { defs := ds, self := (nameS di.name, di.params.drop 1), res := di.res, j := di.cj, loop := di.params.head? == some .fuel, nat := fun s => Nf.contains s } ks Nf := by
  have hil : i < ds.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨fun s => by simp, fun j d hd => ?_, fun sn sps hs => ?_⟩
  · have hd' : ds[j]? = some d := by simp only [List.getElem?_take] at hd; split at hd <;> simp_all
    refine ⟨hd', fun he => ?_, hK j d hd'⟩
    exact findDef_none hn d (List.mem_of_getElem? hd) (hI _ _ _ _ hd' hi he)
  · obtain ⟨h1, h2⟩ := hself sn sps hs
    have h3 := hK i di hi
    have hl : (ds.take i).length = i := by simp; omega
    rw [h1] at h3 ⊢
    simp only [hl]
    exact ⟨rfl, rfl, h3.2, h2.symm, by rw [h3.1]; rfl, di, hi, rfl, h1, h2.symm⟩

theorem tyOk_mt {s : Sh} {y : Ty} (h : tyOk s y = true) : Mt s y ∧ y ≠ .bot ∧ y ≠ .inp := by
  cases y <;> simp [tyOk] at h
  · subst h; exact ⟨.inl rfl, by simp, by simp⟩
  · subst h; exact ⟨.inr (.inl ⟨rfl, rfl⟩), by simp, by simp⟩

theorem binders_BI {ps : List Ps} {start nx : Nat} {bs : Bs} {Nf : List Nat} (h1 : ∀ b ∈ binders start ps bs, b.1 + b.2.width ≤ nx) (h2 : Ps.sh .nt ∉ ps)
    (h3 : ∀ s sh, (s, Ps.sh sh) ∉ bs) (h4 : ∀ s, start ≤ s → s < nx → s ∉ Nf) :
    BI (binders start ps bs) nx Nf ∧ natBs Nf (binders start ps bs) = binders start ps bs := by
  have key : ∀ s sh, (s, Ps.sh sh) ∈ binders start ps bs → sh ≠ .nt ∧ s ∉ Nf := by
    intro s sh h
    rcases binders_ge ps start bs _ h with h5 | h5
    · exact absurd h5 (h3 _ _)
    · refine ⟨by rintro rfl; exact h2 h5.2, h4 s h5.1 ?_⟩
      have := h1 _ h; have := width_pos sh; simp only [Ps.width] at *; omega
  exact ⟨⟨h1, fun s h => (key s _ h).1 rfl, fun s sh h hN => absurd hN (key s sh h).2⟩, nb_id fun s sh h => (key s sh h).2⟩

theorem BI.src {bs nx Nf} (j : Nat) (h : BI bs nx Nf) : BI (srcV j bs) nx Nf :=
  ⟨fun b hb => h.lo b (srcV_mem.1 hb), fun s hs => h.nt s (srcV_mem.1 hs), fun s sh hs => h.uw s sh (srcV_mem.1 hs)⟩
theorem nb_src {Nf : List Nat} {bs : Bs} (j : Nat) (h : natBs Nf bs = bs) : natBs Nf (srcV j bs) = srcV j bs := by
  conv => rhs; rw [← h]
  unfold natBs srcV
  rw [List.map_reverse, ← mv_map, List.map_reverse]

theorem STy.no_loop {C bs tl nx a y nx'} (h : STy C bs tl nx a y nx') : ∀ z s, a ≠ .loop z s := by cases h <;> intro z s <;> simp

theorem emitDef_some {ds : List DefI} {ks Nf : List Nat} {i : Nat} {di : DefI} {da : DefA} {b : Na} (hi : ds[i]? = some di) (hK : KS ds ks) (hI : Inj ds)
    (hn : findDef (ds.take i) di.name = none) (hnt : .sh .nt ∉ di.params) (hw : (di.params.flatMap Ps.kinds).length = da.npw) (hD : DSh (ds.take i) di da b)
    (hN : natsD ks da = some Nf) (he : b.erase = da.body) : ∃ tv, emitDef ds (fun s => Nf.contains s) di b = some tv := by
  have hlo := binders_below di.params 0 [] (by simp)
  rw [Nat.zero_add, hw] at hlo
  have hN : (ty ks (if da.kind = 1 then [0] else []) .u da.body).map (·.2) = some Nf := by
    unfold natsD at hN; split at hN
    · exact hN
    · cases hN
  obtain ⟨⟨t, N'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hN
  have h2 : Nf = N' := h2.symm
  subst h2
  rw [← he] at h1
  cases hD with
  | @plain _ y hk hF hb ht =>
    simp only [hk, Nat.zero_ne_one, ite_false] at h1
    have K := ctx_of hi hK hI hn (Nf := Nf) none .uw (by simp)
    have gb := ty_grow hb _ _ _ _ h1
    have hN0 : HN [] da.npw Nf := HN.back (fun _ _ => Iff.rfl) gb
    obtain ⟨hB, hid⟩ := binders_BI (Nf := Nf) (ps := di.params) (start := 0) hlo hnt (by simp) (fun s _ h => by rw [hN0 s h]; simp)
    replace hB := hB.src di.cj; replace hid := nb_src di.cj hid
    obtain ⟨m1, m2, m3⟩ := tyOk_mt ht
    obtain ⟨X, sh, h3, _, h4⟩ := (emit_ok K hb _ _ _ _ h1 (fun _ _ => Iff.rfl) (by simp) hB m3 (by simp)).u rfl _ m1 (by simp)
    rw [hid, h4 m2] at h3
    unfold emitDef
    split
    · exact absurd rfl (hb.no_loop _ _)
    · simp only [h3, bind, Option.bind_some, ite_true]; exact ⟨_, rfl⟩
  | @loop ps z tz n1 s ts x hk hp hF hz htz hs hts =>
    simp only [hk, ite_true, Na.erase, ty] at h1
    split at h1
    · cases h1
    obtain ⟨⟨t1, N1⟩, q2, q3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨⟨t2, N2⟩, q4, q5⟩ := Option.map_eq_some_iff.1 q3
    have q6 : Nf = N2 := (congrArg Prod.snd q5).symm
    subst q6
    have Kz := ctx_of hi hK hI hn (Nf := Nf) none .uw (by simp)
    have Ks := ctx_of hi hK hI hn (Nf := Nf) (some (di.name, ps)) di.res (by simp [hp])
    have gz := ty_grow hz _ _ _ _ q2; have gs := ty_grow hs _ _ _ _ q4
    have hN1 : HN N1 n1 Nf := HN.back (fun _ _ => Iff.rfl) gs
    have hN0 : HN [0] da.npw Nf := hN1.back gz
    have hnpw : 1 ≤ da.npw := by rw [← hw, hp]; simp [Ps.kinds]
    rw [hp] at hlo hnt
    simp only [binders] at hlo
    simp only [List.mem_cons, not_or] at hnt
    obtain ⟨hB, hid⟩ := binders_BI (Nf := Nf) (ps := ps) (start := 0 + Ps.width .fuel) (bs := [(0, .fuel)]) hlo hnt.2 (by simp) (fun s h h' => by
      rw [hN0 s h']; simp [Ps.width] at h ⊢; omega)
    replace hB := hB.src di.cj; replace hid := nb_src di.cj hid
    have hbs : binders 0 di.params [] = binders (0 + Ps.width .fuel) ps [(0, .fuel)] := by rw [hp]; rfl
    rw [hbs] at hz hs
    obtain ⟨m1, m2, m3⟩ := tyOk_mt htz
    obtain ⟨X, sh, k1, _, k2⟩ := (emit_ok Kz hz _ _ _ _ q2 hN1 (by simp; omega) hB m3 (by simp)).u rfl _ m1 (by simp)
    rw [hid, k2 m2] at k1
    have hB' : BI ((0, .fuel) :: srcV di.cj (binders (0 + Ps.width .fuel) ps [(0, .fuel)])) n1 Nf := by
      have hB1 := hB.mono gz.1
      refine ⟨fun b hb => ?_, fun s hs => ?_, fun s sh hs => ?_⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · have := gz.1; simp [Ps.width]; omega
        · exact hB1.lo b hb
      · rcases List.mem_cons.1 hs with h | h
        · cases h
        · exact hB1.nt s h
      · rcases List.mem_cons.1 hs with h | h
        · cases h
        · exact hB1.uw s sh h
    have hid' : natBs Nf ((0, .fuel) :: srcV di.cj (binders (0 + Ps.width .fuel) ps [(0, .fuel)])) = (0, .fuel) :: srcV di.cj (binders (0 + Ps.width .fuel) ps [(0, .fuel)]) := by
      show (0, _) :: natBs Nf _ = _; rw [hid]; simp
    have hx := NanoMain.join_s hts
    have hms : Mt di.res ts := by subst hx; exact (mt_join hts (.inl rfl)).1
    obtain ⟨Y, ss, k3, k4, _⟩ := (emit_ok Ks hs _ _ _ _ q4 (fun _ _ => Iff.rfl) (gz.lt (by simp; omega)) hB' (inp_join hts).1 (fun _ => rfl)).u rfl _ hms (fun _ => rfl)
    rw [hid'] at k3
    unfold emitDef
    simp only [hbs, k1, k3, k4, bind, Option.bind_some]
    rw [ite_eq_right (by simp [hp]), ite_eq_left ⟨by simp [agree], trivial, rfl⟩]; exact ⟨_, rfl⟩

/-! ## the program -/
theorem emitAllL_some {ds : List DefI} {ks : List Nat} (hK : KS ds ks) (hI : Inj ds) : ∀ {i as st bs}, PSh ds i as st bs → (as.all (numOkD ks)) = true →
    ∃ o, emitAllL ds i (as.map (natList ks)) as st = some o ∧ o.map (·.1) = (ds.drop i |>.take as.length).map fun d => nameS d.name := by
  intro i as st bs h
  induction h with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | @cons i da as st b st' bs di hi hid ha hs hw hn hnt _ ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨o, h1, h2⟩ := ih hall.2
    obtain ⟨Nf, hNf⟩ := Option.isSome_iff_exists.1 hall.1
    obtain ⟨tv, h3⟩ := emitDef_some hi hK hI hn hnt hw hs hNf (annot_erase _ _ _ _ ha)
    refine ⟨(nameS di.name, tv.1, tv.2) :: o, ?_, ?_⟩
    · simp only [List.map_cons, emitAllL, hid, ne_eq, not_true_eq_false, ite_false, ha, hi, bind, Option.bind_some, natList, hNf, Option.getD_some, h3, h1]
    · have hil := (List.getElem?_eq_some_iff.1 hi)
      rw [List.drop_eq_getElem_cons hil.1, hil.2]
      simp only [List.map_cons, List.length_cons, List.take_succ_cons, h2]

theorem PSh.ks {ds : List DefI} : ∀ {i as st bs}, PSh ds i as st bs → ∀ (j : Nat) (d : DefI) (da : DefA), ds[i + j]? = some d → as[j]? = some da →
    (da.kind == 1) = (d.params.head? == some .fuel) ∧ .fuel ∉ d.params.tail := by
  intro i as st bs h
  induction h with
  | nil => intro j d da _ h; simp at h
  | @cons i da as st b st' bs di hi hid ha hs hw hn hnt _ ih =>
    intro j d da' h1 h2
    cases j with
    | zero =>
      simp only [Nat.add_zero, hi, Option.some.injEq, List.getElem?_cons_zero] at h1 h2; subst h1 h2
      cases hs with
      | plain hk hF => exact ⟨by rw [hk, fuel_head hF]; rfl, fun h => hF (List.mem_of_mem_tail h)⟩
      | loop hk hp hF => rw [hk, hp]; exact ⟨rfl, hF⟩
    | succ j => exact ih j d da' (by rw [← h1]; congr 1; omega) (by simpa using h2)

/-- **every parsed program that passes the number rule has a Lean term** -/
theorem emitAll_some {fuel f : Nat} {ts : List Tok} {ds : List DefI} {as : List DefA} (h : pDefs fuel f [] ts = some (ds, as)) (hn : numOkP as = true) (hI : Inj ds) :
    ∃ o, emitAll ds (as.map (·.kind)) 0 as (sideLets ts, sideNils ts) = some o ∧ o.map (·.1) = ds.map fun d => nameS d.name := by
  obtain ⟨bs, ⟨nw, hnw, hl⟩, hP⟩ := pDefs_shape fuel f [] ts ds as h
  rw [List.nil_append] at hnw; subst hnw
  have hK : KS ds (as.map (·.kind)) := by
    intro j d hd
    have hj : j < as.length := by have := (List.getElem?_eq_some_iff.1 hd).1; omega
    have := hP.ks j d as[j] (by simpa using hd) (List.getElem?_eq_getElem hj)
    simpa [List.getD, hj] using this
  obtain ⟨o, h1, h2⟩ := emitAllL_some hK hI hP (by unfold numOkP at hn; exact (Bool.and_eq_true _ _ ▸ hn).1)
  exact ⟨o, h1, by rw [h2, ← hl]; simp⟩

end ExprSpec
