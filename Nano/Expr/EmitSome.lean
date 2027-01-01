/- Nano/Expr/EmitSome: **a parsed program that passes the number rule has a Lean term**: `emitAll` is `some` (`emitAll_some`).

`STy` (ShapeP) gives the shape and the type of every node; the emitter checks both again while it writes the term; here is the proof that no check fails.  The emitter's
binder stack is the parser's.  From the number rule (`NumSpec.ty`) only one thing is needed: a value of a `let` or an operand of a comparison is no block, so the emitter
sees at the value itself whether it is a Nat (`natE`). -/
import Nano.Expr.ShapeP
import Nano.Expr.Correct
set_option linter.constructorNameAsVariable false
namespace ExprSpec
open ParSpec NumSpec

/-! ## the number rule, one step at a time -/
/-- the rule accepts `a` where the surroundings ask for `x` -/
def RT (x : T) (a : Nd) : Prop := ∃ t, ty x a = some t

section rule
variable {x t : T}

theorem ty_bin {op a b} (h : RT x (.bin op a b)) : RT .num a ∧ RT .num b := by
  obtain ⟨t, h⟩ := h
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, h1, q, h2, _⟩ := h
  exact ⟨⟨p, h1⟩, ⟨q, h2⟩⟩
theorem ty_ite {c a b t1 e1} (h : RT x (.ite c a b t1 e1)) : RT .num a ∧ RT .num b ∧ RT x t1 ∧ RT x e1 := by
  obtain ⟨t, h⟩ := h
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, h1, q, h2, h3⟩ := h
  split at h3
  · cases h3
  · simp only [Option.bind_eq_some_iff] at h3
    obtain ⟨p', h4, q', h5, _⟩ := h3
    exact ⟨⟨p, h1⟩, ⟨q, h2⟩, ⟨p', h4⟩, ⟨q', h5⟩⟩
theorem ty_let {s w v b} (h : RT x (.letE s w v b)) : RT .num v ∧ x ≠ .num ∧ RT x b := by
  obtain ⟨t, h⟩ := h
  simp only [ty, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, h1, h2⟩ := h
  split at h2
  · cases h2
  · rename_i hx; rw [not_or] at hx; exact ⟨⟨p, h1⟩, hx.1, ⟨t, h2⟩⟩
theorem ty_pair {cs} (h1 : cs.length ≠ 1) (h : RT x (.pair cs)) : tys x cs = true := by
  obtain ⟨t, h⟩ := h
  match cs, h1, h with
  | [], _, h => rfl
  | [_], h1, _ => exact absurd rfl h1
  | _ :: _ :: _, _, h =>
    simp only [ty, NumSpec.one] at h; split at h
    · assumption
    · cases h
theorem ty_call {i as} (h : RT x (.call i as)) : tys .u as = true := by
  obtain ⟨t, h⟩ := h; simp only [ty] at h; split at h
  · assumption
  · cases h
theorem ty_prim {p as} (hp : p < 11) (h : RT x (.prim p as)) : tys .u as = true := by
  obtain ⟨t, h⟩ := h
  match as, h with
  | [], h => rfl
  | [_], h => simp only [ty] at h; split at h; assumption; cases h
  | [_, _], h => simp only [ty, hp, ite_true] at h; split at h; assumption; cases h
  | _ :: _ :: _ :: _, h => simp only [ty] at h; split at h; assumption; cases h
/-- the operands of an operator between Nats -/
theorem ty_nat {op : Nat} (ho : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 9 ∨ op = 10) {a b : Nd}
    (h : RT x (if op = 9 ∨ op = 10 then .pair [.bin op a b] else .prim (10 + op) [a, b])) : RT .num a ∧ RT .num b := by
  obtain ⟨t, h⟩ := h
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [ty, bind, Option.bind_eq_some_iff] at h <;>
    (obtain ⟨p, h1, q, h2, _⟩ := h; exact ⟨⟨p, h1⟩, ⟨q, h2⟩⟩)
theorem ty_cont {e} (h : RT x (.cont e)) : RT .u e := by
  obtain ⟨t, h⟩ := h; simp only [ty, Option.map_eq_some_iff] at h; obtain ⟨p, h1, _⟩ := h; exact ⟨p, h1⟩
theorem tys_cons {c cs} (h : tys x (c :: cs) = true) : RT x c ∧ tys x cs = true := by
  simp only [tys] at h
  split at h
  · rename_i h1; exact ⟨⟨_, h1⟩, h⟩
  · rename_i h1; exact ⟨⟨_, h1⟩, h⟩
  · cases h
/-- one field: a list's `rd`, `len`, `len'` or a conversion -/
theorem ty_one {x e} (h : RT x (.pair [e])) : ∃ x', RT x' e := by
  have g : ∀ {y : T} {t : T}, (if tys y [e] then some T.u else none) = some t → ∃ x', RT x' e := fun h => by
    split at h
    · rename_i h2; exact ⟨_, (tys_cons h2).1⟩
    · cases h
  obtain ⟨t, h⟩ := h
  cases e with
  | bin op a b =>
    simp only [ty] at h; split at h
    · exact g h
    · rename_i ho
      have hs : isShift op = false := by simp [isShift]; omega
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, h1, q, h2, r, h3, _⟩ := h
      exact ⟨.num, fit .num r, by simp only [ty, hs, h1, h2, h3, bind, Option.bind_some]; rfl⟩
  | _ => simp only [ty] at h; exact g h
theorem ty_con {x : T} {b : Bool} {e : Na} (h : RT x (Na.con b e).erase) : ∃ x', RT x' e.erase := by
  cases b with
  | false => exact ty_one h
  | true => obtain ⟨_, h⟩ := ty_one h; obtain ⟨_, h⟩ := ty_one h; exact ty_one h
theorem ty_blt {t p : Nat} {ps : List Ps} {rs : Sh} (hp : primSig t = some (p, ps, rs)) (ht : 38 < t ∧ t < 42) {as} (h : RT x (bltNd p as)) :
    tys .u as = true := by
  rcases bltSig_split hp ht with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · obtain ⟨_, h⟩ := ty_one h; obtain ⟨_, h⟩ := ty_one h; exact ty_prim (by decide) h
  · exact ty_prim (by decide) (ty_bin h).1
  · obtain ⟨_, h⟩ := ty_one h; exact ty_prim (by decide) h
end rule

theorem erase_flat (as : List Na) : (mkFlatA as).erase = mkPairFlat (Na.eraseL as) := by
  match as with
  | [c] => rfl
  | [] => rfl
  | _ :: _ :: _ => rfl

/-- the slots go up -/
theorem STy.le {C : SC} {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') : nx ≤ nx' := by
  refine STy.rec (C := C) (motive_1 := fun _ _ nx _ _ nx' _ => nx ≤ nx') (motive_2 := fun _ nx _ _ nx' _ => nx ≤ nx')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> omega

theorem args_nil_some {C : SC} {bs nx ps nx'} (h : SArgs C bs nx ps [] nx') : nx' = nx := by
  generalize he : ([] : List Na) = as at h
  induction ps generalizing nx with
  | nil => cases h; rfl
  | cons p ps ih =>
    cases h with
    | inp _ h => exact ih h
    | cons => cases he

/-! ## types and shapes -/
/-- a value of type `y` where shape `s` is asked for -/
def Mt (s : Sh) (y : Ty) : Prop := y = .s s ∨ (y = .lit ∧ (s = .uw ∨ s = .nt)) ∨ y = .bot
/-- Lean makes it a Nat if nothing outside decides -/
def isNt (y : Ty) : Prop := y = .lit ∨ y = .s .nt

theorem join_inv {a b y : Ty} (h : a.join b = some y) (ca : ClT a) (cb : ClT b) : (a = .bot ∧ y = b) ∨ (b = .bot ∧ y = a) ∨ (a = .lit ∧ b = y ∧ (y = .s .uw ∨ y = .s .nt)) ∨
    (b = .lit ∧ a = y ∧ (y = .s .uw ∨ y = .s .nt)) ∨ (a = b ∧ y = b) := by
  unfold Ty.join at h; split at h
  · cases h
  · cases h
  · cases h; simp
  · cases h; simp
  · cases h; exact .inr (.inr (.inl ⟨rfl, rfl, .inl rfl⟩))
  · cases h; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, .inl rfl⟩)))
  · cases h; exact .inr (.inr (.inl ⟨rfl, rfl, .inr rfl⟩))
  · cases h; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, .inr rfl⟩)))
  · exact absurd rfl (cb _ rfl).2
  · exact absurd rfl (ca _ rfl).2
  · exact absurd rfl (ca _ rfl).1
  · exact absurd rfl (cb _ rfl).1
  · exact absurd rfl (ca _ rfl).1
  · exact absurd rfl (cb _ rfl).1
  · exact absurd rfl (cb _ rfl).1
  · exact absurd rfl (ca _ rfl).1
  · split at h
    · cases h; simp_all
    · cases h
theorem inp_join {a b y : Ty} (h : a.join b = some y) : a ≠ .inp ∧ b ≠ .inp := by
  constructor <;> rintro rfl
  · cases h
  · cases a with
    | s x => cases x <;> cases h
    | _ => cases h
theorem mt_join {s : Sh} {a b y : Ty} (h : a.join b = some y) (ca : ClT a) (cb : ClT b) (hm : Mt s y) : Mt s a ∧ Mt s b := by
  unfold Mt at *
  rcases join_inv h ca cb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> simp [← hm]
theorem nt_join {a b y : Ty} (h : a.join b = some y) (ca : ClT a) (cb : ClT b) (ha : a ≠ .bot) (hb : b ≠ .bot) : (isNt a ∧ isNt b) ↔ isNt y := by
  unfold isNt
  rcases join_inv h ca cb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
theorem bot_join {a b y : Ty} (h : a.join b = some y) (ca : ClT a) (cb : ClT b) (ha : a ≠ .bot) (hb : b ≠ .bot) : y ≠ .bot := by
  rcases join_inv h ca cb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem mt_nt {y : Ty} (h : isNt y) : Mt .nt y := by rcases h with rfl | rfl <;> simp [Mt]
theorem mt_ty {y : Ty} {s : Sh} (h : tyShape y = some s) (cy : ClT y) : Mt s y ∧ y ≠ .inp ∧ (s = .nt → y = .s .nt) := by
  cases y with
  | s x =>
    have e : x = s := by cases x <;> first | exact Option.some.inj h | exact absurd rfl (cy _ rfl).1
    subst e; exact ⟨.inl rfl, by simp, by rintro rfl; rfl⟩
  | lit => cases h; exact ⟨.inr (.inl ⟨rfl, .inl rfl⟩), by simp, by simp⟩
  | _ => cases h
theorem mt_let {y : Ty} {s : Sh} (h : tyLet y = some s) (cy : ClT y) : y ≠ .inp ∧ ((isNt y ∧ s = .nt) ∨ (¬ isNt y ∧ Mt s y ∧ s ≠ .nt)) := by
  unfold tyLet at h; split at h
  · cases h; exact ⟨by simp, .inl ⟨.inl rfl, rfl⟩⟩
  · exact absurd rfl (cy _ rfl).1
  · rename_i h1 _; obtain ⟨m1, m2, m3⟩ := mt_ty h cy
    by_cases hs : s = .nt
    · exact ⟨m2, .inl ⟨.inr (m3 hs), hs⟩⟩
    · refine ⟨m2, .inr ⟨?_, m1, hs⟩⟩
      rintro (rfl | rfl)
      · exact h1 rfl
      · simp only [tyShape] at h; cases h; exact hs rfl
theorem isU_key {y : Ty} (h : isU y = true) (cy : ClT y) : y = .lit ∨ y = .s .uw := by
  cases y with
  | s x => cases x <;> first | exact .inr rfl | exact absurd rfl (cy _ rfl).1 | cases h
  | lit => exact .inl rfl
  | _ => cases h
theorem isU_mt {y : Ty} (h : isU y = true) (cy : ClT y) : Mt .uw y ∧ y ≠ .bot ∧ y ≠ .inp := by
  rcases isU_key h cy with rfl | rfl <;> simp [Mt]
/-- the operands of a comparison: both Nats (or plain numbers), or both words -/
theorem cmp_ty {a b : Ty} (ha : isNum a = true) (hb : (isNum b && (a.join b).isSome) = true) (ca : ClT a) (cb : ClT b) :
    a ≠ .inp ∧ b ≠ .inp ∧ ((isNt a ∧ isNt b) ∨ (¬ (isNt a ∧ isNt b) ∧ Mt .uw a ∧ Mt .uw b)) := by
  have key : ∀ y, isNum y = true → ClT y → y = .lit ∨ y = .s .uw ∨ y = .s .nt := by
    intro y h cy; unfold isNum at h; split at h
    · simp
    · exact absurd rfl (cy _ rfl).2
    · rcases isU_key h cy with e | e <;> simp [e]
  rw [Bool.and_eq_true] at hb
  obtain ⟨h1, h2⟩ := hb
  rcases key a ha ca with rfl | rfl | rfl <;> rcases key b h1 cb with rfl | rfl | rfl <;> simp_all [isNt, Mt, Ty.join]

/-! ## what the emitter gets from its surroundings -/
structure Ctx (C : SC) (cx : Cx) : Prop where
  call : ∀ (i : Nat) (d : DefI), C.defs[i]? = some d → cx.defs[i]? = some d ∧ nameS d.name ≠ cx.self.1
  self : ∀ sn sps, C.self = some (sn, sps) → cx.loop = true ∧ cx.self.2 = sps ∧ cx.res = C.res ∧
    ∃ d, cx.defs[C.defs.length]? = some d ∧ nameS d.name = cx.self.1 ∧ d.params = .fuel :: sps ∧ d.res = C.res

/-- the emitter's result on `a`, where the number rule was asked for `x` -/
structure EOk (cx : Cx) (B : Bs) (tl : Bool) (a : Na) (y : Ty) (x : T) : Prop where
  nb : tl = false → y ≠ .bot
  u : ∀ s, Mt s y → (tl = true → s = cx.res) → ∃ X sh, emit cx B (some s) a = some (X, sh) ∧ agree s sh = true ∧ (y ≠ .bot → sh = some s)
  n : x = .num → tl = false → (natE cx.defs B a = true ↔ isNt y)
  n0 : x = .num → tl = false → ∀ s, s ≠ .nt → Mt s y → ∃ X, emit cx B none a = some (X, some s)
  l : x = .num → tl = false → y = .lit → ∀ t, ty .num a.erase = some t → t = .num

/-- a node whose emitted shape does not depend on what is asked for -/
theorem EOk.fix {cx B tl a rs x X} (h : ∀ exp, emit cx B exp a = some (X, some rs)) (h1 : natE cx.defs B a = true ↔ rs = .nt) : EOk cx B tl a (.s rs) x where
  nb _ := by simp
  u s hm _ := by
    rcases hm with h3 | h3 | h3
    · cases h3; exact ⟨X, _, h _, by simp [agree], fun _ => rfl⟩
    · cases h3.1
    · cases h3
  n _ _ := by rw [h1]; simp [isNt]
  n0 _ _ s _ hm := by
    rcases hm with h3 | h3 | h3
    · cases h3; exact ⟨X, h _⟩
    · cases h3.1
    · cases h3
  l _ _ h := by cases h

/-- the binders in scope end below `nx` -/
def BI (bs : Bs) (nx : Nat) : Prop := ∀ b ∈ bs, b.1 + b.2.width ≤ nx
theorem BI.mono {bs nx nx'} (h : BI bs nx) (hle : nx ≤ nx') : BI bs nx' := fun b hb => Nat.le_trans (h b hb) hle
theorem BI.push {bs nx sh} (h : BI bs nx) : BI ((nx, .sh sh) :: bs) (nx + sh.width) := fun b hb => by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact Nat.le_refl _
  · have := h b hb; omega
theorem BI.fresh {bs nx} (h : BI bs nx) : fresh nx bs = true := by
  simp only [ExprSpec.fresh, List.all_eq_true, decide_eq_true_eq]; exact h

theorem inp_some {bs : Bs} (h : hasInp bs) : ∃ i, inpX bs = some (.bv i) := by
  obtain ⟨i, h⟩ := h; exact ⟨i, by simp only [inpX, h, Option.map_some]⟩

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
structure AOk (cx : Cx) (bs : Bs) (nx : Nat) (ps : List Ps) (as : List Na) : Prop where
  len : (ps.filter (· != .inp)).length = as.length
  inp : .inp ∈ ps → hasInp bs
  all : tys .u (Na.eraseL as) = true → BI bs nx → ∃ xs, args cx bs ps as = some xs
  one : ∀ c, as = [c] → RT .u c.erase → BI bs nx → ∃ p X, ps.filter (· != .inp) = [p] ∧ emit cx bs (some (psSh p)) c = some (X, some (psSh p))

theorem mt_ps {p : Ps} {y : Ty} (hp : p ≠ .inp) (h : tyMatch p y = true) (hc : Cl (psSh p)) (cy : ClT y) : Mt (psSh p) y ∧ y ≠ .bot ∧ y ≠ .inp := by
  unfold Cl at hc
  cases y with
  | s x =>
    have := cy x rfl; unfold Cl at this
    cases p with
    | inp => cases h
    | fuel => cases x <;> simp_all [tyMatch, Mt, psSh]
    | sh s => cases x <;> simp_all [tyMatch, Mt, psSh]
  | lit => cases p with
    | inp => cases h
    | fuel => simp [Mt, psSh]
    | sh s => cases s <;> simp_all [tyMatch, Mt, psSh]
  | bot => cases p <;> first | (cases h; done) | (rename_i s; cases s <;> cases h)
  | inp => cases p <;> first | exact absurd rfl hp | (cases h; done) | (rename_i s; cases s <;> cases h)

theorem prim_info {t p ps rs} (h : primSig t = some (p, ps, rs)) (h5 : p ≠ 5) :
    (∃ n, primInfo p = (n, ps, rs)) ∧ ¬ (p = 5 ∨ p = 0 ∨ 9 < p) ∧ (p = 1 ↔ rs = .nt) := by
  unfold primSig at h
  split at h
  case h_10 => cases h
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; first | exact absurd rfl h5 | exact ⟨⟨_, rfl⟩, by decide, by decide⟩)

theorem blt_info {t p ps rs} (h : primSig t = some (p, ps, rs)) (ht : 38 < t ∧ t < 42) :
    (∃ n, primInfo p = (n, ps, rs)) ∧ (ps.map fun q => if q == .inp then .sh .ls else q) = bltSig t ∧ ¬ (p = 0 ∨ 3 < p) ∧ (p = 1 ↔ rs = .nt) := by
  have : t = 39 ∨ t = 40 ∨ t = 41 := by omega
  rcases this with rfl | rfl | rfl <;> (simp only [primSig, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨_, rfl⟩, rfl, by decide, by decide⟩)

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

/-- a tuple's field where no type is known -/
theorem fld {cx : Cx} {B : Bs} {a : Na} {y : Ty} {x : T} {cs : List Nd} {s : Sh} (cy : ClT y) (e : EOk cx B false a y x) (h : tys .num (a.erase :: cs) = true) (hx : x = .num) (hs : tyShape y = some s) :
    ∃ X, emit cx B (none <|> if natE cx.defs B a then some .nt else none) a = some (X, some s) ∧ agree s (none <|> if natE cx.defs B a then some .nt else none) = true := by
  obtain ⟨m1, _, m3⟩ := mt_ty hs cy
  by_cases hn : natE cx.defs B a = true
  · rw [ite_eq_left hn]
    have hy : y = .s .nt := by
      rcases (e.n hx rfl).1 hn with h1 | h1
      · obtain ⟨⟨t, h2⟩, _⟩ := tys_cons h
        have := e.l hx rfl h1 t h2; subst this
        simp only [tys, h2] at h; cases h
      · exact h1
    subst hy; simp only [tyShape] at hs; cases hs
    obtain ⟨X, sh, k1, _, k2⟩ := e.u .nt (.inl rfl) (by simp)
    rw [k2 (by simp)] at k1; exact ⟨X, k1, rfl⟩
  · rw [ite_eq_right hn]
    have hs' : s ≠ .nt := fun h1 => hn ((e.n hx rfl).2 (.inr (m3 h1)))
    obtain ⟨X, k1⟩ := e.n0 hx rfl s hs' m1; exact ⟨X, k1, rfl⟩

theorem emit_ok {C : SC} {cx : Cx} (K : Ctx C cx) {bs tl nx a y nx'} (h : STy C bs tl nx a y nx') :
    ∀ x, RT x a.erase → BI bs nx → y ≠ .inp → EOk cx bs tl a y x := by
  refine STy.rec (C := C) (motive_1 := fun bs tl nx a y _ _ => ∀ x, RT x a.erase → BI bs nx → y ≠ .inp → EOk cx bs tl a y x)
    (motive_2 := fun bs nx ps as _ _ => AOk cx bs nx ps as)
    ?const ?loc ?inp ?bin ?nat ?ite ?letE ?letP ?pair ?call ?self ?prim ?blt ?con ?nil ?cont ?anil ?ainp ?acons h
  case const =>
    intro bs tl nx v x _ _ _
    refine ⟨fun _ => by simp, fun s hm _ => ?_, fun _ _ => by simp [natE, isNt], fun _ _ s hs hm => ?_, fun _ _ _ t ht => ?_⟩
    · rcases hm with h2 | ⟨-, rfl | rfl⟩ | h2
      · cases h2
      · exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
      · exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
      · cases h2
    · rcases hm with h2 | ⟨-, rfl | rfl⟩ | h2
      · cases h2
      · exact ⟨_, rfl⟩
      · exact absurd rfl hs
      · cases h2
    · simp only [Na.erase, ty, fit] at ht; cases ht; rfl
  case loc =>
    intro bs tl nx s i sh hs hc x _ _ _
    refine .fix (X := .bv i) (fun exp => ?_) ?_
    · simp only [emit, hs, bind, Option.bind_some, width_pos sh, and_self, ite_true]
    · simp only [natE, hs]; cases sh <;> simp
  case inp => intro bs tl nx s _ x _ _ hi; exact absurd rfl hi
  case bin =>
    intro bs tl nx op a ta n1 b tb n2 hop sa hua sb hub ia ib x h hB _
    obtain ⟨h1, h2⟩ := ty_bin h
    obtain ⟨ma, ba, na⟩ := isU_mt hua sa.cl; obtain ⟨mb, bb, nb⟩ := isU_mt hub sb.cl
    obtain ⟨X, _, h4, _, k4⟩ := (ia _ h1 hB na).u _ ma (by simp)
    obtain ⟨Y, _, h5, _, k5⟩ := (ib _ h2 (hB.mono sa.le) nb).u _ mb (by simp)
    rw [k4 ba] at h4; rw [k5 bb] at h5
    refine .fix (X := binX op X Y) (fun exp => ?_) (by simp [natE])
    simp only [emit, h4, h5, bind, Option.bind_some]; exact ite_eq_left ⟨trivial, trivial, hop⟩
  case nat =>
    intro bs tl nx op a ta n1 b tb n2 hop sa sb hj ia ib x h hB _
    obtain ⟨h1, h2⟩ := ty_nat hop h
    obtain ⟨na, nb⟩ := inp_join hj
    obtain ⟨ma, mb⟩ := mt_join (s := .nt) hj sa.cl sb.cl (.inl rfl)
    have ea := ia _ h1 hB na
    have eb := ib _ h2 (hB.mono sa.le) nb
    obtain ⟨X, _, h4, _, k4⟩ := ea.u _ ma (by simp)
    obtain ⟨Y, _, h5, _, k5⟩ := eb.u _ mb (by simp)
    rw [k4 (ea.nb rfl)] at h4; rw [k5 (eb.nb rfl)] at h5
    refine .fix (X := binN op X Y) (fun exp => ?_) (by simp [natE])
    simp only [emit, h4, h5, bind, Option.bind_some]; exact ite_eq_left ⟨trivial, trivial, hop⟩
  case ite =>
    intro bs tl nx c a ta n1 b tb n2 t1 tt n3 e1 te n4 y hc sa hua sb hub st se hj ia ib it ie x h hB hi
    obtain ⟨h1, h2, h4, h5⟩ := ty_ite h
    have B1 := hB.mono sa.le; have B2 := B1.mono sb.le; have B3 := B2.mono st.le
    obtain ⟨na, nb, hcmp⟩ := cmp_ty hua hub sa.cl sb.cl
    have ea := ia _ h1 hB na
    have eb := ib _ h2 B1 nb
    have hni := inp_join hj
    have et := it _ h4 B2 hni.1
    have ee := ie _ h5 B3 hni.2
    -- the condition
    have hcond : ∃ n X Y, (natE cx.defs bs a && natE cx.defs bs b) = n ∧
        emit cx bs (some (if n = true then .nt else .uw)) a = some (X, some (if n = true then .nt else .uw)) ∧
        emit cx bs (some (if n = true then .nt else .uw)) b = some (Y, some (if n = true then .nt else .uw)) := by
      have key : ∀ s, Mt s ta → Mt s tb → ∃ X Y, emit cx bs (some s) a = some (X, some s) ∧ emit cx bs (some s) b = some (Y, some s) := by
        intro s ma mb
        obtain ⟨X, _, k1, _, k2⟩ := ea.u _ ma (by simp); obtain ⟨Y, _, k3, _, k4⟩ := eb.u _ mb (by simp)
        rw [k2 (ea.nb rfl)] at k1; rw [k4 (eb.nb rfl)] at k3; exact ⟨X, Y, k1, k3⟩
      have hn : (natE cx.defs bs a && natE cx.defs bs b) = true ↔ (isNt ta ∧ isNt tb) := by rw [Bool.and_eq_true, ea.n rfl rfl, eb.n rfl rfl]
      rcases hcmp with hnn | ⟨hnn, ma, mb⟩
      · obtain ⟨X, Y, k⟩ := key .nt (mt_nt hnn.1) (mt_nt hnn.2)
        exact ⟨true, X, Y, hn.2 hnn, k⟩
      · obtain ⟨X, Y, k⟩ := key .uw ma mb
        exact ⟨false, X, Y, Bool.eq_false_iff.2 fun h => hnn (hn.1 h), k⟩
    obtain ⟨n, X, Y, hn, hX, hY⟩ := hcond
    -- the branches
    have fin : ∀ exp r Z W zs ws, emit cx bs exp t1 = some (Z, zs) → emit cx bs exp e1 = some (W, ws) → (exp <|> zs <|> ws) = some r →
        agree r zs = true → agree r ws = true → ∃ V, emit cx bs exp (.ite c a b t1 e1) = some (V, some r) := by
      intro exp r Z W zs ws k1 k2 k3 k4 k5
      simp only [emit, hn, hX, hY, k1, k2, k3, bind, Option.bind_some]; exact ⟨_, ite_eq_left ⟨trivial, trivial, hc, k4, k5⟩⟩
    refine ⟨fun h => bot_join hj st.cl se.cl (et.nb h) (ee.nb h), fun s hm hs => ?_, fun hx ht => ?_, fun hx ht s hs hm => ?_, fun hx ht hl t hty => ?_⟩
    · obtain ⟨m1, m2⟩ := mt_join hj st.cl se.cl hm
      obtain ⟨Z, zs, k1, k2, _⟩ := et.u s m1 hs
      obtain ⟨W, ws, k4, k5, _⟩ := ee.u s m2 hs
      obtain ⟨V, k7⟩ := fin _ s _ _ _ _ k1 k4 rfl k2 k5
      exact ⟨V, _, k7, by simp [agree], fun _ => rfl⟩
    · rw [natE, Bool.and_eq_true, et.n hx ht, ee.n hx ht]; exact nt_join hj st.cl se.cl (et.nb ht) (ee.nb ht)
    · obtain ⟨m1, m2⟩ := mt_join hj st.cl se.cl hm
      obtain ⟨Z, k1⟩ := et.n0 hx ht s hs m1
      obtain ⟨W, k2⟩ := ee.n0 hx ht s hs m2
      exact fin _ _ _ _ _ _ k1 k2 rfl (by simp [agree]) (by simp [agree])
    · subst hx hl
      have hl1 : tt = .lit ∧ te = .lit := by
        have := et.nb ht; have := ee.nb ht
        rcases join_inv hj st.cl se.cl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ | ⟨h, h'⟩ <;> simp_all
      simp only [Na.erase, ty, bind, Option.bind_eq_some_iff] at hty
      obtain ⟨_, _, _, _, hty⟩ := hty
      split at hty
      · cases hty
      simp only [Option.bind_eq_some_iff, ite_true] at hty
      obtain ⟨p, k1, q, k2, k3⟩ := hty
      rw [et.l rfl ht hl1.1 p k1, ee.l rfl ht hl1.2 q k2] at k3
      simp [branch, join] at k3; exact k3.symm
  case letE =>
    intro bs tl nx v tv n1 s b tb n2 sv hs sb hi iv ib x h hB _
    obtain ⟨h1, hx0, h2⟩ := ty_let h
    obtain ⟨hvi, hv⟩ := mt_let hs sv.cl
    have B1 := hB.mono sv.le
    have ev := iv _ h1 hB hvi
    have key : ∃ V, (emit cx bs (if natE cx.defs bs v = true then some .nt else none) v = some (V, some s)) ∧ (natE cx.defs bs v = true → s = .nt) := by
      rcases hv with ⟨hn, rfl⟩ | ⟨hn, hm, hs'⟩
      · obtain ⟨V, _, k1, _, k2⟩ := ev.u _ (mt_nt hn) (by simp)
        rw [k2 (ev.nb rfl)] at k1
        exact ⟨V, by rw [ite_eq_left ((ev.n rfl rfl).2 hn)]; exact k1, fun _ => rfl⟩
      · have hb : ¬ natE cx.defs bs v = true := fun h => hn ((ev.n rfl rfl).1 h)
        obtain ⟨V, k1⟩ := ev.n0 rfl rfl s hs' hm
        exact ⟨V, by rw [ite_eq_right hb]; exact k1, fun h => absurd h hb⟩
    obtain ⟨V, k1, k3⟩ := key
    have eb := ib _ h2 B1.push hi
    refine ⟨eb.nb, fun s' hm hr => ?_, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0⟩
    obtain ⟨Z, zs, h3, h4, h5⟩ := eb.u s' hm hr
    refine ⟨.lt true (shTy s) V Z, zs, ?_, h4, h5⟩
    simp only [emit, Bool.not_false, Bool.true_and, bind]
    rw [k1]; simp only [Option.bind_some]
    rw [ite_eq_right (not_not_intro ⟨trivial, B1.fresh, k3⟩), ite_eq_right (by decide), h3]; rfl
  case letP =>
    intro bs tl nx v tv n1 l rr b tb n2 sv hs sb hi iv ib x h hB _
    obtain ⟨h1, hx0, h2⟩ := ty_let h
    obtain ⟨hm, hvi, hs'⟩ := mt_ty hs sv.cl
    have hs' : Sh.p l rr ≠ .nt := by simp
    have B1 := hB.mono sv.le
    obtain ⟨V, k1⟩ := (iv _ h1 hB hvi).n0 rfl rfl _ hs' hm
    have eb := ib _ h2 B1.push.push hi
    refine ⟨eb.nb, fun s' hm hr => ?_, fun hx => absurd hx hx0, fun hx => absurd hx hx0, fun hx => absurd hx hx0⟩
    obtain ⟨Z, zs, h3, h4, _⟩ := eb.u s' hm hr
    suffices ∃ W, emit cx bs (some s') (.letE true n1 (l.width + rr.width) v b) = some (W, some s') by
      obtain ⟨W, h6⟩ := this; exact ⟨W, _, h6, by simp [agree], fun _ => rfl⟩
    simp only [emit, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, bind, k1, Option.bind_some, ite_true]
    rw [ite_eq_right (not_not_intro ⟨rfl, B1.fresh, fun h => by cases h⟩), h3]
    simp only [Option.bind_some, show ((some s' : Option Sh) <|> zs) = some s' from rfl, h4, ite_true]; exact ⟨_, rfl⟩
  case pair =>
    intro bs tl nx a ta n1 sa b tb n2 sb Sa ha Sb hb ia ib x h hB _
    obtain ⟨h1, h2⟩ := tys_cons (ty_pair (by simp [Na.eraseL]) h)
    obtain ⟨h3, _⟩ := tys_cons h2
    obtain ⟨ma, ai, an⟩ := mt_ty ha Sa.cl; obtain ⟨mb, bi, bn⟩ := mt_ty hb Sb.cl
    have ea := ia _ h1 hB ai
    have eb := ib _ h3 (hB.mono Sa.le) bi
    have fin : ∀ exp X Y, emit cx bs (expP cx.defs bs exp a b).1 a = some (X, some sa) → emit cx bs (expP cx.defs bs exp a b).2 b = some (Y, some sb) →
        agree sa (expP cx.defs bs exp a b).1 = true → agree sb (expP cx.defs bs exp a b).2 = true → ∃ V, emit cx bs exp (.pair [a, b]) = some (V, some (.p sa sb)) := by
      intro exp X Y k1 k2 k3 k4
      simp only [emit, k1, k2, k3, k4, bind, Option.bind_some, and_self, ite_true]; exact ⟨_, rfl⟩
    refine ⟨fun _ => by simp, fun s hm _ => ?_, fun _ _ => by simp [natE, isNt], fun hx _ s _ hm => ?_, fun _ _ h => by cases h⟩ <;> rcases hm with h5 | h5 | h5
    · cases h5
      obtain ⟨X, sx, k1, _, k2⟩ := ea.u sa ma (by simp)
      obtain ⟨Y, sy, k3, _, k4⟩ := eb.u sb mb (by simp)
      rw [k2 (ea.nb rfl)] at k1; rw [k4 (eb.nb rfl)] at k3
      obtain ⟨V, k5⟩ := fin (some (.p sa sb)) X Y k1 k3 (by simp [agree, expP, expSplit]) (by simp [agree, expP, expSplit])
      exact ⟨V, _, k5, by simp [agree], fun _ => rfl⟩
    · cases h5.1
    · cases h5
    · cases h5
      obtain ⟨X, k1, k2⟩ := fld Sa.cl ea (hx ▸ ty_pair (by simp [Na.eraseL]) h) hx ha
      obtain ⟨Y, k3, k4⟩ := fld Sb.cl eb (hx ▸ h2) hx hb
      exact fin none X Y k1 k3 k2 k4
    · cases h5.1
    · cases h5
  case call =>
    intro bs tl nx i d as n1 hd _ hc ia x h hB _
    obtain ⟨k1, k2⟩ := K.call i d hd
    obtain ⟨xs, h1⟩ := ia.all (ty_call h) hB
    exact .fix (X := apps (.c (nameS d.name) []) (mv d.cj xs)) (fun exp => by simp only [emit, k1, bind, Option.bind_some, k2, ite_false, h1]) (by simp [natE, k1])
  case self =>
    intro bs tl nx sn sps as n1 hs hf _ hc ia x h hB _
    obtain ⟨k1, k2, k4, d, k6, k7, k8, k9⟩ := K.self sn sps hs
    obtain ⟨xs, h3⟩ := ia.all (tys_cons (ty_call h)).2 hB
    obtain ⟨i, bb, f1, f2, f3⟩ := hf
    refine .fix (X := apps (.c (nameS d.name) []) (mv d.cj (.bv i :: xs))) (fun exp => ?_) (by simp [natE, k6, k9])
    simp only [emit, k6, bind, Option.bind_some, k7, k1, ite_true, Bool.true_eq_false, ite_false, emitSelf, k8, List.head?_cons, ne_eq, not_true_eq_false, f1, f2, f3, isFuelAt,
      beq_self_eq_true, Bool.and_self, List.drop_succ_cons, List.drop_zero, h3, k9]
  case prim =>
    intro bs tl nx tg p ps rs as n1 hp h5 _ ia x h hB _
    obtain ⟨⟨n, k1⟩, k2, k4⟩ := prim_info hp h5
    obtain ⟨xs, h3⟩ := ia.all (ty_prim (by unfold primSig at hp; split at hp <;> first | (cases hp; decide) | cases hp) h) hB
    exact .fix (X := apps (.c n []) xs) (fun exp => by simp only [emit, k2, ite_false, k1, h3, bind, Option.bind_some]) (by simp [natE, k4])
  case blt =>
    intro bs tl nx tg p ps rs as n1 hp ht _ ia x h hB _
    obtain ⟨⟨n, k1⟩, k0, k2, k4⟩ := blt_info hp ht
    obtain ⟨xs, h3⟩ := ia.all (ty_blt hp ht h) hB
    exact .fix (X := apps (.c n []) xs) (fun exp => by simp only [emit, k2, ite_false, k1, k0, h3, bind, Option.bind_some]) (by simp [natE, k4])
  case con =>
    intro bs tl nx b a ta n1 sa hu ia x h hB _
    obtain ⟨x', h1⟩ := ty_con h
    obtain ⟨m1, m2, m3⟩ := isU_mt hu sa.cl
    obtain ⟨X, _, h4, _, k4⟩ := (ia _ h1 hB m3).u _ m1 (by simp)
    rw [k4 m2] at h4
    exact .fix (X := X) (fun exp => by simp only [emit, h4, bind, Option.bind_some, ite_true]) (by simp [natE])
  case nil =>
    intro bs tl nx lst x _ _ _
    exact .fix (X := if lst then (.app (.c "List.nil" [0]) (.c "UInt8" [])) else (.c "bnew" [])) (fun exp => by cases lst <;> rfl) (by cases lst <;> simp [natE])
  case cont =>
    intro bs nx sn sps as n1 hs hf _ hne ia x h hB _
    have h1 := ty_cont h
    rw [erase_flat] at h1
    obtain ⟨k1, hself, k4, _⟩ := K.self sn sps hs
    obtain ⟨i, bb, f1, f2, f3⟩ := hf
    refine ⟨fun h => by (cases h), fun s hm hr => ?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    have hr := hr rfl; subst hr
    suffices ∃ X, emit cx bs (some cx.res) (.cont (mkFlatA as)) = some (X, none) by
      obtain ⟨X, hX⟩ := this; exact ⟨X, none, hX, rfl, fun h => absurd rfl h⟩
    have hlen := ia.len
    match as, ia, h1, hne, hlen with
    | [c], ia, h1, _, hlen =>
      obtain ⟨q, X, h2, h3⟩ := ia.one c rfl h1 hB
      have hfind : sps.find? (· != .inp) = some q := by rw [← List.head?_filter, h2]; rfl
      obtain ⟨xs, h4⟩ := mapM_some (g := fun q => if q == Ps.inp then inpX bs else some X) sps (fun q hq => by
        by_cases h5 : q = .inp
        · subst h5; obtain ⟨j, h6⟩ := inp_some (ia.inp hq); exact ⟨.bv j, by simp only [beq_self_eq_true, ite_true, h6]⟩
        · exact ⟨X, by simp [h5]⟩)
      rw [emit_cont_some k1 f1]
      simp only [hself, hlen, List.length_cons, List.length_nil, Nat.zero_add, ite_true, hfind, Option.bind_some, mkFlatA, h3, ne_eq, not_true_eq_false, ite_false, h4]; exact ⟨_, rfl⟩
    | c :: d :: as, ia, h1, _, hlen =>
      obtain ⟨xs, h4⟩ := ia.all (ty_pair (by simp [Na.eraseL]) h1) hB
      rw [emit_cont_some k1 f1]
      simp only [hself, hlen, List.length_cons, Nat.add_eq_right, Nat.add_one_ne_zero, ite_false, mkFlatA, h4, Option.bind_some]; exact ⟨_, rfl⟩
  case anil =>
    intro bs nx
    exact ⟨rfl, fun h => by simp at h, fun _ _ => ⟨[], by simp [args, inps]⟩, fun c h => by cases h⟩
  case ainp =>
    intro bs nx ps as n1 hI _ ia
    obtain ⟨i, hi⟩ := inp_some hI
    refine ⟨by simpa using ia.len, fun _ => hI, fun h hB => ?_, fun c hc h hB => ?_⟩
    · obtain ⟨xs, h1⟩ := ia.all h hB
      exact args_inp hi h1
    · obtain ⟨p, X, h1, h2⟩ := ia.one c hc h hB
      exact ⟨p, X, by simpa using h1, h2⟩
  case acons =>
    intro bs nx p ps a ta n1 as n2 hp Sa hm Ss hc ia is
    obtain ⟨m1, m2, m3⟩ := mt_ps hp hm hc Sa.cl
    have hd : RT .u a.erase → BI bs nx → ∃ X, emit cx bs (some (psSh p)) a = some (X, some (psSh p)) := fun h hB => by
      obtain ⟨X, sh, h4, _, h5⟩ := (ia _ h hB m3).u _ m1 (by simp)
      rw [h5 m2] at h4; exact ⟨X, h4⟩
    refine ⟨by simp [hp, is.len], fun h => ?_, fun h hB => ?_, fun c hc h hB => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hp
      · exact is.inp h
    · obtain ⟨h1, h2⟩ := tys_cons h
      obtain ⟨xs, h3⟩ := is.all h2 (hB.mono Sa.le)
      obtain ⟨X, h4⟩ := hd h1 hB
      exact args_cons_some hp h4 h3
    · cases hc
      obtain ⟨X, h4⟩ := hd h hB
      refine ⟨p, X, ?_, h4⟩
      have := is.len; simp only [List.length_nil, List.length_eq_zero_iff] at this
      simp [hp, this]

/-! ## a def -/
/-- the emitter tells defs apart by their names as strings -/
def Inj (ds : List DefI) : Prop := ∀ (j k : Nat) (d e : DefI), ds[j]? = some d → ds[k]? = some e → nameS d.name = nameS e.name → d.name = e.name

theorem findDef_none {ds : List DefI} {n : List Nat} (h : findDef ds n = none) : ∀ d ∈ ds, d.name ≠ n := by
  intro d hd he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  unfold findDef at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h (ds[j], j) (by rw [List.mk_mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hj)
  simp [he] at this

theorem ctx_of {ds : List DefI} {i : Nat} {di : DefI} (hi : ds[i]? = some di) (hI : Inj ds)
    (hn : findDef (ds.take i) di.name = none) (self : Option (List Nat × List Ps)) (res : Sh)
    (hself : ∀ sn sps, self = some (sn, sps) → di.params = .fuel :: sps ∧ res = di.res) :
    Ctx ⟨ds.take i, self, res⟩ { defs := ds, self := (nameS di.name, di.params.drop 1), res := di.res, j := di.cj, loop := di.params.head? == some .fuel } := by
  have hil : i < ds.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨fun j d hd => ?_, fun sn sps hs => ?_⟩
  · have hd' : ds[j]? = some d := by simp only [List.getElem?_take] at hd; split at hd <;> simp_all
    exact ⟨hd', fun he => findDef_none hn d (List.mem_of_getElem? hd) (hI _ _ _ _ hd' hi he)⟩
  · obtain ⟨h1, h2⟩ := hself sn sps hs
    have hl : (ds.take i).length = i := by simp; omega
    simp only [hl, h1]
    exact ⟨rfl, rfl, h2.symm, di, hi, rfl, h1, h2.symm⟩

theorem tyOk_mt {s : Sh} {y : Ty} (h : tyOk s y = true) (hc : Cl s) (cy : ClT y) : Mt s y ∧ y ≠ .bot ∧ y ≠ .inp := by
  unfold Cl at hc
  cases y with
  | s x => have := cy x rfl; unfold Cl at this; cases x <;> simp_all [tyOk, Mt]
  | lit => cases s <;> simp_all [tyOk, Mt]
  | _ => cases h

theorem BI.src {bs nx} (j : Nat) (h : BI bs nx) : BI (srcV j bs) nx := fun b hb => h b (srcV_mem.1 hb)

theorem STy.no_loop {C bs tl nx a y nx'} (h : STy C bs tl nx a y nx') : ∀ z s, a ≠ .loop z s := by cases h <;> intro z s <;> simp

theorem emitDef_some {ds : List DefI} {i : Nat} {di : DefI} {da : DefA} {b : Na} (hi : ds[i]? = some di) (hI : Inj ds)
    (hn : findDef (ds.take i) di.name = none) (hw : (di.params.flatMap Ps.kinds).length = da.npw) (hD : DSh (ds.take i) di da b)
    (hN : numOkD da = true) (he : b.erase = da.body) : ∃ tv, emitDef ds di b = some tv := by
  have hlo : BI (binders 0 di.params []) da.npw := by
    have := binders_below di.params 0 [] (by simp); rw [Nat.zero_add, hw] at this; exact this
  have h1 : RT .u b.erase := by
    rw [he]; exact Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hN).2
  have hB := hlo.src di.cj
  cases hD with
  | @plain _ y hk hF hb ht hc =>
    have K := ctx_of hi hI hn none .uw (by simp)
    obtain ⟨m1, m2, m3⟩ := tyOk_mt ht hc hb.cl
    obtain ⟨X, sh, h3, _, h4⟩ := (emit_ok K hb _ h1 hB m3).u _ m1 (by simp)
    rw [h4 m2] at h3
    unfold emitDef
    split
    · exact absurd rfl (hb.no_loop _ _)
    · simp only [srcV] at h3; simp only [h3, bind, Option.bind_some, ite_true]; exact ⟨_, rfl⟩
  | @loop ps z tz n1 s ts x hk hp hF hz htz hs hts hc =>
    have q : RT .u z.erase ∧ RT .u s.erase := by
      obtain ⟨t, h1⟩ := h1
      simp only [Na.erase, ty] at h1
      obtain ⟨t1, q2, q3⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨t2, q4, q5⟩ := Option.map_eq_some_iff.1 q3
      exact ⟨⟨_, q2⟩, ⟨_, q4⟩⟩
    have Kz := ctx_of hi hI hn none .uw (by simp)
    have Ks := ctx_of hi hI hn (some (di.name, ps)) di.res (by simp [hp])
    have hnpw : 1 ≤ da.npw := by rw [← hw, hp]; simp [Ps.kinds]
    obtain ⟨m1, m2, m3⟩ := tyOk_mt htz hc hz.cl
    obtain ⟨X, sh, k1, _, k2⟩ := (emit_ok Kz hz _ q.1 hB m3).u _ m1 (by simp)
    rw [k2 m2] at k1
    have hB' : BI ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) n1 := by
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · have := hz.le; simp [Ps.width]; omega
      · exact hB.mono hz.le b hb
    have hms : Mt di.res ts := (mt_join hts.2 hs.cl (fun x e => by cases e; exact hc) (.inl (by rw [hts.1]))).1
    obtain ⟨Y, ss, k3, k4, _⟩ := (emit_ok Ks hs _ q.2 hB' (inp_join hts.2).1).u _ hms (fun _ => rfl)
    unfold emitDef
    simp only [srcV] at k1 k3
    simp only [k1, k3, k4, bind, Option.bind_some]
    rw [ite_eq_right (by simp [hp]), ite_eq_left ⟨by simp [agree], trivial, rfl⟩]; exact ⟨_, rfl⟩

/-! ## the program -/
theorem findDef_name {ds : List DefI} {n : List Nat} {q : Nat × DefI} (h : findDef ds n = some q) : q.2.name = n := by
  unfold findDef at h
  obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  simpa using List.find?_some h1
theorem inj_w {ds : List DefI} (h : Inj ds) : Inj (ds.map DefI.words) := fun j k d e h1 h2 h3 => by
  obtain ⟨d', e1, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans h1)
  obtain ⟨e', e2, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans h2)
  exact h j k d' e' e1 e2 h3
theorem findDef_w (ds : List DefI) (n : List Nat) (h : findDef ds n = none) : findDef (ds.map DefI.words) n = none := by
  cases h1 : findDef (ds.map DefI.words) n with
  | none => rfl
  | some q =>
    obtain ⟨i, d⟩ := q
    have h2 := List.mem_of_getElem? (NanoMain.findDef_get h1)
    obtain ⟨d', hd, rfl⟩ := List.mem_map.1 h2
    exact absurd (findDef_name h1) (findDef_none h d' hd)
theorem emitAll_ok {ds : List DefI} (hI : Inj ds) : ∀ {i as st bs}, PSh ds i as st bs → as.all numOkD = true →
    ∃ o, emitAll (ds.map DefI.words) i as st = some o ∧ o.map (·.1) = (ds.drop i |>.take as.length).map fun d => nameS d.name := by
  intro i as st bs h
  induction h with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | @cons i da as st b st' bs di hi hid ha hs hw hn _ ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨o, h1, h2⟩ := ih hall.2
    obtain ⟨tv, h3⟩ := emitDef_some (i := i) (ds := ds.map DefI.words) (di := DefI.words di) (by simp [hi]) (inj_w hI) (by rw [← List.map_take]; exact findDef_w _ _ hn) (by rw [← hw]; exact congrArg List.length (flat_w di.params)) (by rw [← List.map_take]; exact hs) hall.1 (annot_erase _ _ _ _ ha)
    refine ⟨(nameS di.name, tv.1, tv.2) :: o, ?_, ?_⟩
    · have hi' : (ds.map DefI.words)[i]? = some (DefI.words di) := by simp [hi]
      simp only [emitAll, hid, ne_eq, not_true_eq_false, ite_false, ha, hi', bind, Option.bind_some, h3, h1]; rfl
    · have hil := (List.getElem?_eq_some_iff.1 hi)
      rw [List.drop_eq_getElem_cons hil.1, hil.2]
      simp only [List.map_cons, List.length_cons, List.take_succ_cons, h2]

/-- **every parsed program that passes the number rule has a Lean term** -/
theorem emitAll_some {fuel f : Nat} {ts : List Tok} {ds : List DefI} {as : List DefA} (h : pDefs fuel f [] ts = some (ds, as)) (hn : numOkP as = true) (hI : Inj ds) :
    ∃ o, emitAll (ds.map DefI.words) 0 as (sideLets ts, sideNils ts) = some o ∧ o.map (·.1) = ds.map fun d => nameS d.name := by
  obtain ⟨bs, ⟨nw, hnw, hl⟩, hP⟩ := pDefs_shape fuel f [] ts ds as (by simp) h
  rw [List.nil_append] at hnw; subst hnw
  obtain ⟨o, h1, h2⟩ := emitAll_ok hI hP (by unfold numOkP at hn; exact (Bool.and_eq_true _ _ ▸ hn).1)
  exact ⟨o, h1, by rw [h2, ← hl]; simp⟩

end ExprSpec
