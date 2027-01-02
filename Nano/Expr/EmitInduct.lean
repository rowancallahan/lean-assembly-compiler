/- Nano/Expr/EmitInduct: ONE induction principle for the reference Expr emitter (`emit` / `args` / `emitSelf` of ExprSpec).

A property of the emitter is given as two MOTIVES (`ME` for `emit`, `MA` for `args`: relations between the arguments and
the successful result) and one OBLIGATION per emit clause, stated on the sub-results: the clause's sub-calls (as
equations), the checks it passed, and the motives of the sub-results.  The `unfold` / `rcases` / `split` plumbing, the
rejected forms (`loop`, a pair that is not a 2-pair) and the structural recursion over `Na` (with its 11 `cont` patterns)
are proven here, once.

* `ConstCl … ArgsConsCl`: the obligations (the fields of `EmitCl`);
* `emit_const … args_cons`: one node kind from its obligation(s) and the motives of its children;
* `emit_rec`: the recursion over `Na` / `List Na` from the node-kind facts;
* `EmitCl`, `emit_induct`: all obligations in one structure, and both together.

A new emit clause = one new obligation here (and its lines in the node's lemma); each property then needs exactly the
new clause's own argument.  Users (bridge/Bridge/Gen): Calls, EmitScope, NoFuel, XshOk. -/
import Nano.Expr.ExprSpec
namespace ExprSpec
open ParSpec

/-! ## motives: arguments, then the result -/
abbrev MotN : Type := Bs → Option Sh → Na → X → Option Sh → Prop
abbrev MotA : Type := Bs → List Ps → List Na → List X → Prop

section
variable (cx : Cx)

/-- "the motive holds of every successful `emit` of `e`" / "… `args` of `as`" -/
abbrev EH (ME : MotN) (e : Na) : Prop := ∀ bs exp x os, emit cx bs exp e = some (x, os) → ME bs exp e x os
abbrev AH (MA : MotA) (as : List Na) : Prop := ∀ bs ps xs, args cx bs ps as = some xs → MA bs ps as xs

/-! ## the obligations, one per emit clause -/

/-- a literal, of the expected numeral class -/
abbrev ConstCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (c : UInt64),
  ME bs exp (.const c) (lit (match exp with | some .nt => Sh.nt | _ => .uw) c.toNat)
    (some (match exp with | some .nt => Sh.nt | _ => .uw))

/-- a local: the innermost value binder of its slot -/
abbrev LocCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (s w i : Nat) (sh : Sh),
  findSlot s bs = some (i, sh) → (w = sh.width) ∧ (0 < w) → ME bs exp (.loc s w) (.bv i) (some sh)

/-- a UInt64 operator -/
abbrev BinCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (op : Nat) (a b : Na) (x y : X),
  emit cx bs (some .uw) a = some (x, some .uw) → emit cx bs (some .uw) b = some (y, some .uw) → OpTab.OpOk op →
  ME bs (some .uw) a x (some .uw) → ME bs (some .uw) b y (some .uw) → ME bs exp (.bin op a b) (binX op x y) (some .uw)

/-- an operator between two Nats -/
abbrev NatCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (op : Nat) (a b : Na) (x y : X),
  emit cx bs (some .nt) a = some (x, some .nt) → emit cx bs (some .nt) b = some (y, some .nt) → NatOp op →
  ME bs (some .nt) a x (some .nt) → ME bs (some .nt) b y (some .nt) → ME bs exp (.nat op a b) (binN op x y) (some .nt)

/-- `if a (==|<|>) b then t else e`: `n` = the comparison is at Nat, `r` = the branches' shape -/
abbrev IteCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (cmp : Nat) (a b t e : Na) (n : Bool) (x y tx ex : X)
    (ts es : Option Sh) (r : Sh),
  (natE cx.defs bs a && natE cx.defs bs b) = n →
  emit cx bs (some (if n = true then Sh.nt else Sh.uw)) a = some (x, some (if n = true then Sh.nt else Sh.uw)) →
  emit cx bs (some (if n = true then Sh.nt else Sh.uw)) b = some (y, some (if n = true then Sh.nt else Sh.uw)) →
  emit cx bs exp t = some (tx, ts) → emit cx bs exp e = some (ex, es) → (exp <|> ts <|> es) = some r →
  (cmp = 1) ∨ (cmp = 2) ∨ (cmp = 4) → agree r ts = true → agree r es = true →
  ME bs (some (if n = true then Sh.nt else Sh.uw)) a x (some (if n = true then Sh.nt else Sh.uw)) →
  ME bs (some (if n = true then Sh.nt else Sh.uw)) b y (some (if n = true then Sh.nt else Sh.uw)) →
  ME bs exp t tx ts → ME bs exp e ex es → ME bs exp (.ite cmp a b t e) (iteX r n cmp x y tx ex) (some r)

/-- `let x := e1; b`: `ev` = the expected shape of the value (Nat if the value is one), `s1` = its shape -/
abbrev LetCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (s w : Nat) (e1 b : Na) (ev : Option Sh) (x1 : X) (s1 : Sh)
    (bx : X) (bsh : Option Sh),
  (if natE cx.defs bs e1 = true then some Sh.nt else none) = ev →
  emit cx bs ev e1 = some (x1, some s1) → (s1.width = w) ∧ (fresh s bs = true) →
  emit cx ((s, .sh s1) :: bs) exp b = some (bx, bsh) →
  ME bs ev e1 x1 (some s1) → ME ((s, .sh s1) :: bs) exp b bx bsh →
  ME bs exp (.letE false s w e1 b) (.lt true (shTy s1) x1 bx) bsh

/-- `let (x, y) := e1; b`: the value has a pair shape `l × r`, `R` = the body's shape -/
abbrev LetPairCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (s w : Nat) (e1 b : Na) (x1 : X) (l r : Sh) (bx : X)
    (bsh : Option Sh) (R : Sh),
  emit cx bs none e1 = some (x1, some (.p l r)) →
  ((Sh.p l r).width = w) ∧ (fresh s bs = true) →
  emit cx ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b = some (bx, bsh) → (exp <|> bsh) = some R → agree R bsh = true →
  ME bs none e1 x1 (some (.p l r)) → ME ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b bx bsh →
  ME bs exp (.letE true s w e1 b)
    (apps (.c "Prod.casesOn" [1, 0, 0]) [shTy l, shTy r, .lam (shTy (.p l r)) (shTy R), x1, .lam (shTy l) (.lam (shTy r) bx)])
    (some R)

/-- a 2-tuple -/
abbrev PairCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (a b : Na) (ax bx : X) (A B : Sh),
  emit cx bs (expP cx.defs bs exp a b).1 a = some (ax, some A) → emit cx bs (expP cx.defs bs exp a b).2 b = some (bx, some B) →
  (agree A (expP cx.defs bs exp a b).1 = true) ∧ (agree B (expP cx.defs bs exp a b).2 = true) →
  ME bs (expP cx.defs bs exp a b).1 a ax (some A) → ME bs (expP cx.defs bs exp a b).2 b bx (some B) →
  ME bs exp (.pair [a, b]) (apps (.c "Prod.mk" [0, 0]) [shTy A, shTy B, ax, bx]) (some (.p A B))

/-- the call of another def -/
abbrev CallCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (exp : Option Sh) (i : Nat) (as : List Na) (d : DefI) (xs : List X),
  cx.defs[i]? = some d → nameS d.name ≠ cx.self.1 → args cx bs d.params as = some xs →
  MA bs d.params as xs → ME bs exp (.call i as) (apps (.c (nameS d.name) []) (mv d.cj xs)) (some d.res)

/-- G5, a non-tail self-call of a fuel loop: the def applied to the fuel binder `fi` and the rest -/
abbrev SelfCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (exp : Option Sh) (i : Nat) (a0 : Na) (rest : List Na) (d : DefI)
    (fi : Nat) (b : Nat × Ps) (xs : List X),
  cx.defs[i]? = some d → nameS d.name = cx.self.1 → cx.loop = true → d.params.head? = some .fuel →
  findB (fun b => b.2 == .fuel) bs = some fi → bs[fi]? = some b → isFuelAt b.1 a0 = true →
  args cx bs (d.params.drop 1) rest = some xs → MA bs (d.params.drop 1) rest xs →
  ME bs exp (.call i (a0 :: rest)) (apps (.c (nameS d.name) []) (mv d.cj (.bv fi :: xs))) (some d.res)

/-- a conversion between bytes and words: nothing in the term -/
abbrev ConCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (b : Bool) (e : Na) (x : X),
  emit cx bs (some .uw) e = some (x, some .uw) → ME bs (some .uw) e x (some .uw) → ME bs exp (.con b e) x (some .uw)

/-- `[]` and `bnew` -/
abbrev NilCl (ME : MotN) : Prop :=
  (∀ (bs : Bs) (exp : Option Sh), ME bs exp (.nil true) (.app (.c "List.nil" [0]) (.c "UInt8" [])) (some .ls)) ∧
  (∀ (bs : Bs) (exp : Option Sh), ME bs exp (.nil false) (.c "bnew" []) (some .bf))

/-- a primitive -/
abbrev PrimCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (exp : Option Sh) (p : Nat) (as : List Na) (xs : List X),
  ¬ ((p = 5) ∨ (p = 0) ∨ (9 < p)) → args cx bs (primInfo p).2.1 as = some xs → MA bs (primInfo p).2.1 as xs →
  ME bs exp (.prim p as) (apps (.c (primInfo p).1 []) xs) (some (primInfo p).2.2)

/-- `rd`, `len`, `len'` of a built list: the parameter that is the input for `.prim` is a list value here -/
abbrev bltPs (p : Nat) : List Ps := (primInfo p).2.1.map fun q => if q == .inp then .sh .ls else q
abbrev BltCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (exp : Option Sh) (p : Nat) (as : List Na) (xs : List X),
  ¬ ((p = 0) ∨ (3 < p)) → args cx bs (bltPs p) as = some xs → MA bs (bltPs p) as xs →
  ME bs exp (.blt p as) (apps (.c (primInfo p).1 []) xs) (some (primInfo p).2.2)

/-- CONTINUE of a loop with one non-input state `p`: the self call on the fuel binder `fi` -/
abbrev ContCl (ME : MotN) : Prop := ∀ (bs : Bs) (exp : Option Sh) (e : Na) (fi : Nat) (p : Ps) (x : X) (xs : List X),
  exp = some cx.res → cx.loop = true → findB (fun b => b.2 == .fuel) bs = some fi →
  (cx.self.2.filter (· != .inp)).length = 1 → cx.self.2.find? (· != .inp) = some p →
  emit cx bs (some (psSh p)) e = some (x, some (psSh p)) →
  cx.self.2.mapM (fun q => if q == .inp then inpX bs else some x) = some xs →
  ME bs (some (psSh p)) e x (some (psSh p)) → ME bs exp (.cont e) (apps (.c cx.self.1 []) (mv cx.j (.bv fi :: xs))) none

/-- CONTINUE with a tuple of states -/
abbrev ContPairCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (exp : Option Sh) (cs : List Na) (fi : Nat) (xs : List X),
  exp = some cx.res → cx.loop = true → findB (fun b => b.2 == .fuel) bs = some fi →
  (cx.self.2.filter (· != .inp)).length ≠ 1 → args cx bs cx.self.2 cs = some xs → MA bs cx.self.2 cs xs →
  ME bs exp (.cont (.pair cs)) (apps (.c cx.self.1 []) (mv cx.j (.bv fi :: xs))) none

/-- no argument left: the remaining parameters are inputs -/
abbrev ArgsNilCl (MA : MotA) : Prop := ∀ (bs : Bs) (ps : List Ps) (xs : List X), inps bs ps = some xs → MA bs ps [] xs

/-- an argument for parameter `p`, after `n` leading input parameters (each the input binder `ix`) -/
abbrev ArgsConsCl (ME : MotN) (MA : MotA) : Prop := ∀ (bs : Bs) (ps : List Ps) (a : Na) (as : List Na) (n : Nat) (p : Ps)
    (ps' : List Ps) (ix x : X) (rest : List X),
  leadInp ps = (n, p :: ps') → (n ≠ 0 → inpX bs = some ix) → emit cx bs (some (psSh p)) a = some (x, some (psSh p)) →
  args cx bs ps' as = some rest → ME bs (some (psSh p)) a x (some (psSh p)) → MA bs ps' as rest →
  MA bs ps (a :: as) (List.replicate n ix ++ x :: rest)

variable {cx}

/-! ## the node kinds: the plumbing, once per kind -/

theorem emit_const {ME : MotN} (c : ConstCl ME) (k : UInt64) : EH cx ME (.const k) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact c bs exp k

theorem emit_loc {ME : MotN} (c : LocCl ME) (s w : Nat) : EH cx ME (.loc s w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot s bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hw; cases h; exact c _ _ _ _ _ _ h1 hw
  · cases h

theorem emit_bin {ME : MotN} (c : BinCl cx ME) {op : Nat} {a b : Na} (iha : EH cx ME a) (ihb : EH cx ME b) :
    EH cx ME (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl, hop⟩ := hc
    cases h
    exact c _ _ _ _ _ _ _ h1 h2 hop (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem emit_nat {ME : MotN} (c : NatCl cx ME) {op : Nat} {a b : Na} (iha : EH cx ME a) (ihb : EH cx ME b) :
    EH cx ME (.nat op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .nt) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .nt) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl, hop⟩ := hc
    cases h
    exact c _ _ _ _ _ _ _ h1 h2 hop (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem emit_ite {ME : MotN} (c : IteCl cx ME) {cmp : Nat} {a b t e : Na} (iha : EH cx ME a) (ihb : EH cx ME b)
    (iht : EH cx ME t) (ihe : EH cx ME e) : EH cx ME (.ite cmp a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.defs bs a && natE cx.defs bs b) = n at h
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
  · rename_i hc
    obtain ⟨rfl, rfl, hcmp, hat, hae⟩ := hc
    cases h
    subst ho
    exact c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn h1 h2 h3 h4 hr hcmp hat hae (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
      (iht _ _ _ _ h3) (ihe _ _ _ _ h4)
  · cases h

theorem emit_let {ME : MotN} (c : LetCl cx ME) (cp : LetPairCl cx ME) {pr : Bool} {s w : Nat} {e1 b : Na}
    (ih1 : EH cx ME e1) (ihb : EH cx ME b) : EH cx ME (.letE pr s w e1 b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hev : (if (!pr && natE cx.defs bs e1) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev e1 with _ | ⟨x1, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | s1 <;> simp only at h
  · cases h
  split at h
  · cases h
  rename_i hck
  have hck := Decidable.not_not.mp hck
  cases pr with
  | true =>
    simp only [ite_true] at h
    have hev : ev = none := by simpa using hev.symm
    subst hev
    rcases s1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · rename_i hag
      cases h
      exact cp _ _ _ _ _ _ _ _ _ _ _ _ h1 ⟨hck.1, hck.2.1⟩ h2 hR hag (ih1 _ _ _ _ h1) (ihb _ _ _ _ h2)
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((s, .sh s1) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact c _ _ _ _ _ _ _ _ _ _ _ (by simpa using hev) h1 ⟨hck.1, hck.2.1⟩ h2 (ih1 _ _ _ _ h1) (ihb _ _ _ _ h2)

theorem emit_pair {ME : MotN} (c : PairCl cx ME) {a b : Na} (iha : EH cx ME a) (ihb : EH cx ME b) :
    EH cx ME (.pair [a, b]) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (expP cx.defs bs exp a b).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expP cx.defs bs exp a b).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · rename_i hag
    cases h
    exact c _ _ _ _ _ _ _ _ h1 h2 hag (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

/-- a pair that is not a 2-pair is rejected -/
theorem emit_pair_other {ME : MotN} {cs : List Na} (hc : cs.length ≠ 2) : EH cx ME (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

/-- a loop node is rejected (loops are def bodies: `emitDef`) -/
theorem emit_loop {ME : MotN} (z s : Na) : EH cx ME (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem emit_call {ME : MotN} {MA : MotA} (c : CallCl cx ME MA) (cs : SelfCl cx ME MA) {i : Nat} {as : List Na}
    (ih : AH cx MA as) (iht : ∀ (a0 : Na) (rest : List Na), as = a0 :: rest → AH cx MA rest) : EH cx ME (.call i as) := by
  intro bs exp x os h
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hnm
    split at h
    · cases h
    rename_i hloop
    have hloop : cx.loop = true := by simpa using hloop
    cases as with
    | nil => simp [emitSelf] at h
    | cons a0 rest =>
      simp only [emitSelf] at h
      split at h
      · cases h
      rename_i hph
      have hph := Decidable.not_not.mp hph
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only at h)
      · cases h
      split at h
      · cases h
      rename_i hfa
      have hfa : isFuelAt b.1 a0 = true := by simpa using hfa
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact cs _ _ _ _ _ _ _ _ _ h1 hnm hloop hph hfi hb hfa h2 (iht a0 rest rfl _ _ _ h2)
  · rename_i hne
    rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact c _ _ _ _ _ xs h1 hne h2 (ih _ _ _ h2)

theorem emit_nil {ME : MotN} (c : NilCl ME) (lst : Bool) : EH cx ME (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact c.2 _ _
  · simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact c.1 _ _

theorem emit_prim {ME : MotN} {MA : MotA} (c : PrimCl cx ME MA) {p : Nat} {as : List Na} (ih : AH cx MA as) :
    EH cx ME (.prim p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rename_i hp
  have key := c bs exp p as
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h key
  simp only at h key
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact key _ hp h2 (ih _ _ _ h2)

theorem emit_blt {ME : MotN} {MA : MotA} (c : BltCl cx ME MA) {p : Nat} {as : List Na} (ih : AH cx MA as) :
    EH cx ME (.blt p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rename_i hp
  have key := c bs exp p as
  unfold bltPs at key
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h key
  simp only at h key
  rcases h2 : args cx bs (ps.map fun q => if q == .inp then .sh .ls else q) as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact key _ hp h2 (ih _ _ _ h2)

theorem con_inv {bs : Bs} {exp : Option Sh} {b : Bool} {e : Na} {x : X} {os : Option Sh} (h : emit cx bs exp (.con b e) = some (x, os)) :
    os = some .uw ∧ emit cx bs (some .uw) e = some (x, some .uw) := by
  simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨y, s, h1, h⟩ := h
  split at h
  · rename_i hs
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : s = some .uw := by simpa using hs
    subst this; exact ⟨rfl, h1⟩
  · cases h
theorem emit_con {ME : MotN} (c : ConCl cx ME) {b : Bool} {e : Na} (ih : EH cx ME e) : EH cx ME (.con b e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) e with _ | ⟨y, s⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · rename_i e; subst e; cases h; exact c _ _ _ _ _ h1 (ih _ _ _ _ h1)
  · cases h

theorem emit_cont {ME : MotN} {MA : MotA} (c : ContCl cx ME) (cp : ContPairCl cx ME MA) {e : Na} (ihe : EH cx ME e)
    (hcs : ∀ (cs : List Na), e = .pair cs → AH cx MA cs) : EH cx ME (.cont e) := by
  intro bs exp x os h
  unfold emit at h
  split at h
  · cases h
  rename_i hg
  simp only [not_or, Decidable.not_not, Bool.not_eq_false] at hg
  obtain ⟨hexp, hloop⟩ := hg
  have k1 := c bs exp e
  have kp := fun cs => cp bs exp cs
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h k1 kp; simp only at h k1 kp
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hlen
    rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact k1 _ _ _ _ hexp hloop hfi hlen hp hee hm (ihe _ _ _ _ hee)
  · rename_i hlen
    cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact kp _ _ _ hexp hloop hfi hlen ha (hcs cs rfl _ _ _ ha)
    | _ => simp at h

theorem args_nil {MA : MotA} (c : ArgsNilCl MA) : AH cx MA [] := by
  intro bs ps xs h
  simp only [args] at h
  exact c _ _ _ h

theorem args_cons {ME : MotN} {MA : MotA} (c : ArgsConsCl cx ME MA) {a : Na} {as : List Na} (iha : EH cx ME a)
    (ihas : AH cx MA as) : AH cx MA (a :: as) := by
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
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    exact c bs ps a as 0 p ps' (.bv 0) x rest hl (fun h0 => absurd rfl h0) h1 h2 (iha _ _ _ _ h1) (ihas _ _ _ h2)
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    exact c bs ps a as m p ps' ix x rest hl (fun _ => hix) h1 h2 (iha _ _ _ _ h1) (ihas _ _ _ h2)

/-! ## the recursion over the nodes -/
section
variable {ME : MotN} {MA : MotA}
  (hconst : ∀ (k : UInt64), EH cx ME (.const k)) (hloc : ∀ (s w : Nat), EH cx ME (.loc s w))
  (hbin : ∀ (op : Nat) (a b : Na), EH cx ME a → EH cx ME b → EH cx ME (.bin op a b))
  (hnat : ∀ (op : Nat) (a b : Na), EH cx ME a → EH cx ME b → EH cx ME (.nat op a b))
  (hite : ∀ (cmp : Nat) (a b t e : Na), EH cx ME a → EH cx ME b → EH cx ME t → EH cx ME e → EH cx ME (.ite cmp a b t e))
  (hlet : ∀ (pr : Bool) (s w : Nat) (e1 b : Na), EH cx ME e1 → EH cx ME b → EH cx ME (.letE pr s w e1 b))
  (hpair : ∀ (a b : Na), EH cx ME a → EH cx ME b → EH cx ME (.pair [a, b]))
  (hcall : ∀ (i : Nat) (as : List Na), AH cx MA as → (∀ (a0 : Na) (rest : List Na), as = a0 :: rest → AH cx MA rest) →
    EH cx ME (.call i as))
  (hprim : ∀ (p : Nat) (as : List Na), AH cx MA as → EH cx ME (.prim p as)) (hblt : ∀ (p : Nat) (as : List Na), AH cx MA as → EH cx ME (.blt p as)) (hcon : ∀ (b : Bool) (e : Na), EH cx ME e → EH cx ME (.con b e)) (hnil : ∀ (lst : Bool), EH cx ME (.nil lst))
  (hcont : ∀ (e : Na), EH cx ME e → (∀ (cs : List Na), e = .pair cs → AH cx MA cs) → EH cx ME (.cont e))
  (hanil : AH cx MA []) (hacons : ∀ (a : Na) (as : List Na), EH cx ME a → AH cx MA as → AH cx MA (a :: as))
include hconst hloc hbin hnat hite hlet hpair hcall hprim hblt hcon hnil hcont hanil hacons

set_option linter.unusedSectionVars false in  -- each of the two uses the other's hypotheses through the recursion
mutual
/-- the recursion over `Na`, once: from one fact per node kind (as `emit_const … args_cons` give them) -/
theorem emit_rec : ∀ (e : Na), EH cx ME e
  | .const k => hconst k
  | .loc s w => hloc s w
  | .bin op a b => hbin op a b (emit_rec a) (emit_rec b)
  | .nat op a b => hnat op a b (emit_rec a) (emit_rec b)
  | .ite cmp a b t e => hite cmp a b t e (emit_rec a) (emit_rec b) (emit_rec t) (emit_rec e)
  | .letE pr s w e1 b => hlet pr s w e1 b (emit_rec e1) (emit_rec b)
  | .pair [a, b] => hpair a b (emit_rec a) (emit_rec b)
  | .pair [] => emit_pair_other (by simp)
  | .pair [_] => emit_pair_other (by simp)
  | .pair (_ :: _ :: _ :: _) => emit_pair_other (by simp)
  | .call i [] => hcall i [] (args_rec []) (fun _ _ h => by cases h)
  | .call i (a :: as) => hcall i (a :: as) (args_rec (a :: as)) (fun _ _ h => by cases h; exact args_rec as)
  | .prim p as => hprim p as (args_rec as)
  | .blt p as => hblt p as (args_rec as)
  | .con b e => hcon b e (emit_rec e)
  | .nil lst => hnil lst
  | .loop z s => emit_loop z s
  | .cont (.pair cs) => hcont _ (emit_rec (.pair cs)) (fun cs' h => by cases h; exact args_rec cs)
  | .cont (.const k) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.loc s w) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.bin o a b) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.nat o a b) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.letE pr s w e1 b) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.call i as) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.prim p as) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.blt p as) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.con b e) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.nil l) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.loop z s) => hcont _ (emit_rec _) (fun _ h => by cases h)
  | .cont (.cont e) => hcont _ (emit_rec _) (fun _ h => by cases h)
theorem args_rec : ∀ (as : List Na), AH cx MA as
  | [] => hanil
  | a :: as => hacons a as (emit_rec a) (args_rec as)
end
end

/-! ## the principle -/
variable (cx) in
/-- every obligation of the emitter -/
structure EmitCl (ME : MotN) (MA : MotA) : Prop where
  const : ConstCl ME
  loc : LocCl ME
  bin : BinCl cx ME
  nat : NatCl cx ME
  ite : IteCl cx ME
  let_ : LetCl cx ME
  letp : LetPairCl cx ME
  pair : PairCl cx ME
  call : CallCl cx ME MA
  self : SelfCl cx ME MA
  nil : NilCl ME
  prim : PrimCl cx ME MA
  blt : BltCl cx ME MA
  con : ConCl cx ME
  cont : ContCl cx ME
  contp : ContPairCl cx ME MA
  anil : ArgsNilCl MA
  acons : ArgsConsCl cx ME MA

/-- **the emitter's induction principle**: two motives and their clauses give the motives of every successful `emit`
and `args` -/
theorem emit_induct {ME : MotN} {MA : MotA} (c : EmitCl cx ME MA) : (∀ (e : Na), EH cx ME e) ∧ (∀ (as : List Na), AH cx MA as) :=
  have hE := emit_rec (emit_const c.const) (emit_loc c.loc) (fun _ _ _ => emit_bin c.bin) (fun _ _ _ => emit_nat c.nat) (fun _ _ _ _ _ => emit_ite c.ite)
    (fun _ _ _ _ _ => emit_let c.let_ c.letp) (fun _ _ => emit_pair c.pair) (fun _ _ => emit_call c.call c.self)
    (fun _ _ => emit_prim c.prim) (fun _ _ => emit_blt c.blt) (fun _ _ => emit_con c.con) (emit_nil c.nil) (fun _ => emit_cont c.cont c.contp) (args_nil c.anil)
    (fun _ _ => args_cons c.acons)
  have hA := args_rec (emit_const c.const) (emit_loc c.loc) (fun _ _ _ => emit_bin c.bin) (fun _ _ _ => emit_nat c.nat) (fun _ _ _ _ _ => emit_ite c.ite)
    (fun _ _ _ _ _ => emit_let c.let_ c.letp) (fun _ _ => emit_pair c.pair) (fun _ _ => emit_call c.call c.self)
    (fun _ _ => emit_prim c.prim) (fun _ _ => emit_blt c.blt) (fun _ _ => emit_con c.con) (emit_nil c.nil) (fun _ => emit_cont c.cont c.contp) (args_nil c.anil)
    (fun _ _ => args_cons c.acons)
  ⟨hE, hA⟩

end
end ExprSpec
