/- Nano/Expr/Correct: eval_emit (EXPR.md §6 step 2). `Ev` is the big-step meaning of the Expr fragment (the
constants' Lean meaning); the theorem: for a program whose Exprs `emitAll` produces, every result `Sem` computes is
the meaning of the emitted Expr of `m` applied to the input. -/
import Nano.Expr.Eval
import Nano.Main.SemCore
import Nano.Expr.SrcOrder
import Nano.Expr.Annot
namespace ExprSpec
open NanoMain ParSpec

/-! ## the big-step meaning of the fragment -/
mutual
inductive Ev (P : Prog) : List V → X → V → Prop
  | bv {env i v} : env[i]? = some v → Ev P env (.bv i) v
  | lt {env nd t v b a r} : Ev P env v a → Ev P (a :: env) b r → Ev P env (.lt nd t v b) r
  | litU {env ls k i} : Ev P env (apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (.w (UInt64.ofNat k))
  | litN {env ls k i} : Ev P env (apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i]) (.n k)
  | bin {env n ls t1 t2 t3 i a b x y z} : binV n x y = some z → Ev P env a (.w x) → Ev P env b (.w y) →
      Ev P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.w z)
  /-- on Nats: Lean's exact value, however large -/
  | binN {env n ls t1 t2 t3 i a b x y z} : binNV n x y = some z → Ev P env a (.n x) → Ev P env b (.n y) →
      Ev P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.n z)
  | iteT {env ls T c d t e r} : EvB P env c true → Ev P env t r → Ev P env (apps (.c "ite" ls) [T, c, d, t, e]) r
  | iteF {env ls T c d t e r} : EvB P env c false → Ev P env e r → Ev P env (apps (.c "ite" ls) [T, c, d, t, e]) r
  | mk {env ls A B a b x y} : Ev P env a x → Ev P env b y → Ev P env (apps (.c "Prod.mk" ls) [A, B, a, b]) (.p x y)
  | cases {env ls A B M v T1 T2 body x y r} : Ev P env v (.p x y) → Ev P (y :: x :: env) body r →
      Ev P env (apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)]) r
  | natZ {env ls M d z T s r} : Ev P env d (.n 0) → Ev P env z r →
      Ev P env (apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r
  | natS {env ls M d z T s k r} : Ev P env d (.n (k + 1)) → Ev P (.n k :: env) s r →
      Ev P env (apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r
  | nil {env ls T} : Ev P env (.app (.c "List.nil" ls) T) (.l [])
  | prim {env n as vs r} : EvL P env as vs → prim n vs = some r → Ev P env (apps (.c n []) as) r
  | call {env n as vs body b r} : EvL P env as vs → P.lookup n = some body → strip vs.length body = some b →
      Ev P vs.reverse b r → Ev P env (apps (.c n []) as) r
inductive EvB (P : Prog) : List V → X → Bool → Prop
  | eq {env ls ls' B T I a b tr x y} : Ev P env a (.w x) → Ev P env b (.w y) →
      EvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y)
  | lt {env ls T I a b x y} : Ev P env a (.w x) → Ev P env b (.w y) →
      EvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) (decide (x < y))
  | eqN {env ls ls' B T I a b tr x y} : Ev P env a (.n x) → Ev P env b (.n y) →
      EvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y)
  | ltN {env ls T I a b x y} : Ev P env a (.n x) → Ev P env b (.n y) →
      EvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) (decide (x < y))
inductive EvL (P : Prog) : List V → List X → List V → Prop
  | nil {env} : EvL P env [] []
  | cons {env a as v vs} : Ev P env a v → EvL P env as vs → EvL P env (a :: as) (v :: vs)
end

/-! ## values ↔ Sem's flat words -/
/-- `R sh v ws`: the value `v` of shape `sh` is Sem's words `ws` -/
inductive R : Sh → V → List W → Prop
  | uw (v : UInt64) : R .uw (.w v) [.w v]
  | bf (l : List UInt64) : R .bf (.b l) [.b l]
  /-- its length is a `UInt64`: `len' o` is the length as a Nat, counted in one word -/
  | ls {o : List UInt8} {ws : List UInt64} : ws.map UInt64.toUInt8 = o → ws.length < 2 ^ 64 → R .ls (.l o) [.b ws]
  | nt {k : Nat} {u : UInt64} : u.toNat = k → R .nt (.n k) [.w u]
  | p {a b : Sh} {x y : V} {xs ys : List W} : R a x xs → R b y ys → R (.p a b) (.p x y) (xs ++ ys)

theorem R.len : ∀ {sh v ws}, R sh v ws → ws.length = sh.width
  | _, _, _, .uw _ => rfl | _, _, _, .bf _ => rfl | _, _, _, .ls _ _ => rfl | _, _, _, .nt _ => rfl
  | _, _, _, .p ha hb => by simp [Sh.width, ha.len, hb.len]

/-- arguments: values for parameter kinds `ps` (the input as `.l inp`) and Sem's flat argument words -/
inductive ArgsR (inp : List UInt8) : List Ps → List V → List W → Prop
  | nil : ArgsR inp [] [] []
  | inp {ps vs ws} : ArgsR inp ps vs ws → ArgsR inp (.inp :: ps) (.l inp :: vs) ws
  | sh {p ps v vs xs ws} : p ≠ .inp → R (psSh p) v xs → ArgsR inp ps vs ws → ArgsR inp (p :: ps) (v :: vs) (xs ++ ws)

/-- binders ↔ Sem's slot environment: a value binder's value is its slot range; the input is `.l inp`; a fuel
binder's value is unconstrained (its slot is rewritten by the loop) -/
inductive EnvR (inp : List UInt8) (env : List W) : Bs → List V → Prop
  | nil : EnvR inp env [] []
  | inp {s bs venv} : EnvR inp env bs venv → EnvR inp env ((s, .inp) :: bs) (.l inp :: venv)
  | fuel {s bs venv k} : EnvR inp env bs venv → EnvR inp env ((s, .fuel) :: bs) (.n k :: venv)
  | sh {s sh bs v venv} : R sh v ((env.drop s).take sh.width) → EnvR inp env bs venv →
      EnvR inp env ((s, .sh sh) :: bs) (v :: venv)

/-- the binder a slot stands for: its value is the slot's range, or it is a loop's counter (`FuelAt` knows its value) -/
theorem findSlot_R {inp env} : ∀ {bs venv s i sh}, EnvR inp env bs venv → findSlot s bs = some (i, sh) →
    (∃ v, venv[i]? = some v ∧ R sh v ((env.drop s).take sh.width)) ∨ (sh = .nt ∧ bs[i]? = some (s, .fuel))
  | _, _, _, _, _, .nil, h => by simp [findSlot] at h
  | _, _, _, i, sh, .inp (s := s') hr, h => by
    simp only [findSlot, Option.map_eq_some_iff] at h
    obtain ⟨⟨j, sh'⟩, hj, he⟩ := h; simp at he; obtain ⟨rfl, rfl⟩ := he
    simpa using findSlot_R hr hj
  | _, _, s, i, sh, .fuel (s := s') hr, h => by
    simp only [findSlot] at h
    split at h
    · rename_i hs; simp at h; obtain ⟨rfl, rfl⟩ := h; subst hs; exact .inr ⟨rfl, rfl⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨j, sh'⟩, hj, he⟩ := h; simp at he; obtain ⟨rfl, rfl⟩ := he
      simpa using findSlot_R hr hj
  | _, _, s, i, sh, .sh (s := s') (v := v0) h0 hr, h => by
    simp only [findSlot] at h
    split at h
    · rename_i hs; simp at h; obtain ⟨rfl, rfl⟩ := h; subst hs; exact .inl ⟨v0, rfl, h0⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨j, sh'⟩, hj, he⟩ := h; simp at he; obtain ⟨rfl, rfl⟩ := he
      simpa using findSlot_R hr hj

/-! ## Sem inversion -/
theorem val_ok {r : Out} {ws : List W} : val r = .ok ws ↔ r = .ok (.inl ws) := by
  unfold val; split <;> simp_all

/-- the monad-unfolding simp set for `ev` -/
macro "evsimp" l:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map, val] $[$l]?)

theorem ev_bin {cx op a b env r} (h : ev cx (.bin op a b) env = .ok r) :
    ∃ x y z, ev cx a env = .ok (.inl [.w x]) ∧ ev cx b env = .ok (.inl [.w y]) ∧ binop op x y = .ok z ∧
      r = .inl [.w z] := by
  simp only [ev] at h
  rcases ha : ev cx a env with _ | (xs | xs) <;> rw [ha] at h <;> (try evsimp at h) <;> try cases h
  rcases hb : ev cx b env with _ | (ys | ys) <;> rw [hb] at h <;> (try evsimp at h) <;> try cases h
  match xs, ys, h with
  | [.w x], [.w y], h =>
    dsimp only at h
    rcases hz : binop op x y with _ | z <;> rw [hz] at h <;> (try evsimp at h) <;> try cases h
    exact ⟨x, y, z, rfl, rfl, hz, rfl⟩

theorem ev_ite {cx c a b t e env r} (h : ev cx (.ite c a b t e) env = .ok r) :
    ∃ x y, ev cx a env = .ok (.inl [.w x]) ∧ ev cx b env = .ok (.inl [.w y]) ∧
      CmpTab.CmpOk c ∧ ev cx (if CmpTab.sem c x y then t else e) env = .ok r := by
  simp only [ev] at h
  rcases ha : ev cx a env with _ | (xs | xs) <;> rw [ha] at h <;> (try evsimp at h) <;> try cases h
  rcases hb : ev cx b env with _ | (ys | ys) <;> rw [hb] at h <;> (try evsimp at h) <;> try cases h
  match xs, ys, h with
  | [.w x], [.w y], h =>
    refine ⟨x, y, rfl, rfl, ?_⟩
    dsimp only at h
    by_cases hc : CmpTab.CmpOk c
    · refine ⟨hc, ?_⟩; rw [ite_eq_left hc] at h; split <;> simp_all
    · rw [ite_eq_right hc] at h; cases h

theorem ev_let {cx s w v b env r} (h : ev cx (.letE s w v b) env = .ok r) :
    ∃ x env', ev cx v env = .ok (.inl x) ∧ x.length = w ∧ setSlots env s x = .ok env' ∧ ev cx b env' = .ok r := by
  simp only [ev] at h
  rcases hv : ev cx v env with _ | (x | x) <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  by_cases hw : x.length = w
  · simp only [hw, ite_true] at h
    rcases hs : setSlots env s x with _ | env' <;> rw [hs] at h <;> (try evsimp at h) <;> try cases h
    exact ⟨x, env', rfl, hw, hs, h⟩
  · simp [hw] at h

theorem ev_cont {cx e env r} (h : ev cx (.cont e) env = .ok r) : ∃ x, ev cx e env = .ok (.inl x) ∧ r = .inr x := by
  simp only [ev] at h
  rcases hv : ev cx e env with _ | (x | x) <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  exact ⟨x, rfl, rfl⟩

theorem ev_pair {cx cs env r} (h : ev cx (.pair cs) env = .ok r) : ∃ xs, evL cx cs env = .ok xs ∧ r = .inl xs := by
  simp only [ev] at h
  rcases hv : evL cx cs env with _ | xs <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  exact ⟨xs, rfl, rfl⟩

theorem ev_call {cx i as env r} (h : ev cx (.call i as) env = .ok r) :
    ∃ xs f ys, evL cx as env = .ok xs ∧ cx.defs[i]? = some f ∧ f xs = .ok ys ∧ r = .inl ys := by
  simp only [ev] at h
  rcases hv : evL cx as env with _ | xs <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  rcases hf : cx.defs[i]? with _ | f <;> rw [hf] at h <;> (try evsimp at h) <;> try cases h
  rcases hy : f xs with _ | ys <;> rw [hy] at h <;> (try evsimp at h) <;> try cases h
  exact ⟨xs, f, ys, rfl, rfl, hy, rfl⟩

theorem ev_prim {cx p as env r} (h : ev cx (.prim p as) env = .ok r) :
    ∃ xs ys, evL cx as env = .ok xs ∧ NanoMain.prim cx p xs = .ok ys ∧ r = .inl ys := by
  simp only [ev] at h
  rcases hv : evL cx as env with _ | xs <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  rcases hy : NanoMain.prim cx p xs with _ | ys <;> rw [hy] at h <;> (try evsimp at h) <;> try cases h
  exact ⟨xs, ys, rfl, hy, rfl⟩

theorem evL_cons {cx a as env r} (h : evL cx (a :: as) env = .ok r) :
    ∃ x xs, ev cx a env = .ok (.inl x) ∧ evL cx as env = .ok xs ∧ r = x ++ xs := by
  simp only [evL] at h
  rcases ha : ev cx a env with _ | (x | x) <;> rw [ha] at h <;> (try evsimp at h) <;> try cases h
  rcases hv : evL cx as env with _ | xs <;> rw [hv] at h <;> (try evsimp at h) <;> try cases h
  exact ⟨x, xs, rfl, rfl, rfl⟩

theorem ev_loc {cx s w env r} (h : ev cx (.loc s w) env = .ok r) : s + w ≤ env.length ∧ r = .inl ((env.drop s).take w) := by
  simp only [ev] at h; split at h
  · simp at h; exact ⟨by assumption, h.symm⟩
  · cases h

/-! ## setSlots -/
theorem setSlots_frame {env env' : List W} {s : Nat} {x : List W} (h : setSlots env s x = .ok env')
    {s' w : Nat} (hle : s' + w ≤ s) : (env'.drop s').take w = (env.drop s').take w := by
  unfold setSlots at h
  split at h
  · rename_i hk; simp at h; subst h
    rw [List.take_drop, List.take_drop]
    have : s' + w ≤ (env.take s).length := by simp; omega
    rw [List.take_append_of_le_length this, List.take_take]
    congr 1; congr 1; omega
  · cases h

theorem setSlots_at {env env' : List W} {s : Nat} {x : List W} (h : setSlots env s x = .ok env') :
    (env'.drop s).take x.length = x := by
  unfold setSlots at h
  split at h
  · rename_i hk; simp at h; subst h
    have : (env.take s).length = s := by simp; omega
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp
  · cases h

/-! ## environments -/
theorem EnvR.frame {inp env env' s x} (hs : setSlots env s x = .ok env') :
    ∀ {bs venv}, fresh s bs = true → EnvR inp env bs venv → EnvR inp env' bs venv
  | _, _, _, .nil => .nil
  | _, _, hf, .inp h => .inp (h.frame hs (by simp_all [fresh]))
  | _, _, hf, .fuel h => .fuel (h.frame hs (by simp_all [fresh]))
  | (s', .sh sh0) :: bs', v' :: venv', hf, .sh h0 h => by
    simp only [fresh, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    refine .sh ?_ (h.frame hs (by simpa [fresh] using hf.2))
    rw [setSlots_frame hs (by simpa [Ps.width] using hf.1)]; exact h0

theorem inpX_R {inp env} : ∀ {bs venv x}, EnvR inp env bs venv → inpX bs = some x →
    ∃ i, x = .bv i ∧ venv[i]? = some (.l inp)
  | _, _, _, .nil, h => by simp [inpX, findB] at h
  | _, _, x, .inp (s := s) hr, h => by
    simp [inpX, findB] at h; subst h; exact ⟨0, rfl, rfl⟩
  | _, _, x, .fuel (s := s) hr, h => by
    simp only [inpX, findB, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    simp at hj; obtain ⟨j', hj', rfl⟩ := hj
    obtain ⟨i, hi, hv⟩ := inpX_R hr (show inpX _ = some (.bv j') by simp [inpX, hj'])
    cases hi; exact ⟨j' + 1, rfl, by simpa using hv⟩
  | _, _, x, .sh (s := s) _ hr, h => by
    simp only [inpX, findB, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    simp at hj; obtain ⟨j', hj', rfl⟩ := hj
    obtain ⟨i, hi, hv⟩ := inpX_R hr (show inpX _ = some (.bv j') by simp [inpX, hj'])
    cases hi; exact ⟨j' + 1, rfl, by simpa using hv⟩

/-- the fuel binder that a slot stands for holds the slot's word -/
def FuelSl (bs : Bs) (venv : List V) (env : List W) : Prop :=
  ∀ s i sh, bs[i]? = some (s, .fuel) → findSlot s bs = some (i, sh) →
    ∃ k, venv[i]? = some (.n k) ∧ k < 2 ^ 64 ∧ (env.drop s).take 1 = [.w (UInt64.ofNat k)]

/-- the innermost fuel binder holds `.n k`, and (G5) its slot holds the word `k` (a non-tail self-call passes the
slot, `LOCAL 0 1`, for the binder) -/
def FuelAt (bs : Bs) (venv : List V) (env : List W) (k : Nat) : Prop :=
  (∀ fi, findB (fun b => b.2 == .fuel) bs = some fi → venv[fi]? = some (.n k) ∧ k < 2 ^ 64 ∧
    ∃ s, bs[fi]? = some (s, .fuel) ∧ (env.drop s).take 1 = [.w (UInt64.ofNat k)]) ∧ FuelSl bs venv env

theorem FuelAt.push0 {bs venv env k s p v} (h : FuelAt bs venv env k) (hp : p ≠ .fuel) :
    FuelAt ((s, p) :: bs) (v :: venv) env k := by
  refine ⟨fun fi hf => ?_, fun s1 i sh hb hf => ?_⟩
  · have hq : ((s, p).2 == Ps.fuel) = false := by simpa using hp
    simp only [findB, hq, Bool.false_eq_true, ite_false] at hf
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hf
    simpa using h.1 j hj
  · cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2 hp
    | succ i =>
      have h1 : findSlot s1 bs = some (i, sh) := by
        cases p with
        | fuel => exact absurd rfl hp
        | inp => simp only [findSlot, Option.map_eq_some_iff] at hf; obtain ⟨⟨j, x⟩, h2, h3⟩ := hf; cases h3; exact h2
        | sh y =>
          simp only [findSlot] at hf
          split at hf
          · cases hf
          · simp only [Option.map_eq_some_iff] at hf; obtain ⟨⟨j, x⟩, h2, h3⟩ := hf; cases h3; exact h2
      simpa using h.2 s1 i sh (by simpa using hb) h1

theorem FuelAt.push {bs venv env k s sh v} (h : FuelAt bs venv env k) : FuelAt ((s, .sh sh) :: bs) (v :: venv) env k :=
  h.push0 (by simp)

/-- a write at a fresh slot keeps the fuel binder's slot -/
theorem FuelAt.frame {bs venv env env' k s x} (h : FuelAt bs venv env k) (hs : setSlots env s x = .ok env')
    (hf : fresh s bs = true) : FuelAt bs venv env' k := by
  have keep : ∀ {i s0 : Nat}, bs[i]? = some (s0, Ps.fuel) → (env'.drop s0).take 1 = (env.drop s0).take 1 := by
    intro i s0 h1
    have := of_decide_eq_true ((List.all_eq_true.1 hf) _ (List.mem_of_getElem? h1))
    simp only [Ps.width] at this
    exact setSlots_frame hs this
  refine ⟨fun fi hfi => ?_, fun s0 i sh hb hi => ?_⟩
  · obtain ⟨a, b, s0, h1, h2⟩ := h.1 fi hfi
    exact ⟨a, b, s0, h1, by rw [keep h1]; exact h2⟩
  · obtain ⟨m, a, b, c⟩ := h.2 s0 i sh hb hi
    exact ⟨m, a, b, by rw [keep hb]; exact c⟩

/-! ## the node lemma -/
/-- a def call's meaning: the def's value, its λs stripped by the arguments, evaluated in them -/
def EvCall (P : Prog) (n : String) (vs : List V) (v : V) : Prop :=
  ∃ body b, P.lookup n = some body ∧ strip vs.length body = some b ∧ Ev P vs.reverse b v

/-- arguments moved to their places in the source -/
theorem EvL.mv {P env} (j : Nat) {as : List X} {vs : List V} (h : EvL P env as vs) : EvL P env (ParSpec.mv j as) (ParSpec.mv j vs) := by
  have split : ∀ (n : Nat) {as vs}, EvL P env as vs → EvL P env (as.take n) (vs.take n) ∧ EvL P env (as.drop n) (vs.drop n) := by
    intro n; induction n with
    | zero => intro as vs h; exact ⟨.nil, h⟩
    | succ n ih =>
      intro as vs h
      cases h with
      | nil => exact ⟨.nil, .nil⟩
      | cons h1 h2 => obtain ⟨a, b⟩ := ih h2; exact ⟨.cons h1 a, b⟩
  have app : ∀ {as bs vs ws}, EvL P env as vs → EvL P env bs ws → EvL P env (as ++ bs) (vs ++ ws) := by
    intro as; induction as with
    | nil => intro bs vs ws h1 h2; cases h1; exact h2
    | cons a as ih => intro bs vs ws h1 h2; cases h1 with | cons h3 h4 => exact .cons h3 (ih h4 h2)
  cases h with
  | nil => exact .nil
  | cons h1 h2 => obtain ⟨a, b⟩ := split j h2; exact app a (.cons h1 b)

/-- what a node needs: callee meanings (`defs`), and for a loop's step arm the meaning of a CONTINUE (`kont`:
Sem's continuation from payload `st` is the self call at fuel `k`) -/
structure Hyp (P : Prog) (cx : Ctx) (cxe : Cx) (res : Sh) (k : Nat) (Kont : List W → Except Stop (List W)) : Prop where
  inp : cx.inp.length < 2 ^ 64
  cap : cx.κ < 2 ^ 64
  defs : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), cx.defs[i]? = some f → cxe.defs[i]? = some d → ∀ ws r vs, f ws = .ok r →
    ArgsR cx.inp d.params vs ws → ∃ v, EvCall P (nameS d.name) (mv d.cj vs) v ∧ R d.res v r
  kont : ∀ st r vs, Kont st = .ok r → ArgsR cx.inp cxe.self.2 vs st →
    ∃ v, EvCall P cxe.self.1 (mv cxe.j (.n k :: vs)) v ∧ R res v r

def NodeOK (P : Prog) (cx : Ctx) (cxe : Cx) (res : Sh) (k : Nat) (Kont : List W → Except Stop (List W)) (e : Na) : Prop :=
  ∀ bs exp x sh env venv, emit cxe bs exp e = some (x, sh) → EnvR cx.inp env bs venv → FuelAt bs venv env k →
    (∀ ws, ev cx e.erase env = .ok (.inl ws) → ∃ v s', sh = some s' ∧ Ev P venv x v ∧ R s' v ws) ∧
    (∀ st r, ev cx e.erase env = .ok (.inr st) → Kont st = .ok r → ∃ v, Ev P venv x v ∧ R res v r)

theorem const_ok {P cx cxe res k Kont} (v : UInt64) : NodeOK P cx cxe res k Kont (.const v) := by
  intro bs exp x sh env venv he _ _
  unfold emit at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨fun ws hw => ?_, fun st r hw => by simp [Na.erase, ev] at hw⟩
  simp [Na.erase, ev] at hw; subst hw
  split
  · exact ⟨_, _, rfl, Ev.litN, .nt rfl⟩
  · refine ⟨_, _, rfl, ?_, .uw v⟩
    have h := Ev.litU (P := P) (env := venv) (ls := [0]) (k := v.toNat) (i := .app (.c "UInt64.instOfNat" []) (.nat v.toNat))
    have e : UInt64.ofNat v.toNat = v := by simp
    rw [e] at h; exact h

theorem loc_ok {P cx cxe res k Kont} (s w : Nat) : NodeOK P cx cxe res k Kont (.loc s w) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  rcases hf : findSlot s bs with _ | ⟨i, sh0⟩ <;> rw [hf] at he <;> simp only [bind, Option.bind] at he
  · cases he
  split at he
  · rename_i hw; simp at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨v, hv, hR⟩ : ∃ v, venv[i]? = some v ∧ R sh0 v ((env.drop s).take sh0.width) := by
      rcases findSlot_R hr hf with h | ⟨rfl, hb⟩
      · exact h
      · obtain ⟨m, h1, h2, h3⟩ := hfu.2 s i _ hb hf
        refine ⟨_, h1, ?_⟩
        show R .nt _ ((env.drop s).take 1)
        rw [h3]; exact .nt (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h2)
    refine ⟨fun ws hws => ?_, fun st r hws => by simp [Na.erase] at hws; have := (ev_loc hws).2; cases this⟩
    simp only [Na.erase] at hws
    obtain ⟨-, hws⟩ := ev_loc hws; simp at hws; subst hws
    exact ⟨v, sh0, rfl, .bv hv, by rw [hw.1]; exact hR⟩
  · cases he

theorem bin_ok {P cx cxe res k Kont op a b} (ha : NodeOK P cx cxe res k Kont a) (hb : NodeOK P cx cxe res k Kont b) :
    NodeOK P cx cxe res k Kont (.bin op a b) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  rcases hea : emit cxe bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
  · cases he
  split at he
  · rename_i hc; simp at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, h1, h7⟩ := hc
    have key : ∀ r, ev cx (Na.erase (.bin op a b)) env = .ok r →
        ∃ x y z, Ev P venv xa (.w x) ∧ Ev P venv xb (.w y) ∧ binop op x y = .ok z ∧ r = .inl [.w z] := by
      intro r hr'
      obtain ⟨x, y, z, h1', h2', h3', rfl⟩ := ev_bin hr'
      obtain ⟨va, _, hsa, hva, hRa⟩ := (ha bs _ _ _ env venv hea hr hfu).1 _ h1'
      obtain ⟨vb, _, hsb, hvb, hRb⟩ := (hb bs _ _ _ env venv heb hr hfu).1 _ h2'
      cases hsa; cases hsb; cases hRa; cases hRb
      exact ⟨x, y, z, hva, hvb, h3', rfl⟩
    refine ⟨fun ws hws => ?_, fun st r hws _ => ?_⟩
    · obtain ⟨x, y, z, hx, hy, hz, he⟩ := key _ hws; cases he
      refine ⟨.w z, .uw, rfl, ?_, .uw z⟩
      op_cases (show OpTab.OpOk op by simp only [OpTab.OpOk]; omega) <;>
        (simp [binop] at hz; subst hz; exact Ev.bin rfl hx hy)
    · obtain ⟨x, y, z, -, -, -, he⟩ := key _ hws; cases he
  · cases he

/-- the meaning of an operator between Nats: Lean's value, where there is one -/
theorem ev_nat {cx op a b env r} (hop : NatOp op) (h : ev cx (if op = 9 ∨ op = 10 then .pair [.bin op a b] else .prim (10 + op) [a, b]) env = .ok r) :
    ∃ xs ys, ev cx a env = .ok (.inl xs) ∧ ev cx b env = .ok (.inl ys) ∧ ∀ x y : UInt64, xs = [.w x] → ys = [.w y] →
      ∃ z : UInt64, r = .inl [.w z] ∧ binNV (binName op) x.toNat y.toNat = some z.toNat := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceEqDiff, or_false, or_self, false_or, or_true, true_or, ite_true, ite_false, Nat.reduceAdd] at h
  iterate 3
    · obtain ⟨zs, us, h1, h2, rfl⟩ := ev_prim h
      obtain ⟨xs, ws, h3, h4, rfl⟩ := evL_cons h1
      obtain ⟨ys, ws', h5, h6, rfl⟩ := evL_cons h4
      simp only [evL, Except.ok.injEq] at h6; subst h6
      refine ⟨xs, ys, h3, h5, fun x y e1 e2 => ?_⟩
      subst e1 e2
      simp only [NanoMain.prim, List.append_nil, List.singleton_append] at h2
      first
        | (split at h2
           · rename_i hl; cases h2
             exact ⟨_, rfl, by
               first
               | (show some (x.toNat + y.toNat) = some (x + y).toNat; rw [UInt64.toNat_add, Nat.mod_eq_of_lt hl])
               | (show some (x.toNat * y.toNat) = some (x * y).toNat; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hl])⟩
           · cases h2)
        | (cases h2
           refine ⟨_, rfl, ?_⟩
           show some (x.toNat - y.toNat) = some _
           refine congrArg some ?_
           split
           · rename_i q; rw [UInt64.lt_iff_toNat_lt] at q; show _ = 0; omega
           · rename_i q; rw [UInt64.lt_iff_toNat_lt] at q; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)])
  all_goals
    obtain ⟨zs, h1, rfl⟩ := ev_pair h
    obtain ⟨xs, ws, h3, h4, rfl⟩ := evL_cons h1
    simp only [evL, Except.ok.injEq] at h4; subst h4
    obtain ⟨x, y, z, h5, h6, h7, h8⟩ := ev_bin h3
    cases h8
    refine ⟨_, _, h5, h6, fun x' y' e1 e2 => ?_⟩
    cases e1; cases e2
    simp [binop] at h7; subst h7
    first
    | exact ⟨_, rfl, (by show some (x.toNat / y.toNat) = some (x / y).toNat; rw [UInt64.toNat_div])⟩
    | exact ⟨_, rfl, (by show some (x.toNat % y.toNat) = some (x % y).toNat; rw [UInt64.toNat_mod])⟩

theorem nat_ok {P cx cxe res k Kont op a b} (ha : NodeOK P cx cxe res k Kont a) (hb : NodeOK P cx cxe res k Kont b) :
    NodeOK P cx cxe res k Kont (.nat op a b) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  rcases hea : emit cxe bs (some .nt) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs (some .nt) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
  · cases he
  split at he
  · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, hop⟩ := hc
    have key : ∀ r, ev cx (Na.erase (.nat op a b)) env = .ok r →
        ∃ (x y : Nat) (z : UInt64), Ev P venv xa (.n x) ∧ Ev P venv xb (.n y) ∧ binNV (binName op) x y = some z.toNat ∧ r = .inl [.w z] := by
      intro r hr'
      obtain ⟨xs, ys, h1', h2', h3'⟩ := ev_nat hop hr'
      obtain ⟨va, _, hsa, hva, hRa⟩ := (ha bs _ _ _ env venv hea hr hfu).1 _ h1'
      obtain ⟨vb, _, hsb, hvb, hRb⟩ := (hb bs _ _ _ env venv heb hr hfu).1 _ h2'
      cases hsa; cases hsb
      rcases hRa with _ | _ | _ | ⟨rfl⟩; rcases hRb with _ | _ | _ | ⟨rfl⟩
      obtain ⟨z, h4, h5⟩ := h3' _ _ rfl rfl
      exact ⟨_, _, z, hva, hvb, h5, h4⟩
    refine ⟨fun ws hws => ?_, fun st r hws _ => ?_⟩
    · obtain ⟨x, y, z, hx, hy, hz, he⟩ := key _ hws; cases he
      refine ⟨.n z.toNat, .nt, rfl, ?_, .nt rfl⟩
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> exact Ev.binN hz hx hy
    · obtain ⟨x, y, z, -, -, -, he⟩ := key _ hws; cases he
  · cases he

theorem agree_eq {r : Sh} {t : Option Sh} {s : Sh} (h : agree r t = true) (ht : t = some s) : s = r := by
  subst ht; simpa [agree] using h

/-- a comparison operand's value: a word, or (Nat comparison) its Nat -/
def nv (n : Bool) (x : UInt64) : V := if n then .n x.toNat else .w x

theorem ite_of {P venv T c d xt xe v} (bc : Bool) (hB : EvB P venv c bc) (hv : Ev P venv (if bc then xt else xe) v) :
    Ev P venv (apps (.c "ite" [1]) [T, c, d, xt, xe]) v := by
  cases bc
  · exact .iteF hB hv
  · exact .iteT hB hv

theorem cond_evC {P venv n xa xb x y cmp r xt xe v bc} (hx : Ev P venv xa (nv n x)) (hy : Ev P venv xb (nv n y))
    (hc : cmp = 1 ∨ cmp = 2) (hbc : CmpTab.sem cmp x y = bc)
    (hv : Ev P venv (if bc then xt else xe) v) : Ev P venv (iteC r n cmp xa xb xt xe) v := by
  subst hbc
  have h21 : ((2 : Nat) = 1) = False := by decide
  rcases hc with rfl | rfl <;> cases n <;> simp only [nv, Bool.false_eq_true, ↓reduceIte] at hx hy hv <;>
    simp only [iteC, Bool.false_eq_true, h21, ↓reduceIte]
  · refine ite_of (decide (x = y)) ?_ (by simpa using hv)
    have h := EvB.eq (P := P) (env := venv) (ls := [1]) (ls' := [0]) (B := .c "Bool" []) (tr := .c "Bool.true" [])
      (T := U) (I := beqInstU) hx hy
    rwa [show (x == y) = decide (x = y) by by_cases h' : x = y <;> simp [h']] at h
  · refine ite_of (decide (x = y)) ?_ (by simpa using hv)
    have h := EvB.eqN (P := P) (env := venv) (ls := [1]) (ls' := [0]) (B := .c "Bool" []) (tr := .c "Bool.true" [])
      (T := .c "Nat" []) (I := apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []]) hx hy
    rwa [show (x.toNat == y.toNat) = decide (x = y) by by_cases h' : x = y <;> simp [h', UInt64.toNat_inj]] at h
  · refine ite_of (decide (x < y)) ?_ (by simpa using hv)
    exact EvB.lt (ls := [0]) (T := U) (I := .c "instLTUInt64" []) hx hy
  · refine ite_of (decide (x < y)) ?_ (by simpa using hv)
    have h := EvB.ltN (P := P) (env := venv) (ls := [0]) (T := .c "Nat" []) (I := .c "instLTNat" []) hx hy
    rwa [show decide (x.toNat < y.toNat) = decide (x < y) by simp [UInt64.lt_iff_toNat_lt]] at h

theorem cond_ev {P venv n xa xb x y cmp r xt xe v bc} (hx : Ev P venv xa (nv n x)) (hy : Ev P venv xb (nv n y))
    (hc : CmpTab.CmpOk cmp) (hbc : CmpTab.sem cmp x y = bc)
    (hv : Ev P venv (if bc then xt else xe) v) : Ev P venv (iteX r n cmp xa xb xt xe) v := by
  unfold iteX
  rcases hc with rfl | rfl | rfl
  · exact cond_evC hx hy (.inl rfl) hbc hv
  · exact cond_evC hx hy (.inr rfl) hbc hv
  · exact cond_evC hy hx (.inr rfl) (by rw [← hbc, CmpTab.sem_2, CmpTab.sem_4]) hv

theorem ite_ok {P cx cxe res k Kont c a b t e} (ha : NodeOK P cx cxe res k Kont a) (hb : NodeOK P cx cxe res k Kont b)
    (ht : NodeOK P cx cxe res k Kont t) (hel : NodeOK P cx cxe res k Kont e) :
    NodeOK P cx cxe res k Kont (.ite c a b t e) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  simp only at he
  generalize (natE cxe.defs bs a && natE cxe.defs bs b) = n at he
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at he
  rcases hea : emit cxe bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;>
    simp only [bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;>
    simp only at he
  · cases he
  rcases het : emit cxe bs exp t with _ | ⟨xt, st⟩ <;> rw [het] at he <;> simp only at he
  · cases he
  rcases hee : emit cxe bs exp e with _ | ⟨xe, se⟩ <;> rw [hee] at he <;> simp only at he
  · cases he
  rcases hr0 : exp <|> st <|> se with _ | r0 <;> rw [hr0] at he <;> simp only at he
  · cases he
  split at he
  · rename_i hc; simp at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, hcmp, hagt, hage⟩ := hc
    -- the operands (words, or their Nats) and Sem's branch
    have opnd : ∀ (xo : X) (so : Option Sh) (q : Na), NodeOK P cx cxe res k Kont q →
        emit cxe bs (some o) q = some (xo, so) →
        so = some o → ∀ x, ev cx q.erase env = .ok (.inl [.w x]) → Ev P venv xo (nv n x) := by
      intro xo so q hq heo hso x hx
      obtain ⟨vo, _, hs, hvo, hRo⟩ := (hq bs _ _ _ env venv heo hr hfu).1 _ hx
      rw [hso] at hs; cases hs
      cases n
      · simp at ho; subst ho; cases hRo; simpa [nv] using hvo
      · simp at ho; subst ho; cases hRo with
        | nt hk => subst hk; simpa [nv] using hvo
    have key : ∀ q, ev cx (Na.erase (.ite c a b t e)) env = .ok q →
        ∃ x y, Ev P venv xa (nv n x) ∧ Ev P venv xb (nv n y) ∧
          ev cx (if CmpTab.sem c x y then t.erase else e.erase) env = .ok q := by
      intro q hq
      obtain ⟨x, y, h1, h2, -, h3⟩ := ev_ite hq
      exact ⟨x, y, opnd _ _ a ha hea rfl x h1, opnd _ _ b hb heb rfl y h2, h3⟩
    refine ⟨fun ws hws => ?_, fun st0 r hws hk => ?_⟩
    · obtain ⟨x, y, hx, hy, hbr⟩ := key _ hws
      generalize hbc : CmpTab.sem c x y = bc at hbr
      cases bc
      · rw [ite_eq_right (by decide)] at hbr
        obtain ⟨v, s', hs', hv, hR⟩ := (hel bs _ _ _ env venv hee hr hfu).1 _ hbr
        exact ⟨v, r0, rfl, cond_ev hx hy hcmp hbc (by simpa using hv), (agree_eq hage hs') ▸ hR⟩
      · rw [ite_eq_left rfl] at hbr
        obtain ⟨v, s', hs', hv, hR⟩ := (ht bs _ _ _ env venv het hr hfu).1 _ hbr
        exact ⟨v, r0, rfl, cond_ev hx hy hcmp hbc (by simpa using hv), (agree_eq hagt hs') ▸ hR⟩
    · obtain ⟨x, y, hx, hy, hbr⟩ := key _ hws
      generalize hbc : CmpTab.sem c x y = bc at hbr
      cases bc
      · rw [ite_eq_right (by decide)] at hbr
        obtain ⟨v, hv, hR⟩ := (hel bs _ _ _ env venv hee hr hfu).2 _ _ hbr hk
        exact ⟨v, cond_ev hx hy hcmp hbc (by simpa using hv), hR⟩
      · rw [ite_eq_left rfl] at hbr
        obtain ⟨v, hv, hR⟩ := (ht bs _ _ _ env venv het hr hfu).2 _ _ hbr hk
        exact ⟨v, cond_ev hx hy hcmp hbc (by simpa using hv), hR⟩
  · cases he

theorem take_split {L xs ys : List W} (h : L.take (xs ++ ys).length = xs ++ ys) :
    L.take xs.length = xs ∧ (L.drop xs.length).take ys.length = ys := by
  rw [List.length_append] at h
  constructor
  · rw [show xs.length = min xs.length (xs.length + ys.length) by omega, ← List.take_take, h]; simp
  · rw [show ys.length = xs.length + ys.length - xs.length by omega, ← List.drop_take, h]; simp

theorem let_ok {P cx cxe res k Kont pr s w v b} (hv : NodeOK P cx cxe res k Kont v)
    (hb : NodeOK P cx cxe res k Kont b) : NodeOK P cx cxe res k Kont (.letE pr s w v b) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  simp only at he
  generalize (!pr && natE cxe.defs bs v) = n at he
  rcases hev : emit cxe bs (if n = true then some .nt else none) v with _ | ⟨xv, sv⟩ <;> rw [hev] at he <;>
    simp only [bind, Option.bind] at he
  · cases he
  rcases sv with _ | vsh <;> simp only at he
  · cases he
  split at he
  · cases he
  rename_i hck; obtain ⟨hw, hfr, -⟩ := Decidable.not_not.mp hck
  -- Sem's value, written at slot s
  have val : ∀ q, ev cx (Na.erase (.letE pr s w v b)) env = .ok q →
      ∃ a xs env', Ev P venv xv a ∧ R vsh a xs ∧ setSlots env s xs = .ok env' ∧ ev cx b.erase env' = .ok q := by
    intro q hq
    obtain ⟨xs, env', h1, h2, h3, h4⟩ := ev_let hq
    obtain ⟨a, _, hs, ha, hRa⟩ := (hv bs _ _ _ env venv hev hr hfu).1 _ h1
    cases hs
    exact ⟨a, xs, env', ha, hRa, h3, h4⟩
  cases pr with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at he
    rcases heb : emit cxe ((s, .sh vsh) :: bs) exp b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
    · cases he
    simp at he; obtain ⟨rfl, rfl⟩ := he
    have env_ok : ∀ a xs env', R vsh a xs → setSlots env s xs = .ok env' →
        EnvR cx.inp env' ((s, .sh vsh) :: bs) (a :: venv) := by
      intro a xs env' hRa hs
      refine .sh ?_ (hr.frame hs hfr)
      rw [← hRa.len]; rw [setSlots_at hs]; exact hRa
    refine ⟨fun ws hws => ?_, fun st r hws hk => ?_⟩
    · obtain ⟨a, xs, env', ha, hRa, hs, hbody⟩ := val _ hws
      obtain ⟨vb, s', hs', hvb, hRb⟩ := (hb _ _ _ _ env' _ heb (env_ok a xs env' hRa hs) (hfu.frame hs hfr).push).1 _ hbody
      exact ⟨vb, s', hs', Ev.lt ha hvb, hRb⟩
    · obtain ⟨a, xs, env', ha, hRa, hs, hbody⟩ := val _ hws
      obtain ⟨vb, hvb, hRb⟩ := (hb _ _ _ _ env' _ heb (env_ok a xs env' hRa hs) (hfu.frame hs hfr).push).2 _ _ hbody hk
      exact ⟨vb, Ev.lt ha hvb, hRb⟩
  | true =>
    simp only [ite_true] at he
    rcases vsh with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at he
    all_goals try cases he
    rcases heb : emit cxe ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b with _ | ⟨xb, sb⟩ <;>
      rw [heb] at he <;> simp only at he
    · cases he
    rcases hR0 : exp <|> sb with _ | R0 <;> rw [hR0] at he <;> simp only at he
    · cases he
    split at he
    · rename_i hag; simp at he; obtain ⟨rfl, rfl⟩ := he
      have env_ok : ∀ a xs env', R (.p l r) a xs → setSlots env s xs = .ok env' →
          ∃ a1 a2, a = .p a1 a2 ∧ EnvR cx.inp env' ((s + l.width, .sh r) :: (s, .sh l) :: bs) (a2 :: a1 :: venv) := by
        intro a xs env' hRa hs
        cases hRa with
        | p h1 h2 =>
          rename_i a1 a2 xs1 ys1
          have hat := setSlots_at hs
          obtain ⟨hx1, hy1⟩ := take_split hat
          refine ⟨a1, a2, rfl, .sh ?_ (.sh ?_ (hr.frame hs hfr))⟩
          · rw [← List.drop_drop, ← h1.len, ← h2.len, hy1]; exact h2
          · rw [← h1.len, hx1]; exact h1
      refine ⟨fun ws hws => ?_, fun st r1 hws hk => ?_⟩
      · obtain ⟨a, xs, env', ha, hRa, hs, hbody⟩ := val _ hws
        obtain ⟨a1, a2, rfl, henv⟩ := env_ok a xs env' hRa hs
        obtain ⟨vb, s', hs', hvb, hRb⟩ := (hb _ _ _ _ env' _ heb henv (hfu.frame hs hfr).push.push).1 _ hbody
        exact ⟨vb, R0, rfl, Ev.cases ha hvb, (agree_eq hag hs') ▸ hRb⟩
      · obtain ⟨a, xs, env', ha, hRa, hs, hbody⟩ := val _ hws
        obtain ⟨a1, a2, rfl, henv⟩ := env_ok a xs env' hRa hs
        obtain ⟨vb, hvb, hRb⟩ := (hb _ _ _ _ env' _ heb henv (hfu.frame hs hfr).push.push).2 _ _ hbody hk
        exact ⟨vb, Ev.cases ha hvb, hRb⟩
    · cases he

theorem evL_nil {cx env r} (h : evL cx [] env = .ok r) : r = [] := by simp [evL] at h; exact h

theorem leadInp_spec : ∀ (ps : List Ps) n p ps', leadInp ps = (n, p :: ps') →
    ps = List.replicate n .inp ++ p :: ps' ∧ p ≠ .inp
  | .inp :: ps, n, p, ps', h => by
    simp only [leadInp] at h
    rcases h' : leadInp ps with ⟨m, r⟩
    rw [h'] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := leadInp_spec ps m p ps' h'
    exact ⟨by rw [h1]; simp [List.replicate_succ], h2⟩
  | [], n, p, ps', h => by simp [leadInp] at h
  | .fuel :: ps, n, p, ps', h => by simp [leadInp] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, by simp⟩
  | .sh sh :: ps, n, p, ps', h => by simp [leadInp] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, by simp⟩

theorem ArgsR.inps {inp} : ∀ (n : Nat) {ps vs ws}, ArgsR inp ps vs ws →
    ArgsR inp (List.replicate n .inp ++ ps) (List.replicate n (.l inp) ++ vs) ws
  | 0, _, _, _, h => by simpa using h
  | n + 1, _, _, _, h => by simpa [List.replicate_succ] using ArgsR.inp (ArgsR.inps n h)

theorem EvL.app {P env} : ∀ {as bs vs ws}, EvL P env as vs → EvL P env bs ws → EvL P env (as ++ bs) (vs ++ ws)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha h1, h2 => .cons ha (EvL.app h1 h2)

theorem EvL.rep {P env x v} (h : Ev P env x v) : ∀ (n : Nat), EvL P env (List.replicate n x) (List.replicate n v)
  | 0 => .nil
  | n + 1 => by simpa [List.replicate_succ] using EvL.cons h (EvL.rep h n)

theorem inps_ok {P inp env venv bs} (hr : EnvR inp env bs venv) :
    ∀ (ps : List Ps) xs, inps bs ps = some xs → ∃ vs, EvL P venv xs vs ∧ ArgsR inp ps vs []
  | [], xs, h => by simp [inps] at h; subst h; exact ⟨[], .nil, .nil⟩
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | ys <;> rw [h2] at h <;> simp at h
    subst h
    obtain ⟨i, rfl, hv⟩ := inpX_R hr h1
    obtain ⟨vs, hvs, hA⟩ := inps_ok hr ps ys h2
    exact ⟨_, .cons (.bv hv) hvs, .inp hA⟩
  | .fuel :: ps, xs, h => by simp [inps] at h
  | .sh _ :: ps, xs, h => by simp [inps] at h

theorem args_ok {P cx cxe res k Kont} : ∀ (ps : List Ps) (as : List Na), (∀ a ∈ as, NodeOK P cx cxe res k Kont a) →
    ∀ bs xs env venv, args cxe bs ps as = some xs → EnvR cx.inp env bs venv → FuelAt bs venv env k →
    ∀ ws, evL cx (Na.eraseL as) env = .ok ws → ∃ vs, EvL P venv xs vs ∧ ArgsR cx.inp ps vs ws
  | ps, [], _, bs, xs, env, venv, he, hr, _, ws, hw => by
    unfold args at he
    simp [Na.eraseL] at hw; rw [evL_nil hw]; exact inps_ok hr ps xs he
  | ps, a :: as, hall, bs, xs, env, venv, he, hr, hfu, ws, hw => by
    unfold args at he
    rcases hl : leadInp ps with ⟨n, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at he <;> simp only at he
    · cases he
    obtain ⟨hps, hp⟩ := leadInp_spec ps n p ps' hl
    obtain ⟨ix, hix, he⟩ : ∃ ix, (n ≠ 0 → inpX bs = some ix) ∧ (do
        let (x, sx) ← emit cxe bs (some (psSh p)) a
        if sx ≠ some (psSh p) then none else
        some (List.replicate n ix ++ x :: (← args cxe bs ps' as))) = some xs := by
      by_cases hn : n = 0
      · subst hn; exact ⟨.bv 0, fun h => absurd rfl h, by simpa using he⟩
      · rw [ite_eq_right hn] at he
        rcases hi : inpX bs with _ | ix <;> rw [hi] at he <;> simp only [bind, Option.bind] at he
        · cases he
        exact ⟨ix, fun _ => rfl, he⟩
    rcases hea : emit cxe bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
    · cases he
    split at he
    · cases he
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases hrest : args cxe bs ps' as with _ | xs' <;> rw [hrest] at he <;> simp at he
    subst he
    obtain ⟨wa, wr, h1, h2, rfl⟩ := evL_cons (by simpa [Na.eraseL] using hw)
    obtain ⟨va, s', hs', hva, hRa⟩ := (hall a (by simp) bs _ _ _ env venv hea hr hfu).1 _ h1
    cases hs'
    obtain ⟨vs, hvs, hA⟩ := args_ok ps' as (fun a' h' => hall a' (by simp [h'])) bs xs' env venv hrest hr hfu wr h2
    have hix' : n ≠ 0 → Ev P venv ix (.l cx.inp) := fun hn => by
      obtain ⟨i, rfl, hv⟩ := inpX_R hr (hix hn); exact .bv hv
    refine ⟨List.replicate n (.l cx.inp) ++ va :: vs, ?_, by rw [hps]; exact ArgsR.inps n (.sh hp hRa hA)⟩
    refine EvL.app ?_ (.cons hva hvs)
    by_cases hn : n = 0
    · subst hn; exact .nil
    · exact EvL.rep (hix' hn) n

theorem pair_ok {P cx cxe res k Kont a b} (ha : NodeOK P cx cxe res k Kont a) (hb : NodeOK P cx cxe res k Kont b) :
    NodeOK P cx cxe res k Kont (.pair [a, b]) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  generalize expP cxe.defs bs exp a b = pe at he
  obtain ⟨ea, eb⟩ := pe
  simp only at he
  rcases hea : emit cxe bs ea a with _ | ⟨xa, sa⟩ <;> simp only [hea, bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs eb b with _ | ⟨xb, sb⟩ <;> simp only [heb] at he
  · cases he
  rcases sa with _ | A <;> simp only at he
  · cases he
  rcases sb with _ | B <;> simp only at he
  · cases he
  split at he
  · simp at he; obtain ⟨rfl, rfl⟩ := he
    have key : ∀ q, ev cx (Na.erase (.pair [a, b])) env = .ok q →
        ∃ va vb xs ys, Ev P venv xa va ∧ Ev P venv xb vb ∧ R A va xs ∧ R B vb ys ∧ q = .inl (xs ++ ys) := by
      intro q hq
      obtain ⟨ws, hws, rfl⟩ := ev_pair hq
      obtain ⟨xs, r1, h1, h2, rfl⟩ := evL_cons (by simpa [Na.erase, Na.eraseL] using hws)
      obtain ⟨ys, r2, h3, h4, rfl⟩ := evL_cons h2
      rw [evL_nil h4]
      obtain ⟨va, _, hs1, hva, hR1⟩ := (ha bs _ _ _ env venv hea hr hfu).1 _ h1
      obtain ⟨vb, _, hs2, hvb, hR2⟩ := (hb bs _ _ _ env venv heb hr hfu).1 _ h3
      cases hs1; cases hs2
      exact ⟨va, vb, xs, ys, hva, hvb, hR1, hR2, by simp⟩
    refine ⟨fun ws hws => ?_, fun st r hws _ => ?_⟩
    · obtain ⟨va, vb, xs, ys, hva, hvb, h1, h2, he⟩ := key _ hws; cases he
      exact ⟨.p va vb, _, rfl, Ev.mk hva hvb, .p h1 h2⟩
    · obtain ⟨_, _, _, _, _, _, _, _, he⟩ := key _ hws; cases he
  · cases he

theorem nil_ok {P cx cxe res k Kont} (lst : Bool) : NodeOK P cx cxe res k Kont (.nil lst) := by
  intro bs exp x sh env venv he _ _
  unfold emit at he; simp only [Option.some.injEq] at he
  have key : ∀ q, ev cx (Na.erase (.nil lst)) env = .ok q → q = .inl [.b []] := by
    intro q hq
    obtain ⟨xs, ys, h1, h2, rfl⟩ := ev_prim (by simpa [Na.erase] using hq)
    rw [evL_nil h1] at h2; simp [NanoMain.prim] at h2; rw [h2]
  refine ⟨fun ws hws => ?_, fun st r hws _ => by cases key _ hws⟩
  cases key _ hws
  cases lst
  · simp at he; obtain ⟨rfl, rfl⟩ := he
    exact ⟨.b [], .bf, rfl, Ev.prim (as := []) .nil rfl, .bf []⟩
  · simp at he; obtain ⟨rfl, rfl⟩ := he
    exact ⟨.l [], .ls, rfl, Ev.nil, .ls rfl (by simp)⟩

theorem push_ok {κ : Nat} {l : List UInt64} {v : UInt64} {ys : List W} (h : NanoMain.push κ l v = .ok ys) :
    ys = [.b (l ++ [v])] ∧ l.length < κ := by
  unfold NanoMain.push at h; split at h
  · rename_i hl; simp at h; exact ⟨h.symm, hl⟩
  · cases h

/-- the prims: Sem's prim and the fragment's constant agree on related arguments -/
theorem prim_rel {cx : Ctx} (hin : cx.inp.length < 2 ^ 64) (hκ : cx.κ < 2 ^ 64) {p : Nat} (hp : ¬ (p = 5 ∨ p = 0 ∨ 9 < p)) {vs ws ys}
    (hA : ArgsR cx.inp (primInfo p).2.1 vs ws) (hs : NanoMain.prim cx p ws = .ok ys) :
    ∃ r, ExprSpec.prim (primInfo p).1 vs = some r ∧ R (primInfo p).2.2 r ys := by
  have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [primInfo] at hA ⊢
  · rcases hA with _ | ⟨h⟩ | ⟨hp, _, _⟩
    · cases h; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .nt (by simp; omega)⟩
    · exact absurd rfl hp
  · rcases hA with _ | ⟨h⟩ | ⟨hp, _, _⟩
    · rcases h with _ | _ | ⟨_, h1, h2⟩
      cases h1; cases h2; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .uw _⟩
    · exact absurd rfl hp
  · rcases hA with _ | ⟨h⟩ | ⟨hp, _, _⟩
    · cases h; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .uw _⟩
    · exact absurd rfl hp
  · rcases hA with _ | _ | ⟨_, h1, h⟩
    rcases h with _ | _ | ⟨_, h2, h3⟩
    cases h3; cases h2
    rcases h1 with _ | _ | ⟨ho, _⟩
    simp only [List.append_nil, List.singleton_append, NanoMain.prim] at hs
    have hl := (push_ok hs).2
    rw [(push_ok hs).1]; exact ⟨_, rfl, .ls (by simp [← ho]) (by simp; omega)⟩
  · rcases hA with _ | _ | ⟨_, h1, h⟩
    cases h; cases h1; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .uw _⟩
  · rcases hA with _ | _ | ⟨_, h1, h⟩
    rcases h with _ | _ | ⟨_, h2, h3⟩
    cases h3; cases h2; cases h1; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .uw _⟩
  · rcases hA with _ | _ | ⟨_, h1, h⟩
    rcases h with _ | _ | ⟨_, h2, h⟩
    rcases h with _ | _ | ⟨_, h3, h4⟩
    cases h4; cases h3; cases h2; cases h1; simp [NanoMain.prim] at hs; subst hs; exact ⟨_, rfl, .bf _⟩
  · rcases hA with _ | _ | ⟨_, h1, h⟩
    rcases h with _ | _ | ⟨_, h2, h3⟩
    cases h3; cases h2; cases h1
    simp only [List.append_nil, List.singleton_append, NanoMain.prim] at hs
    rw [(push_ok hs).1]; exact ⟨_, rfl, .bf _⟩

/-! `rd`, `len`, `len'` of a list that the program built -/
theorem ev_blt {cx p as env q} (hp : p = 1 ∨ p = 2 ∨ p = 3) (h : ev cx (bltNd p as) env = .ok q) :
    ∃ xs, evL cx as env = .ok xs ∧ ((p ≠ 2 ∧ ∃ l, xs = [.b l] ∧ q = .inl [.w l.length.toUInt64]) ∨
      (p = 2 ∧ ∃ (l : List UInt64) (i : UInt64), xs = [.b l, .w i] ∧ q = .inl [.w (l.getD i.toNat 0 &&& 255)])) := by
  have one : ∀ {e r}, ev cx (.pair [e]) env = .ok r → ∃ x, ev cx e env = .ok (.inl x) ∧ r = .inl x := by
    intro e r h
    obtain ⟨xs, h1, rfl⟩ := ev_pair h
    obtain ⟨x, ys, h2, h3, rfl⟩ := evL_cons h1
    rw [evL_nil h3]; exact ⟨x, h2, by simp⟩
  have six : ∀ {r}, ev cx (.prim 6 as) env = .ok r → ∃ l, evL cx as env = .ok [.b l] ∧ r = .inl [.w l.length.toUInt64] := by
    intro r h
    obtain ⟨xs, ys, h1, h2, rfl⟩ := ev_prim h
    unfold NanoMain.prim at h2; split at h2 <;> simp_all
  rcases hp with rfl | rfl | rfl
  · obtain ⟨x, h1, rfl⟩ := one h
    obtain ⟨y, h2, h3⟩ := one h1
    obtain ⟨l, h4, h5⟩ := six h2
    exact ⟨_, h4, .inl ⟨by decide, l, rfl, by rw [h3]; exact h5⟩⟩
  · obtain ⟨x, y, z, h1, h2, h3, rfl⟩ := ev_bin h
    obtain ⟨w, h4, h5⟩ := one h2
    simp [ev] at h4; subst h4; simp at h5; subst h5
    obtain ⟨xs, ys, h6, h7, h8⟩ := ev_prim h1
    unfold NanoMain.prim at h7; split at h7 <;> simp_all
    subst h7; simp at h8; subst h8
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    simp [binop] at h3
    exact h3.symm
  · obtain ⟨x, h1, rfl⟩ := one h
    obtain ⟨l, h4, h5⟩ := six h1
    exact ⟨_, h4, .inl ⟨by decide, l, rfl, h5⟩⟩

theorem and255 (w : UInt64) : w.toUInt8.toUInt64 = w &&& 255 := by
  apply UInt64.toNat_inj.mp; simp [Nat.and_two_pow_sub_one_eq_mod _ 8]

theorem blt_ok {P cx cxe res k Kont p as} (hall : ∀ a ∈ as, NodeOK P cx cxe res k Kont a) : NodeOK P cx cxe res k Kont (.blt p as) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  split at he
  · cases he
  rename_i hp
  have hp : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at he; simp only at he
  generalize hqs : (ps.map fun q => if q == Ps.inp then Ps.sh Sh.ls else q) = qs at he
  rcases hxs : args cxe bs qs as with _ | xs <;> rw [hxs] at he <;> simp only [bind, Option.bind] at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  have key : ∀ q, ev cx (Na.erase (.blt p as)) env = .ok q →
      ∃ v ys, Ev P venv (apps (.c n []) xs) v ∧ R r v ys ∧ q = .inl ys := by
    intro q hq
    obtain ⟨ws, h1, h2⟩ := ev_blt hp (by simpa [Na.erase] using hq)
    obtain ⟨vs, hvs, hA⟩ := args_ok qs as hall bs xs env venv hxs hr hfu ws h1
    have hv : ∃ v ys, ExprSpec.prim n vs = some v ∧ R r v ys ∧ q = .inl ys := by
      have ls1 : ∀ {vs ws ps}, ArgsR cx.inp (.sh .ls :: ps) vs ws → ∃ o l vs' ws', vs = .l o :: vs' ∧ ws = .b l :: ws' ∧ l.map UInt64.toUInt8 = o ∧
          l.length < 2 ^ 64 ∧ ArgsR cx.inp ps vs' ws' := by
        intro vs ws ps h
        rcases h with _ | _ | ⟨_, a1, a2⟩
        rcases a1 with _ | _ | ⟨ho, hl⟩
        exact ⟨_, _, _, _, rfl, rfl, ho, hl, a2⟩
      rcases hp with rfl | rfl | rfl <;> simp only [primInfo, Prod.mk.injEq] at hpi <;> obtain ⟨rfl, rfl, rfl⟩ := hpi <;> subst hqs
      · obtain ⟨_, l, rfl, rfl⟩ | ⟨h, _⟩ := h2
        · obtain ⟨o, l', vs', ws', rfl, e, rfl, hl, h3⟩ := ls1 hA
          cases e; cases h3
          exact ⟨_, _, rfl, .nt (by simp; omega), rfl⟩
        · cases h
      · obtain ⟨h, _⟩ | ⟨_, l, i, rfl, rfl⟩ := h2
        · exact absurd rfl h
        · obtain ⟨o, l', vs', ws', rfl, e, rfl, hl, h3⟩ := ls1 hA
          cases e
          generalize hz : [W.w i] = z at h3
          rcases h3 with _ | _ | ⟨_, a1, a2⟩
          cases a1; cases a2; cases hz
          refine ⟨_, _, rfl, .uw _, ?_⟩
          rw [← and255]; simp [List.getD_eq_getElem?_getD]
          cases l[i.toNat]? <;> simp
      · obtain ⟨_, l, rfl, rfl⟩ | ⟨h, _⟩ := h2
        · obtain ⟨o, l', vs', ws', rfl, e, rfl, hl, h3⟩ := ls1 hA
          cases e; cases h3
          exact ⟨_, _, rfl, .uw _, by simp⟩
        · cases h
    obtain ⟨v, ys, a, b, c⟩ := hv
    exact ⟨v, ys, Ev.prim hvs a, b, c⟩
  refine ⟨fun ws hws => ?_, fun st r1 hws _ => ?_⟩
  · obtain ⟨v, ys, hv, hR, he⟩ := key _ hws; cases he; exact ⟨v, r, rfl, hv, hR⟩
  · obtain ⟨_, _, _, _, he⟩ := key _ hws; cases he

theorem prim_ok {P cx cxe res k Kont p as} (hin : cx.inp.length < 2 ^ 64) (hκ : cx.κ < 2 ^ 64)
    (hall : ∀ a ∈ as, NodeOK P cx cxe res k Kont a) : NodeOK P cx cxe res k Kont (.prim p as) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  split at he
  · cases he
  rename_i hp
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at he; simp only at he
  rcases hxs : args cxe bs ps as with _ | xs <;> rw [hxs] at he <;> simp only [bind, Option.bind] at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  have key : ∀ q, ev cx (Na.erase (.prim p as)) env = .ok q →
      ∃ v ys, Ev P venv (apps (.c n []) xs) v ∧ R r v ys ∧ q = .inl ys := by
    intro q hq
    obtain ⟨ws, ys, h1, h2, rfl⟩ := ev_prim (by simpa [Na.erase] using hq)
    obtain ⟨vs, hvs, hA⟩ := args_ok ps as hall bs xs env venv hxs hr hfu ws h1
    rw [show ps = (primInfo p).2.1 by rw [hpi]] at hA
    obtain ⟨v, hv, hR⟩ := prim_rel hin hκ hp hA h2
    rw [hpi] at hv hR
    exact ⟨v, ys, Ev.prim hvs hv, hR, rfl⟩
  refine ⟨fun ws hws => ?_, fun st r1 hws _ => ?_⟩
  · obtain ⟨v, ys, hv, hR, he⟩ := key _ hws; cases he; exact ⟨v, r, rfl, hv, hR⟩
  · obtain ⟨_, _, _, _, he⟩ := key _ hws; cases he

theorem call_ok {P cx cxe res k Kont i as} (H : Hyp P cx cxe res k Kont)
    (hall : ∀ a ∈ as, NodeOK P cx cxe res k Kont a) : NodeOK P cx cxe res k Kont (.call i as) := by
  intro bs exp x sh env venv he hr hfu
  unfold emit at he
  rcases hd : cxe.defs[i]? with _ | d <;> rw [hd] at he <;> simp only [bind, Option.bind] at he
  · cases he
  by_cases hn : nameS d.name = cxe.self.1
  · -- G5: a non-tail self-call, `CALL i (LOCAL s 1, rest)` with `s` the fuel binder's slot
    rw [ite_eq_left hn] at he
    split at he
    · cases he
    cases as with
    | nil => simp [emitSelf] at he
    | cons a0 rest =>
      simp only [emitSelf] at he
      split at he
      · cases he
      rename_i hph
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at he <;> simp only [bind, Option.bind] at he
      · cases he
      obtain ⟨hvk, hk, s0, hb, hs0⟩ := hfu.1 fi hfi
      rw [hb] at he; simp only at he
      split at he
      · cases he
      rename_i ha0
      rcases hxs : args cxe bs (d.params.drop 1) rest with _ | xs <;> rw [hxs] at he <;>
        simp only at he
      · cases he
      simp at he; obtain ⟨rfl, rfl⟩ := he
      have ha0' : a0 = .loc s0 1 := by
        cases a0 <;> simp [isFuelAt] at ha0
        obtain ⟨rfl, rfl⟩ := ha0; rfl
      subst ha0'
      have hps : d.params = .fuel :: d.params.drop 1 := by
        rcases h : d.params with _ | ⟨p, ps⟩ <;> simp_all
      have key : ∀ q, ev cx (Na.erase (.call i (.loc s0 1 :: rest))) env = .ok q →
          ∃ v ys, Ev P venv (apps (.c (nameS d.name) []) (mv d.cj (.bv fi :: xs))) v ∧ R d.res v ys ∧ q = .inl ys := by
        intro q hq
        obtain ⟨ws, f, ys, h1, hf, h2, rfl⟩ := ev_call (by simpa [Na.erase] using hq)
        obtain ⟨x0, wr, e0, e1, rfl⟩ := evL_cons (by simpa [Na.eraseL, Na.erase] using h1)
        obtain ⟨-, e0'⟩ := ev_loc e0
        simp only [Sum.inl.injEq] at e0'
        rw [hs0] at e0'; subst e0'
        obtain ⟨vs, hvs, hA⟩ := args_ok (d.params.drop 1) rest (fun a h => hall a (by simp [h])) bs xs env venv hxs
          hr hfu wr e1
        have hA' : ArgsR cx.inp d.params (.n k :: vs) ([.w (UInt64.ofNat k)] ++ wr) := by
          rw [hps]; exact .sh (by simp) (.nt (UInt64.toNat_ofNat_of_lt hk)) hA
        obtain ⟨v, ⟨body, b, hl, hs, hb⟩, hR⟩ := H.defs i f d hf hd _ ys _ h2 hA'
        exact ⟨v, ys, Ev.call (EvL.mv d.cj (.cons (.bv hvk) hvs)) hl hs hb, hR, rfl⟩
      refine ⟨fun ws hws => ?_, fun st r1 hws _ => ?_⟩
      · obtain ⟨v, ys, hv, hR, he⟩ := key _ hws; cases he; exact ⟨v, d.res, rfl, hv, hR⟩
      · obtain ⟨_, _, _, _, he⟩ := key _ hws; cases he
  rw [ite_eq_right hn] at he
  rcases hxs : args cxe bs d.params as with _ | xs <;> rw [hxs] at he <;> simp only at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  have key : ∀ q, ev cx (Na.erase (.call i as)) env = .ok q →
      ∃ v ys, Ev P venv (apps (.c (nameS d.name) []) (mv d.cj xs)) v ∧ R d.res v ys ∧ q = .inl ys := by
    intro q hq
    obtain ⟨ws, f, ys, h1, hf, h2, rfl⟩ := ev_call (by simpa [Na.erase] using hq)
    obtain ⟨vs, hvs, hA⟩ := args_ok d.params as hall bs xs env venv hxs hr hfu ws h1
    obtain ⟨v, ⟨body, b, hl, hs, hb⟩, hR⟩ := H.defs i f d hf hd ws ys vs h2 hA
    exact ⟨v, ys, Ev.call (EvL.mv d.cj hvs) hl hs hb, hR, rfl⟩
  refine ⟨fun ws hws => ?_, fun st r1 hws _ => ?_⟩
  · obtain ⟨v, ys, hv, hR, he⟩ := key _ hws; cases he; exact ⟨v, d.res, rfl, hv, hR⟩
  · obtain ⟨_, _, _, _, he⟩ := key _ hws; cases he

theorem loop_ok {P cx cxe res k Kont z s} : NodeOK P cx cxe res k Kont (.loop z s) := by
  intro bs exp x sh env venv he; unfold emit at he; cases he

/-- states that are all the input: their argument Exprs evaluate to `.l inp`, no words -/
theorem allInp_args {P inp venv bs x} (hi : ∀ y, inpX bs = some y → Ev P venv y (.l inp)) :
    ∀ (sps : List Ps) xs, sps.filter (· != .inp) = [] →
      sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs → ∃ vs, EvL P venv xs vs ∧ ArgsR inp sps vs []
  | [], xs, _, h => by simp at h; subst h; exact ⟨[], .nil, .nil⟩
  | q :: sps, xs, hf, h => by
    by_cases hq : q = .inp
    · subst hq
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false] at hf
      simp only [List.mapM_cons, beq_self_eq_true, ite_true, bind, Option.bind] at h
      rcases h2 : sps.mapM (fun q => if q == .inp then inpX bs else some x) with _ | ys <;> rw [h2] at h
      · rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      subst h
      obtain ⟨vs, hvs, hA⟩ := allInp_args hi sps ys hf h2
      exact ⟨_, .cons (hi y h1) hvs, .inp hA⟩
    · simp [hq] at hf

theorem single_args {P inp venv bs x v ws p} (hi : ∀ y, inpX bs = some y → Ev P venv y (.l inp))
    (hx : Ev P venv x v) (hR : R (psSh p) v ws) :
    ∀ (sps : List Ps) xs, (sps.filter (· != .inp)).length = 1 → sps.find? (· != .inp) = some p →
      sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs → ∃ vs, EvL P venv xs vs ∧ ArgsR inp sps vs ws
  | [], xs, h, _, _ => by simp at h
  | q :: sps, xs, hl, hf, h => by
    by_cases hq : q = .inp
    · subst hq
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false] at hl
      simp only [List.find?_cons, bne_self_eq_false] at hf
      simp only [List.mapM_cons, beq_self_eq_true, ite_true, bind, Option.bind] at h
      rcases h2 : sps.mapM (fun q => if q == .inp then inpX bs else some x) with _ | ys <;> rw [h2] at h
      · rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      subst h
      obtain ⟨vs, hvs, hA⟩ := single_args hi hx hR sps ys hl hf h2
      exact ⟨_, .cons (hi y h1) hvs, .inp hA⟩
    · have hq' : (q != .inp) = true := by simpa using hq
      simp only [List.find?_cons, hq', Option.some.injEq] at hf; subst hf
      simp only [List.filter_cons, hq', ite_true, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hl
      have hqi : (q == .inp) = false := by simpa using hq
      simp only [List.mapM_cons, hqi, Bool.false_eq_true, ite_false, bind, Option.bind] at h
      rcases h2 : sps.mapM (fun q => if q == .inp then inpX bs else some x) with _ | ys <;> rw [h2] at h <;> simp at h
      subst h
      obtain ⟨vs, hvs, hA⟩ := allInp_args hi sps ys hl h2
      exact ⟨v :: vs, .cons hx hvs, by simpa using ArgsR.sh hq hR hA⟩

theorem cont_ok {P cx cxe res k Kont e} (H : Hyp P cx cxe res k Kont) (he0 : NodeOK P cx cxe res k Kont e)
    (hcs : ∀ cs, e = .pair cs → ∀ a ∈ cs, NodeOK P cx cxe res k Kont a) : NodeOK P cx cxe res k Kont (.cont e) := by
  intro bs exp x sh env venv he hr hfu
  have hi : ∀ y, inpX bs = some y → Ev P venv y (.l cx.inp) := fun y hy => by
    obtain ⟨i, rfl, hv⟩ := inpX_R hr hy; exact .bv hv
  refine ⟨fun ws hws => ?_, fun st r hws hk => ?_⟩
  · obtain ⟨_, _, h⟩ := ev_cont (by simpa [Na.erase] using hws); cases h
  obtain ⟨x0, hx0, hst⟩ := ev_cont (by simpa [Na.erase] using hws)
  have hst : st = x0 := by simpa using hst
  subst hst
  unfold emit at he
  split at he
  · cases he
  rcases hself : cxe.self with ⟨n, sps⟩
  rw [hself] at he; simp only at he
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at he <;> simp only [bind, Option.bind] at he
  · cases he
  have hfv := (hfu.1 fi hfi).1
  split at he
  · rename_i hlen
    rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at he <;> simp only at he
    · cases he
    rcases hee : emit cxe bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at he <;> simp only at he
    · cases he
    split at he
    · cases he
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at he <;> simp at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨v, s', hs', hv, hR⟩ := (he0 bs _ _ _ env venv hee hr hfu).1 _ hx0
    cases hs'
    obtain ⟨vs, hvs, hA⟩ := single_args hi hv hR sps xs hlen hp hm
    obtain ⟨v', ⟨body, b, hl, hs, hb⟩, hR'⟩ := H.kont st r vs hk (by rw [hself]; exact hA)
    rw [hself] at hl
    exact ⟨v', Ev.call (EvL.mv cxe.j (.cons (.bv hfv) hvs)) hl hs hb, hR'⟩
  · cases e with
    | pair cs =>
      simp only at he
      rcases hxs : args cxe bs sps cs with _ | xs <;> rw [hxs] at he <;> simp at he
      obtain ⟨rfl, -⟩ := he
      obtain ⟨ws, hws', hq⟩ := ev_pair (by simpa [Na.erase] using hx0)
      have hq : st = ws := by simpa using hq
      subst hq
      obtain ⟨vs, hvs, hA⟩ := args_ok sps cs (hcs cs rfl) bs xs env venv hxs hr hfu st hws'
      obtain ⟨v', ⟨body, b, hl, hs, hb⟩, hR'⟩ := H.kont st r vs hk (by rw [hself]; exact hA)
      rw [hself] at hl
      exact ⟨v', Ev.call (EvL.mv cxe.j (.cons (.bv hfv) hvs)) hl hs hb, hR'⟩
    | _ => simp at he

/-- one field has the field's value -/
theorem ev_one {cx e env r} (h : ev cx (.pair [e]) env = .ok r) : ∃ x, ev cx e env = .ok (.inl x) ∧ r = .inl x := by
  obtain ⟨xs, h1, rfl⟩ := ev_pair h
  obtain ⟨x, ys, h2, h3, rfl⟩ := evL_cons h1
  rw [evL_nil h3]; exact ⟨x, h2, by simp⟩

/-- a conversion between bytes and words keeps the word -/
theorem con_ok {P cx cxe res k Kont b e} (ih : NodeOK P cx cxe res k Kont e) : NodeOK P cx cxe res k Kont (.con b e) := by
  intro bs exp x sh env venv he hr hfu
  simp only [emit, bind, Option.bind] at he
  rcases h1 : emit cxe bs (some .uw) e with _ | ⟨y, s⟩ <;> rw [h1] at he <;> simp only at he
  · cases he
  split at he
  case isFalse => cases he
  rename_i hs; subst hs; cases he
  have key : ∀ q, ev cx (Na.con b e).erase env = .ok q → ∃ ws, ev cx e.erase env = .ok (.inl ws) ∧ q = .inl ws := by
    intro q hq
    cases b with
    | false => exact ev_one hq
    | true =>
      obtain ⟨x1, h2, rfl⟩ := ev_one hq
      obtain ⟨x2, h3, e2⟩ := ev_one h2; cases e2
      exact ev_one h3 |>.elim fun x3 h => ⟨x3, h.1, h.2⟩
  refine ⟨fun ws hws => ?_, fun st r hws _ => ?_⟩
  · obtain ⟨ws', h2, e2⟩ := key _ hws; cases e2
    exact (ih _ _ _ _ _ _ h1 hr hfu).1 _ h2
  · obtain ⟨ws', h2, e2⟩ := key _ hws; cases e2

/-! ## all nodes -/
mutual
theorem node_ok {P cx cxe res k Kont} (H : Hyp P cx cxe res k Kont) : ∀ e, NodeOK P cx cxe res k Kont e
  | .const v => const_ok v
  | .loc s w => loc_ok s w
  | .bin _ a b => bin_ok (node_ok H a) (node_ok H b)
  | .nat _ a b => nat_ok (node_ok H a) (node_ok H b)
  | .ite _ a b t e => ite_ok (node_ok H a) (node_ok H b) (node_ok H t) (node_ok H e)
  | .letE _ _ _ v b => let_ok (node_ok H v) (node_ok H b)
  | .pair [] => fun _ _ _ _ _ _ he => by unfold emit at he; cases he
  | .pair [a] => fun _ _ _ _ _ _ he => by unfold emit at he; cases he
  | .pair [a, b] => pair_ok (node_ok H a) (node_ok H b)
  | .pair (_ :: _ :: _ :: _) => fun _ _ _ _ _ _ he => by unfold emit at he; cases he
  | .call _ as => call_ok H (nodeL_ok H as)
  | .prim _ as => prim_ok H.inp H.cap (nodeL_ok H as)
  | .blt _ as => blt_ok (nodeL_ok H as)
  | .con _ e => con_ok (node_ok H e)
  | .nil l => nil_ok l
  | .loop _ _ => loop_ok
  | .cont (.pair cs) => cont_ok H (node_ok H (.pair cs)) (fun cs' h => by cases h; exact nodeL_ok H cs)
  | .cont (.const v) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.nat o a b) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.blt p as) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.con b e) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_ok H (node_ok H _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_ok H (node_ok H _) (fun _ h => by cases h)
theorem nodeL_ok {P cx cxe res k Kont} (H : Hyp P cx cxe res k Kont) : ∀ (as : List Na), ∀ a ∈ as, NodeOK P cx cxe res k Kont a
  | [] => fun _ h => by cases h
  | a :: as => List.forall_mem_cons.2 ⟨node_ok H a, nodeL_ok H as⟩
end

/-! ## annotation keeps the IR -/
mutual
theorem annot_erase : ∀ (e : Nd) st b st', annot e st = some (b, st') → b.erase = e
  | .const v, st, b, st', h => by simp [annot] at h; obtain ⟨rfl, -⟩ := h; rfl
  | .loc s w, st, b, st', h => by simp [annot] at h; obtain ⟨rfl, -⟩ := h; rfl
  | .bin op a c, st, b, st', h => by
    rcases annot_bin_some h with ⟨a', s1, c', h1, h2, rfl⟩ | ⟨rfl, rfl, as, as', rfl, h1, rfl⟩
    · simp [Na.erase, annot_erase a _ _ _ h1, annot_erase c _ _ _ h2]
    · have := annot_erase (.prim 7 as) _ _ _ h1
      simp only [Na.erase, Nd.prim.injEq, true_and] at this; simp [Na.erase, bltNd, this]
  | .ite cm a c t e, st, b, st', h => by
    simp only [annot, bind, Option.bind] at h
    rcases h1 : annot a st with _ | ⟨a', s1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : annot c s1 with _ | ⟨c', s2⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    rcases h3 : annot t s2 with _ | ⟨t', s3⟩ <;> rw [h3] at h <;> simp only at h
    · cases h
    rcases h4 : annot e s3 with _ | ⟨e', s4⟩ <;> rw [h4] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h
    simp [Na.erase, annot_erase a _ _ _ h1, annot_erase c _ _ _ h2, annot_erase t _ _ _ h3, annot_erase e _ _ _ h4]
  | .letE s w v c, ([], ns), b, st', h => by simp [annot] at h
  | .letE s w v c, (pr :: ls, ns), b, st', h => by
    simp only [annot, bind, Option.bind] at h
    rcases h1 : annot v (ls, ns) with _ | ⟨v', s1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : annot c s1 with _ | ⟨c', s2⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h; simp [Na.erase, annot_erase v _ _ _ h1, annot_erase c _ _ _ h2]
  | .pair cs, st, b, st', h => by
    rcases annot_pair_some h with ⟨cs', h1, rfl⟩ | ⟨a, a', rfl, h1, rfl⟩ | ⟨op, x, y, a', rfl, h1, rfl⟩ | ⟨as, as', rfl, h1, rfl⟩ | ⟨as, as', rfl, h1, rfl⟩ | ⟨op, a, c, a', s1, c', ho, rfl, h1, h2, rfl⟩
    · have h2 := annotL_erase _ _ _ _ h1; simp [Na.erase, h2]
    · have h2 := annot_erase _ _ _ _ h1; simp [Na.erase, h2, ParSpec.hide]
    · have h2 := annot_erase _ _ _ _ h1; simp [Na.erase, h2]
    · have h2 := annotL_erase _ _ _ _ h1; simpa [Na.erase, Na.eraseL, bltNd] using h2
    · have h2 := annotL_erase _ _ _ _ h1; simpa [Na.erase, Na.eraseL, bltNd] using h2
    · simp only [Na.erase, annot_erase a _ _ _ h1, annot_erase c _ _ _ h2, ho, ite_true]
  | .call i as, st, b, st', h => by
    simp only [annot, bind, Option.bind] at h
    rcases h1 : annotL as st with _ | ⟨as', s1⟩ <;> rw [h1] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h; simp [Na.erase, annotL_erase as _ _ _ h1]
  | .prim p as, st, b, st', h => by
    by_cases hp : p = 5 ∧ as = []
    · obtain ⟨rfl, rfl⟩ := hp
      rcases st with ⟨ls, _ | ⟨n, ns⟩⟩ <;> simp [annot] at h
      obtain ⟨rfl, -⟩ := h; rfl
    · rcases annot_prim_some hp h with ⟨as', h1, rfl⟩ | ⟨op, a, c, a', s1, c', ho, rfl, rfl, h1, h2, rfl⟩
      · simp [Na.erase, annotL_erase as _ _ _ h1]
      · have h9 : ¬ (op = 9 ∨ op = 10) := by omega
        simp only [Na.erase, annot_erase a _ _ _ h1, annot_erase c _ _ _ h2, h9, ite_false]
  | .loop z s, st, b, st', h => by
    simp only [annot, bind, Option.bind] at h
    rcases h1 : annot z st with _ | ⟨z', s1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : annot s s1 with _ | ⟨s', s2⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h; simp [Na.erase, annot_erase z _ _ _ h1, annot_erase s _ _ _ h2]
  | .cont e, st, b, st', h => by
    simp only [annot, bind, Option.bind] at h
    rcases h1 : annot e st with _ | ⟨e', s1⟩ <;> rw [h1] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h; simp [Na.erase, annot_erase e _ _ _ h1]
theorem annotL_erase : ∀ (as : List Nd) st bs st', annotL as st = some (bs, st') → Na.eraseL bs = as
  | [], st, bs, st', h => by simp [annotL] at h; obtain ⟨rfl, -⟩ := h; rfl
  | a :: as, st, bs, st', h => by
    simp only [annotL, bind, Option.bind] at h
    rcases h1 : annot a st with _ | ⟨a', s1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : annotL as s1 with _ | ⟨as', s2⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, -⟩ := h; simp [Na.eraseL, annot_erase a _ _ _ h1, annotL_erase as _ _ _ h2]
end

/-! ## parameters -/
theorem ArgsR.len {inp} : ∀ {ps vs ws}, ArgsR inp ps vs ws → vs.length = ps.length
  | _, _, _, .nil => rfl
  | _, _, _, .inp h => by simp [h.len]
  | _, _, _, .sh _ _ h => by simp [h.len]

theorem strip_lamX : ∀ (ps : List Ps) (b : X), strip ps.length (lamX ps b) = some b
  | [], b => rfl
  | p :: ps, b => by simp [lamX, strip] at *; exact strip_lamX ps b

theorem binders_len : ∀ (s : Nat) (ps : List Ps) (bs : Bs), (binders s ps bs).length = ps.length + bs.length
  | _, [], _ => by simp [binders]
  | s, p :: ps, bs => by simp [binders, binders_len _ ps]; omega

theorem binders_slot : ∀ (s0 : Nat) (ps : List Ps) (bs0 : Bs), ∀ b ∈ binders s0 ps bs0, b ∈ bs0 ∨ s0 ≤ b.1
  | _, [], _, b, h => .inl (by simpa [binders] using h)
  | s0, p :: ps, bs0, b, h => by
    simp only [binders] at h
    rcases binders_slot _ ps _ b h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (Nat.le_refl _)
      · exact .inl h
    · exact .inr (by omega)

theorem psSh_width : ∀ {p : Ps}, p ≠ .inp → (psSh p).width = p.width
  | .inp, h => absurd rfl h
  | .fuel, _ => rfl
  | .sh _, _ => rfl

theorem params_env {inp} : ∀ {ps vs ws}, ArgsR inp ps vs ws → ∀ (s0 : Nat) (bs0 : Bs) (venv0 : List V) (env : List W),
    (env.drop s0).take ws.length = ws → EnvR inp env bs0 venv0 → EnvR inp env (binders s0 ps bs0) (vs.reverse ++ venv0)
  | _, _, _, .nil, s0, bs0, venv0, env, _, h => by simpa [binders] using h
  | _, _, ws, .inp (ps := ps) (vs := vs) hA, s0, bs0, venv0, env, hw, h => by
    simp only [binders, List.reverse_cons, List.append_assoc, List.singleton_append]
    have := params_env hA (s0 + Ps.width .inp) ((s0, .inp) :: bs0) (.l inp :: venv0) env (by simpa [Ps.width] using hw) (.inp h)
    exact this
  | _, _, _, .sh (p := p) (ps := ps) (v := v) (vs := vs) (xs := xs) (ws := ws) hp hR hA, s0, bs0, venv0, env, hw, h => by
    simp only [binders, List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨h1, h2⟩ := take_split hw
    have hlen : xs.length = p.width := by rw [hR.len, psSh_width hp]
    have hhead : EnvR inp env ((s0, p) :: bs0) (v :: venv0) := by
      cases p with
      | inp => exact absurd rfl hp
      | fuel => cases hR; exact .fuel h
      | sh sh => simp only [psSh] at hR; exact .sh (by rw [← hR.len, h1]; exact hR) h
    refine params_env hA (s0 + p.width) _ _ env ?_ hhead
    rw [← List.drop_drop, ← hlen]; exact h2

/-- every fuel binder's value is a number and its slot holds the word -/
def FuelAll (bs : Bs) (venv : List V) (env : List W) : Prop :=
  bs.length = venv.length ∧ ∀ x ∈ List.zip bs venv, x.1.2 = .fuel → ∃ k, x.2 = .n k ∧ k < 2 ^ 64 ∧ (env.drop x.1.1).take 1 = [.w (UInt64.ofNat k)]

theorem findB_at {q : Nat × Ps → Bool} : ∀ {bs : Bs} {fi : Nat}, findB q bs = some fi → ∃ b, bs[fi]? = some b ∧ q b = true
  | [], _, h => by simp [findB] at h
  | b :: bs, fi, h => by
    simp only [findB] at h
    split at h
    · rename_i hq; cases h; exact ⟨b, rfl, hq⟩
    · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using findB_at hi

theorem FuelAll.word {bs : Bs} {venv : List V} {env : List W} (h : FuelAll bs venv env) {i s : Nat} (hb : bs[i]? = some (s, .fuel)) :
    ∃ k, venv[i]? = some (.n k) ∧ k < 2 ^ 64 ∧ (env.drop s).take 1 = [.w (UInt64.ofNat k)] := by
  have hl := (List.getElem?_eq_some_iff.1 hb).1
  have hv : venv[i]? = some (venv[i]'(h.1 ▸ hl)) := List.getElem?_eq_getElem _
  obtain ⟨k, e1, e2, e3⟩ := h.2 ((s, Ps.fuel), venv[i]'(h.1 ▸ hl)) (List.mem_of_getElem? (i := i) (by
    rw [List.getElem?_zip_eq_some]; exact ⟨hb, hv⟩)) rfl
  exact ⟨k, hv.trans (congrArg some e1), e2, e3⟩

/-- the step clause: the predecessor `k` at the head, in slot 0; the parameters below it, the counter's own binder at slot 0 out of date -/
theorem FuelAt.head {bs venv env env1 k} (hk : k < 2 ^ 64) (h : (env1.drop 0).take 1 = [.w (UInt64.ofNat k)]) (ha : FuelAll bs venv env)
    (he : ∀ s, 0 < s → (env1.drop s).take 1 = (env.drop s).take 1) : FuelAt ((0, .fuel) :: bs) (.n k :: venv) env1 k := by
  refine ⟨fun fi hf => ?_, fun s i sh hb hf => ?_⟩
  · simp only [findB, beq_self_eq_true, ite_true, Option.some.injEq] at hf
    subst hf; exact ⟨rfl, hk, 0, rfl, h⟩
  · simp only [findSlot] at hf
    split at hf
    · rename_i hs; cases hf; subst hs; exact ⟨k, rfl, hk, h⟩
    · rename_i hs
      simp only [Option.map_eq_some_iff] at hf; obtain ⟨⟨j, x⟩, -, h3⟩ := hf; cases h3
      obtain ⟨m, a, b, c⟩ := ha.word (i := j) (s := s) (by simpa using hb)
      exact ⟨m, by simpa using a, b, by rw [he s (by omega)]; exact c⟩

theorem FuelAll.at {bs venv env} (h : FuelAll bs venv env) : ∃ k, FuelAt bs venv env k := by
  have hB : FuelSl bs venv env := fun s i sh hb _ => h.word hb
  cases hf : findB (fun b => b.2 == .fuel) bs with
  | none => exact ⟨0, fun fi hfi => (by rw [hf] at hfi; cases hfi), hB⟩
  | some fi =>
    obtain ⟨⟨s, p⟩, hb, hp⟩ := findB_at hf
    have hp : p = .fuel := by simpa using hp
    subst hp
    obtain ⟨k, e1, e2, e3⟩ := h.word hb
    exact ⟨k, fun fi' hf' => (by rw [hf] at hf'; cases hf'; exact ⟨e1, e2, s, hb, e3⟩), hB⟩

theorem FuelAll.cons {bs venv env s p v} (h : FuelAll bs venv env)
    (h0 : p = .fuel → ∃ k, v = .n k ∧ k < 2 ^ 64 ∧ (env.drop s).take 1 = [.w (UInt64.ofNat k)]) : FuelAll ((s, p) :: bs) (v :: venv) env := by
  refine ⟨by simp [h.1], fun x hx hf => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h0 hf
  · exact h.2 x hx hf

/-- the parameter binders: every fuel binder holds its word (from the arguments' `R .nt`) -/
theorem fuelAll_params {inp} : ∀ {ps vs ws}, ArgsR inp ps vs ws → ∀ (s0 : Nat) (bs0 : Bs) (venv0 : List V) (env : List W),
    (env.drop s0).take ws.length = ws → FuelAll bs0 venv0 env → FuelAll (binders s0 ps bs0) (vs.reverse ++ venv0) env
  | _, _, _, .nil, s0, bs0, venv0, env, _, h => by simpa [binders] using h
  | _, _, ws, .inp (ps := ps) (vs := vs) hA, s0, bs0, venv0, env, hw, h => by
    simp only [binders, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact fuelAll_params hA (s0 + Ps.width .inp) ((s0, .inp) :: bs0) (.l inp :: venv0) env (by simpa [Ps.width] using hw) (h.cons (by simp))
  | _, _, _, .sh (p := p) (ps := ps) (v := v) (vs := vs) (xs := xs) (ws := ws) hp hR hA, s0, bs0, venv0, env, hw, h => by
    simp only [binders, List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨h1, h2⟩ := take_split hw
    have hlen : xs.length = p.width := by rw [hR.len, psSh_width hp]
    have h2' : (env.drop (s0 + p.width)).take ws.length = ws := by rw [← List.drop_drop, ← hlen]; exact h2
    refine fuelAll_params hA _ _ _ env h2' (h.cons fun hf => ?_)
    subst hf
    simp only [psSh] at hR
    cases hR with
    | nt hu =>
      rename_i k u
      exact ⟨k, rfl, hu ▸ u.toNat_lt, by rw [← hu, UInt64.ofNat_toNat]; simpa using h1⟩

/-! ## the parameters in the order of the source -/
theorem FuelAll.src {bs venv env} (j : Nat) (h : FuelAll bs venv env) : FuelAll (srcV j bs) (srcV j venv) env :=
  ⟨by simp [mv_length, h.1], fun x hx => h.2 x ((srcV_zip j h.1 x).1 hx)⟩

theorem envR_iff {inp env} : ∀ {bs : Bs} {venv : List V}, EnvR inp env bs venv ↔ (bs.length = venv.length ∧ ∀ x ∈ List.zip bs venv, EnvR inp env [x.1] [x.2])
  | [], [] => ⟨fun _ => ⟨rfl, fun x hx => by cases hx⟩, fun _ => .nil⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩
  | b :: bs, v :: venv => by
    have ih := envR_iff (inp := inp) (env := env) (bs := bs) (venv := venv)
    constructor
    · intro h
      have key : EnvR inp env [b] [v] ∧ EnvR inp env bs venv := by
        cases h with
        | inp h => exact ⟨.inp .nil, h⟩
        | fuel h => exact ⟨.fuel .nil, h⟩
        | sh h0 h => exact ⟨.sh h0 .nil, h⟩
      obtain ⟨h1, h2⟩ := ih.1 key.2
      refine ⟨by simp [h1], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact key.1
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      have h3 := ih.2 ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩
      have h4 := h2 (b, v) (by simp)
      cases h4 with
      | inp => exact .inp h3
      | fuel => exact .fuel h3
      | sh h0 => exact .sh h0 h3

theorem EnvR.src {inp env bs venv} (j : Nat) (h : EnvR inp env bs venv) : EnvR inp env (srcV j bs) (srcV j venv) := by
  obtain ⟨h1, h2⟩ := envR_iff.1 h
  exact envR_iff.2 ⟨by simp [mv_length, h1], fun x hx => h2 x ((srcV_zip j h1 x).1 hx)⟩

theorem setSlots_frame_above {env env' : List W} {s : Nat} {x : List W} (h : setSlots env s x = .ok env')
    {s' w : Nat} (hle : s + x.length ≤ s') : (env'.drop s').take w = (env.drop s').take w := by
  unfold setSlots at h
  split at h
  · rename_i hk; simp at h; subst h
    have hl : (env.take s ++ x).length = s + x.length := by simp; omega
    rw [← List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; omega),
      List.nil_append, hl, List.drop_drop, show s + x.length + (s' - (s + x.length)) = s' by omega]
  · cases h

/-- writes at slots below every value binder keep the binders' values (input / fuel binders have none) -/
theorem EnvR.frame_above {inp env env' s x} (hs : setSlots env s x = .ok env') :
    ∀ {bs venv}, (∀ b ∈ bs, (∃ sh, b.2 = .sh sh) → s + x.length ≤ b.1) → EnvR inp env bs venv → EnvR inp env' bs venv
  | _, _, _, .nil => .nil
  | _, _, hf, .inp h => .inp (h.frame_above hs (fun b hb => hf b (by simp [hb])))
  | _, _, hf, .fuel h => .fuel (h.frame_above hs (fun b hb => hf b (by simp [hb])))
  | (s', .sh sh0) :: bs', v' :: venv', hf, .sh h0 h => by
    refine .sh ?_ (h.frame_above hs (fun b hb => hf b (by simp [hb])))
    have hle : s + x.length ≤ s' := hf (s', .sh sh0) (by simp) ⟨sh0, rfl⟩
    rw [setSlots_frame_above hs hle]; exact h0

/-! ## defs -/
theorem loopRun_zero {fz fs : List W → Out} {env r} (h : loopRun fz fs 0 env = .ok r) : fz env = .ok (.inl r) := by
  simp only [loopRun] at h; exact val_ok.1 h

theorem loopRun_succ {fz fs : List W → Out} {m env r} (h : loopRun fz fs (m + 1) env = .ok r) :
    ∃ env1, setSlots env 0 [.w (UInt64.ofNat m)] = .ok env1 ∧
      (fs env1 = .ok (.inl r) ∨ ∃ st env2, fs env1 = .ok (.inr st) ∧ setSlots env1 1 st = .ok env2 ∧ loopRun fz fs m env2 = .ok r) := by
  simp only [loopRun] at h
  rcases h1 : setSlots env 0 [.w (UInt64.ofNat m)] with _ | env1 <;> rw [h1] at h <;> (try evsimp at h) <;> try cases h
  refine ⟨env1, rfl, ?_⟩
  rcases h2 : fs env1 with _ | (v | st) <;> rw [h2] at h <;> (try evsimp at h) <;> try cases h
  · exact .inl rfl
  · rcases h3 : setSlots env1 1 st with _ | env2 <;> rw [h3] at h <;> (try evsimp at h) <;> try cases h
    exact .inr ⟨st, env2, rfl, h3, h⟩

theorem ev_loop {cx z s env r} (h : ev cx (.loop z s) env = .ok r) :
    ∃ n rest r', env = .w n :: rest ∧ loopRun (fun e => ev cx z e) (fun e => ev cx s e) n.toNat env = .ok r' ∧ r = .inl r' := by
  simp only [ev] at h
  split at h
  · rename_i n rest
    rcases h1 : loopRun (fun e => ev cx z e) (fun e => ev cx s e) n.toNat (.w n :: rest) with _ | r' <;>
      rw [h1] at h <;> (try evsimp at h) <;> try cases h
    exact ⟨n, rest, r', rfl, h1, rfl⟩
  · cases h

/-- callee meanings for a def list -/
def DefsHyp (P : Prog) (cx : Ctx) (ds : List DefI) : Prop :=
  ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), cx.defs[i]? = some f → ds[i]? = some d →
    ∀ ws r vs, f ws = .ok r → ArgsR cx.inp d.params vs ws → ∃ v, EvCall P (nameS d.name) (mv d.cj vs) v ∧ R d.res v r

/-- a fuel loop: at fuel m, from any slot environment whose parameter slots hold the states -/
theorem fuelLoop_ok {P : Prog} {cx : Ctx} {ds : List DefI} {di : DefI} {sps : List Ps} {z s : Na} {zx sx : X} {zs ss : Option Sh}
    (hin : cx.inp.length < 2 ^ 64) (hκ : cx.κ < 2 ^ 64) (hdefs : DefsHyp P cx ds) (hps : di.params = .fuel :: sps)
    (hz : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) z = some (zx, zs))
    (hs : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s = some (sx, ss))
    (hzs : agree di.res zs = true) (hss : agree di.res ss = true)
    (hl : P.lookup (nameS di.name) = some (lamX (mv di.cj di.params) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
      .bv ((mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj), zx, .lam (.c "Nat" []) sx]))) :
    ∀ (m : Nat) (env : List W) (svs : List V) (r : List W), EnvR cx.inp env (binders 0 di.params []) (svs.reverse ++ [.n m]) → svs.length = sps.length →
      FuelAll (binders 0 di.params []) (svs.reverse ++ [.n m]) env → m < 2 ^ 64 →
      loopRun (fun e => ev cx z.erase e) (fun e => ev cx s.erase e) m env = .ok r →
      ∃ v, Ev P (srcV di.cj (svs.reverse ++ [.n m])) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
        .bv ((mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj), zx, .lam (.c "Nat" []) sx]) v ∧ R di.res v r := by
  have hidx : ∀ (svs : List V) (m : Nat), svs.length = sps.length →
      (srcV di.cj (svs.reverse ++ [V.n m]))[(mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj]? = some (.n m) := by
    intro svs m h
    have : (mv di.cj (binders 0 di.params []).reverse).length - 1 = svs.length := by simp [mv_length, binders_len, hps, h]
    rw [this]; exact srcV_idx _ _ _
  have hdefs' : ∀ k Kont, (∀ st r vs, Kont st = .ok r → ArgsR cx.inp (di.params.drop 1) vs st →
      ∃ v, EvCall P (nameS di.name) (mv di.cj (.n k :: vs)) v ∧ R di.res v r) →
      Hyp P cx ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ di.res k Kont :=
    fun k Kont hk => ⟨hin, hκ, hdefs, hk⟩
  intro m
  induction m with
  | zero =>
    intro env svs r hr hsv hfx _ hrun
    have h0 := loopRun_zero hrun
    obtain ⟨k, hk⟩ := (hfx.src di.cj).at
    obtain ⟨v, s', hs', hv, hR⟩ := (node_ok (hdefs' k (fun _ => .error .stuck) (fun _ _ _ h => by cases h)) z
      _ _ _ _ env _ hz (hr.src di.cj) hk).1 _ h0
    exact ⟨v, Ev.natZ (.bv (hidx svs 0 hsv)) hv, (agree_eq hzs hs') ▸ hR⟩
  | succ m ih =>
    intro env svs r hr hsv hfx hm hrun
    obtain ⟨env1, h1, hcase⟩ := loopRun_succ hrun
    have hs1 : (env1.drop 0).take 1 = [.w (UInt64.ofNat m)] := by simpa using setSlots_at h1
    have hbig : ∀ b ∈ binders 0 di.params [], (∃ sh, b.2 = .sh sh) → 0 + [W.w (UInt64.ofNat m)].length ≤ b.1 := by
      intro b hb ⟨sh, hsh⟩
      rw [hps] at hb; simp only [binders] at hb
      rcases binders_slot 1 sps [(0, .fuel)] b hb with h | h
      · simp at h; rw [h] at hsh; cases hsh
      · simpa using h
    have hr1 : EnvR cx.inp env1 ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (.n m :: srcV di.cj (svs.reverse ++ [.n (m + 1)])) :=
      .fuel ((hr.frame_above h1 hbig).src di.cj)
    have hfu : FuelAt ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (.n m :: srcV di.cj (svs.reverse ++ [.n (m + 1)])) env1 m :=
      FuelAt.head (by omega) hs1 (hfx.src di.cj) fun s hs => setSlots_frame_above h1 (by simp only [List.length_singleton]; omega)
    let Kont : List W → Except Stop (List W) := fun st => (setSlots env1 1 st).bind
      (loopRun (fun e => ev cx z.erase e) (fun e => ev cx s.erase e) m)
    have hK : ∀ st r vs, Kont st = .ok r → ArgsR cx.inp (di.params.drop 1) vs st →
        ∃ v, EvCall P (nameS di.name) (mv di.cj (.n m :: vs)) v ∧ R di.res v r := by
      intro st r vs hk hA
      simp only [Kont] at hk
      rcases h2 : setSlots env1 1 st with _ | env2 <;> rw [h2] at hk <;> simp only [Except.bind] at hk
      · cases hk
      rw [hps] at hA; simp only [List.drop_succ_cons, List.drop_zero] at hA
      have henv2 : EnvR cx.inp env2 (binders 0 di.params []) (vs.reverse ++ [.n m]) := by
        rw [hps]; simp only [binders]
        exact params_env hA 1 [(0, .fuel)] [.n m] env2 (by simpa using setSlots_at h2) (.fuel .nil)
      have hfx2 : FuelAll (binders 0 di.params []) (vs.reverse ++ [.n m]) env2 := by
        rw [hps]; simp only [binders]
        have hs2 : (env2.drop 0).take 1 = [.w (UInt64.ofNat m)] := by
          rw [setSlots_frame h2 (s' := 0) (w := 1) (by omega)]; exact hs1
        exact fuelAll_params hA 1 [(0, .fuel)] [.n m] env2 (by simpa using setSlots_at h2)
          (FuelAll.cons (bs := []) (venv := []) ⟨rfl, by simp⟩ fun _ => ⟨m, rfl, by omega, hs2⟩)
      obtain ⟨v, hv, hR⟩ := ih env2 vs r henv2 hA.len hfx2 (by omega) hk
      refine ⟨v, ⟨_, _, hl, ?_, by simpa [srcV] using hv⟩, hR⟩
      have : (mv di.cj (V.n m :: vs)).length = (mv di.cj di.params).length := by rw [mv_length, mv_length, hps]; simp [hA.len]
      rw [this]; exact strip_lamX _ _
    have H := hdefs' m Kont hK
    rcases hcase with hv | ⟨st, env2, hv, h2, hrest⟩
    · obtain ⟨v, s', hs', hev, hR⟩ := (node_ok H s _ _ _ _ env1 _ hs hr1 hfu).1 _ hv
      exact ⟨v, Ev.natS (.bv (hidx svs (m + 1) hsv)) hev, (agree_eq hss hs') ▸ hR⟩
    · obtain ⟨v, hev, hR⟩ := (node_ok H s _ _ _ _ env1 _ hs hr1 hfu).2 st r hv (by simp [Kont, h2, Except.bind, hrest])
      exact ⟨v, Ev.natS (.bv (hidx svs (m + 1) hsv)) hev, hR⟩

theorem defMean_ok {inp κ ms d ws r} (h : defMean inp κ ms d ws = .ok r) :
    ev ⟨inp, κ, ms⟩ d.body (ws ++ List.replicate (d.nslots - d.npw) (.w 0)) = .ok (.inl r) := by
  simp only [defMean] at h
  split at h
  · rcases h1 : ev ⟨inp, κ, ms⟩ d.body (ws ++ List.replicate (d.nslots - d.npw) (.w 0)) with _ | (v | v) <;>
      rw [h1] at h <;> (try evsimp at h) <;> try cases h
    split at h
    · simp at h; subst h; exact h1
    · cases h
  · cases h

/-- **a def's meaning**: Sem's meaning of a def = the meaning of its emitted Expr, called on related arguments -/
theorem def_ok {P : Prog} {inp : List UInt8} {κ : Nat} {ms : List (List W → Except Stop (List W))} {ds : List DefI}
    {di : DefI} {da : DefA} {b : Na} {t val : X} (hin : inp.length < 2 ^ 64) (hκ : κ < 2 ^ 64) (hdefs : DefsHyp P ⟨inp, κ, ms⟩ ds)
    (hb : b.erase = da.body) (he : emitDef ds di b = some (t, val)) (hl : P.lookup (nameS di.name) = some val) :
    ∀ ws r vs, defMean inp κ ms da ws = .ok r → ArgsR inp di.params vs ws →
      ∃ v, EvCall P (nameS di.name) (mv di.cj vs) v ∧ R di.res v r := by
  intro ws r vs hm hA
  have hev := defMean_ok hm
  rw [← hb] at hev
  have henv : EnvR inp (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) (binders 0 di.params []) vs.reverse := by
    simpa using params_env hA 0 [] [] _ (by simp) .nil
  have hfx0 : FuelAll (binders 0 di.params []) vs.reverse (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) := by
    simpa using fuelAll_params hA 0 [] [] (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) (by simp) ⟨rfl, by simp⟩
  have hstrip : ∀ x, strip (mv di.cj vs).length (lamX (mv di.cj di.params) x) = some x := fun x => by
    rw [mv_length, hA.len, ← mv_length di.cj di.params]; exact strip_lamX _ x
  by_cases hlp : ∃ z s, b = .loop z s
  · obtain ⟨z, s, rfl⟩ := hlp
    unfold emitDef at he
    simp only at he
    split at he
    · cases he
    rename_i hhd
    rcases hz : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;>
      rw [hz] at he <;> simp only [bind, Option.bind] at he
    · cases he
    rcases hs : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;>
      rw [hs] at he <;> simp only at he
    · cases he
    split at he
    · rename_i hc; simp at he; obtain ⟨-, rfl⟩ := he
      obtain ⟨hzs, hss, -⟩ := hc
      obtain ⟨sps, hps⟩ : ∃ sps, di.params = .fuel :: sps := by
        rcases h : di.params with _ | ⟨p, sps⟩
        · rw [h] at hhd; simp at hhd
        · rw [h] at hhd; simp at hhd; subst hhd; exact ⟨sps, rfl⟩
      rw [hps] at hA
      rcases hA with _ | _ | @⟨p, ps, v0, svs, xs, ws', hp0, h0, hA'⟩
      rcases h0 with _ | _ | _ | @⟨k, u, hu⟩
      obtain ⟨n, rest, r', henv0, hrun, hr⟩ := ev_loop (by simpa [Na.erase] using hev)
      simp only [List.cons.injEq, W.w.injEq] at henv0
      obtain ⟨hun, hrest⟩ := henv0
      subst hun; cases hr
      have henv' : EnvR inp (W.w u :: (ws' ++ List.replicate (da.nslots - da.npw) (.w 0))) (binders 0 di.params [])
          (svs.reverse ++ [.n u.toNat]) := by
        rw [hu]; simpa using henv
      have hfx' : FuelAll (binders 0 di.params []) (svs.reverse ++ [.n u.toNat])
          (W.w u :: (ws' ++ List.replicate (da.nslots - da.npw) (.w 0))) := by
        rw [hu]; simpa using hfx0
      obtain ⟨v, hv, hR⟩ := fuelLoop_ok hin hκ hdefs hps hz hs hzs hss hl u.toNat _ svs r henv' hA'.len hfx' u.toNat_lt
        (by subst hrest; simpa using hrun)
      have hstr := strip_lamX (mv di.cj di.params) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
        .bv ((mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj), zx, .lam (.c "Nat" []) sx])
      have hlen : (mv di.cj (V.n k :: svs)).length = (mv di.cj di.params).length := by rw [mv_length, mv_length, hps]; simp [hA'.len]
      rw [← hlen] at hstr
      exact ⟨v, ⟨_, _, hl, hstr, by rw [← hu]; simpa [srcV] using hv⟩, hR⟩
    · cases he
  · have he' : (do
        let (bx, bsh) ← emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) b
        if bsh = some di.res then some (piX (mv di.cj di.params) (shTy di.res), lamX (mv di.cj di.params) bx) else none) = some (t, val) := by
      cases b with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hlp
      | _ => unfold emitDef at he; exact he
    rcases heb : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;>
      rw [heb] at he' <;> simp only [bind, Option.bind] at he'
    · cases he'
    split at he'
    · rename_i hbs; simp at he'; obtain ⟨-, rfl⟩ := he'
      obtain ⟨k, hk⟩ := (hfx0.src di.cj).at
      have H : Hyp P ⟨inp, κ, ms⟩ ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ di.res k (fun _ => .error .stuck) :=
        ⟨hin, hκ, hdefs, fun _ _ _ h => by cases h⟩
      obtain ⟨v, s', hs', hv, hR⟩ := (node_ok H b _ _ _ _ _ _ heb (henv.src di.cj) hk).1 _ hev
      rw [hbs] at hs'; cases hs'
      exact ⟨v, ⟨_, _, hl, hstrip bx, by simpa [srcV] using hv⟩, hR⟩
    · cases he'

/-! ## programs -/
/-- the program table of emitted defs -/
def progOf (o : List (String × X × X)) : Prog := o.map fun e => (e.1, e.2.2)

theorem lookup_of_mem {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) :
    ∀ {n t v}, (n, t, v) ∈ o → (progOf o).lookup n = some v := by
  induction o with
  | nil => intro _ _ _ h; cases h
  | cons e o ih =>
    intro n t v h
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [progOf, List.map_cons, List.lookup_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : (n == e.1) = false := by
        simp only [beq_eq_false_iff_ne]; intro he; apply hnd.1; rw [← he]; exact List.mem_map.2 ⟨_, h, rfl⟩
      rw [hne]; exact ih hnd.2 h

theorem prog_inv {P : Prog} {inp : List UInt8} {κ : Nat} {ds : List DefI} (hin : inp.length < 2 ^ 64) (hκ : κ < 2 ^ 64) :
    ∀ (as : List DefA) (j : Nat) (ms : List (List W → Except Stop (List W))) (st : Sd)
      (o' : List (String × X × X)), emitAll ds j as st = some o' → (∀ n t v, (n, t, v) ∈ o' → P.lookup n = some v) → ms.length = j →
      DefsHyp P ⟨inp, κ, ms⟩ ds →
      (means inp κ ms as).length = j + as.length ∧ DefsHyp P ⟨inp, κ, means inp κ ms as⟩ ds
  | [], j, ms, st, o', _, _, hl, hd => by simpa [means] using ⟨hl, hd⟩
  | da :: as, j, ms, st, o', he, hlk, hl, hd => by
    unfold emitAll at he
    split at he
    · cases he
    rename_i hid
    rcases ha : annot da.body st with _ | ⟨b, st1⟩ <;> rw [ha] at he <;> simp only [bind, Option.bind] at he
    · cases he
    rcases hdi : ds[j]? with _ | di <;> rw [hdi] at he <;> simp only at he
    · cases he
    rcases hed : emitDef ds di b with _ | ⟨t, v⟩ <;> rw [hed] at he <;> simp only at he
    · cases he
    rcases hrest : emitAll ds (j + 1) as st1 with _ | o2 <;> rw [hrest] at he <;> simp only at he
    · cases he
    simp at he; subst he
    -- one more entry `g` (at index j = this def) meeting def j's contract
    have ext : ∀ g : List W → Except Stop (List W), (∀ ws r vs, g ws = .ok r → ArgsR inp di.params vs ws →
        ∃ v, EvCall P (nameS di.name) (mv di.cj vs) v ∧ R di.res v r) → DefsHyp P ⟨inp, κ, ms ++ [g]⟩ ds := by
      intro g hg i f d hf hdd ws r vs hfr hA
      simp only at hf
      by_cases hij : i < ms.length
      · rw [List.getElem?_append_left hij] at hf; exact hd i f d hf hdd ws r vs hfr hA
      · have hi : i = ms.length := by
          have := (List.getElem?_eq_some_iff.1 hf).1; simp at this; omega
        subst hi
        rw [List.getElem?_append_right (by omega)] at hf; simp at hf; subst hf
        rw [hl, hdi] at hdd; cases hdd
        exact hg ws r vs hfr hA
    -- G5: def j at every self-call depth (depth 0: the self entry answers `cap`, never `.ok`)
    have hR : ∀ jj ws r vs, defMeanR inp κ ms da jj ws = .ok r → ArgsR inp di.params vs ws →
        ∃ v, EvCall P (nameS di.name) (mv di.cj vs) v ∧ R di.res v r := by
      intro jj
      induction jj with
      | zero =>
        exact def_ok (P := P) (κ := κ) hin hκ (ext _ fun _ _ _ h => by cases h) (annot_erase _ _ _ _ ha) hed
          (hlk _ t _ (by simp))
      | succ jj ih =>
        exact def_ok (P := P) (κ := κ) hin hκ (ext _ ih) (annot_erase _ _ _ _ ha) hed (hlk _ t _ (by simp))
    have hd' : DefsHyp P ⟨inp, κ, ms ++ [defMeanX inp κ ms da]⟩ ds :=
      ext _ fun ws r vs h hA => hR _ ws r vs h hA
    obtain ⟨h1, h2⟩ := prog_inv hin hκ as (j + 1) _ st1 o2 hrest (fun n t v h => hlk n t v (by simp [h])) (by simp [hl]) hd'
    simp only [means]
    exact ⟨by rw [h1]; simp; omega, h2⟩

/-- **eval_emit**: for a program whose Exprs `emitAll` produces (distinct names; the last def is `m (x : List UInt8)
: List UInt8`), every output Sem computes on an input is the meaning `Ev` of the emitted Expr of `m` applied to the
input -/
theorem eval_emit {ds : List DefI} {p : List DefA} {st : Sd} {o : List (String × X × X)} {inp : List UInt8} {κ : Nat}
    {out : List UInt8} {dm : DefI}
    (he : emitAll ds 0 p st = some o) (hnd : (o.map (·.1)).Nodup) (hin : inp.length < 2 ^ 64)
    (hm : ds[p.length - 1]? = some dm) (hmn : dm.name = [109]) (hmp : dm.params = [.inp]) (hmr : dm.res = .ls)
    (hs : Sem κ p inp = .ok out) (hκ : κ < 2 ^ 64 := by decide) : Ev (progOf o) [.l inp] (.app (.c "m" []) (.bv 0)) (.l out) := by
  have hP : ∀ n t v, (n, t, v) ∈ o → (progOf o).lookup n = some v := fun n t v h => lookup_of_mem hnd h
  obtain ⟨hlen, hdefs⟩ := prog_inv (P := progOf o) (κ := κ) hin hκ p 0 [] st o he hP rfl
    (fun i f d h => by simp at h)
  simp only [Sem] at hs
  rcases hlast : (means inp κ [] p).getLast? with _ | f <;> rw [hlast] at hs <;> simp only at hs
  · cases hs
  rcases hf : f [] with _ | r <;> rw [hf] at hs
  · cases hs
  rcases r with _ | ⟨_ | l, _ | _⟩ <;> simp at hs
  have hfi : (means inp κ [] p)[p.length - 1]? = some f := by
    rw [List.getLast?_eq_getElem?] at hlast; simpa [hlen] using hlast
  obtain ⟨v, ⟨body, b, hl, hst, hev⟩, hR⟩ := hdefs (p.length - 1) f dm hfi hm [] [.b l] [.l inp] hf
    (by rw [hmp]; exact .inp .nil)
  rw [show mv dm.cj [V.l inp] = [.l inp] by simp [mv]] at hst hev
  rw [hmr] at hR
  rcases hR with _ | _ | ⟨ho, _⟩
  rw [hmn] at hl
  have : nameS [109] = "m" := by decide
  rw [this] at hl
  rw [← hs, ho]
  exact Ev.call (as := [.bv 0]) (.cons (.bv rfl) .nil) hl hst hev

theorem eraseDups_len_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le n (as.filter fun b => !b == a) (by simp at h; omega)
    simp; omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le n (as.filter fun b => !b == a) (by simp at hn; omega)
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have hall : ∀ b ∈ as, (!b == a) = true := List.length_filter_eq_length_iff.mp hf
    have hfe : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr hall
    rw [hfe] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups n as (by simp at hn; omega) h⟩
    have := hall a ha; simp at this

end ExprSpec
