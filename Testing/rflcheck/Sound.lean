/- Sound: THE theorem.  If each def of a typed program, with its calls read as the functions `F`, is its function in `F`
(`Prog.Holds`), then nano's table of that program means `F`; so a text that nano reads as this table computes `m`
(`correct`, the statement of Testing/trialexport's `nano.correct`). -/
import Typed
import ProofLemmas
namespace Rfl
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc

def enc : (t : Ty) → t.den → V
  | .u64, x => .w x | .u8, x => .w (UInt8.toUInt64 x) | .bool, x => .w (bif x then 1 else 0) | .nat, x => .n x
  | .bytes, x => .l x | .buf, x => .b x | .prod a b, x => .p (enc a x.1) (enc b x.2)

def encEnv : (Γ : Ctx) → Env Γ → List V
  | [], _ => []
  | t :: Γ, e => enc t e.1 :: encEnv Γ e.2

theorem encEnv_length : (Γ : Ctx) → (e : Env Γ) → (encEnv Γ e).length = Γ.length
  | [], _ => rfl
  | _ :: Γ, e => congrArg (· + 1) (encEnv_length Γ e.2)

theorem encEnv_rev : (a : Ctx) → {b : Ctx} → (x : Env a) → (y : Env b) →
    encEnv _ (Env.rev a x y) = (encEnv a x).reverseAux (encEnv b y)
  | [], _, _, _ => rfl
  | t :: a, _, (v0, x), y => encEnv_rev a (b := t :: _) x (v0, y)

theorem encEnv_app : (a : Ctx) → {b : Ctx} → (x : Env a) → (y : Env b) →
    encEnv _ (Env.app a x y) = encEnv a x ++ encEnv b y
  | [], _, _, _ => rfl
  | _ :: a, _, (_, x), y => congrArg (_ :: ·) (encEnv_app a x y)

theorem app_split : (a : Ctx) → {b : Ctx} → (e : Env (a ++ b)) → Env.app a (Env.split a e).1 (Env.split a e).2 = e
  | [], _, _ => rfl
  | _ :: a, _, (v0, e) => congrArg (Prod.mk v0) (app_split a e)

theorem var_get : {Γ : Ctx} → {t : Ty} → (i : Var Γ t) → (e : Env Γ) → (encEnv Γ e)[i.idx]? = some (enc t (i.get e))
  | _, _, .z, _ => rfl
  | _, _, .s i, e => var_get i e.2

theorem app_curry : {ps : Ctx} → {r : Ty} → (f : Env ps → r.den) → (e : Env ps) → (Fn.curry f).app e = f e
  | [], _, _, _ => rfl
  | _ :: _, _, f, (v0, e) => app_curry (fun e => f (v0, e)) e

/-! ## conditions -/

/-- the code `f`, given a result type and two arms, takes the arm that `c` says -/
def Tests (P : Prog) (env : List V) (f : ParSpec.Sh → X → X → X) (c : Bool) : Prop :=
  ∀ r t e v0, Ev P env (bif c then t else e) v0 → Ev P env (f r t e) v0

theorem iteEq {P env r a b t e x y v0} (ha : Ev P env a (.w x)) (hb : Ev P env b (.w y))
    (h : Ev P env (bif x == y then t else e) v0) : Ev P env (iteC r false 1 a b t e) v0 := by
  unfold iteC; dsimp only [Bool.false_eq_true, ↓reduceIte]
  cases hc : x == y <;> rw [hc] at h
  · exact .iteF (hc ▸ .eq ha hb) h
  · exact .iteT (hc ▸ .eq ha hb) h

theorem iteEqN {P env r a b t e v0} {x y : Nat} (ha : Ev P env a (.n x)) (hb : Ev P env b (.n y))
    (h : Ev P env (bif x == y then t else e) v0) : Ev P env (iteC r true 1 a b t e) v0 := by
  unfold iteC; dsimp only [↓reduceIte]
  cases hc : x == y <;> rw [hc] at h
  · exact .iteF (hc ▸ .eqN ha hb) h
  · exact .iteT (hc ▸ .eqN ha hb) h

theorem iteLt {P env r a b t e x y v0} (ha : Ev P env a (.w x)) (hb : Ev P env b (.w y))
    (h : Ev P env (bif decide (x < y) then t else e) v0) : Ev P env (iteC r false 2 a b t e) v0 := by
  unfold iteC; dsimp only [Bool.false_eq_true, ↓reduceIte, OfNat.ofNat]
  cases hc : decide (x < y) <;> rw [hc] at h
  · exact .iteF (hc ▸ .lt ha hb) h
  · exact .iteT (hc ▸ .lt ha hb) h

theorem iteLtN {P env r a b t e v0} {x y : Nat} (ha : Ev P env a (.n x)) (hb : Ev P env b (.n y))
    (h : Ev P env (bif decide (x < y) then t else e) v0) : Ev P env (iteC r true 2 a b t e) v0 := by
  unfold iteC; dsimp only [↓reduceIte, OfNat.ofNat]
  cases hc : decide (x < y) <;> rw [hc] at h
  · exact .iteF (hc ▸ .ltN ha hb) h
  · exact .iteT (hc ▸ .ltN ha hb) h

theorem flip {P env r c t e v0} {neg : Bool} {f : ParSpec.Sh → X → X → X} (h : Tests P env f c)
    (hv : Ev P env (bif (neg ^^ c) then t else e) v0) :
    Ev P env (if neg then f r e t else f r t e) v0 := by
  cases neg
  · exact h r t e v0 (by simpa using hv)
  · exact h r e t v0 (by cases c <;> simpa using hv)

theorem leaf_tests {P env neg nat cmp a b c} (h : Tests P env (fun r t e => iteX r nat cmp a b t e) c) :
    Tests P env (Leaf.mk neg nat cmp a b).ite (neg ^^ c) :=
  fun _ _ _ _ hv => flip h hv

theorem cmp_sound {P env a b} (c : Cmp) (t : CTy) (x y : t.ty.den) (ha : Ev P env a (enc t.ty x)) (hb : Ev P env b (enc t.ty y)) :
    Tests P env (cmpLeaf c t.isNat a b).ite (@decide (cmpT c t x y).p (cmpT c t x y).dec) := by
  have eq64 (x y : UInt64) : (x == y) = decide (x = y) := rfl
  have eq8 (x y : UInt8) : (x.toUInt64 == y.toUInt64) = decide (x = y) := by
    rw [eq64]; exact decide_eq_decide.2 UInt8.toUInt64_inj
  have lt8 (x y : UInt8) : decide (x.toUInt64 < y.toUInt64) = decide (x < y) :=
    decide_eq_decide.2 UInt8.toUInt64_lt
  have le64 (x y : UInt64) : (!decide (y < x)) = decide (x ≤ y) := by rw [← decide_not]; exact decide_eq_decide.2 UInt64.not_lt
  have le8 (x y : UInt8) : (!decide (y < x)) = decide (x ≤ y) := by rw [← decide_not]; exact decide_eq_decide.2 UInt8.not_lt
  have leN (x y : Nat) : (!decide (y < x)) = decide (x ≤ y) := by rw [← decide_not]; exact decide_eq_decide.2 Nat.not_lt
  have eqN (x y : Nat) : (x == y) = decide (x = y) := by rw [Bool.eq_iff_iff]; simp
  have wrap {neg nat cmp a b s d} (h : Tests P env (fun r t e => iteX r nat cmp a b t e) s) (hd : (neg ^^ s) = d) :
      Tests P env (Leaf.mk neg nat cmp a b).ite d := hd ▸ leaf_tests h
  cases t <;> cases c <;> dsimp only [cmpLeaf, CTy.isNat, cmpT, Test.mk', CTy.ty, enc] at ha hb ⊢
  -- u64
  · exact wrap (s := decide (x < y)) (fun _ _ _ _ h => iteLt ha hb h) (Bool.false_xor _)
  · exact wrap (s := decide (y < x)) (fun _ _ _ _ h => iteLt hb ha h) (by rw [Bool.true_xor]; exact le64 x y)
  · exact wrap (s := decide (y < x)) (fun _ _ _ _ h => iteLt hb ha h) (Bool.false_xor _)
  · exact wrap (s := decide (x < y)) (fun _ _ _ _ h => iteLt ha hb h) (by rw [Bool.true_xor]; exact le64 y x)
  · exact wrap (s := x == y) (fun _ _ _ _ h => iteEq ha hb h) (by rw [Bool.false_xor, eq64]; exact decide_eq_decide.2 Iff.rfl)
  · exact wrap (s := x == y) (fun _ _ _ _ h => iteEq ha hb h) (by rw [Bool.true_xor, eq64]; exact (decide_not ..).symm)
  -- u8
  · exact wrap (s := decide (x.toUInt64 < y.toUInt64)) (fun _ _ _ _ h => iteLt ha hb h) (by rw [Bool.false_xor, lt8]; exact decide_eq_decide.2 Iff.rfl)
  · exact wrap (s := decide (y.toUInt64 < x.toUInt64)) (fun _ _ _ _ h => iteLt hb ha h) (by rw [Bool.true_xor, lt8]; exact le8 x y)
  · exact wrap (s := decide (y.toUInt64 < x.toUInt64)) (fun _ _ _ _ h => iteLt hb ha h) (by rw [Bool.false_xor, lt8]; rfl)
  · exact wrap (s := decide (x.toUInt64 < y.toUInt64)) (fun _ _ _ _ h => iteLt ha hb h) (by rw [Bool.true_xor, lt8]; exact le8 y x)
  · exact wrap (s := x.toUInt64 == y.toUInt64) (fun _ _ _ _ h => iteEq ha hb h) (by rw [Bool.false_xor, eq8]; exact decide_eq_decide.2 Iff.rfl)
  · exact wrap (s := x.toUInt64 == y.toUInt64) (fun _ _ _ _ h => iteEq ha hb h) (by rw [Bool.true_xor, eq8]; exact (decide_not ..).symm)
  -- nat
  · exact wrap (s := decide (x < y)) (fun _ _ _ _ h => iteLtN ha hb h) (Bool.false_xor _)
  · exact wrap (s := decide (y < x)) (fun _ _ _ _ h => iteLtN hb ha h) (by rw [Bool.true_xor]; exact leN x y)
  · exact wrap (s := decide (y < x)) (fun _ _ _ _ h => iteLtN hb ha h) (Bool.false_xor _)
  · exact wrap (s := decide (x < y)) (fun _ _ _ _ h => iteLtN ha hb h) (by rw [Bool.true_xor]; exact leN y x)
  · exact wrap (s := x == y) (fun _ _ _ _ h => iteEqN ha hb h) (by rw [Bool.false_xor, eqN]; exact decide_eq_decide.2 Iff.rfl)
  · exact wrap (s := x == y) (fun _ _ _ _ h => iteEqN ha hb h) (by rw [Bool.true_xor, eqN]; exact (decide_not ..).symm)

theorem ev_one {P env} : Ev P env one (.n 1) := .litN
theorem ev_zero {P env} : Ev P env zero (.n 0) := .litN

def num (b : Bool) : Nat := bif b then 1 else 0

theorem isOne_tests {P env neg n b} (h : Ev P env n (.n (num b))) : Tests P env (isOne neg n).ite (neg ^^ b) :=
  leaf_tests (c := b) fun _ _ _ _ hv => iteEqN h ev_one (by cases b <;> exact hv)

inductive All (P : Prog) (env : List V) : List Leaf → Bool → Prop
  | nil : All P env [] true
  | cons {l ls a b} : Tests P env l.ite a → All P env ls b → All P env (l :: ls) (a && b)

inductive Any (P : Prog) (env : List V) : List X → Bool → Prop
  | nil : Any P env [] false
  | cons {c cs a b} : Ev P env c (.n (num a)) → Any P env cs b → Any P env (c :: cs) (a || b)

theorem andVal_sound {P env ls b} (h : All P env ls b) : Ev P env (andVal ls) (.n (num b)) := by
  induction h with
  | nil => exact ev_one
  | @cons l ls a b hl _ ih =>
    refine hl .nt _ _ _ ?_
    cases a
    · exact ev_zero
    · exact ih

theorem orVal_sound {P env cs b} (h : Any P env cs b) : Ev P env (orVal cs) (.n (num b)) := by
  induction h with
  | nil => exact ev_zero
  | @cons c cs a b hc _ ih =>
    refine leaf_tests (neg := false) (c := a) (fun _ _ _ _ hv => iteEqN hc ev_one (by cases a <;> exact hv)) .nt _ _ _ ?_
    cases a
    · exact ih
    · exact ev_one

theorem All.append {P env xs ys a b} (hx : All P env xs a) (hy : All P env ys b) : All P env (xs ++ ys) (a && b) := by
  induction hx with
  | nil => simpa using hy
  | cons hl _ ih => rw [Bool.and_assoc]; exact .cons hl ih
theorem Any.append {P env xs ys a b} (hx : Any P env xs a) (hy : Any P env ys b) : Any P env (xs ++ ys) (a || b) := by
  induction hx with
  | nil => simpa using hy
  | cons hl _ ih => rw [Bool.or_assoc]; exact .cons hl ih
theorem All.one {P env l b} (h : Tests P env l.ite b) : All P env [l] b := by simpa using All.cons h .nil
theorem Any.one {P env c b} (h : Ev P env c (.n (num b))) : Any P env [c] b := by simpa using Any.cons h .nil

/-- all four views of a condition say `b` -/
structure CndOK (P : Prog) (env : List V) (c : Cnd) (b : Bool) : Prop where
  leaf : Tests P env c.leaf.ite b
  ands : All P env c.ands b
  ors : Any P env c.ors b

theorem CndOK.val {P env c b} (h : CndOK P env c b) : Ev P env c.val (.n (num b)) := by
  unfold Cnd.val; split
  · exact andVal_sound h.ands
  · exact orVal_sound h.ors
theorem CndOK.ite {P env c b} (h : CndOK P env c b) : Tests P env c.ite b := by
  intro r t e v0 hv
  unfold Cnd.ite; split
  · exact h.leaf r t e v0 hv
  · exact isOne_tests (neg := false) h.val r t e v0 (by simpa using hv)
theorem CndOK.single {P env plain l b} (h : Tests P env l.ite b) : CndOK P env (.single plain l) b :=
  ⟨h, .one h, .one (andVal_sound (.one h))⟩
theorem CndOK.mkAnd {P env xs ys a b} (hx : All P env xs a) (hy : All P env ys b) : CndOK P env (.mkAnd xs ys) (a && b) := by
  have hv := andVal_sound (hx.append hy)
  have hl : Tests P env (isOne false (andVal (xs ++ ys))).ite (a && b) := by
    have h := isOne_tests (neg := false) hv; rwa [Bool.false_xor] at h
  exact ⟨hl, hx.append hy, .one hv⟩
theorem CndOK.mkOr {P env xs ys a b} (hx : Any P env xs a) (hy : Any P env ys b) : CndOK P env (.mkOr xs ys) (a || b) := by
  have hv := orVal_sound (hx.append hy)
  have hl : Tests P env (isOne false (orVal (xs ++ ys))).ite (a || b) := by
    have h := isOne_tests (neg := false) hv; rwa [Bool.false_xor] at h
  exact ⟨hl, .one hl, hx.append hy⟩
theorem CndOK.mkNot {P env c b} (h : CndOK P env c b) : CndOK P env (.mkNot c none) (!b) := by
  have hl : Tests P env (isOne true c.val).ite (!b) := by
    have h := isOne_tests (neg := true) h.val; rwa [Bool.true_xor] at h
  exact .single hl

theorem pand {P env c d} (x y : Test) (hc : CndOK P env c (@decide x.p x.dec)) (hd : CndOK P env d (@decide y.p y.dec)) :
    CndOK P env (.mkAnd [c.leaf] d.ands) (@decide (x.p ∧ y.p) (@instDecidableAnd _ _ x.dec y.dec)) := by
  obtain ⟨p, dp⟩ := x
  obtain ⟨q, dq⟩ := y
  have := CndOK.mkAnd (.one hc.leaf) hd.ands
  rwa [← Bool.decide_and] at this

theorem por {P env c d} (x y : Test) (hc : CndOK P env c (@decide x.p x.dec)) (hd : CndOK P env d (@decide y.p y.dec)) :
    CndOK P env (.mkOr [andVal c.ands] d.ors) (@decide (x.p ∨ y.p) (@instDecidableOr _ _ x.dec y.dec)) := by
  obtain ⟨p, dp⟩ := x
  obtain ⟨q, dq⟩ := y
  have := CndOK.mkOr (.one (andVal_sound hc.ands)) hd.ors
  rwa [← Bool.decide_or] at this

/-! ## values of the operators -/

theorem bin_sound {P env a b x y} (o : Op) (ha : Ev P env a (.w x)) (hb : Ev P env b (.w y)) :
    Ev P env (bin64 o a b) (.w (o.den64 x y)) := by
  cases o <;> exact .bin rfl ha hb

theorem mask_eq (x : UInt64) : x &&& UInt64.ofNat 255 = x.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_and, show (UInt64.ofNat 255).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl
theorem mask_sound {P env a x} (ha : Ev P env a (.w x)) : Ev P env (mask a) (.w x.toUInt8.toUInt64) :=
  mask_eq x ▸ bin_sound .and ha .litU

theorem shift_amount (y : UInt8) : y.toUInt64 &&& UInt64.ofNat 7 = (y % 8).toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_and, show (UInt64.ofNat 7).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem bin8_sound {P env a b} {x y : UInt8} (o : Op) (ha : Ev P env a (.w x.toUInt64)) (hb : Ev P env b (.w y.toUInt64)) :
    Ev P env (bin8 o a b) (.w (o.den8 x y).toUInt64) := by
  have hs : Ev P env (bin64 .and b (ExprSpec.lit .uw 7)) (.w (y % 8).toUInt64) := by
    have h : Ev P env (bin64 .and b (ExprSpec.lit .uw 7)) (.w (y.toUInt64 &&& UInt64.ofNat 7)) := bin_sound .and hb .litU
    rwa [shift_amount] at h
  have down (z : UInt64) (w : UInt8) (h : z.toUInt8 = w) (hz : Ev P env (bin8 o a b) (.w z.toUInt8.toUInt64)) :
      Ev P env (bin8 o a b) (.w w.toUInt64) := by subst h; exact hz
  cases o
  case add => exact down (x.toUInt64 + y.toUInt64) _ (by simp [Op.den8]) (mask_sound (bin_sound .add ha hb))
  case sub => exact down (x.toUInt64 - y.toUInt64) _ (by simp [Op.den8]) (mask_sound (bin_sound .sub ha hb))
  case mul => exact down (x.toUInt64 * y.toUInt64) _ (by simp [Op.den8]) (mask_sound (bin_sound .mul ha hb))
  case shl =>
    exact down (x.toUInt64 <<< (y % 8).toUInt64) _ (by
      apply UInt8.toNat_inj.1
      have h : y.toNat % 8 % 64 = y.toNat % 8 := by omega
      simp [Op.den8, UInt8.toNat_shiftLeft, UInt64.toNat_shiftLeft, h]) (mask_sound (bin_sound .shl ha hs))
  case shr =>
    have h : x.toUInt64 >>> (y % 8).toUInt64 = (x >>> y).toUInt64 := by
      apply UInt64.toNat_inj.1
      have h : y.toNat % 8 % 64 = y.toNat % 8 := by omega
      simp [UInt8.toNat_shiftRight, UInt64.toNat_shiftRight, h]
    exact h ▸ bin_sound .shr ha hs
  case and => simpa [bin8, Op.den8, Op.den64] using bin_sound .and ha hb
  case or => simpa [bin8, Op.den8, Op.den64] using bin_sound .or ha hb
  case xor => simpa [bin8, Op.den8, Op.den64] using bin_sound .xor ha hb
  case div => simpa [bin8, Op.den8, Op.den64] using bin_sound .div ha hb
  case mod => simpa [bin8, Op.den8, Op.den64] using bin_sound .mod ha hb

theorem prim_sound (p : Prim) (e : Env p.ps) : prim p.name (encEnv p.ps e) = some (enc p.ret (p.den e)) := by
  cases p <;> rfl

/-! ## terms -/

/-- every earlier def means its function in `F` -/
def FOK (P : Prog) {Δ} (F : FEnv Δ) : Prop :=
  ∀ s (f : Mem Δ s), ∃ body b, P.lookup s.name = some body ∧ strip s.ps.length body = some b ∧
    ∀ e : Env s.ps, Ev P (encEnv _ (Env.rev s.ps (b := []) e PUnit.unit)) b (enc s.ret ((f.get F).app e))

/-- the counter of the enclosing loop step is `n` -/
def Fuel (R : Rec) (n : Nat) (env : List V) : Prop := R.base ≤ env.length ∧ env[env.length - R.base]? = some (.n n)
theorem Fuel.cons {R n env} (x : V) (h : Fuel R n env) : Fuel R n (x :: env) := by
  obtain ⟨h1, h2⟩ := h
  have e : (x :: env).length - R.base = (env.length - R.base) + 1 := by simp; omega
  exact ⟨by simp; omega, by rw [e]; exact h2⟩

/-- a recursive call means `r` -/
def SOK (P : Prog) (R : Rec) : (σ : Option Sig) → Self σ → List V → Prop
  | none, _, _ => True
  | some s, r, env => ∃ n, Fuel R n env ∧ ∀ (env : List V) (l : List X) (a : Env s.ps), Fuel R n env → EvL P env l (encEnv s.ps a) →
      Ev P env (apps (.c R.name []) (l.take R.j ++ .bv (env.length - R.base) :: l.drop R.j)) (enc s.ret (r a))

theorem SOK.cons {P R σ r env} (x : V) (h : SOK P R σ r env) : SOK P R σ r (x :: env) := by
  cases σ
  · trivial
  · obtain ⟨n, hf, h⟩ := h; exact ⟨n, hf.cons x, h⟩

mutual
theorem Tm.sound {P : Prog} {Δ} {F : FEnv Δ} (R : Rec) (hF : FOK P F) : {σ : Option Sig} → {Γ : Ctx} → {t : Ty} →
    (m : Tm Δ σ Γ t) → (r : Self σ) → (e : Env Γ) → SOK P R σ r (encEnv Γ e) → Ev P (encEnv Γ e) (m.x R) (enc t (m.den F r e))
  | _, _, _, .var i, _, e, _ => .bv (var_get i e)
  | _, _, _, .lit _, _, _, _ => .litU
  | _, _, _, .lit8 k h, _, _, _ => by
    have e : (UInt8.ofNat k).toUInt64 = UInt64.ofNat k := by
      apply UInt64.toNat_inj.1; simp; omega
    show Ev P _ (ExprSpec.lit .uw k) (.w (UInt8.ofNat k).toUInt64)
    rw [e]; exact .litU
  | _, _, _, .litN _, _, _, _ => .litN
  | _, _, _, .litB b, _, _, _ => by cases b <;> exact .litU
  | _, _, _, .bin o a b, r, e, h => by
    have den : (Tm.bin o a b).den F r e = o.den64 (a.den F r e) (b.den F r e) := by cases o <;> rfl
    rw [den]; exact bin_sound o (a.sound R hF r e h) (b.sound R hF r e h)
  | _, _, _, .bin8 o a b, r, e, h => by
    have den : (Tm.bin8 o a b).den F r e = o.den8 (a.den F r e) (b.den F r e) := by cases o <;> rfl
    rw [den]; exact bin8_sound o (a.sound R hF r e h) (b.sound R hF r e h)
  | _, _, _, .toU64 a, r, e, h => a.sound R hF r e h
  | _, _, _, .toU8 a, r, e, h => mask_sound (a.sound R hF r e h)
  | _, _, _, .pair a b, r, e, h => .mk (a.sound R hF r e h) (b.sound R hF r e h)
  | _, _, _, .letPair p b, r, e, h =>
    .cases (p.sound R hF r e h) (b.sound R hF r ((p.den F r e).2, (p.den F r e).1, e) ((h.cons _).cons _))
  | _, _, _, .letE v b, r, e, h => .lt (v.sound R hF r e h) (b.sound R hF r (v.den F r e, e) (h.cons _))
  | _, _, t, .ite c a b, r, e, h => by
    refine (PE.sound R hF c r e h).ite t.sh _ _ _ ?_
    have ha := a.sound R hF r e h
    have hb := b.sound R hF r e h
    simp only [Tm.den]
    generalize c.den F r e = d
    obtain ⟨p, dec⟩ := d
    cases dec
    · exact hb
    · exact ha
  | _, _, t, .matchLit i k a b, r, e, h => by
    have ha := a.sound R hF r e h
    have hb := b.sound R hF r e h
    have hi : Ev P (encEnv _ e) (.bv i.idx) (.w (i.get e)) := .bv (var_get i e)
    refine leaf_tests (neg := false) (c := decide (i.get e = UInt64.ofNat k)) (nat := false) (cmp := 1)
      (a := ExprSpec.lit .uw k) (b := .bv i.idx) (fun _ _ _ _ hv => iteEq .litU hi ?_) t.sh _ _ _ ?_
    · have c : (UInt64.ofNat k == i.get e) = decide (i.get e = UInt64.ofNat k) := by
        rw [show (UInt64.ofNat k == i.get e) = decide (UInt64.ofNat k = i.get e) from rfl]
        exact decide_eq_decide.2 eq_comm
      rw [c]; exact hv
    · have den : (Tm.matchLit i k a b).den F r e = if i.get e = (OfNat.ofNat k : UInt64) then a.den F r e else b.den F r e := rfl
      rw [den, Bool.false_xor]
      by_cases hk : i.get e = (OfNat.ofNat k : UInt64)
      · have hk' : i.get e = UInt64.ofNat k := hk
        rw [if_pos hk, decide_eq_true hk']; exact ha
      · have hk' : ¬ i.get e = UInt64.ofNat k := hk
        rw [if_neg hk, decide_eq_false hk']; exact hb
  | _, _, _, @Tm.call _ _ _ s f as, r, e, h => by
    obtain ⟨body, b, hl, hs, hb⟩ := hF s f
    refine .call (Args.sound R hF as r e h) hl (by rw [encEnv_length]; exact hs) ?_
    have eq : encEnv _ (Env.rev s.ps (b := []) (as.den F r e) PUnit.unit) = (encEnv s.ps (as.den F r e)).reverse :=
      encEnv_rev s.ps (b := []) _ _
    have := hb (as.den F r e)
    rwa [eq] at this
  | _, _, _, @Tm.self _ _ s as, r, e, h => by
    obtain ⟨n, hf, hr⟩ := h
    have := hr _ _ (as.den F r e) hf (Args.sound R hF as r e ⟨n, hf, hr⟩)
    rw [encEnv_length] at this
    exact this
  | _, _, _, .prim p as, r, e, h => .prim (Args.sound R hF as r e h) (prim_sound p _)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .bnew, _, _, _ => .prim (as := []) .nil rfl
theorem Args.sound {P : Prog} {Δ} {F : FEnv Δ} (R : Rec) (hF : FOK P F) : {σ : Option Sig} → {Γ ts : Ctx} →
    (as : Args Δ σ Γ ts) → (r : Self σ) → (e : Env Γ) → SOK P R σ r (encEnv Γ e) →
    EvL P (encEnv Γ e) (as.x R) (encEnv ts (as.den F r e))
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .cons a as, r, e, h => .cons (a.sound R hF r e h) (Args.sound R hF as r e h)
theorem PE.sound {P : Prog} {Δ} {F : FEnv Δ} (R : Rec) (hF : FOK P F) : {σ : Option Sig} → {Γ : Ctx} →
    (c : PE Δ σ Γ) → (r : Self σ) → (e : Env Γ) → SOK P R σ r (encEnv Γ e) →
    CndOK P (encEnv Γ e) (c.cnd R) (@decide (c.den F r e).p (c.den F r e).dec)
  | _, _, .cmp c t a b, r, e, h => .single (cmp_sound c t _ _ (a.sound R hF r e h) (b.sound R hF r e h))
  | _, _, .and a b, r, e, h => pand _ _ (PE.sound R hF a r e h) (PE.sound R hF b r e h)
  | _, _, .or a b, r, e, h => por _ _ (PE.sound R hF a r e h) (PE.sound R hF b r e h)
  | _, _, .not a, r, e, h => by
    have := (PE.sound R hF a r e h).mkNot
    simp only [PE.den, PE.cnd, decide_not]
    exact this
  | _, _, .tru b, r, e, h => by
    have := BE.sound R hF b r e h
    simp only [PE.den, PE.cnd, Test.mk', Bool.decide_eq_true]
    exact this
theorem BE.sound {P : Prog} {Δ} {F : FEnv Δ} (R : Rec) (hF : FOK P F) : {σ : Option Sig} → {Γ : Ctx} →
    (c : BE Δ σ Γ) → (r : Self σ) → (e : Env Γ) → SOK P R σ r (encEnv Γ e) → CndOK P (encEnv Γ e) (c.cnd R) (c.den F r e)
  | _, _, .eq t a b, r, e, h => by
    have := cmp_sound .eq t _ _ (a.sound R hF r e h) (b.sound R hF r e h)
    refine .single ?_
    cases t <;> simp only [cmpLeaf, cmpT, Test.mk', BE.den, beqT] at this ⊢ <;> exact this
  | _, _, .ne t a b, r, e, h => by
    have := cmp_sound .ne t _ _ (a.sound R hF r e h) (b.sound R hF r e h)
    refine .single ?_
    cases t <;> simp only [cmpLeaf, cmpT, Test.mk', BE.den, bneT, ne_eq, decide_not] at this ⊢ <;> exact this
  | _, _, .and a b, r, e, h => by
    exact .mkAnd (BE.sound R hF a r e h).ands (.one (BE.sound R hF b r e h).leaf)
  | _, _, .or a b, r, e, h => by
    exact .mkOr (BE.sound R hF a r e h).ors (.one (andVal_sound (BE.sound R hF b r e h).ands))
  | _, _, .not a, r, e, h => (BE.sound R hF a r e h).mkNot
  | _, _, .dec p, r, e, h => PE.sound R hF p r e h
  | _, _, .var b, r, e, h => by
    have hb := b.sound R hF r e h
    refine .single (?_ : Tests P _ (Leaf.mk false false 1 (b.x R) (ExprSpec.lit .uw 1)).ite (b.den F r e))
    refine fun rt t f v0 hv => leaf_tests (neg := false) (c := b.den F r e) (fun _ _ _ _ hv => iteEq hb .litU ?_) rt t f v0 ?_
    · revert hv; generalize b.den F r e = w
      cases w <;> exact id
    · rw [Bool.false_xor]; exact hv
end

/-! ## defs -/

theorem strip_lamX : (ps : List ParSpec.Ps) → (b : X) → strip ps.length (lamX ps b) = some b
  | [], _ => rfl
  | _ :: ps, b => strip_lamX ps b

theorem Def.sound {P : Prog} {Δ s} {F : FEnv Δ} (d : Def Δ s) (hF : FOK P F) (hl : P.lookup s.name = some d.value) :
    ∃ b, strip s.ps.length d.value = some b ∧
      ∀ e : Env s.ps, Ev P (encEnv _ (Env.rev s.ps (b := []) e PUnit.unit)) b (enc s.ret (d.den F e)) := by
  cases d with
  | @plain name ps ret body =>
    refine ⟨body.x ⟨"", 0, 0⟩, ?_, fun e => body.sound _ hF PUnit.unit _ trivial⟩
    have := strip_lamX (ps.map fun t => .sh t.sh) (body.x ⟨"", 0, 0⟩)
    rwa [List.length_map] at this
  | @loop name pre post ret z st =>
    let ps := pre ++ .nat :: post
    let R : Rec := ⟨name, pre.length, ps.length + 1⟩
    let body := apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) ret.x, .bv (ps.length - 1 - pre.length), z.x R, .lam (.c "Nat" []) (st.x R)]
    have hs : strip ps.length (Def.loop z st).value = some body := by
      have := strip_lamX (ps.map fun t => .sh t.sh) body
      rwa [List.length_map] at this
    let env (n : Nat) (a : Env pre) (b : Env post) := Env.rev ps (b := []) (Env.app pre a (b := .nat :: post) (n, b)) PUnit.unit
    have henv (n a b) : encEnv _ (env n a b) = (encEnv pre a ++ .n n :: encEnv post b).reverse := by
      have h : encEnv _ (env n a b) = (encEnv _ (Env.app pre a (b := .nat :: post) (n, b))).reverse :=
        encEnv_rev ps (b := []) _ _
      exact h.trans (congrArg List.reverse (encEnv_app pre (b := .nat :: post) a (n, b)))
    have hlen (n a b) : (encEnv _ (env n a b)).length = ps.length := by
      simp [henv, ps, encEnv_length]; omega
    have hk (n a b) : Ev P (encEnv _ (env n a b)) (.bv (ps.length - 1 - pre.length)) (.n n) := by
      refine .bv ?_
      have : ps.length - 1 - pre.length = post.length := by simp [ps]
      rw [this, henv, List.reverse_append, List.reverse_cons, List.append_assoc]
      rw [List.getElem?_append_right (by simp [encEnv_length])]
      simp [encEnv_length]
    have main : ∀ n a b, Ev P (encEnv _ (env n a b)) body (enc ret (loopDen F z st n a b)) := by
      intro n
      induction n with
      | zero => exact fun a b => .natZ (hk 0 a b) (z.sound R hF PUnit.unit _ trivial)
      | succ n ih =>
        intro a b
        refine .natS (hk (n + 1) a b) ?_
        refine st.sound R hF _ (n, env (n + 1) a b) ⟨n, ?_, ?_⟩
        · refine ⟨show ps.length + 1 ≤ (encEnv _ (env (n + 1) a b)).length + 1 by rw [hlen]; exact Nat.le_refl _, ?_⟩
          have : (encEnv _ (show Env (.nat :: ps.reverseAux []) from (n, env (n + 1) a b))).length - R.base = 0 := by
            show (encEnv _ (env (n + 1) a b)).length + 1 - (ps.length + 1) = 0
            rw [hlen]; omega
          rw [this]; rfl
        · intro venv l args hf hargs
          have split : encEnv _ args = encEnv pre (Env.split pre args).1 ++ encEnv post (Env.split pre args).2 := by
            rw [← encEnv_app, app_split]
          refine .call (vs := encEnv pre (Env.split pre args).1 ++ .n n :: encEnv post (Env.split pre args).2) ?_ hl
            (b := body) ?_ ?_
          · have ins : ∀ (l : List X) (vs ws : List V), EvL P venv l (vs ++ ws) →
                EvL P venv (l.take vs.length ++ .bv (venv.length - R.base) :: l.drop vs.length) (vs ++ .n n :: ws) := by
              intro l vs ws
              induction vs generalizing l with
              | nil => exact fun h => .cons (.bv hf.2) h
              | cons v0 vs ih =>
                intro h
                cases h with
                | cons h1 h2 => exact .cons h1 (ih _ h2)
            have h := ins l _ _ (split ▸ hargs)
            rwa [encEnv_length] at h
          · have : (encEnv pre (Env.split pre args).1 ++ .n n :: encEnv post (Env.split pre args).2).length = ps.length := by
              simp [ps, encEnv_length]
            rw [this]; exact hs
          · rw [← henv]; exact ih _ _
    refine ⟨body, hs, fun e => ?_⟩
    have := main (Env.split pre e).2.1 (Env.split pre e).1 (Env.split pre e).2.2
    have he : env (Env.split pre e).2.1 (Env.split pre e).1 (Env.split pre e).2.2 = Env.rev ps (b := []) e PUnit.unit := by
      show Env.rev ps (b := []) (Env.app pre _ (b := .nat :: post) (Env.split pre e).2) PUnit.unit = _
      rw [app_split]
    rw [he] at this
    exact this

/-- a loop is the function `f` if the clause `0` of `f` is `zero`, and the clause `n + 1` of `f` is `step` with the recursive
call read as `f` itself.  (The induction on the counter, done once.) -/
theorem loop_ok {Δ name pre post ret} (F : FEnv Δ)
    (zero : Tm Δ none ((pre ++ .nat :: post).reverseAux []) ret)
    (step : Tm Δ (some ⟨name, pre ++ post, ret⟩) (.nat :: (pre ++ .nat :: post).reverseAux []) ret)
    (f : Fn (pre ++ .nat :: post) ret)
    (h0 : ∀ a b, zero.den F PUnit.unit (Env.rev _ (b := []) (Env.app pre a (b := .nat :: post) ((0 : Nat), b)) PUnit.unit) =
      f.app (Env.app pre a (b := .nat :: post) ((0 : Nat), b)))
    (h1 : ∀ n a b, step.den F (fun e => f.app (Env.app pre (Env.split pre e).1 (b := .nat :: post) (n, (Env.split pre e).2)))
        (n, Env.rev _ (b := []) (Env.app pre a (b := .nat :: post) (n + 1, b)) PUnit.unit) =
      f.app (Env.app pre a (b := .nat :: post) (n + 1, b))) :
    (Def.loop (name := name) zero step).fn F = f := by
  have main : ∀ n a b, loopDen F zero step n a b = f.app (Env.app pre a (b := .nat :: post) (n, b)) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro a b
      refine .trans ?_ (h1 n a b)
      show step.den F _ _ = step.den F _ _
      congr 1
      funext e
      exact ih _ _
  have den : (Def.loop (name := name) zero step).den F = f.app := by
    funext e
    show loopDen F zero step _ _ _ = _
    rw [main]
    exact congrArg f.app (app_split pre e)
  unfold Def.fn
  rw [den]
  exact curry_app f
where
  curry_app {ps : Ctx} {r : Ty} (f : Fn ps r) : Fn.curry f.app = f := by
    induction ps with
    | nil => rfl
    | cons t ps ih => exact funext fun v0 => ih (f v0)

/-- a def without recursion is `f` if its body is `f` on all arguments -/
theorem plain_ok {Δ s} (d : Def Δ s) (F : FEnv Δ) (f : Fn s.ps s.ret) (h : ∀ e, d.den F e = f.app e) : d.fn F = f := by
  unfold Def.fn
  rw [funext h]
  exact loop_ok.curry_app f

/-- **THE THEOREM** -/
theorem Program.sound {P : Prog} : {Δ : List Sig} → (p : Program Δ) → (F : FEnv Δ) → p.Holds F →
    (∀ d ∈ p.table, P.lookup d.1 = some d.2.2) → FOK P F
  | _, .nil, _, _, _ => fun _ f => nomatch f
  | _, @Program.snoc Δ s p d, F, h, hP => by
    have hF : FOK P F.2 := p.sound F.2 h.1 fun x hx => hP x (List.mem_append_left _ hx)
    have hl : P.lookup s.name = some d.value := hP d.entry (List.mem_append_right _ (List.mem_singleton.2 rfl))
    intro s' f
    cases f with
    | z =>
      obtain ⟨b, hs, hb⟩ := d.sound hF hl
      refine ⟨d.value, b, hl, hs, fun e => ?_⟩
      have eq : ((Mem.z : Mem (s :: Δ) s).get F).app e = d.den F.2 e := by
        show F.1.app e = _
        rw [← h.2]; exact app_curry _ _
      rw [eq]; exact hb e
    | s f => exact hF _ f

theorem lookup_nodup : (o : List (String × X × X)) → (o.map (·.1)).Nodup → ∀ d ∈ o, (progOf o).lookup d.1 = some d.2.2
  | d0 :: o, h, d, hd => by
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [progOf]
    · have ne : (d.1 == d0.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro e; exact h.1 (e ▸ List.mem_map_of_mem hd)
      have := lookup_nodup o h.2 d hd
      simp only [progOf, List.map_cons, List.lookup_cons, ne] at this ⊢
      exact this

/-- the program: the defs `p` before `m`, and `m` itself, which is compared only on inputs of fewer than 2^64 bytes
(a list is walked with a `UInt64` index) -/
abbrev mSig : Sig := ⟨"m", [.bytes], .bytes⟩

theorem correct {Δ} (p : Program Δ) (d : Def Δ mSig) (F : FEnv Δ) (f : List UInt8 → List UInt8) (src : List UInt8)
    (holds : p.Holds F) (main : ∀ input : List UInt8, input.length < 2 ^ 64 → d.den F (input, PUnit.unit) = f input)
    (names : ((p.snoc d).table.map (·.1)).Nodup) (read : emitXs src = .ok (p.snoc d).table) : Trial.CodeComputes src f := by
  have look := lookup_nodup _ names
  have hF : FOK (progOf (p.snoc d).table) F := p.sound F holds fun x hx => look x (List.mem_append_left _ hx)
  have hl : (progOf (p.snoc d).table).lookup "m" = some d.value :=
    look d.entry (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have ev (input : List UInt8) (h : input.length < 2 ^ 64) : Ev (progOf (p.snoc d).table) [.l input] mainX (.l (f input)) := by
    obtain ⟨b, hs, hb⟩ := d.sound hF hl
    have := hb (input, PUnit.unit)
    rw [main input h] at this
    exact .call (as := [.bv 0]) (.cons (.bv rfl) .nil) hl hs this
  intro machine compile H compiled input s call hr
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hr.2.2.1.inputSmall (by decide)
  exact entrySrc H read hr.1 hin hr.2.1 (ev input hin) hr.2.2.1 hr.2.2.2.2 hr.2.2.2.1

end Rfl

namespace Rfl
/-- the fixed recipe where `rfl` is not enough: unfold both sides, split every test, simplify -/
syntax "rfl_recipe" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| rfl_recipe [$ids,*]) => do
    let ids : Array (Lean.TSyntax `ident) := ids.getElems
    `(tactic| (
      try intro x _h
      try repeat (refine funext fun _ => ?_)
      try simp only [Def.fn, Def.den, Fn.curry, Fn.app, Env.rev, Env.app, Env.split, Tm.den, Args.den, PE.den, BE.den, cmpT, beqT, bneT, Test.mk', Prim.den, Var.get, Mem.get, Op.den64, Op.den8, $[$ids:ident],*]
      repeat' split
      all_goals (first | rfl | (simp_all (config := { decide := false }) [Def.fn, Def.den, Fn.curry, Fn.app, Env.rev, Env.app, Env.split, Tm.den, Args.den, PE.den, BE.den, cmpT, beqT, bneT, Test.mk', Prim.den, Var.get, Mem.get, Op.den64, Op.den8, $[$ids:ident],*]; done) | (simp_all; (try split) <;> (first | rfl | omega | simp_all)))))
end Rfl
