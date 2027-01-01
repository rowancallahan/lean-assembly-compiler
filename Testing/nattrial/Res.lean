/- NAT-TRIAL: the per-program relation. `PEv P env x v`: whatever value a run below the capacity has for `x` (`Cap.Ev`), it is `v`.
The rules have the names and argument order of `Ev`'s constructors, so ProofGen's proofs carry over. Proofs follow Nano/Expr/EvDet.lean.
Nothing here is trusted: `RightOrStops` / `CodeComputes` (NatLemmas) do not mention these relations. -/
import CapEv
import Nano.Expr.EvSem
namespace ExprSpec
open NanoMain

def PEv (P : Prog) (env : List V) (x : X) (v : V) : Prop := NamesOK P → ∀ r, Cap.Ev P env x r → r = v
def PEvB (P : Prog) (env : List V) (x : X) (q : Bool) : Prop := NamesOK P → ∀ r, Cap.EvB P env x r → r = q
def PEvL (P : Prog) (env : List V) (as : List X) (vs : List V) : Prop := NamesOK P → ∀ ws, Cap.EvL P env as ws → ws = vs
/-- no run below the capacity has a value for `x` -/
def NoEv (P : Prog) (env : List V) (x : X) : Prop := NamesOK P → ∀ r, ¬ Cap.Ev P env x r

theorem NoEv.any {P env x v} (h : NoEv P env x) : PEv P env x v := fun hP r hr => absurd hr (h hP r)

variable {P : Prog}

theorem PEv.bv {env i v} (h : env[i]? = some v) : PEv P env (.bv i) v := by
  intro hP r h2; generalize e : X.bv i = y at h2
  cases h2 <;> (try spk)
  · cases e; rename_i h2; rw [h] at h2; cases h2; rfl

theorem PEv.lt {env nd t v b a r} (ha : PEv P env v a) (hb : PEv P (a :: env) b r) : PEv P env (.lt nd t v b) r := by
  intro hP r h2; generalize e : X.lt nd t v b = y at h2
  cases h2 <;> (try spk)
  · cases e; rename_i ha' hb'; cases ha hP _ ha'; exact hb hP _ hb'

/-- a `let` whose value no run below the capacity has: anything may be said of the rest -/
theorem NoEv.lt {env nd t v b} (ha : NoEv P env v) : NoEv P env (.lt nd t v b) := by
  intro hP r h2; generalize e : X.lt nd t v b = y at h2
  cases h2 <;> (try spk)
  · cases e; rename_i ha' hb'; exact ha hP _ ha'

theorem PEv.litU {env ls k i} : PEv P env (apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (.w (UInt64.ofNat k)) := by
  intro hP r h2; generalize e : apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  · obtain ⟨-, -, e⟩ := capps_eq e; cases e; rfl

theorem PEv.litN {env ls k i} : PEv P env (apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i]) (.n k) := by
  intro hP r h2; generalize e : apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  · obtain ⟨-, -, e⟩ := capps_eq e; cases e; rfl

/-- the values of an operator's term -/
theorem bin_inv {env n ls t1 t2 t3 i a b r} (hP : NamesOK P) (hn : n ∈ binNames)
    (h2 : Cap.Ev P env (apps (.c n ls) [t1, t2, t3, i, a, b]) r) :
    (∃ x y z, (Cap.Ev P env a (.w x)) ∧ (Cap.Ev P env b (.w y)) ∧ (binV n x y = some z) ∧ (r = .w z)) ∨
    (∃ x y z, (Cap.Ev P env a (.n x)) ∧ (Cap.Ev P env b (.n y)) ∧ (binNV n x y = some z) ∧ (r = .n z)) := by
  generalize e : apps (.c n ls) [t1, t2, t3, i, a, b] = y at h2
  cases h2 <;> (try spk)
  all_goals first
    | (have hn' := (capps_eq e).1; subst hn'; exact (bin_prim hn (prim_name (by assumption))).elim)
    | (have hn' := (capps_eq e).1; subst hn'; exact (not_def hP (by assumption) (binNames_frag hn)).elim)
    | (rename_i hz' ha' hb'
       obtain ⟨hn, -, e2⟩ := capps_eq e; subst hn; simp only [List.cons.injEq, and_true] at e2
       obtain ⟨-, -, -, -, rfl, rfl⟩ := e2
       first | exact .inl ⟨_, _, _, ha', hb', hz', rfl⟩ | exact .inr ⟨_, _, _, ha', hb', hz', rfl⟩)
    | (have hn' := (capps_eq e).1; subst hn'; exact absurd hn (by decide))

/-- the general rule for an operator: from what the operands' values are, words or `Nat`s -/
theorem PEv.bin' {env n ls t1 t2 t3 i a b r} (hn : n ∈ binNames)
    (h : NamesOK P → ∀ x y z, Cap.Ev P env a (.w x) → Cap.Ev P env b (.w y) → binV n x y = some z → V.w z = r)
    (h' : NamesOK P → ∀ x y z, Cap.Ev P env a (.n x) → Cap.Ev P env b (.n y) → binNV n x y = some z → V.n z = r) :
    PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) r := fun hP r' h2 => by
  rcases bin_inv hP hn h2 with ⟨x, y, z, ha, hb, hz, rfl⟩ | ⟨x, y, z, ha, hb, hz, rfl⟩
  · exact h hP x y z ha hb hz
  · exact h' hP x y z ha hb hz

theorem PEv.bin {env n ls t1 t2 t3 i a b x y z} (hz : binV n x y = some z) (ha : PEv P env a (.w x)) (hb : PEv P env b (.w y)) :
    PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.w z) :=
  .bin' (binV_name hz) (fun hP _ _ _ ha' hb' hz' => by
    cases ha hP _ ha'; cases hb hP _ hb'; rw [hz] at hz'; cases hz'; rfl) fun hP _ _ _ ha' _ _ => by cases ha hP _ ha'

/-- the same between two `Nat`s -/
theorem PEv.binN {env n ls t1 t2 t3 i a b x y z} (hz : binNV n x y = some z) (ha : PEv P env a (.n x)) (hb : PEv P env b (.n y)) :
    PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.n z) :=
  .bin' (binNV_name hz) (fun hP _ _ _ ha' _ _ => by cases ha hP _ ha') fun hP _ _ _ ha' hb' hz' => by
    cases ha hP _ ha'; cases hb hP _ hb'; rw [hz] at hz'; cases hz'; rfl

/-- `if`: from what each arm's value is -/
theorem PEv.ite' {env ls T c d t e r} (h1 : NamesOK P → Cap.EvB P env c true → PEv P env t r) (h2 : NamesOK P → Cap.EvB P env c false → PEv P env e r) :
    PEv P env (apps (.c "ite" ls) [T, c, d, t, e]) r := by
  intro hP r h3; generalize e' : apps (.c "ite" ls) [T, c, d, t, e] = y at h3
  cases h3 <;> (try spk) <;> (try pc)
  all_goals
    rename_i hc' ht'
    obtain ⟨-, -, e2⟩ := capps_eq e'; simp only [List.cons.injEq, and_true] at e2
    obtain ⟨-, rfl, -, rfl, rfl⟩ := e2
    first | exact h1 hP hc' hP _ ht' | exact h2 hP hc' hP _ ht'

theorem PEv.iteT {env ls T c d t e r} (hc : PEvB P env c true) (ht : PEv P env t r) : PEv P env (apps (.c "ite" ls) [T, c, d, t, e]) r :=
  .ite' (fun _ _ => ht) fun hP h => absurd (hc hP _ h) (by decide)
theorem PEv.iteF {env ls T c d t e r} (hc : PEvB P env c false) (he : PEv P env e r) : PEv P env (apps (.c "ite" ls) [T, c, d, t, e]) r :=
  .ite' (fun hP h => absurd (hc hP _ h) (by decide)) fun _ _ => he

theorem PEv.mk {env ls A B a b x y} (ha : PEv P env a x) (hb : PEv P env b y) : PEv P env (apps (.c "Prod.mk" ls) [A, B, a, b]) (.p x y) := by
  intro hP r h2; generalize e : apps (.c "Prod.mk" ls) [A, B, a, b] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  rename_i ha' hb'
  obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
  obtain ⟨-, -, rfl, rfl⟩ := e2
  rw [ha hP _ ha', hb hP _ hb']

theorem PEv.cases {env ls A B M v T1 T2 body x y r} (hv : PEv P env v (.p x y)) (hb : PEv P (y :: x :: env) body r) :
    PEv P env (apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)]) r := by
  intro hP r h2; generalize e : apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  rename_i hv' hb'
  obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
  obtain ⟨-, -, -, rfl, -, -, rfl⟩ := e2
  have h := hv hP _ hv'; simp only [V.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  exact hb hP _ hb'

theorem PEv.natZ {env ls M d z T s r} (hd : PEv P env d (.n 0)) (hz : PEv P env z r) :
    PEv P env (apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r := by
  intro hP r h2; generalize e : apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  all_goals
    rename_i hd' hz'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
    obtain ⟨-, rfl, rfl, -, -⟩ := e2
    first | exact hz hP _ hz' | cases hd hP _ hd'

theorem PEv.natS {env ls M d z T s k r} (hd : PEv P env d (.n (k + 1))) (hs : PEv P (.n k :: env) s r) :
    PEv P env (apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r := by
  intro hP r h2; generalize e : apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  all_goals
    rename_i hd' hs'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
    obtain ⟨-, rfl, -, -, rfl⟩ := e2
    first
      | (have h := hd hP _ hd'; simp only [V.n.injEq, Nat.add_right_cancel_iff] at h; subst h; exact hs hP _ hs')
      | cases hd hP _ hd'

theorem PEv.nil {env ls T} : PEv P env (.app (.c "List.nil" ls) T) (.l []) := by
  intro hP r h2; generalize e : X.app (.c "List.nil" ls) T = y at h2
  cases h2 <;> (try spk)
  all_goals first
    | rfl
    | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
       exact absurd (prim_name (by assumption)) (by simp [primNames]))
    | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
       exact (not_def hP (by assumption) (by simp [fragNames, binNames, primNames])).elim)

/-- the general rule for a prim -/
theorem PEv.prim' {env n as r} (hn : n ∈ primNames)
    (h : NamesOK P → ∀ vs z, Cap.EvL P env as vs → ExprSpec.prim n vs = some z → Cap.PrimCap n vs → z = r) : PEv P env (apps (.c n []) as) r := by
  intro hP r h2; generalize e : apps (.c n []) as = y at h2
  cases h2 <;> (try spk)
  case prim hc' hs' hp' =>
    obtain ⟨hn, -, rfl⟩ := capps_eq e; subst hn
    exact h hP _ _ hs' hp' hc'
  all_goals first
    | (have hn' := (capps_eq e).1; subst hn'
       exact (not_def hP (by assumption) (primNames_frag hn)).elim)
    | (have hn' := (capps_eq e).1; subst hn'
       exact (bin_prim (by first | exact binV_name (by assumption) | exact binNV_name (by assumption)) hn).elim)
    | (have hn' := (capps_eq e).1; subst hn'; exact absurd hn (by simp [primNames]))
    | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn', -⟩, -⟩ := h; subst hn'
       exact absurd hn (by simp [primNames]))

theorem Cap.PrimCap.len_lt {n : String} {x : List UInt8} (h : Cap.PrimCap n [.l x]) (hn : n = "len") : x.length < 2 ^ 64 := by
  generalize e : [V.l x] = vs at h
  cases h with
  | push h => cases e
  | len h => cases e; exact h
  | put h => cases e
  | no _ _ h => exact absurd hn h
theorem Cap.PrimCap.push_lt {n : String} {l : List UInt64} {v : V} (h : Cap.PrimCap n [.b l, v]) (hn : n = "bpush") : l.length < κC := by
  generalize e : [V.b l, v] = vs at h
  cases h with
  | push h => cases e; exact h
  | len h => cases e
  | put h => cases e
  | no h => exact absurd hn h

theorem Cap.PrimCap.put_lt {n : String} {l : List UInt8} {v : V} (h : Cap.PrimCap n [.l l, v]) (hn : n = "put") : l.length < κC := by
  generalize e : [V.l l, v] = vs at h
  cases h with
  | push h => cases e
  | len h => cases e
  | put h => cases e; exact h
  | no _ h => exact absurd hn h

theorem PEv.prim {env n as vs r} (hs : PEvL P env as vs) (hp : ExprSpec.prim n vs = some r) : PEv P env (apps (.c n []) as) r :=
  .prim' (prim_name hp) fun hP _ _ hs' hp' _ => by cases hs hP _ hs'; rw [hp] at hp'; cases hp'; rfl

/-- the general rule for a def -/
theorem PEv.call' {env n as body r} (hl : P.lookup n = some body)
    (h : NamesOK P → ∀ vs b z, Cap.EvL P env as vs → strip vs.length body = some b → Cap.Ev P vs.reverse b z → z = r) : PEv P env (apps (.c n []) as) r := by
  intro hP r h2; generalize e : apps (.c n []) as = y at h2
  cases h2 <;> (try spk)
  case call hl' hst' hs' hb' =>
    obtain ⟨hn, -, rfl⟩ := capps_eq e; subst hn
    rw [hl] at hl'; cases hl'
    exact h hP _ _ _ hs' hst' hb'
  all_goals first
    | (have hn := (capps_eq e).1; subst hn
       exact (not_def hP hl (primNames_frag (prim_name (by assumption)))).elim)
    | (have hn := (capps_eq e).1; subst hn
       exact (not_def hP hl (binNames_frag (by first | exact binV_name (by assumption) | exact binNV_name (by assumption)))).elim)
    | (have hn := (capps_eq e).1; subst hn
       exact (not_def hP hl (by simp [fragNames, binNames, primNames])).elim)
    | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
       exact (not_def hP hl (by simp [fragNames, binNames, primNames])).elim)

theorem PEv.call {env n as vs body b r} (hs : PEvL P env as vs) (hl : P.lookup n = some body) (hst : strip vs.length body = some b)
    (hb : PEv P vs.reverse b r) : PEv P env (apps (.c n []) as) r :=
  .call' hl fun hP _ _ _ hs' hst' hb' => by
    cases hs hP _ hs'; rw [hst] at hst'; cases hst'; exact hb hP _ hb'

theorem NoEv.call {env n as vs body b} (hs : PEvL P env as vs) (hl : P.lookup n = some body) (hst : strip vs.length body = some b)
    (hb : NoEv P vs.reverse b) : NoEv P env (apps (.c n []) as) := fun hP r hr => by
  -- two different values, one argument: `PEv` for all targets
  have h (t : V) : r = t := PEv.call (r := t) hs hl hst hb.any hP r hr
  have := (h (.w 0)).symm.trans (h (.n 0)); cases this

/-! ### tests -/
theorem PEvB.eq' {env ls ls' B T I a b tr q}
    (h : NamesOK P → ∀ x y, Cap.Ev P env a (.w x) → Cap.Ev P env b (.w y) → (x == y) = q)
    (h' : NamesOK P → ∀ x y, Cap.Ev P env a (.n x) → Cap.Ev P env b (.n y) → (x == y) = q) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) q := by
  intro hP r h2; generalize e : apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr] = y at h2
  cases h2 <;> (try spk)
  all_goals
    rename_i ha' hb'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
    obtain ⟨-, e3, -⟩ := e2
    obtain ⟨-, -, e4⟩ := capps_eq e3; simp only [List.cons.injEq, and_true] at e4
    obtain ⟨-, -, rfl, rfl⟩ := e4
    first | exact h hP _ _ ha' hb' | exact h' hP _ _ ha' hb'

theorem PEvB.lt' {env ls T I a b q}
    (h : NamesOK P → ∀ x y, Cap.Ev P env a (.w x) → Cap.Ev P env b (.w y) → decide (x < y) = q)
    (h' : NamesOK P → ∀ x y, Cap.Ev P env a (.n x) → Cap.Ev P env b (.n y) → decide (x < y) = q) :
    PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) q := by
  intro hP r h2; generalize e : apps (.c "LT.lt" ls) [T, I, a, b] = y at h2
  cases h2 <;> (try spk)
  all_goals
    rename_i ha' hb'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
    obtain ⟨-, -, rfl, rfl⟩ := e2
    first | exact h hP _ _ ha' hb' | exact h' hP _ _ ha' hb'

theorem PEvB.eq {env ls ls' B T I a b tr x y} (ha : PEv P env a (.w x)) (hb : PEv P env b (.w y)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y) :=
  .eq' (fun hP _ _ ha' hb' => by cases ha hP _ ha'; cases hb hP _ hb'; rfl) fun hP _ _ ha' _ => by cases ha hP _ ha'
theorem PEvB.lt {env ls T I a b x y} (ha : PEv P env a (.w x)) (hb : PEv P env b (.w y)) :
    PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) (decide (x < y)) :=
  .lt' (fun hP _ _ ha' hb' => by cases ha hP _ ha'; cases hb hP _ hb'; rfl) fun hP _ _ ha' _ => by cases ha hP _ ha'
theorem PEvB.eqN {env ls ls' B T I a b tr x y} (ha : PEv P env a (.n x)) (hb : PEv P env b (.n y)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y) :=
  .eq' (fun hP _ _ ha' _ => by cases ha hP _ ha') fun hP _ _ ha' hb' => by cases ha hP _ ha'; cases hb hP _ hb'; rfl
theorem PEvB.ltN {env ls T I a b x y} (ha : PEv P env a (.n x)) (hb : PEv P env b (.n y)) :
    PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) (decide (x < y)) :=
  .lt' (fun hP _ _ ha' _ => by cases ha hP _ ha') fun hP _ _ ha' hb' => by cases ha hP _ ha'; cases hb hP _ hb'; rfl

theorem PEvL.nil {env} : PEvL P env [] [] := fun _ _ h => by cases h; rfl
theorem PEvL.cons {env a as v vs} (h : PEv P env a v) (hs : PEvL P env as vs) : PEvL P env (a :: as) (v :: vs) :=
  fun hP _ h' => by cases h' with | cons h1 h2 => rw [h hP _ h1, hs hP _ h2]

end ExprSpec
