/- What a successful PMP check says. -/
import LeanRV64D
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

abbrev St := SequentialState RegisterType trivialChoiceSource

/-- A PMP entry that grants something. -/
def grants (c : BitVec 8) : Prop :=
  _get_Pmpcfg_ent_R c = 1#1 ∨ _get_Pmpcfg_ent_W c = 1#1 ∨ _get_Pmpcfg_ent_X c = 1#1

/-- Every PMP entry that grants something matches inside `[lo, hi)` only: "one region is open and
all else is closed". Said with the model's own address decoding and matching; `prev` is the address
register below, as the model reads it, and 0 for entry 0 (a `TOR` entry starts there). -/
def Confined (lo hi : Nat) (s : St) : Prop :=
  ∀ (i : Nat) (a w prev pa : BitVec 64) (cfg : Vector (BitVec 8) 64), i < 64 →
    s.regs.get? .pmpcfg_n = some cfg → pmpReadAddrReg i s = .ok pa s →
    (if i = 0 then prev = 0#64 else pmpReadAddrReg (i - 1) s = .ok prev s) →
    pmpMatchAddr (.Physaddr a) w cfg[i]! pa prev s = .ok .PMP_Match s → grants cfg[i]! →
    lo ≤ a.toNat ∧ a.toNat + w.toNat ≤ hi

/- Computations that leave the whole state as it is. -/

def Frozen {α} (x : SailM α) : Prop := ∀ s a t, x s = .ok a t → t = s

theorem frozen_pure {α} (a : α) : Frozen (pure a : SailM α) := by
  intro s b t h; cases h; rfl

theorem frozen_throw {α} (e : Error exception) : Frozen (throw e : SailM α) := by
  intro s b t h; cases h

theorem frozen_bind {α β} {x : SailM α} {f : α → SailM β} (hx : Frozen x) (hf : ∀ a, Frozen (f a)) :
    Frozen (x >>= f) := by
  intro s b t h
  change EStateM.bind x f s = _ at h
  unfold EStateM.bind at h
  cases e : x s with
  | ok a s1 =>
    rw [e] at h
    have := hx _ _ _ e
    subst this
    exact hf _ _ _ _ h
  | error er s1 => rw [e] at h; cases h

theorem frozen_read (r : Register) : Frozen (readReg r : SailM _) := by
  intro s a t h
  change PreSail.readReg r s = _ at h
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
  cases e : s.regs.get? r <;> rw [e] at h <;> cases h
  rfl

theorem frozen_assert (p : Bool) (m : String) : Frozen (sail_assert p m : SailM Unit) := by
  intro s a t h
  cases p
  · cases h
  · cases h; rfl

theorem frozen_internal {α} (f : String) (l : Int) (m : String) :
    Frozen (internal_error f l m : SailM α) := by
  intro s a t h; cases h

theorem frozen_addr (n : Nat) : Frozen (pmpReadAddrReg n) := by
  intro s a t h
  unfold pmpReadAddrReg at h
  simp only [bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get] at h
  cases e1 : s.regs.get? .pmpcfg_n <;> rw [e1] at h <;> simp only [EStateM.pure] at h
  · cases h
  cases e2 : s.regs.get? .pmpaddr_n <;> rw [e2] at h <;> simp only [EStateM.pure] at h
  · cases h
  revert h
  generalize BitVec.access _ 1 = m
  have : m = 0#1 ∨ m = 1#1 := by revert m; decide
  have keep : ∀ (c : Prop) [Decidable c] (x y : BitVec 64) (r : EStateM.Result (Error exception)
      St (BitVec 64)), (if c then EStateM.pure x else EStateM.pure y) s = r →
      EStateM.Result.ok a t = r → t = s := by
    intro c _ x y r h1 h2
    subst h1
    split at h2 <;> cases h2 <;> rfl
  rcases this with rfl | rfl
  · exact fun h => keep _ _ _ _ rfl h.symm
  · exact fun h => keep _ _ _ _ rfl h.symm

theorem frozen_match (a : physaddr) (w c pa prev) : Frozen (pmpMatchAddr a w c pa prev) := by
  unfold pmpMatchAddr
  cases a
  dsimp only
  repeat' split
  all_goals first
    | exact frozen_pure _
    | exact frozen_bind (frozen_assert _ _) (fun _ => frozen_pure _)

theorem frozen_rwx (c : BitVec 8) (acc) : Frozen (pmpCheckRWX c acc) := by
  unfold pmpCheckRWX
  repeat' split
  all_goals first
    | exact frozen_pure _
    | exact frozen_internal _ _ _

theorem frozen_fault (acc) : Frozen (accessFaultFromAccessType acc) := by
  unfold accessFaultFromAccessType
  repeat' split
  all_goals first
    | exact frozen_pure _
    | exact frozen_internal _ _ _

/-- A check that says yes means the entry grants something. -/
theorem rwx_grants {c : BitVec 8} {acc} {s t : St} (h : pmpCheckRWX c acc s = .ok true t) :
    grants c := by
  unfold pmpCheckRWX at h
  unfold grants
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with h _; simp [beq_iff_eq] at h; grind)

/- Reading an early-return block backwards. -/

theorem exc_bind {ε α β} {x : ExceptT ε SailM α} {f : α → ExceptT ε SailM β} {s t : St}
    {r : Except ε β} (h : ExceptT.run (x >>= f) s = .ok r t) :
    (∃ a s1, ExceptT.run x s = .ok (.ok a) s1 ∧ ExceptT.run (f a) s1 = .ok r t) ∨
    (∃ e, ExceptT.run x s = .ok (.error e) t ∧ r = .error e) := by
  change EStateM.bind (ExceptT.run x) (ExceptT.bindCont f) s = _ at h
  unfold EStateM.bind at h
  cases e : ExceptT.run x s with
  | error er s1 => rw [e] at h; cases h
  | ok a s1 =>
    rw [e] at h
    cases a with
    | ok a => exact Or.inl ⟨a, s1, rfl, h⟩
    | error er => cases h; exact Or.inr ⟨er, rfl, rfl⟩

/-- A lifted computation that changes nothing, followed by the rest. -/
theorem exc_lift {ε α β} {x : SailM α} (hx : Frozen x) {f : α → ExceptT ε SailM β} {s t : St}
    {r : Except ε β} (h : ExceptT.run ((liftM x : ExceptT ε SailM α) >>= f) s = .ok r t) :
    ∃ a, x s = .ok a s ∧ ExceptT.run (f a) s = .ok r t := by
  have key : ∀ s y t, ExceptT.run (liftM x : ExceptT ε SailM α) s = .ok y t →
      ∃ a, x s = .ok a t ∧ y = .ok a := by
    intro s y t h
    change EStateM.map Except.ok x s = _ at h
    unfold EStateM.map at h
    cases e : x s with
    | error er s1 => rw [e] at h; cases h
    | ok a s1 => rw [e] at h; cases h; exact ⟨a, rfl, rfl⟩
  rcases exc_bind h with ⟨a, s1, h1, h2⟩ | ⟨e, h1, _⟩
  · obtain ⟨a', k, q⟩ := key _ _ _ h1
    cases q
    cases hx _ _ _ k
    exact ⟨a, k, h2⟩
  · obtain ⟨a', _, q⟩ := key _ _ _ h1
    cases q

/-- A loop whose body changes nothing and whose early returns all satisfy `Q`. -/
theorem loop_frozen {β α : Type} (r : IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → ExceptT (Error exception ⊕ α) SailM (ForInStep β)) (Q : α → Prop)
    (s : St) (hf : ∀ i h b x t, ExceptT.run (f i h b) s = .ok x t → t = s ∧ ∀ e, x = .error (.inr e) → Q e)
    {t : St} {x : Except (Error exception ⊕ α) β}
    (h : ExceptT.run (forIn' r init f) s = .ok x t) : t = s ∧ ∀ e, x = .error (.inr e) → Q e := by
  change ExceptT.run (IntRange.forIn' r init f) s = _ at h
  unfold IntRange.forIn' at h
  dsimp only at h
  have key : ∀ (b : β) (i : Int) (hs : (i - r.start) % r.step = 0) x t,
      ExceptT.run (IntRange.forIn'.loop r f b i hs) s = .ok x t →
      t = s ∧ ∀ e, x = .error (.inr e) → Q e := by
    intro b i hs
    induction b, i, hs using IntRange.forIn'.loop.induct r with
    | case1 b i hs hm ih =>
      intro x t h
      rw [IntRange.forIn'.loop, dif_pos hm] at h
      rcases exc_bind h with ⟨a, s1, h1, h2⟩ | ⟨e, h1, q⟩
      · obtain ⟨e1, _⟩ := hf _ _ _ _ _ h1
        rw [e1] at h2
        cases a with
        | done b' => cases h2; exact ⟨rfl, fun e q => by cases q⟩
        | yield b' => exact ih b' _ _ h2
      · obtain ⟨a, b⟩ := hf _ _ _ _ _ h1
        refine ⟨a, fun e' q' => b e' ?_⟩
        subst q; cases q'; rfl
    | case2 b i hs hm =>
      intro x t h
      rw [IntRange.forIn'.loop, dif_neg hm] at h
      cases h
      exact ⟨rfl, fun e q => by cases q⟩
  exact key _ _ _ _ _ h

/-- What "access allowed" means for a level below Machine. -/
def Inside (lo hi : Nat) (a : BitVec 64) (w : Nat) : Prop := lo ≤ a.toNat ∧ a.toNat + w % 2 ^ 64 ≤ hi

theorem run_cases {α : Type} {m : SailME α α} {s t : St} {v : α} (h : SailME.run m s = .ok v t) :
    ExceptT.run m s = .ok (.ok v) t ∨ ExceptT.run m s = .ok (.error (.inr v)) t := by
  change EStateM.bind (ExceptT.run m) _ s = _ at h
  unfold EStateM.bind at h
  cases e : ExceptT.run m s with
  | error er s1 => rw [e] at h; cases h
  | ok x s1 =>
    rw [e] at h
    match x, h with
    | .ok a, h => cases h; exact Or.inl rfl
    | .error (.inr a), h => cases h; exact Or.inr rfl
    | .error (.inl er), h => cases h

theorem lift_ok {ε α} {x : SailM α} {s t : St} {r : Except ε α}
    (h : ExceptT.run (liftM x : ExceptT ε SailM α) s = .ok r t) : ∃ a, r = .ok a := by
  change EStateM.map Except.ok x s = _ at h
  unfold EStateM.map at h
  cases e : x s with
  | error er s1 => rw [e] at h; cases h
  | ok a s1 => rw [e] at h; cases h; exact ⟨a, rfl⟩

theorem read_get {s : St} {cfg : Vector (BitVec 8) 64}
    (h : (readReg .pmpcfg_n : SailM _) s = .ok cfg s) : s.regs.get? .pmpcfg_n = some cfg := by
  change PreSail.readReg _ s = _ at h
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get] at h
  cases g : s.regs.get? .pmpcfg_n <;> rw [g] at h <;> cases h
  rfl

/-- A check that lets a level below Machine through has found an open entry around the access. -/
theorem pmp_spec {lo hi : Nat} {a : BitVec 64} {w : Nat} {acc : MemoryAccessType mem_payload}
    {p : Privilege} {s t : St} (conf : Confined lo hi s) (below : p ≠ .Machine)
    (h : pmpCheck (.Physaddr a) w acc p s = .ok none t) : t = s ∧ Inside lo hi a w := by
  have notM : (p == Privilege.Machine) = false := by
    cases p <;> first | rfl | exact absurd rfl below
  unfold pmpCheck at h
  have count : (sys_pmp_count == 0) = false := by decide
  simp only [count, Bool.false_eq_true, ite_false] at h
  replace h := run_cases h
  have width : (to_bits (l := 64) w : BitVec 64).toNat = w % 2 ^ 64 := by
    simp [to_bits, get_slice_int]
  rcases h with h | h
  all_goals
    rcases exc_bind h with ⟨u, s2, loop, rest⟩ | ⟨e, loop, q⟩
  all_goals
    have L := loop_frozen (Q := fun e => e = none → Inside lo hi a w) _ _ _ s
      (fun i hm b x t1 h => by
        have hi64 : i.toNat < 64 := by
          have u := hm.1
          have c : (sys_pmp_count : Int) = 16 := by decide
          dsimp only at u
          rw [if_pos (by decide)] at u
          omega
        dsimp only at h
        split at h
        all_goals
          rename_i pos
          first
            | (obtain ⟨prev, hprev, h⟩ := exc_lift (frozen_addr _) h
               have below' : if i.toNat = 0 then prev = 0#64
                   else pmpReadAddrReg (i.toNat - 1) s = .ok prev s := by
                 have pos : 0 < i := by simpa using pos
                 rw [if_neg (by omega)]
                 have e : (i -i 1).toNat = i.toNat - 1 := by
                   show (i - 1).toNat = i.toNat - 1
                   omega
                 rw [e] at hprev
                 exact hprev)
            | (rw [pure_bind] at h
               have below' : if i.toNat = 0 then (zeros (n := 64)) = 0#64
                   else pmpReadAddrReg (i.toNat - 1) s = .ok (zeros (n := 64)) s := by
                 have pos : i ≤ 0 := by simpa using pos
                 rw [if_pos (by omega)]
                 rfl)
          obtain ⟨cfg, hcfg, h⟩ := exc_lift (frozen_read _) h
          rw [pure_bind] at h
          obtain ⟨pa, hpa, h⟩ := exc_lift (frozen_addr _) h
          obtain ⟨m, hm, h⟩ := exc_lift (frozen_match _ _ _ _ _) h
          cases m <;> dsimp only at h
          · simp only [pure_bind] at h
            cases h
            exact ⟨rfl, fun e q => by cases q⟩
          · simp only [bind_assoc, pure_bind] at h
            obtain ⟨f, _, h⟩ := exc_lift (frozen_fault _) h
            cases h
            exact ⟨rfl, fun e q => by cases q; intro c; cases c⟩
          · simp only [bind_assoc] at h
            obtain ⟨ok, hok, h⟩ := exc_lift (frozen_rwx _ _) h
            simp only [notM, Bool.false_and, Bool.or_false] at h
            cases ok
            · simp only [Bool.false_eq_true, ite_false, bind_assoc, pure_bind] at h
              obtain ⟨f, _, h⟩ := exc_lift (frozen_fault _) h
              cases h
              exact ⟨rfl, fun e q => by cases q; intro c; cases c⟩
            · simp only [ite_true, pure_bind] at h
              cases h
              refine ⟨rfl, fun e q _ => ?_⟩
              have found := conf _ a (to_bits w) _ pa cfg hi64 (read_get hcfg) hpa below' hm
                (rwx_grants hok)
              exact ⟨found.1, by rw [← width]; exact found.2⟩) loop
  -- the loop ran to its end: below Machine that is a fault
  · obtain ⟨rfl, _⟩ := L
    simp only [notM, Bool.false_eq_true, ite_false] at rest
    obtain ⟨f, _, rest⟩ := exc_lift (frozen_fault _) rest
    cases rest
  · cases q
  · obtain ⟨rfl, _⟩ := L
    simp only [notM, Bool.false_eq_true, ite_false] at rest
    obtain ⟨f, _, rest⟩ := exc_lift (frozen_fault _) rest
    cases rest
  · cases q
    exact ⟨L.1, L.2 none rfl rfl⟩

end Restricted
