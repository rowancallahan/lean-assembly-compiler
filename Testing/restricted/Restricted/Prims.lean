/- The primitives of the Sail monad that generated code uses, one lemma each. The names `keeps.*`
are what the generator in Gen.lean looks up. -/
import Restricted.Keeps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

section
variable [Scope]

theorem K_modify {s0 : St} (f : St → St) (h : ∀ s, (f s).regs = s.regs ∧ (f s).mem = s.mem) :
    K s0 (modify f : SailM PUnit) :=
  K_state _ (fun s => ⟨h s, trivial⟩)

theorem K_error {s0 : St} {α} [Post α] (e : Error exception) : K s0 (throw e : SailM α) :=
  K_state _ (fun _ => ⟨rfl, rfl⟩)

theorem K_choose {s0 : St} (p : Primitive) [Post p.reflect] (h : ∀ a : p.reflect, Post.P a) :
    K s0 (PreSail.choose p : SailM p.reflect) :=
  K_state _ (fun _ => ⟨⟨rfl, rfl⟩, h _⟩)

end

/-- A computation that leaves all registers and memory alone. -/
def Still {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with
    | .ok _ s' => s'.regs = s.regs ∧ s'.mem = s.mem
    | .error _ s' => s'.regs = s.regs ∧ s'.mem = s.mem

/-- What an unknown hook must leave alone: the listed registers and mstatus fields. -/
def KeepsRights {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with
    | .ok _ t | .error _ t => (∀ r ∈ fixedRegs, t.regs.get? r = s.regs.get? r) ∧
        (t.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask)

def KeepsMemory {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with | .ok _ t | .error _ t => t.mem = s.mem

/-- ASSUMPTION about the model. It declares four platform hooks as bare axioms (RiscvExtras.lean);
nothing is known about them. We assume only that they keep the listed registers and mstatus
fields: they may change any other register, and memory. -/
class QuietHooks : Prop where
  term_write : ∀ {α : Type} (x : α), KeepsRights (plat_term_write x)
  load_reservation : ∀ a n, KeepsRights (load_reservation a n)
  cancel_reservation : ∀ u, KeepsRights (cancel_reservation u)
  random_bits : ∀ u, KeepsRights (get_16_random_bits u)

/-- ASSUMPTION, needed only for statements about memory: the hooks do not write it. -/
class QuietMemory : Prop where
  term_write : ∀ {α : Type} (x : α), KeepsMemory (plat_term_write x)
  load_reservation : ∀ a n, KeepsMemory (load_reservation a n)
  cancel_reservation : ∀ u, KeepsMemory (cancel_reservation u)
  random_bits : ∀ u, KeepsMemory (get_16_random_bits u)

def Harmless [Scope] {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with | .ok _ t => Same s t | .error _ t => Same s t

/-- What the proofs use: the two assumptions, as far as the scope needs them. -/
class HooksOk [Scope] : Prop where
  term_write : ∀ {α : Type} (x : α), Harmless (plat_term_write x)
  load_reservation : ∀ a n, Harmless (load_reservation a n)
  cancel_reservation : ∀ u, Harmless (cancel_reservation u)
  random_bits : ∀ u, Harmless (get_16_random_bits u)

theorem harmless_of [Scope] {α} {x : SailM α} (r : KeepsRights x)
    (m : Scope.on = true → KeepsMemory x) : Harmless x := by
  intro s
  have r := r s
  have m : ∀ (h : Scope.on = true), _ := fun h => m h s
  cases e : x s <;> rw [e] at r <;> rw [e] at m <;>
    exact ⟨r.1, r.2, fun a ha => by rw [m ha.1]⟩

theorem HooksOk.of [Scope] [QuietHooks] (m : Scope.on = true → QuietMemory) : HooksOk :=
  ⟨fun x => harmless_of (QuietHooks.term_write x) (fun h => (m h).term_write x),
   fun a n => harmless_of (QuietHooks.load_reservation a n) (fun h => (m h).load_reservation a n),
   fun u => harmless_of (QuietHooks.cancel_reservation u) (fun h => (m h).cancel_reservation u),
   fun u => harmless_of (QuietHooks.random_bits u) (fun h => (m h).random_bits u)⟩

theorem Same.trans [Scope] {a b c : St} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.mstatus.trans h.mstatus, h.mem.trans g.mem⟩

theorem K_harmless [Scope] {s0 : St} {α} [Post α] (x : SailM α) (h : Harmless x)
    (hp : ∀ a : α, Post.P a) : K s0 x := by
  intro s hs
  have := h s
  split <;> rename_i heq <;> rw [heq] at this
  · exact ⟨hs.trans this, hp _⟩
  · exact hs.trans this

abbrev User (s0 : St) : Prop := s0.regs.get? .cur_privilege = some .User

theorem mprv_mask (v : BitVec 64) : _get_Mstatus_MPRV (v &&& execMask) = _get_Mstatus_MPRV v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [_get_Mstatus_MPRV, Sail.BitVec.extractLsb, execMask]

/-- Where a run starts. The last two only matter when memory is watched. -/
structure Start [Scope] (s0 : St) : Prop where
  user : User s0
  mprv : Scope.on = true → ∀ m, s0.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1
  pmp : Scope.on = true → ∀ s : St, s.regs.get? .pmpcfg_n = s0.regs.get? .pmpcfg_n →
    s.regs.get? .pmpaddr_n = s0.regs.get? .pmpaddr_n → Confined Scope.lo Scope.hi s

/-- A later state in User mode with the same mstatus fields and PMP registers starts a run too. -/
theorem Start.move [Scope] {s t : St} (h0 : Start s) (u : User t)
    (ms : (t.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask))
    (c : t.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n)
    (a : t.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n) : Start t := by
  refine ⟨u, fun on m hm => ?_, fun on s' c' a' => h0.pmp on s' (c'.trans c) (a'.trans a)⟩
  rw [hm] at ms
  cases hm0 : s.regs.get? .mstatus with
  | none => rw [hm0] at ms; cases ms
  | some m0 =>
    rw [hm0] at ms
    have ms : m &&& execMask = m0 &&& execMask := Option.some.inj ms
    rw [← mprv_mask, ms, mprv_mask]
    exact h0.mprv on m0 hm0

theorem K_still [Scope] {s0 : St} {α} [Post α] (x : SailM α) (h : Still x) (hp : ∀ a : α, Post.P a) :
    K s0 x := by
  refine K_state _ (fun s => ?_)
  have := h s
  split <;> rename_i heq <;> rw [heq] at this
  · exact ⟨this, hp _⟩
  · exact this

theorem still_pure {α} (a : α) : Still (pure a : SailM α) := fun _ => ⟨rfl, rfl⟩
theorem still_throw {α} (e : Error exception) : Still (throw e : SailM α) := fun _ => ⟨rfl, rfl⟩
theorem still_modify (f : St → St) (h : ∀ s, (f s).regs = s.regs ∧ (f s).mem = s.mem) :
    Still (modify f : SailM PUnit) := h
theorem still_bind {α β} {x : SailM α} {f : α → SailM β} (hx : Still x) (hf : ∀ a, Still (f a)) :
    Still (x >>= f) := by
  intro s
  change match (EStateM.bind x f) s with | .ok _ s' => _ | .error _ s' => _
  unfold EStateM.bind
  have h := hx s
  cases hxs : x s with
  | ok a s1 =>
    rw [hxs] at h; dsimp only
    have h2 := hf a s1
    cases hfs : f a s1 <;> rw [hfs] at h2 <;> exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩
  | error e s1 => rw [hxs] at h; exact h

theorem still_readByte (a : Nat) : Still (PreSail.readByte a : SailM (BitVec 8)) := by
  intro s
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? a <;> exact ⟨rfl, rfl⟩

theorem still_forM {α} (l : List α) (f : α → SailM PUnit) (h : ∀ a, Still (f a)) :
    Still (l.forM f) := by
  induction l with
  | nil => exact still_pure _
  | cons a l ih => exact still_bind (h a) (fun _ => ih)

theorem still_readBytes (n a : Nat) :
    Still (PreSail.readBytes n a : SailM (BitVec (8 * n) × Option Bool)) := by
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    match n with
    | 0 => exact still_pure _
    | 1 => exact still_bind (still_readByte a) (fun _ => still_pure _)
    | k + 2 =>
      unfold PreSail.readBytes
      exact still_bind (still_readByte a) (fun _ =>
        still_bind (ih (k + 1) (by omega) _) (fun _ => still_pure _))

/- The Sail primitives the model calls. -/

section
variable [Scope] {s0 : St} (h0 : Start s0)
include h0

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.undefined_vector {α} [Post (Vector α n)]
    (a : α) (hp : ∀ v : Vector α n, Post.P v) :
    K s0 (PreSail.undefined_vector n a : SailM (Vector α n)) :=
  K_still _ (still_pure _) hp

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sail_assert (p : Bool) (m : String) :
    K s0 (PreSail.sail_assert p m : SailM Unit) := by
  refine K_still _ ?_ (fun _ => trivial)
  unfold _root_.Sail.ConcurrencyInterfaceV1.PreSail.sail_assert; split
  · exact still_pure _
  · exact still_throw _

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sailThrow {α} [Post α] (e : exception) :
    K s0 (PreSail.sailThrow e : SailM α) :=
  K_state _ (fun _ => ⟨rfl, rfl⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector (n : Nat) :
    K s0 (PreSail.undefined_bitvector n : SailM (BitVec n)) :=
  K_state _ (fun _ => ⟨⟨rfl, rfl⟩, trivial⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sail_barrier {α} (a : α) :
    K s0 (PreSail.sail_barrier a : SailM Unit) :=
  K_still _ (still_pure _) (fun _ => trivial)

theorem keeps.LeanRV64D.Functions.internal_error {α} [Post α] (f : String) (l : Int) (m : String) :
    K s0 (_root_.LeanRV64D.Functions.internal_error f l m : SailM α) := by
  have _ := h0
  refine K_state _ (fun _ => ?_)
  unfold _root_.LeanRV64D.Functions.internal_error
  exact ⟨rfl, rfl⟩

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.readBytes (n a : Nat) :
    K s0 (PreSail.readBytes n a : SailM (BitVec (8 * n) × Option Bool)) := by
  have _ := h0
  exact K_still _ (still_readBytes n a) (fun _ => ⟨trivial, trivial⟩)

theorem keeps.plat_term_write [HooksOk] {α : Type} (x : α) : K s0 (plat_term_write x) :=
  K_harmless _ (HooksOk.term_write x) (fun _ => trivial)

theorem keeps.load_reservation [HooksOk] (a : Arch.pa) (n : Nat) :
    K s0 (load_reservation a n) :=
  K_harmless _ (HooksOk.load_reservation a n) (fun _ => trivial)

theorem keeps.cancel_reservation [HooksOk] (u : Unit) : K s0 (cancel_reservation u) :=
  K_harmless _ (HooksOk.cancel_reservation u) (fun _ => trivial)

theorem keeps.get_16_random_bits [HooksOk] (u : Unit) : K s0 (get_16_random_bits u) :=
  K_harmless _ (HooksOk.random_bits u) (fun _ => trivial)

end

end Restricted

namespace Restricted

theorem bind_ok {α β} {x : SailM α} {f : α → SailM β} {s t : St} {b : β}
    (h : (x >>= f) s = .ok b t) : ∃ a s1, x s = .ok a s1 ∧ f a s1 = .ok b t := by
  change EStateM.bind x f s = _ at h
  unfold EStateM.bind at h
  cases hx : x s with
  | ok a s1 => rw [hx] at h; exact ⟨a, s1, rfl, h⟩
  | error e s1 => rw [hx] at h; cases h

theorem assert_ok {p : Bool} {m : String} {s t : St} {u : Unit}
    (h : (PreSail.sail_assert p m : SailM Unit) s = .ok u t) : p = true ∧ t = s := by
  cases p
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem K_assert [Scope] {s0 : St} {β} [Post β] (p : Bool) (m : String) (f : Unit → SailM β)
    (hf : p = true → K s0 (f ())) : K s0 ((PreSail.sail_assert p m : SailM Unit) >>= f) := by
  intro s hs
  cases p
  · exact hs
  · exact hf rfl s hs

theorem K_assertE [Scope] {s0 : St} {ε β} [Post ε] [Post β] (p : Bool) (m : String)
    (f : Unit → ExceptT ε SailM β) (hf : p = true → K s0 (f ())) :
    K s0 ((liftM (PreSail.sail_assert p m : SailM Unit) : ExceptT ε SailM Unit) >>= f) := by
  cases p
  · intro s hs; exact hs
  · exact hf rfl

end Restricted
