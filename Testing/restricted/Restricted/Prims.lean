/- The primitives of the Sail monad that generated code uses, one lemma each. The names `keeps.*`
are what the generator in Gen.lean looks up. -/
import Restricted.Keeps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

section
variable [Scope]

theorem K_error {s0 : St} {α} [Post α] (e : Error exception) : K s0 (throw e : SailM α) :=
  K_state _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ ag => ⟨rfl, ag⟩)

theorem K_choose {s0 : St} (p : Primitive) [Post p.reflect] (h : ∀ a : p.reflect, Post.P a) :
    K s0 (PreSail.choose p : SailM p.reflect) :=
  K_state _ (fun _ => ⟨⟨rfl, rfl⟩, h _⟩) (fun _ s t ag => by
    simp only [PreSail.choose, ag.choice]
    exact ⟨rfl, ag⟩)

end

/-- A computation that leaves all registers and memory alone. -/
def Still {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with
    | .ok _ s' => s'.regs = s.regs ∧ s'.mem = s.mem
    | .error _ s' => s'.regs = s.regs ∧ s'.mem = s.mem

/-- What an unknown hook must leave alone: the listed registers and mstatus fields; no register
and no byte of memory goes away. -/
def KeepsRights {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with
    | .ok _ t | .error _ t => (∀ r ∈ fixedRegs, t.regs.get? r = s.regs.get? r) ∧
        (t.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask) ∧
        (Present s t ∧ NoLoss s t)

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

/-- ASSUMPTION, needed only for the statement about devices: the hooks write no device register. -/
def KeepsDevices {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with | .ok _ t | .error _ t => ∀ r ∈ devRegs, t.regs.get? r = s.regs.get? r

class QuietDevices : Prop where
  term_write : ∀ {α : Type} (x : α), KeepsDevices (plat_term_write x)
  load_reservation : ∀ a n, KeepsDevices (load_reservation a n)
  cancel_reservation : ∀ u, KeepsDevices (cancel_reservation u)
  random_bits : ∀ u, KeepsDevices (get_16_random_bits u)

/-- ASSUMPTION, needed only for statements about reading: a hook run from two states that agree
ends alike. So it does not read memory outside the window (or whatever it reads, it does not show),
and `get_16_random_bits` gives the same answer in both runs. -/
class LocalHooks (lo hi : Nat) : Prop where
  term_write : ∀ {α : Type} (x : α) (s t : St), Agree lo hi s t →
    Alike lo hi (plat_term_write x s) (plat_term_write x t)
  load_reservation : ∀ a n (s t : St), Agree lo hi s t →
    Alike lo hi (load_reservation a n s) (load_reservation a n t)
  cancel_reservation : ∀ u (s t : St), Agree lo hi s t →
    Alike lo hi (cancel_reservation u s) (cancel_reservation u t)
  random_bits : ∀ u (s t : St), Agree lo hi s t →
    Alike lo hi (get_16_random_bits u s) (get_16_random_bits u t)

def Harmless [Scope] {α} (x : SailM α) : Prop :=
  (∀ s : St, match x s with | .ok _ t => Same s t | .error _ t => Same s t) ∧
  (Scope.par = true → ∀ s t : St, Agree Scope.lo Scope.hi s t →
    Alike Scope.lo Scope.hi (x s) (x t))

/-- What the proofs use: the assumptions, as far as the scope needs them. -/
class HooksOk [Scope] : Prop where
  term_write : ∀ {α : Type} (x : α), Harmless (plat_term_write x)
  load_reservation : ∀ a n, Harmless (load_reservation a n)
  cancel_reservation : ∀ u, Harmless (cancel_reservation u)
  random_bits : ∀ u, Harmless (get_16_random_bits u)

theorem harmless_of [Scope] {α} {x : SailM α} (r : KeepsRights x)
    (m : Scope.on = true → KeepsMemory x)
    (p : Scope.par = true → ∀ s t : St, Agree Scope.lo Scope.hi s t →
      Alike Scope.lo Scope.hi (x s) (x t))
    (d : Scope.dev = true → KeepsDevices x) : Harmless x := by
  refine ⟨fun s => ?_, p⟩
  have r := r s
  have m : ∀ (h : Scope.on = true), _ := fun h => m h s
  have d : ∀ (h : Scope.dev = true), _ := fun h => d h s
  cases e : x s <;> rw [e] at r <;> rw [e] at m <;> rw [e] at d <;>
    exact ⟨r.1, r.2.1, fun a ha => by rw [m ha.1], fun h => d h, r.2.2.1, r.2.2.2⟩

theorem HooksOk.of [Scope] [QuietHooks] (m : Scope.on = true → QuietMemory)
    (p : Scope.par = true → LocalHooks Scope.lo Scope.hi)
    (d : Scope.dev = true → QuietDevices := by intro h; cases h) : HooksOk :=
  ⟨fun x => harmless_of (QuietHooks.term_write x) (fun h => (m h).term_write x)
     (fun h => (p h).term_write x) (fun h => (d h).term_write x),
   fun a n => harmless_of (QuietHooks.load_reservation a n) (fun h => (m h).load_reservation a n)
     (fun h => (p h).load_reservation a n) (fun h => (d h).load_reservation a n),
   fun u => harmless_of (QuietHooks.cancel_reservation u) (fun h => (m h).cancel_reservation u)
     (fun h => (p h).cancel_reservation u) (fun h => (d h).cancel_reservation u),
   fun u => harmless_of (QuietHooks.random_bits u) (fun h => (m h).random_bits u)
     (fun h => (p h).random_bits u) (fun h => (d h).random_bits u)⟩

theorem Same.trans [Scope] {a b c : St} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.mstatus.trans h.mstatus, h.mem.trans g.mem⟩

theorem K_harmless [Scope] {s0 : St} {α} [Post α] (x : SailM α) (h : Harmless x)
    (hp : ∀ a : α, Post.P a) : K s0 x := by
  refine ⟨fun s hs => ?_, fun par s t _ ag => h.2 par s t ag⟩
  have := h.1 s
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

/-- `[lo, hi)` stays away from `[base, base + size)`, not even touching it. -/
def Clear (lo hi base size : Nat) : Prop := hi < base ∨ base + size < lo

/-- The window holds no device: CLINT, the simple interrupt generator, HTIF. -/
def DevicesOutside (lo hi : Nat) (s : St) : Prop :=
  Clear lo hi 0x2000000 0xC0000 ∧ Clear lo hi 0xC000000 0x20 ∧
  ∀ b, s.regs.get? .htif_tohost_base = some (some b) → Clear lo hi b.toNat 8 ∧ b.toNat + 8 < 2^64

/-- Where a run starts. The last two only matter when memory is watched. -/
structure Start [Scope] (s0 : St) : Prop where
  user : User s0
  mprv : Scope.on = true → ∀ m, s0.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1
  pmp : Scope.on = true → ∀ s : St, s.regs.get? .pmpcfg_n = s0.regs.get? .pmpcfg_n →
    s.regs.get? .pmpaddr_n = s0.regs.get? .pmpaddr_n → Confined Scope.lo Scope.hi s
  -- reading only: User shadow stacks are off (see README)
  sse : Scope.par = true → ∀ v, s0.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1
  -- devices only
  away : Scope.dev = true → DevicesOutside Scope.lo Scope.hi s0

/-- A later state in User mode with the same mstatus fields and PMP registers starts a run too. -/
theorem Start.move [Scope] {s t : St} (h0 : Start s) (u : User t)
    (ms : (t.regs.get? .mstatus).map (· &&& execMask) = (s.regs.get? .mstatus).map (· &&& execMask))
    (c : t.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n)
    (a : t.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n)
    (e : t.regs.get? .senvcfg = s.regs.get? .senvcfg)
    (b : t.regs.get? .htif_tohost_base = s.regs.get? .htif_tohost_base) : Start t := by
  refine ⟨u, fun on m hm => ?_, fun on s' c' a' => h0.pmp on s' (c'.trans c) (a'.trans a),
    fun p v hv => h0.sse p v (e ▸ hv), fun d =>
      ⟨(h0.away d).1, (h0.away d).2.1, fun x hx => (h0.away d).2.2 x (b ▸ hx)⟩⟩
  rw [hm] at ms
  cases hm0 : s.regs.get? .mstatus with
  | none => rw [hm0] at ms; cases ms
  | some m0 =>
    rw [hm0] at ms
    have ms : m &&& execMask = m0 &&& execMask := Option.some.inj ms
    rw [← mprv_mask, ms, mprv_mask]
    exact h0.mprv on m0 hm0

theorem K_still [Scope] {s0 : St} {α} [Post α] (x : SailM α) (h : Still x) (hp : ∀ a : α, Post.P a)
    (p : Scope.par = true → ∀ s t, Agree Scope.lo Scope.hi s t →
      Alike Scope.lo Scope.hi (x s) (x t)) : K s0 x := by
  refine K_state _ (fun s => ?_) p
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
  K_still _ (still_pure _) hp (fun _ _ _ ag => ⟨rfl, ag⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sail_assert (p : Bool) (m : String) :
    K s0 (PreSail.sail_assert p m : SailM Unit) := by
  unfold _root_.Sail.ConcurrencyInterfaceV1.PreSail.sail_assert; split
  · exact KM.pure (m := SailM) trivial
  · exact K_error _

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sailThrow {α} [Post α] (e : exception) :
    K s0 (PreSail.sailThrow e : SailM α) :=
  K_state _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ ag => ⟨rfl, ag⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector (n : Nat) :
    K s0 (PreSail.undefined_bitvector n : SailM (BitVec n)) :=
  KM.pure (m := SailM) trivial

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sail_barrier {α} (a : α) :
    K s0 (PreSail.sail_barrier a : SailM Unit) :=
  KM.pure (m := SailM) trivial

theorem keeps.LeanRV64D.Functions.internal_error {α} [Post α] (f : String) (l : Int) (m : String) :
    K s0 (_root_.LeanRV64D.Functions.internal_error f l m : SailM α) := by
  have _ := h0
  unfold _root_.LeanRV64D.Functions.internal_error
  exact K_state _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ ag => ⟨rfl, ag⟩)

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

theorem readReg_ok {r : Register} {s t : St} {a : RegisterType r}
    (h : (readReg r : SailM _) s = .ok a t) : t = s ∧ s.regs.get? r = some a := by
  change PreSail.readReg r s = _ at h
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hr : s.regs.get? r with
  | none => rw [hr] at h; cases h
  | some v => rw [hr] at h; cases h; exact ⟨rfl, rfl⟩

theorem assert_ok {p : Bool} {m : String} {s t : St} {u : Unit}
    (h : (PreSail.sail_assert p m : SailM Unit) s = .ok u t) : p = true ∧ t = s := by
  cases p
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem K_assert [Scope] {s0 : St} {β} [Post β] (p : Bool) (m : String) (f : Unit → SailM β)
    (hf : p = true → K s0 (f ())) : K s0 ((PreSail.sail_assert p m : SailM Unit) >>= f) := by
  cases p
  · exact K_error (s0 := s0) (α := β) (.Assertion m)
  · exact hf rfl

theorem K_assertE [Scope] {s0 : St} {ε β} [Post ε] [Post β] (p : Bool) (m : String)
    (f : Unit → ExceptT ε SailM β) (hf : p = true → K s0 (f ())) :
    K s0 ((liftM (PreSail.sail_assert p m : SailM Unit) : ExceptT ε SailM Unit) >>= f) := by
  cases p
  · exact K_state (s0 := s0) _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ ag => ⟨rfl, ag⟩)
  · exact hf rfl

end Restricted
