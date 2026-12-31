/- The primitives of the Sail monad that generated code uses, one lemma each. The names `keeps.*`
are what the generator in Gen.lean looks up. -/
import Restricted.Keeps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

theorem K_modify {s0 : St} (f : St → St) (h : ∀ s, (f s).regs = s.regs) :
    K s0 (modify f : SailM PUnit) :=
  K_state _ (fun s => ⟨h s, trivial⟩)

theorem K_error {s0 : St} {α} [Post α] (e : Error exception) : K s0 (throw e : SailM α) :=
  K_state _ (fun _ => rfl)

theorem K_choose {s0 : St} (p : Primitive) [Post p.reflect] (h : ∀ a : p.reflect, Post.P a) :
    K s0 (PreSail.choose p : SailM p.reflect) :=
  K_state _ (fun _ => ⟨rfl, h _⟩)

/-- A computation that leaves all registers alone. -/
def Still {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with | .ok _ s' => s'.regs = s.regs | .error _ s' => s'.regs = s.regs

/-- A computation that changes no register of `fixedRegs` and no mstatus field of `execMask`. -/
def Harmless {α} (x : SailM α) : Prop :=
  ∀ s : St, match x s with | .ok _ t => Same s t | .error _ t => Same s t

/-- ASSUMPTION about the model. It declares four platform hooks as bare axioms (RiscvExtras.lean);
nothing is known about them. We assume only that they keep `Same`: they may change any other
register, and memory. -/
class QuietHooks : Prop where
  term_write : ∀ {α : Type} (x : α), Harmless (plat_term_write x)
  load_reservation : ∀ a n, Harmless (load_reservation a n)
  cancel_reservation : ∀ u, Harmless (cancel_reservation u)
  random_bits : ∀ u, Harmless (get_16_random_bits u)

theorem Same.trans {a b c : St} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.mstatus.trans h.mstatus⟩

theorem K_harmless {s0 : St} {α} [Post α] (x : SailM α) (h : Harmless x) (hp : ∀ a : α, Post.P a) :
    K s0 x := by
  intro s hs
  have := h s
  split <;> rename_i heq <;> rw [heq] at this
  · exact ⟨hs.trans this, hp _⟩
  · exact hs.trans this

abbrev User (s0 : St) : Prop := s0.regs.get? .cur_privilege = some .User

theorem K_still {s0 : St} {α} [Post α] (x : SailM α) (h : Still x) (hp : ∀ a : α, Post.P a) :
    K s0 x := by
  refine K_state _ (fun s => ?_)
  have := h s
  split <;> rename_i heq <;> rw [heq] at this
  · exact ⟨this, hp _⟩
  · exact this

theorem still_pure {α} (a : α) : Still (pure a : SailM α) := fun _ => rfl
theorem still_throw {α} (e : Error exception) : Still (throw e : SailM α) := fun _ => rfl
theorem still_modify (f : St → St) (h : ∀ s, (f s).regs = s.regs) :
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
    cases hfs : f a s1 <;> rw [hfs] at h2 <;> exact h2.trans h
  | error e s1 => rw [hxs] at h; exact h

theorem still_writeByte (a : Nat) (v : BitVec 8) :
    Still (PreSail.writeByte a v : SailM PUnit) := fun _ => rfl

theorem still_readByte (a : Nat) : Still (PreSail.readByte a : SailM (BitVec 8)) := by
  intro s
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? a <;> exact rfl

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
variable {s0 : St} (h0 : User s0)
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
  K_state _ (fun _ => rfl)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector (n : Nat) :
    K s0 (PreSail.undefined_bitvector n : SailM (BitVec n)) :=
  K_state _ (fun _ => ⟨rfl, trivial⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.sail_barrier {α} (a : α) :
    K s0 (PreSail.sail_barrier a : SailM Unit) :=
  K_still _ (still_pure _) (fun _ => trivial)

theorem keeps.LeanRV64D.Functions.internal_error {α} [Post α] (f : String) (l : Int) (m : String) :
    K s0 (_root_.LeanRV64D.Functions.internal_error f l m : SailM α) := by
  have _ := h0
  refine K_state _ (fun _ => ?_)
  unfold _root_.LeanRV64D.Functions.internal_error
  exact rfl

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.readBytes (n a : Nat) :
    K s0 (PreSail.readBytes n a : SailM (BitVec (8 * n) × Option Bool)) := by
  have _ := h0
  exact K_still _ (still_readBytes n a) (fun _ => ⟨trivial, trivial⟩)

theorem keeps.Sail.ConcurrencyInterfaceV1.PreSail.writeByte (a : Nat) (v : BitVec 8) :
    K s0 (PreSail.writeByte a v : SailM PUnit) := by
  have _ := h0
  exact K_still _ (still_writeByte a v) (fun _ => trivial)

theorem keeps.plat_term_write [QuietHooks] {α : Type} (x : α) : K s0 (plat_term_write x) :=
  K_harmless _ (QuietHooks.term_write x) (fun _ => trivial)

theorem keeps.load_reservation [QuietHooks] (a : Arch.pa) (n : Nat) :
    K s0 (load_reservation a n) :=
  K_harmless _ (QuietHooks.load_reservation a n) (fun _ => trivial)

theorem keeps.cancel_reservation [QuietHooks] (u : Unit) : K s0 (cancel_reservation u) :=
  K_harmless _ (QuietHooks.cancel_reservation u) (fun _ => trivial)

theorem keeps.get_16_random_bits [QuietHooks] (u : Unit) : K s0 (get_16_random_bits u) :=
  K_harmless _ (QuietHooks.random_bits u) (fun _ => trivial)

end

end Restricted
