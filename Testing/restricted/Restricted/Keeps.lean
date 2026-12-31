/- "This computation leaves the registers that hold rights alone", and the rules to combine such facts. -/
import Restricted.Pmp
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- The memory a run may change: all of it when `on` is false, else `[lo, hi)`. -/
class Scope where
  on : Bool
  lo : Nat
  hi : Nat

/-- Memory outside the window is as before. -/
def MemOk [Scope] (s t : St) : Prop :=
  ∀ a, (Scope.on = true ∧ (a < Scope.lo ∨ Scope.hi ≤ a)) → t.mem[a]? = s.mem[a]?

theorem MemOk.refl [Scope] (s : St) : MemOk s s := fun _ _ => rfl
theorem MemOk.trans [Scope] {a b c : St} (h : MemOk a b) (g : MemOk b c) : MemOk a c :=
  fun x hx => (g x hx).trans (h x hx)
theorem MemOk.of_eq [Scope] {s t : St} (h : t.mem = s.mem) : MemOk s t := fun _ _ => by rw [h]

/-- Registers `execute` run in User mode may not write. -/
def fixedRegs : List Register :=
  [.cur_privilege, .hart_state, .mtvec, .stvec, .medeleg, .mideleg, .satp, .pmpcfg_n, .pmpaddr_n,
   .misa, .mie, .mcounteren, .scounteren, .menvcfg, .senvcfg, .mseccfg, .mscratch, .sscratch,
   .mstateen0, .mstateen1, .mstateen2, .mstateen3, .sstateen0, .sstateen1, .sstateen2, .sstateen3,
   .mepc, .sepc]

/-- All of mstatus but FS (13-14), VS (9-10) and SD (63): float and vector code sets these. -/
def execMask : BitVec 64 := ~~~((3#64 <<< 9) ||| (3#64 <<< 13) ||| (1#64 <<< 63))

structure Same [Scope] (s0 s : St) : Prop where
  regs : ∀ r ∈ fixedRegs, s.regs.get? r = s0.regs.get? r
  mstatus : (s.regs.get? .mstatus).map (· &&& execMask) = (s0.regs.get? .mstatus).map (· &&& execMask)
  mem : MemOk s0 s

theorem Same.rfl' [Scope] (s : St) : Same s s := ⟨fun _ _ => rfl, rfl, MemOk.refl s⟩

/-- What a returned value must satisfy. Nothing, unless it can carry a trap. -/
class Post (α : Type) where P : α → Prop
instance (priority := low) postAny {α : Type} : Post α := ⟨fun _ => True⟩
/-- A trap asked for by `execute` carries the privilege it came from: User. -/
instance : Post ExecutionResult := ⟨fun r => ∀ p e pc, r = .Trap (p, e, pc) → p = .User⟩
instance {α β} [Post α] [Post β] : Post (α × β) := ⟨fun x => Post.P x.1 ∧ Post.P x.2⟩
instance {α β} [Post α] [Post β] : Post (α ⊕ β) :=
  ⟨fun | .inl a => Post.P a | .inr b => Post.P b⟩
instance {α β} [Post α] [Post β] : Post (Except α β) :=
  ⟨fun | .error a => Post.P a | .ok b => Post.P b⟩
instance {α β} [Post α] [Post β] : Post (Sail.Result α β) :=
  ⟨fun | .Ok a => Post.P a | .Err b => Post.P b⟩
instance {α} [Post α] : Post (ForInStep α) := ⟨fun | .done a => Post.P a | .yield a => Post.P a⟩

/-- The same for the outcome of a whole step. -/
instance : Post Step := ⟨fun | .Step_Execute (r, _) => Post.P r | _ => True⟩

/-- A monad whose computations can be shown to keep `Same s0`. -/
class KM (m : Type → Type) [Monad m] where
  K : {α : Type} → [Post α] → St → m α → Prop
  pure : ∀ {α} [Post α] {s0} {a : α}, Post.P a → K s0 (Pure.pure a : m α)
  bind : ∀ {α β} [Post α] [Post β] {s0} {x : m α} {f : α → m β},
    K s0 x → (∀ a, Post.P a → K s0 (f a)) → K s0 (x >>= f)

instance [Scope] : KM SailM where
  K {α _} s0 x := ∀ s, Same s0 s →
    match x s with
    | .ok a s' => Same s0 s' ∧ Post.P a
    | .error _ s' => Same s0 s'
  pure h s hs := ⟨hs, h⟩
  bind {α β _ _ s0 x f} hx hf s hs := by
    have h := hx s hs
    change match (EStateM.bind x f) s with | .ok a s' => _ | .error _ s' => _
    unfold EStateM.bind
    split <;> rename_i heq <;> split at heq <;> rename_i heq' <;> rw [heq'] at h
    · have := hf _ h.2 _ h.1; rw [heq] at this; exact this
    · cases heq
    · have := hf _ h.2 _ h.1; rw [heq] at this; exact this
    · cases heq; exact h

/-- `SailME ε`: early return carries an `ε`, which must satisfy its `Post` too. -/
instance [Scope] {ε : Type} [Post ε] : KM (ExceptT ε SailM) where
  K {α _} s0 x := KM.K (m := SailM) s0 (ExceptT.run x : SailM (Except ε α))
  pure h := KM.pure (m := SailM) h
  bind {α β _ _ s0 x f} hx hf := by
    refine KM.bind (m := SailM) hx (fun r hr => ?_)
    cases r with
    | ok a => exact hf a hr
    | error e => exact KM.pure (m := SailM) hr

section
variable [Scope]

/-- `K s0 x` for both monads. -/
abbrev K {m : Type → Type} [Monad m] [KM m] {α : Type} [Post α] (s0 : St) (x : m α) : Prop :=
  KM.K s0 x

/-- A `SailM` computation written where early return is expected (the model does this with
`internal_error`). -/
theorem K_raw {ε α} [Post ε] [Post α] {s0} {x : SailM (Except ε α)}
    (h : KM.K (m := SailM) s0 x) : KM.K (m := ExceptT ε SailM) s0 x := h

/- Primitives. -/

theorem K_at {s0 s : St} {α} [Post α] {x y : SailM α} (hs : Same s0 s) (e : x s = y s)
    (h : K s0 y) :
    match x s with | .ok a s' => Same s0 s' ∧ Post.P a | .error _ s' => Same s0 s' := by
  rw [e]; exact h s hs

theorem K_state {s0 : St} {α} [Post α] (x : SailM α)
    (h : ∀ s, match x s with
      | .ok a s' => (s'.regs = s.regs ∧ s'.mem = s.mem) ∧ Post.P a
      | .error _ s' => s'.regs = s.regs ∧ s'.mem = s.mem) : K s0 x := by
  intro s hs
  have h := h s
  split <;> rename_i heq <;> rw [heq] at h
  · exact ⟨⟨fun r hr => by rw [h.1.1]; exact hs.regs r hr, by rw [h.1.1]; exact hs.mstatus,
      hs.mem.trans (.of_eq h.1.2)⟩, h.2⟩
  · exact ⟨fun r hr => by rw [h.1]; exact hs.regs r hr, by rw [h.1]; exact hs.mstatus,
      hs.mem.trans (.of_eq h.2)⟩

theorem K_writeReg {s0 : St} (r : Register) (v : RegisterType r)
    (h1 : r ∉ fixedRegs) (h2 : r ≠ .mstatus) : K s0 (writeReg r v : SailM PUnit) := by
  intro s hs
  refine ⟨⟨fun q hq => ?_, ?_, hs.mem⟩, trivial⟩
  · have : r ≠ q := fun e => h1 (e ▸ hq)
    change (s.regs.insert r v).get? q = _
    rw [Std.ExtDHashMap.get?_insert]
    simp [this]
    exact hs.regs q hq
  · change ((s.regs.insert r v).get? .mstatus).map _ = _
    rw [Std.ExtDHashMap.get?_insert]
    simp [h2]
    exact hs.mstatus

/-- Writing mstatus is fine when only FS, VS, SD differ from what is there. -/
theorem K_writeMstatus {s0 : St} (f : BitVec 64 → BitVec 64)
    (hf : ∀ v, f v &&& execMask = v &&& execMask) :
    K s0 (readReg .mstatus >>= fun v => writeReg .mstatus (f v) : SailM PUnit) := by
  intro s hs
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get]
  cases hm : s.regs.get? .mstatus with
  | none => exact hs
  | some v =>
    refine ⟨⟨fun q hq => ?_, ?_, hs.mem⟩, trivial⟩
    · have : Register.mstatus ≠ q := fun e => by subst e; simp [fixedRegs] at hq
      change (s.regs.insert .mstatus (f v)).get? q = _
      rw [Std.ExtDHashMap.get?_insert]
      simp [this]
      exact hs.regs q hq
    · change ((s.regs.insert .mstatus (f v)).get? .mstatus).map _ = _
      rw [Std.ExtDHashMap.get?_insert]
      simp [hf, ← hs.mstatus, hm]

/- mstatus: only FS, VS and SD may be written by an instruction. -/

theorem update_mask (v : BitVec 64) (s n : Nat) (y : BitVec n)
    (h : ((BitVec.allOnes n).zeroExtend 64 <<< s) &&& execMask = 0#64) :
    Sail.BitVec.updateSubrange' v s n y &&& execMask = v &&& execMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun z => z.getLsbD i) h
  have hy : n ≤ i - s → y.getLsbD (i - s) = false := fun hn => BitVec.getLsbD_of_ge y _ hn
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.truncate_eq_setWidth, BitVec.getLsbD_zero] at e ⊢
  cases hm : execMask.getLsbD i
  · simp
  · rw [hm] at e
    grind

theorem mstatus_vs (v : BitVec 64) (x : BitVec (10 - 9 + 1)) :
    Sail.BitVec.updateSubrange v 10 9 x &&& execMask = v &&& execMask :=
  update_mask v 9 _ x (by decide)

theorem mstatus_fs (v : BitVec 64) (x : BitVec (14 - 13 + 1)) :
    Sail.BitVec.updateSubrange v 14 13 x &&& execMask = v &&& execMask :=
  update_mask v 13 _ x (by decide)

theorem mstatus_sd (v : BitVec 64) (x : BitVec (63 - 63 + 1)) :
    Sail.BitVec.updateSubrange v 63 63 x &&& execMask = v &&& execMask :=
  update_mask v 63 _ x (by decide)

theorem K_mstatus {s0 : St} {β} [Post β] (f : BitVec 64 → BitVec 64) (g : PUnit → SailM β)
    (hf : ∀ v, f v &&& execMask = v &&& execMask) (hg : ∀ u, K s0 (g u)) :
    K s0 ((readReg .mstatus : SailM _) >>= fun v => writeReg .mstatus (f v) >>= g) := by
  have h := KM.bind (m := SailM) (K_writeMstatus (s0 := s0) f hf) (fun u _ => hg u)
  intro s hs
  have h := h s hs
  simp only [bind, EStateM.bind] at h ⊢
  cases hr : (readReg .mstatus : SailM _) s <;> rw [hr] at h <;> exact h

theorem K_readReg {s0 : St} (r : Register) [Post (RegisterType r)]
    (hp : ∀ a : RegisterType r, Post.P a) : K s0 (readReg r : SailM (RegisterType r)) := by
  refine K_state _ (fun s => ?_)
  simp only [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get]
  cases s.regs.get? r with
  | none => exact ⟨rfl, rfl⟩
  | some v => exact ⟨⟨rfl, rfl⟩, hp v⟩

/-- Reading the privilege level in a User run gives User. -/
theorem K_readPriv {s0 : St} (h0 : s0.regs.get? .cur_privilege = some .User) {β} [Post β]
    (f : Privilege → SailM β) (hf : K s0 (f .User)) :
    K s0 ((readReg .cur_privilege : SailM _) >>= f) := by
  intro s hs
  have hp : s.regs.get? .cur_privilege = some .User :=
    (hs.regs _ (by simp [fixedRegs])).trans h0
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, hp]
  exact hf s hs

theorem K_lift {ε α} [Post ε] [Post α] {s0} {x : SailM α} (h : K s0 x) :
    K s0 (liftM x : ExceptT ε SailM α) := by
  refine KM.bind (m := SailM) h (fun a ha => KM.pure (m := SailM) ?_)
  exact ha

theorem K_readPrivE {s0 : St} (h0 : s0.regs.get? .cur_privilege = some .User) {ε β} [Post ε] [Post β]
    (f : Privilege → ExceptT ε SailM β) (hf : K s0 (f .User)) :
    K s0 ((liftM (readReg .cur_privilege : SailM _) : ExceptT ε SailM _) >>= f) := by
  show KM.K (m := SailM) s0 (ExceptT.run _ : SailM (Except ε β))
  intro s hs
  have hp : s.regs.get? .cur_privilege = some .User :=
    (hs.regs _ (by simp [fixedRegs])).trans h0
  have e : ExceptT.run ((liftM (readReg .cur_privilege : SailM _) : ExceptT ε SailM _) >>= f) s
      = ExceptT.run (f .User) s := by
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind, readReg,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, hp, Pure.pure, EStateM.pure]
  exact K_at hs e (hf)

theorem K_run {s0} {α} [Post α] (x : SailME α α) (h : K s0 x) : K s0 (SailME.run x) := by
  refine KM.bind (m := SailM) h (fun r hr => ?_)
  match r, hr with
  | .ok a, hr => exact KM.pure (m := SailM) hr
  | .error (.inr a), hr => exact KM.pure (m := SailM) hr
  | .error (.inl e), _ => exact K_state _ (fun s => ⟨rfl, rfl⟩)

theorem K_throwE {s0} {ε α} [Post ε] [Post α] (e : ε) (h : Post.P e) :
    K s0 (SailME.throw e : SailME ε α) := by
  exact KM.pure (m := SailM)
    (show Post.P (Except.error (Sum.inr e) : Except (Sail.Error exception ⊕ ε) α) from h)

theorem K_ite {m} [Monad m] [KM m] {α} [Post α] {s0} {c : Prop} [Decidable c] {x y : m α}
    (hx : c → K s0 x) (hy : ¬c → K s0 y) : K s0 (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem K_dite {m} [Monad m] [KM m] {α} [Post α] {s0} {c : Prop} [Decidable c] {x : c → m α}
    {y : ¬c → m α} (hx : ∀ h, K s0 (x h)) (hy : ∀ h, K s0 (y h)) : K s0 (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem K_errorE {s0} {ε α} [Post ε] [Post α] (e : Error exception) :
    K s0 (throw e : SailME ε α) := by
  exact KM.pure (m := SailM)
    (show Post.P (Except.error (Sum.inl e) : Except (Sail.Error exception ⊕ ε) α) from trivial)

/- Loops. -/

theorem K_forIn' {m} [Monad m] [KM m] {β} [Post β] {s0} (r : IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → m (ForInStep β)) (hi : Post.P init)
    (hf : ∀ i h b, Post.P b → K s0 (f i h b)) : K s0 (forIn' r init f) := by
  change K s0 (IntRange.forIn' r init f)
  unfold IntRange.forIn'
  dsimp only
  have key : ∀ (b : β) (i : Int) (hs : (i - r.start) % r.step = 0), Post.P b →
      K s0 (IntRange.forIn'.loop r f b i hs) := by
    intro b i hs
    induction b, i, hs using IntRange.forIn'.loop.induct r with
    | case1 b i hs h ih =>
      intro hb
      rw [IntRange.forIn'.loop, dif_pos h]
      refine KM.bind (hf i h b hb) (fun x hx => ?_)
      cases x with
      | done b' => exact KM.pure hx
      | yield b' => exact ih b' hx
    | case2 b i hs h =>
      intro hb
      rw [IntRange.forIn'.loop, dif_neg h]
      exact KM.pure hb
  exact key _ _ _ hi

theorem K_forIn {m} [Monad m] [KM m] {β} [Post β] {s0} (r : IntRange) (init : β)
    (f : Int → β → m (ForInStep β)) (hi : Post.P init)
    (hf : ∀ i b, Post.P b → K s0 (f i b)) : K s0 (forIn r init f) :=
  K_forIn' r init (fun i _ b => f i b) hi (fun i _ b h => hf i b h)

theorem K_listForM {m} [Monad m] [KM m] {α} {s0} (l : List α) (f : α → m PUnit)
    (hf : ∀ a, K s0 (f a)) : K s0 (l.forM f) := by
  induction l with
  | nil => exact KM.pure (m := m) trivial
  | cons a l ih => exact KM.bind (m := m) (hf a) (fun _ _ => ih)

theorem K_untilFuelM {m} [Monad m] [KM m] {α} [Post α] {s0} (n : Nat) (c : α → m Bool) (init : α)
    (f : α → m α) (hi : Post.P init) (hc : ∀ a, Post.P a → K s0 (c a))
    (hf : ∀ a, Post.P a → K s0 (f a)) : K s0 (untilFuelM n c init f) := by
  unfold untilFuelM
  have key : ∀ (k : Nat) (a : α), Post.P a → @KM.K m _ _ α _ s0 (@untilFuelM.go m α _ c f a k) := by
    intro k
    induction k with
    | zero =>
      intro a ha; rw [untilFuelM.go.eq_1]
      exact KM.bind (m := m) (KM.pure (m := m) ha) (fun _ h => KM.pure (m := m) h)
    | succ k ih =>
      intro a ha; rw [untilFuelM.go.eq_2]
      refine KM.bind (m := m) (hf a ha) (fun x hx => KM.bind (m := m) (hc x hx) (fun b _ => ?_))
      split
      · exact KM.pure (m := m) hx
      · exact ih x hx
  exact key _ _ hi

end

end Restricted
