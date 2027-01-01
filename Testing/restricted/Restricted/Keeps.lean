/- "This computation leaves the registers that hold rights alone", and the rules to combine such facts. -/
import Restricted.Pmp
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- What a proof watches. `on`: memory outside `[lo, hi)` is not written. `par`: and not read,
in the sense that two states equal up to it run alike. -/
class Scope where
  on : Bool
  lo : Nat
  hi : Nat
  par : Bool
  par_on : par = true → on = true
  /-- `dev`: the device registers are not written -/
  dev : Bool
  dev_on : dev = true → on = true

/-- The registers the model keeps its devices in: CLINT, the simple interrupt generator, HTIF. -/
def devRegs : List Register :=
  [.mtimecmp, .mip, .sig_meip, .sig_seip, .htif_tohost, .htif_done, .htif_exit_code,
   .htif_cmd_write, .htif_payload_writes, .htif_tohost_base]

/-- No register is lost: what the state held, it still holds. -/
def Present (s t : St) : Prop := ∀ r, s.regs.get? r ≠ none → t.regs.get? r ≠ none

theorem Present.insert (s : St) (r : Register) (v : RegisterType r) :
    Present s { s with regs := s.regs.insert r v } := by
  intro q h
  change (s.regs.insert r v).get? q ≠ none
  rw [Std.ExtDHashMap.get?_insert]
  split
  · simp
  · exact h

/-- no byte of memory goes away -/
def NoLoss (s t : St) : Prop := ∀ a : Nat, (s.mem[a]?).isSome = true → (t.mem[a]?).isSome = true

/-- Memory outside the window, and the devices when watched, are as before; no register and no
byte of memory is lost. -/
def MemOk [Scope] (s t : St) : Prop :=
  (∀ a, (Scope.on = true ∧ (a < Scope.lo ∨ Scope.hi ≤ a)) → t.mem[a]? = s.mem[a]?) ∧
  (Scope.dev = true → ∀ r ∈ devRegs, t.regs.get? r = s.regs.get? r) ∧ Present s t ∧ NoLoss s t

theorem MemOk.refl [Scope] (s : St) : MemOk s s :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h, fun _ h => h⟩
theorem MemOk.trans [Scope] {a b c : St} (h : MemOk a b) (g : MemOk b c) : MemOk a c :=
  ⟨fun x hx => (g.1 x hx).trans (h.1 x hx), fun d r hr => (g.2.1 d r hr).trans (h.2.1 d r hr), fun r x => g.2.2.1 r (h.2.2.1 r x), fun a x => g.2.2.2 a (h.2.2.2 a x)⟩
theorem MemOk.of_eq [Scope] {s t : St} (m : t.mem = s.mem) (g : t.regs = s.regs) : MemOk s t :=
  ⟨fun _ _ => by rw [m], fun _ _ _ => by rw [g], fun _ h => by rw [g]; exact h,
    fun _ h => by rw [m]; exact h⟩

/-- A write to a register that is not a device's. -/
theorem MemOk.write [Scope] (s : St) (r : Register) (v : RegisterType r)
    (h : Scope.dev = true → r ∉ devRegs) : MemOk s { s with regs := s.regs.insert r v } := by
  refine ⟨fun _ _ => rfl, fun d q hq => ?_, .insert s r v, fun _ h => h⟩
  have ne : r ≠ q := fun e => h d (e ▸ hq)
  change (s.regs.insert r v).get? q = _
  rw [Std.ExtDHashMap.get?_insert]
  simp [ne]

/- Two states a program confined to `[lo, hi)` cannot tell apart. -/

/-- Everything is equal except memory outside the window. -/
structure Agree (lo hi : Nat) (s t : St) : Prop where
  regs : s.regs = t.regs
  choice : s.choiceState = t.choiceState
  tags : s.tags = t.tags
  cycles : s.cycleCount = t.cycleCount
  output : s.sailOutput = t.sailOutput
  mem : ∀ x, lo ≤ x → x < hi → s.mem[x]? = t.mem[x]?

/-- Two runs end alike: the same value or the same model error, in states that agree. A trap is a
value here (`.ok`), with its cause and target in the registers. -/
def Alike {α} (lo hi : Nat) :
    EStateM.Result (Error exception) St α → EStateM.Result (Error exception) St α → Prop
  | .ok a s, .ok b t => a = b ∧ Agree lo hi s t
  | .error e s, .error f t => e = f ∧ Agree lo hi s t
  | _, _ => False

theorem Agree.insert {lo hi : Nat} {s t : St} (h : Agree lo hi s t) (r : Register)
    (v : RegisterType r) :
    Agree lo hi { s with regs := s.regs.insert r v } { t with regs := t.regs.insert r v } :=
  ⟨congrArg (·.insert r v) h.regs, h.choice, h.tags, h.cycles, h.output, h.mem⟩

/-- Registers `execute` run in User mode may not write. -/
def fixedRegs : List Register :=
  [.pma_regions, .mcountinhibit, .minstretcfg, .cur_privilege, .hart_state, .mtvec, .stvec, .medeleg, .mideleg, .satp, .pmpcfg_n, .pmpaddr_n,
   .misa, .mie, .mcounteren, .scounteren, .menvcfg, .senvcfg, .mseccfg, .mscratch, .sscratch,
   .mstateen0, .mstateen1, .mstateen2, .mstateen3, .sstateen0, .sstateen1, .sstateen2, .sstateen3,
   .mepc, .sepc, .htif_tohost_base]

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

/-- One run from a state that keeps `s0`: it still does, and the value is as promised. -/
def Keeps [Scope] {α} [Post α] (s0 : St) (x : SailM α) : Prop :=
  ∀ s, Same s0 s →
    match x s with
    | .ok a s' => Same s0 s' ∧ Post.P a
    | .error _ s' => Same s0 s'

/-- Two runs, from such a state and from one that agrees with it, end alike. -/
def Par [Scope] {α} (s0 : St) (x : SailM α) : Prop :=
  Scope.par = true → ∀ s t, Same s0 s → Agree Scope.lo Scope.hi s t →
    Alike Scope.lo Scope.hi (x s) (x t)

/-- Bind, using a fact about what the first part returns. -/
theorem bind_fact [Scope] {α β} [Post α] [Post β] {s0 : St} {x : SailM α} {f : α → SailM β}
    (Q : α → Prop) (hx : Keeps s0 x ∧ Par s0 x)
    (q : ∀ a s t, Same s0 s → x s = .ok a t → Q a)
    (hf : ∀ a, Post.P a → Q a → Keeps s0 (f a) ∧ Par s0 (f a)) :
    Keeps s0 (x >>= f) ∧ Par s0 (x >>= f) := by
  constructor
  · intro s hs
    have k := hx.1 s hs
    change match (EStateM.bind x f) s with | .ok _ _ => _ | .error _ _ => _
    unfold EStateM.bind
    cases e : x s with
    | error er t => rw [e] at k; exact k
    | ok a t => rw [e] at k; exact (hf a k.2 (q a s t hs e)).1 t k.1
  · intro par s t hs ag
    have p := hx.2 par s t hs ag
    have k := hx.1 s hs
    change Alike _ _ (EStateM.bind x f s) (EStateM.bind x f t)
    unfold EStateM.bind
    cases e1 : x s with
    | error er s1 =>
      rw [e1] at p
      cases e2 : x t with
      | error er2 t1 => rw [e2] at p; exact p
      | ok b t1 => rw [e2] at p; exact p.elim
    | ok a s1 =>
      rw [e1] at p k
      cases e2 : x t with
      | error er2 t1 => rw [e2] at p; exact p.elim
      | ok b t1 =>
        rw [e2] at p
        obtain ⟨rfl, ag1⟩ := p
        exact (hf a k.2 (q a s s1 hs e1)).2 par s1 t1 k.1 ag1

instance [Scope] : KM SailM where
  K {α _} s0 x := Keeps s0 x ∧ Par s0 x
  pure h := ⟨fun s hs => ⟨hs, h⟩, fun _ _ _ _ ag => ⟨rfl, ag⟩⟩
  bind hx hf := bind_fact (fun _ => True) hx (fun _ _ _ _ _ => trivial) (fun a ha _ => hf a ha)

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

/-- A computation that depends on the registers only, state for state. -/
theorem K_state {s0 : St} {α} [Post α] (x : SailM α)
    (h : ∀ s, match x s with
      | .ok a s' => (s'.regs = s.regs ∧ s'.mem = s.mem) ∧ Post.P a
      | .error _ s' => s'.regs = s.regs ∧ s'.mem = s.mem)
    (p : Scope.par = true → ∀ s t, Agree Scope.lo Scope.hi s t →
      Alike Scope.lo Scope.hi (x s) (x t)) : K s0 x := by
  refine ⟨fun s hs => ?_, fun par s t _ ag => p par s t ag⟩
  have h := h s
  split <;> rename_i heq <;> rw [heq] at h
  · exact ⟨⟨fun r hr => by rw [h.1.1]; exact hs.regs r hr, by rw [h.1.1]; exact hs.mstatus,
      hs.mem.trans (.of_eq h.1.2 h.1.1)⟩, h.2⟩
  · exact ⟨fun r hr => by rw [h.1]; exact hs.regs r hr, by rw [h.1]; exact hs.mstatus,
      hs.mem.trans (.of_eq h.2 h.1)⟩

theorem K_writeReg {s0 : St} (r : Register) (v : RegisterType r)
    (h1 : r ∉ fixedRegs) (h2 : r ≠ .mstatus)
    (h3 : Scope.dev = true → r ∉ devRegs := by intro _; decide) :
    K s0 (writeReg r v : SailM PUnit) := by
  refine ⟨fun s hs => ?_, fun _ s t _ ag => ⟨rfl, ag.insert r v⟩⟩
  refine ⟨⟨fun q hq => ?_, ?_, hs.mem.trans (.write s r v h3)⟩, trivial⟩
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
  refine ⟨fun s hs => ?_, fun _ s t _ ag => ?_⟩
  case refine_2 =>
    simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
      EStateM.get, ← ag.regs]
    cases s.regs.get? .mstatus with
    | none => exact ⟨rfl, ag⟩
    | some v => exact ⟨rfl, ag.insert _ _⟩
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get]
  cases hm : s.regs.get? .mstatus with
  | none => exact hs
  | some v =>
    refine ⟨⟨fun q hq => ?_, ?_, hs.mem.trans (.write s .mstatus _ (fun _ => by decide))⟩, trivial⟩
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
  rw [← bind_assoc]
  exact KM.bind (m := SailM) (K_writeMstatus (s0 := s0) f hf) (fun u _ => hg u)

theorem K_readReg {s0 : St} (r : Register) [Post (RegisterType r)]
    (hp : ∀ a : RegisterType r, Post.P a) : K s0 (readReg r : SailM (RegisterType r)) := by
  refine K_state _ (fun s => ?_) (fun _ s t ag => ?_)
  all_goals simp only [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get]
  · cases s.regs.get? r with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨⟨rfl, rfl⟩, hp v⟩
  · rw [← ag.regs]
    cases s.regs.get? r with
    | none => exact ⟨rfl, ag⟩
    | some v => exact ⟨rfl, ag⟩

/-- In a User run, reading the privilege level gives User. -/
theorem read_user {s : St} (hp : s.regs.get? .cur_privilege = some .User) {β}
    (f : Privilege → SailM β) :
    ((readReg .cur_privilege : SailM _) >>= f) s = f .User s := by
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, hp]
  rfl

theorem K_readPriv {s0 : St} (h0 : s0.regs.get? .cur_privilege = some .User) {β} [Post β]
    (f : Privilege → SailM β) (hf : K s0 (f .User)) :
    K s0 ((readReg .cur_privilege : SailM _) >>= f) := by
  have user : ∀ s, Same s0 s → s.regs.get? .cur_privilege = some .User :=
    fun s hs => (hs.regs _ (by simp [fixedRegs])).trans h0
  refine ⟨fun s hs => ?_, fun par s t hs ag => ?_⟩
  · rw [read_user (user s hs)]; exact hf.1 s hs
  · rw [read_user (user s hs), read_user (ag.regs ▸ user s hs)]; exact hf.2 par s t hs ag

theorem K_lift {ε α} [Post ε] [Post α] {s0} {x : SailM α} (h : K s0 x) :
    K s0 (liftM x : ExceptT ε SailM α) := by
  refine KM.bind (m := SailM) h (fun a ha => KM.pure (m := SailM) ?_)
  exact ha

theorem run_lift_bind {ε α β} (x : SailM α) (g : α → ExceptT ε SailM β) :
    ExceptT.run ((liftM x : ExceptT ε SailM α) >>= g) = x >>= fun a => ExceptT.run (g a) := by
  funext s
  change EStateM.bind (EStateM.map Except.ok x) (ExceptT.bindCont g) s
    = EStateM.bind x (fun a => ExceptT.run (g a)) s
  unfold EStateM.bind EStateM.map
  cases x s <;> rfl

theorem K_readPrivE {s0 : St} (h0 : s0.regs.get? .cur_privilege = some .User) {ε β} [Post ε] [Post β]
    (f : Privilege → ExceptT ε SailM β) (hf : K s0 (f .User)) :
    K s0 ((liftM (readReg .cur_privilege : SailM _) : ExceptT ε SailM _) >>= f) := by
  show KM.K (m := SailM) s0 (ExceptT.run _ : SailM (Except ε β))
  have e := run_lift_bind (readReg .cur_privilege : SailM _) f
  rw [e]
  exact K_readPriv h0 (fun p => ExceptT.run (f p)) hf

theorem K_run {s0} {α} [Post α] (x : SailME α α) (h : K s0 x) : K s0 (SailME.run x) := by
  refine KM.bind (m := SailM) h (fun r hr => ?_)
  match r, hr with
  | .ok a, hr => exact KM.pure (m := SailM) hr
  | .error (.inr a), hr => exact KM.pure (m := SailM) hr
  | .error (.inl e), _ => exact K_state _ (fun s => ⟨rfl, rfl⟩) (fun _ _ _ ag => ⟨rfl, ag⟩)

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
