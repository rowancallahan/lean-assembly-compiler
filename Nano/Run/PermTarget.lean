/- The target-neutral part of a PERMISSION target: a target over any machine `M` whose fetches need executable bytes
(`X`) and whose loads / stores need readable-writable bytes (`W`).  Used by the rv2arm target (ArmTarget.lean), the
native AArch64 target (NatTarget.lean) and the x86-64 target (Testing/x86/X86K/XTarget.lean); nothing here mentions an
instruction set.
* `FetchX`, `Keep`, `GoesK`: "the machine runs to the observable state `o`, keeping the permissions" (the conclusion
  of every abstract step fact: `A64Sem`, `A64SemN`, `X86Sem`); `jumpTo`.
* `InBlocks`, `PermLoader`: the loader contract (code executable, the call's data blocks readable / writable).
* `DataK`, `PermOK`, `perm_keep`: the invariant along `Rel`; `perm_m0_obs`, `perm_inv_init`: the `m0_obs` and
  `inv_init` laws of such a target, once.
* `ofInt_toNat'`, `wr_zero`, `ea_wrap`: J-state arithmetic of the step proofs.
* `ObsMem.store8_mem`, `ObsMem.store1_mem`: the memory relation after an 8-byte / a byte store, for ANY new
  observation with that memory (the pc after the store is the target's business). -/
import Nano.Run.HostOn
import Nano.Run.ReturnTo
namespace JT
open Proven.Top SimW CallProbe

variable {M : Machine} {X W : M.State → Nat → Prop}

/-! ## runs that keep the permissions -/

/-- the bytes `pc .. pc + n − 1` are fetchable (`X`: executable) -/
def FetchX (M : Machine) (X : M.State → Nat → Prop) (s : M.State) (n : Nat) : Prop :=
  ∀ k < n, X s ((M.observe s).programCounter.toNat + k)

/-- a run keeps the permissions (`X`: executable, `W`: readable and writable bytes) -/
def Keep {M : Machine} (X W : M.State → Nat → Prop) (s s' : M.State) : Prop :=
  (∀ a, X s a → X s' a) ∧ (∀ a, W s a → W s' a)

/-- the machine runs from `s` to a configured state that shows `o`, keeping the permissions -/
def GoesK (M : Machine) (X W : M.State → Nat → Prop) (s : M.State) (o : MachineState) : Prop :=
  ∃ s', Runs M s s' ∧ M.configured s' ∧ M.observe s' = o ∧ Keep X W s s'

/-- `GoesK`, and every step on the way starts inside the `n` bytes at the program counter of `s` (the instruction or block) -/
def GoesIn (M : Machine) (X W : M.State → Nat → Prop) (n : Nat) (s : M.State) (o : MachineState) : Prop :=
  ∃ s', RunsIn M (M.observe s).programCounter.toNat n s s' ∧ M.configured s' ∧ M.observe s' = o ∧ Keep X W s s'
theorem GoesIn.k {M : Machine} {X W : M.State → Nat → Prop} {n : Nat} {s : M.State} {o : MachineState} (h : GoesIn M X W n s o) : GoesK M X W s o :=
  let ⟨t, r, h⟩ := h; ⟨t, r.runs, h⟩

/-- `o` after a jump to `t` that writes no register -/
def jumpTo (o : MachineState) (t : UInt64) : MachineState := ⟨t, o.register, o.memory⟩

/-! ## the loader contract and the invariant -/

/-- byte `a` is in one of the call's data blocks (input, output, work) -/
def InBlocks (call : Call) (a : Nat) : Prop :=
  (call.inputAddress.toNat ≤ a ∧ a < call.inputAddress.toNat + call.inputLength) ∨
  (call.outputAddress.toNat ≤ a ∧ a < call.outputAddress.toNat + call.outputLength) ∨
  (call.workAddress.toNat ≤ a ∧ a < call.workAddress.toNat + call.workLength)

/-- **the loader contract** on one start state (an ASSUMPTION about the loader / shim, not a machine fact): the code
bytes are executable and the input, output and work blocks readable and writable.  `StartCorrect` constrains only what
`observe` shows; on a machine with unobservable permissions (DeepMind's W^X model) the top theorems hold for the start
states that meet it (`CompileCorrectP`); for a model without permissions (X = W = True) it always holds. -/
def PermLoader {M : Machine} (X W : M.State → Nat → Prop) (s : M.State) (call : Call) (code _x : List UInt8) : Prop :=
  (∀ a, (M.observe s).programCounter.toNat ≤ a → a < (M.observe s).programCounter.toNat + code.length → X s a) ∧
  (∀ a, InBlocks call a → W s a)

/-- byte `a` is one of the layout's data bytes (work cells, input, output) -/
def DataK (K : LayW) (a : Nat) : Prop :=
  (K.lo ≤ a ∧ a < K.hi) ∨ (K.ib ≤ a ∧ a < K.ib + K.il) ∨ (K.ob ≤ a ∧ a < K.ob + K.ol)

/-- the permissions the blocks need: the `n` code bytes at `K.base` executable, the data bytes readable/writable -/
def PermOK {M : Machine} (X W : M.State → Nat → Prop) (K : LayW) (n : Nat) (s : M.State) : Prop :=
  (∀ a, K.base ≤ a → a < K.base + n → X s a) ∧ (∀ a, DataK K a → W s a)

theorem perm_keep {K : LayW} {n : Nat} {s s' : M.State} (h : PermOK X W K n s) (hk : Keep X W s s') :
    PermOK X W K n s' :=
  ⟨fun a h1 h2 => hk.1 a (h.1 a h1 h2), fun a ha => hk.2 a (h.2 a ha)⟩

/-- the `m0_obs` law of a target whose entry memory `m0` is what `observe` shows -/
theorem perm_m0_obs (s : M.State) (a : Nat) : (M.observe s).memory (UInt64.ofNat a) =
    (((M.observe s).memory (UInt64.ofNat a)).map UInt8.toBitVec).map UInt8.ofBitVec := by
  cases (M.observe s).memory (UInt64.ofNat a) <;> rfl

/-- the `inv_init` law of a permission target: the loader contract gives `PermOK` on a layout whose data lies in the
call's blocks -/
theorem perm_inv_init {K : LayW} {s : M.State} {call : Call} {code x : List UInt8} (sc : StartCorrect M s call code x)
    (hld : PermLoader X W s call code x) (hb : K.base = (M.observe s).programCounter.toNat)
    (hlo : K.lo = call.workAddress.toNat) (hhi : K.hi ≤ call.workAddress.toNat + call.workLength)
    (hib : K.ib = call.inputAddress.toNat) (hil : K.il = x.length) (hob : K.ob = call.outputAddress.toNat)
    (hol : K.ol ≤ call.outputLength) : PermOK X W K code.length s := by
  obtain ⟨hx, hw⟩ := hld
  have hxl := sc.inputLength
  refine ⟨fun a h1 h2 => hx a (by omega) (by omega), fun a ha => hw a ?_⟩
  unfold DataK at ha; unfold InBlocks; omega

/-! ## J-state facts every target's step proofs use -/

theorem ofInt_toNat' (f : Int) : (UInt64.ofInt f).toNat = (f % 2 ^ 64).toNat := by
  simp [UInt64.ofInt]; omega

theorem wr_zero (s : CallProbe.St) (val : UInt64) : CallProbe.wr s 0 val = s := by simp [CallProbe.wr]

theorem ea_wrap (x : UInt64) (imm : Int) (h0 : 0 ≤ (x.toNat : Int) + imm) (h1 : (x.toNat : Int) + imm < 2 ^ 64) :
    UInt64.ofNat (CallProbe.ea x imm) = x + UInt64.ofInt imm := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, ofInt_toNat']; simp [CallProbe.ea]; omega

/-! ## stores: the memory part, once for every target -/

theorem toUInt64_inj8 {a b : UInt8} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt8.toNat_inj.1; have := congrArg UInt64.toNat h; simpa using this

/-- a byte store, seen in the cell `c` that holds byte `c + k` -/
theorem cbyte_sbm (m : Nat → UInt64) (a c k : Nat) (val : UInt64) (hc : c % 8 = 0) (hk : k < 8) :
    cbyte (CallProbe.sbm m a val c) k = if c + k = a then val.toUInt8 else cbyte (m c) k := by
  have e1 := lbm_cbyte (CallProbe.sbm m a val) (c + k)
  have e2 := lbm_cbyte m (c + k)
  rw [show c + k - (c + k) % 8 = c by omega, show (c + k) % 8 = k by omega] at e1 e2
  split
  · rename_i h; subst h
    rw [CallProbe.lbm_sbm_same] at e1
    apply toUInt64_inj8; rw [← e1]
    apply UInt64.toNat_inj.1
    simp [UInt64.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 8]
  · rename_i h
    rw [CallProbe.lbm_sbm_other _ _ _ _ h, e2] at e1
    exact (toUInt64_inj8 e1).symm

theorem toNat_ofNat_lt {q : Nat} (h : q < 2 ^ 64) : (UInt64.ofNat q).toNat = q := by simp; omega

/-- an 8-byte store of `val` to the work cell `a` (`o'`: any observation with the memory after the store): J's cell
`a` becomes `val` -/
theorem ObsMem.store8_mem {K : LayW} {n : Nat} {o o' : MachineState} {st : CallProbe.St} (hM : ObsMem K o st)
    (hL : JTarget.LayOK M n K) (hR : M.ramEnd ≤ 2 ^ 32) {a : Nat} (ha : wok K a) (val : UInt64)
    (hm : ∀ (u : UInt64), o'.memory u =
      if (a ≤ u.toNat) ∧ (u.toNat < a + 8) then some (cbyte val (u.toNat - a)) else o.memory u) :
    ObsMem K o' { st with m := CallProbe.upd st.m a val } := by
  have hwa := hL.wlo; have hwb := hL.whi
  have hib := hL.ibh; have hob := hL.obh; have hil := hL.ibl; have hol := hL.obl
  unfold wok at ha
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc' k' hk'
    unfold wok at hc'
    rw [hm, toNat_ofNat_lt (by omega)]
    by_cases e : c' = a
    · subst e; rw [ite_eq_left (by omega)]; simp [CallProbe.upd]
    · rw [ite_eq_right (by omega)]; rw [hM.w c' (by unfold wok; omega) k' hk']; simp [CallProbe.upd, e]
  · intro x hx
    have hx64 : x < 2 ^ 64 := by unfold io outB at hx; omega
    rw [hm, toNat_ofNat_lt hx64]
    by_cases e : a ≤ x ∧ x < a + 8
    · rw [ite_eq_left e, show x - x % 8 = a by omega, show x - a = x % 8 by omega]; simp [CallProbe.upd]
    · rw [ite_eq_right e, hM.bw x hx]; simp [CallProbe.upd, show x - x % 8 ≠ a by omega]
  · intro x hx h1 h2
    rw [hm, toNat_ofNat_lt hx]
    rw [ite_eq_right (fun e => h1 (by unfold wok; omega))]; exact hM.fr x hx h1 h2

/-- a byte store of `val`'s low byte to the `sok` byte `a` (`o'`: any observation with the memory after the store):
J's memory becomes `sbm st.m a val` -/
theorem ObsMem.store1_mem {K : LayW} {n : Nat} {o o' : MachineState} {st : CallProbe.St} (hM : ObsMem K o st)
    (hL : JTarget.LayOK M n K) (hR : M.ramEnd ≤ 2 ^ 32) {a : Nat} (ha : sok K a) (val : UInt64)
    (hm : ∀ (u : UInt64), o'.memory u = if u.toNat = a then some val.toUInt8 else o.memory u) :
    ObsMem K o' { st with m := CallProbe.sbm st.m a val } := by
  have hwa := hL.wlo; have hwb := hL.whi; have hoc := hL.oc
  have hib := hL.ibh; have hob := hL.obh; have hil := hL.ibl; have hol := hL.obl
  have ha' : (K.lo ≤ a - a % 8 ∧ a - a % 8 + 8 ≤ K.hi) ∨ (K.ob ≤ a ∧ a < K.ob + K.ol) := by
    unfold sok wok outB at ha; omega
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc' k' hk'
    have hc8 : c' % 8 = 0 := hc'.2.2
    unfold wok at hc'
    rw [hm, toNat_ofNat_lt (by omega), hM.w c' (by unfold wok; omega) k' hk', cbyte_sbm _ _ _ _ _ hc8 hk']
    by_cases e : c' + k' = a
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
  · intro x hx
    have hx64 : x < 2 ^ 64 := by unfold io outB at hx; omega
    rw [hm, toNat_ofNat_lt hx64, hM.bw x hx]
    rw [cbyte_sbm _ _ _ _ _ (by omega) (Nat.mod_lt _ (by decide)), show x - x % 8 + x % 8 = x by omega]
    by_cases e : x = a
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
  · intro x hx h1 h2
    rw [hm, toNat_ofNat_lt hx]
    rw [ite_eq_right (fun e => by subst e; unfold sok at ha; exact ha.elim h1 h2)]; exact hM.fr x hx h1 h2

/-! ## the observation relation after a step: every target's `Rel` / `Mid` / `NMid` lemma goes through these and
`ObsRel.regs` (Target.lean): what a step does to a new `ObsRel` field is proved in these four, once -/

/-- a step that keeps memory and the kept registers, with J's `wr st rd val` -/
theorem ObsRel.wr {reg : Nat → Nat} {sc : List Nat} {K : LayW} {o0 o o' : MachineState} {st : CallProbe.St}
    (h : ObsRel reg sc K o0 o st) (hmem : o'.memory = o.memory)
    (hkeep : ∀ r, (∀ j, 0 < j → j < 32 → reg j ≠ r) → r ∉ sc → o'.register r = o.register r) (rd : Nat)
    (val : UInt64) : ObsRel reg sc K o0 o' (CallProbe.wr st rd val) :=
  h.regs hmem hkeep
    (by unfold CallProbe.wr; split
        · exact h.x0
        · next hr => simp only [CallProbe.upd]; rw [ite_eq_right (fun e => hr e.symm)]; exact h.x0)
    (by unfold CallProbe.wr; split <;> rfl)

/-- `ObsMem.store8_mem` with the registers (a store writes none) -/
theorem ObsRel.store8_mem {reg : Nat → Nat} {sc : List Nat} {K : LayW} {n : Nat} {o0 o o' : MachineState}
    {st : CallProbe.St} (h : ObsRel reg sc K o0 o st) (hL : JTarget.LayOK M n K) (hR : M.ramEnd ≤ 2 ^ 32) {a : Nat}
    (ha : wok K a) (val : UInt64)
    (hm : ∀ (u : UInt64), o'.memory u =
      if (a ≤ u.toNat) ∧ (u.toNat < a + 8) then some (cbyte val (u.toNat - a)) else o.memory u)
    (hreg : o'.register = o.register) : ObsRel reg sc K o0 o' { st with m := CallProbe.upd st.m a val } :=
  { h.toObsMem.store8_mem hL hR ha val hm with
    x0 := h.x0
    keep := fun r h1 h2 => by rw [hreg]; exact h.keep r h1 h2 }

/-- `ObsMem.store1_mem` with the registers (a store writes none) -/
theorem ObsRel.store1_mem {reg : Nat → Nat} {sc : List Nat} {K : LayW} {n : Nat} {o0 o o' : MachineState}
    {st : CallProbe.St} (h : ObsRel reg sc K o0 o st) (hL : JTarget.LayOK M n K) (hR : M.ramEnd ≤ 2 ^ 32) {a : Nat}
    (ha : sok K a) (val : UInt64)
    (hm : ∀ (u : UInt64), o'.memory u = if u.toNat = a then some val.toUInt8 else o.memory u)
    (hreg : o'.register = o.register) : ObsRel reg sc K o0 o' { st with m := CallProbe.sbm st.m a val } :=
  { h.toObsMem.store1_mem hL hR ha val hm with
    x0 := h.x0
    keep := fun r h1 h2 => by rw [hreg]; exact h.keep r h1 h2 }

end JT
