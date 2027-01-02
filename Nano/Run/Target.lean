/- The machine adapter (the "few small adapters" design, Testing/notes/archive/NANO_V2_ARM.md §0-adapter): everything
from a J run to the owner's `CompileCorrect`/`CompileRuns` is proved ONCE over a `JTarget`.  A target supplies only
* its machine (`M : Machine`, Spec/Top: states, step, observe, configured, calling convention, RAM window),
* its machine words (`blockLen` words per J instruction, `enc`),
* its register locations (`reg`: J register ↦ machine register number; `scratch`: registers its blocks may clobber),
* its layout side condition (`lay`) and its laws: one safe J step = a machine run, one obligation per J instruction
  kind (`StepLaws`, fields `StepAt (.k …)`; `Laws.step_ok` is the generic dispatch), and the return to the host
  (`ret_ok`).  The dispatch itself is relation-generic (`StepAtR`, `StepLawsR`, `StepLawsR.step_ok`): `JTarget.StepLaws`
  and `GTarget.StepLaws` (GTarget.lean, used by x86-64) are its two instances.
`Rel` (the J ↔ machine relation) is defined here, through `M.observe` only. -/
import Spec.Top
import Nano.Run.JLay
import Nano.Run.NoW
namespace JT
open Proven.Top SimW CallProbe

/-- byte `k` (0..3) of a 32-bit word, little-endian -/
def wbyte (w : BitVec 32) (k : Nat) : UInt8 := UInt8.ofBitVec (w.extractLsb' (8 * k) 8)

/-- byte `k` (0..7) of a J memory cell, little-endian -/
def cbyte (v : UInt64) (k : Nat) : UInt8 := (v >>> (8 * k).toUInt64).toUInt8

/-- **the memory part of the J ↔ machine relation**, for an observation `o` and a J state `st`: J memory words (`w`) and
input/output bytes (`bw`) are in memory, the rest of memory is the entry bytes (`fr`) -/
structure ObsMem (K : LayW) (o : MachineState) (st : CallProbe.St) : Prop where
  w : ∀ a, wok K a → ∀ k < 8, o.memory (UInt64.ofNat (a + k)) = some (cbyte (st.m a) k)
  bw : ∀ a, io K a → o.memory (UInt64.ofNat a) = some (cbyte (st.m (a - a % 8)) (a % 8))
  fr : ∀ a, a < 2 ^ 64 → ¬ wok K (a - a % 8) → ¬ outB K a →
    o.memory (UInt64.ofNat a) = (K.m0 a).map UInt8.ofBitVec

/-- **the J ↔ machine observation relation**, the fields shared by `JTarget.Rel`, `GTarget.Rel`, `Mid` (ArmTarget) and
`NMid` (ArmNat): `ObsMem`, J's x0 is zero, and machine registers that are no J register's location (`reg`) and not
scratch keep their entry values (`o0`: the entry observation). All four extend it: a new observation field is added
here, once. Frame lemmas: `ObsRel.regs` here, `ObsRel.wr`,
`ObsRel.store8_mem`/`store1_mem` in PermTarget (A64's pc + 4 forms in ArmTarget). -/
structure ObsRel (reg : Nat → Nat) (scratch : List Nat) (K : LayW) (o0 o : MachineState) (st : CallProbe.St) : Prop
    extends ObsMem K o st where
  x0 : st.x 0 = 0
  keep : ∀ r, (∀ j, 0 < j → j < 32 → reg j ≠ r) → r ∉ scratch → o.register r = o0.register r

/-- **frame**: memory unchanged, the kept registers unchanged, J memory unchanged -/
theorem ObsRel.regs {reg : Nat → Nat} {sc : List Nat} {K : LayW} {o0 o o' : MachineState} {st st' : CallProbe.St}
    (h : ObsRel reg sc K o0 o st) (hmem : o'.memory = o.memory)
    (hkeep : ∀ r, (∀ j, 0 < j → j < 32 → reg j ≠ r) → r ∉ sc → o'.register r = o.register r)
    (h0 : st'.x 0 = 0) (hm : st'.m = st.m) : ObsRel reg sc K o0 o' st' where
  x0 := h0
  keep := fun r h1 h2 => by rw [hkeep r h1 h2]; exact h.keep r h1 h2
  w := fun a ha k hk => by rw [hmem, hm]; exact h.w a ha k hk
  bw := fun a ha => by rw [hmem, hm]; exact h.bw a ha
  fr := fun a ha h1 h2 => by rw [hmem]; exact h.fr a ha h1 h2

/-! ## the J dispatch, once for every target relation -/

/-- the obligation for ONE J instruction `j`, for ANY J ↔ machine relation.  `Run` is the machine's run relation on
its states `σ`; `ι` is the target's FRAME, what stays fixed along a run (`JTarget`: the entry state; `GTarget`: the
image and the entry state); `P i K C` is the target's layout condition and `R i K C` its relation.  Wherever `j` sits
in a program (`C[pc]? = some j`), a safe step there (`SafeX`, whose clause for `j` is the side condition; `step`,
whose clause for `j` is the result) is a machine run keeping `R` -/
def StepAtR {σ ι : Type} (Run : σ → σ → Prop) (P : ι → LayW → List J → Prop)
    (R : ι → LayW → List J → Nat × CallProbe.St → σ → Prop) (j : J) : Prop :=
  ∀ {K : LayW} {C : List J} {i : ι} {pc : Nat} {st : CallProbe.St} {s : σ} {b : Nat × CallProbe.St},
    P i K C → R i K C (pc, st) s → C[pc]? = some j → SafeX K C (pc, st) → CallProbe.step C (pc, st) = some b →
    ∃ s', (Run s s') ∧ (R i K C b s')

/-- **one obligation per J instruction kind** (a new J constructor = one new field here, proved once per target:
`rvSteps`, `armSteps`, x86 `xSteps`) -/
structure StepLawsR {σ ι : Type} (Run : σ → σ → Prop) (P : ι → LayW → List J → Prop)
    (R : ι → LayW → List J → Nat × CallProbe.St → σ → Prop) : Prop where
  addi : ∀ rd rs imm, StepAtR Run P R (.addi rd rs imm)
  ld : ∀ rd rs off, StepAtR Run P R (.ld rd rs off)
  sd : ∀ rs2 rs1 off, StepAtR Run P R (.sd rs2 rs1 off)
  jal : ∀ rd off, StepAtR Run P R (.jal rd off)
  jalr : ∀ rd rs, StepAtR Run P R (.jalr rd rs)
  bgeu : ∀ a b off, StepAtR Run P R (.bgeu a b off)
  alu : ∀ op rd a b, StepAtR Run P R (.alu op rd a b)
  slli : ∀ rd rs sh, StepAtR Run P R (.slli rd rs sh)
  lbu : ∀ rd rs off, StepAtR Run P R (.lbu rd rs off)
  beq : ∀ a b off, StepAtR Run P R (.beq a b off)
  bltu : ∀ a b off, StepAtR Run P R (.bltu a b off)
  srli : ∀ rd rs sh, StepAtR Run P R (.srli rd rs sh)
  bne : ∀ a b off, StepAtR Run P R (.bne a b off)
  sb : ∀ rs2 rs1 off, StepAtR Run P R (.sb rs2 rs1 off)
  /-- the signed branch (A2'), Gen's `blt a, b, +2` -/
  blt : ∀ a b off, StepAtR Run P R (.blt a b off)

theorem StepLawsR.mono {σ ι : Type} {Run Run' : σ → σ → Prop} {P : ι → LayW → List J → Prop} {R : ι → LayW → List J → Nat × CallProbe.St → σ → Prop}
    (hr : ∀ s t, Run s t → Run' s t) (h : StepLawsR Run P R) : StepLawsR Run' P R := by
  have m : ∀ j, StepAtR Run P R j → StepAtR Run' P R j := fun j H _ _ _ _ _ _ _ a1 a2 a3 a4 a5 => let ⟨t, r, q⟩ := H a1 a2 a3 a4 a5; ⟨t, hr _ _ r, q⟩
  exact ⟨fun rd rs imm => m _ (h.addi rd rs imm), fun rd rs off => m _ (h.ld rd rs off), fun rs2 rs1 off => m _ (h.sd rs2 rs1 off), fun rd off => m _ (h.jal rd off), fun rd rs => m _ (h.jalr rd rs), fun a b off => m _ (h.bgeu a b off), fun op rd a b => m _ (h.alu op rd a b), fun rd rs sh => m _ (h.slli rd rs sh), fun rd rs off => m _ (h.lbu rd rs off), fun a b off => m _ (h.beq a b off), fun a b off => m _ (h.bltu a b off), fun rd rs sh => m _ (h.srli rd rs sh), fun a b off => m _ (h.bne a b off), fun rs2 rs1 off => m _ (h.sb rs2 rs1 off), fun a b off => m _ (h.blt a b off)⟩

/-- **one safe J step is a machine run**: the dispatch over the instruction at `pc`, once for every target relation -/
theorem StepLawsR.step_ok {σ ι : Type} {Run : σ → σ → Prop} {P : ι → LayW → List J → Prop}
    {R : ι → LayW → List J → Nat × CallProbe.St → σ → Prop} (h : StepLawsR Run P R) {K : LayW} {C : List J} {i : ι}
    {a b : Nat × CallProbe.St} {s : σ} (hl : P i K C) (hR : R i K C a s) (hS : SafeX K C a)
    (hs : CallProbe.step C a = some b) : ∃ s', (Run s s') ∧ (R i K C b s') := by
  obtain ⟨pc, st⟩ := a
  cases hc : C[pc]? with
  | none => simp [SafeX, hc] at hS
  | some j =>
    cases j with
    | addi rd rs imm => exact h.addi rd rs imm hl hR hc hS hs
    | ld rd rs off => exact h.ld rd rs off hl hR hc hS hs
    | sd rs2 rs1 off => exact h.sd rs2 rs1 off hl hR hc hS hs
    | jal rd off => exact h.jal rd off hl hR hc hS hs
    | jalr rd rs => exact h.jalr rd rs hl hR hc hS hs
    | bgeu a b off => exact h.bgeu a b off hl hR hc hS hs
    | alu op rd a b => exact h.alu op rd a b hl hR hc hS hs
    | slli rd rs sh => exact h.slli rd rs sh hl hR hc hS hs
    | lbu rd rs off => exact h.lbu rd rs off hl hR hc hS hs
    | beq a b off => exact h.beq a b off hl hR hc hS hs
    | bltu a b off => exact h.bltu a b off hl hR hc hS hs
    | srli rd rs sh => exact h.srli rd rs sh hl hR hc hS hs
    | bne a b off => exact h.bne a b off hl hR hc hS hs
    | sb rs2 rs1 off => exact h.sb rs2 rs1 off hl hR hc hS hs
    | blt a b off => exact h.blt a b off hl hR hc hS hs

structure JTarget where
  M : Machine
  /-- machine words per J instruction -/
  blockLen : Nat
  /-- the words of one J instruction -/
  enc : J → List (BitVec 32)
  /-- J register ↦ machine register number (in `M.observe`) -/
  reg : Nat → Nat
  /-- machine registers the blocks may clobber -/
  scratch : List Nat
  /-- the target's side condition on a layout and program (ranges, window, encodability) -/
  lay : LayW → List J → Prop
  /-- the entry memory as bytes (`LayW.m0` of the entry state) -/
  m0 : M.State → Nat → Option (BitVec 8)
  /-- a target-private invariant kept along `Rel` (RISC-V: Sail memory beyond 2^64 unchanged) -/
  inv : LayW → List J → M.State → Prop
  /-- the programs the target encodes faithfully (its translator's validation; RISC-V: all) -/
  valid : List J → Prop
  /-- the loader contract on a start state (call, code, input) beyond `StartCorrect`: what the target's machine needs
  but `observe` cannot show (RISC-V: nothing; a W^X ARM model: code executable, data blocks read-write) -/
  loader : M.State → Call → List UInt8 → List UInt8 → Prop

namespace JTarget
variable (T : JTarget)

/-- the byte address of J instruction `pc` -/
def addr (base pc : Nat) : Nat := base + 4 * T.blockLen * pc

/-- **the J ↔ machine relation** (SimW's `RelW`, stated through `observe`): `s0` is the entry state -/
structure Rel (K : LayW) (C : List J) (s0 : T.M.State) (p : Nat × CallProbe.St) (s : T.M.State) : Prop
    extends ObsRel T.reg T.scratch K (T.M.observe s0) (T.M.observe s) p.2 where
  cfg : T.M.configured s
  pc : (T.M.observe s).programCounter = UInt64.ofNat (T.addr K.base p.1)
  code : ∀ i (h : i < C.length) k (hk : k < (T.enc C[i]).length) b, b < 4 →
    (T.M.observe s).memory (UInt64.ofNat (T.addr K.base i + 4 * k + b)) = some (wbyte (T.enc C[i])[k] b)
  bb : p.2.b = K.base
  /-- the link width is the block size: `w = 4·blockLen` -/
  ww : p.2.ly = CallProbe.LinkLay.lin (T.blockLen - 1)
  x : ∀ j, 0 < j → j < 32 → (T.M.observe s).register (T.reg j) = p.2.x j
  inv : T.inv K C s

/-- the shared observation fields of `Rel` (the parent structure; kept under this name for its users) -/
abbrev Rel.obs {T : JTarget} {K : LayW} {C : List J} {s0 : T.M.State} {p : Nat × CallProbe.St} {s : T.M.State}
    (h : T.Rel K C s0 p s) : ObsRel T.reg T.scratch K (T.M.observe s0) (T.M.observe s) p.2 := h.toObsRel

/-- the generic layout conditions (`LayW.Ok` with the machine's RAM window and `n` code bytes) -/
structure LayOK (M : Machine) (n : Nat) (K : LayW) : Prop where
  b4 : K.base % 4 = 0
  blo : M.ramStart ≤ K.base
  bhi : K.base + n ≤ M.ramEnd
  wlo : M.ramStart ≤ K.lo
  whi : K.hi ≤ M.ramEnd
  cw : K.base + n ≤ K.lo ∨ K.hi ≤ K.base
  ibl : M.ramStart ≤ K.ib
  ibh : K.ib + K.il ≤ M.ramEnd
  obl : M.ramStart ≤ K.ob
  obh : K.ob + K.ol ≤ M.ramEnd
  oc : K.ob + K.ol ≤ K.base ∨ K.base + n ≤ K.ob

/-- the obligation for ONE J instruction `j`: `StepAtR` with the entry state `s0` as the frame -/
def StepAt (j : J) : Prop := StepAtR (Runs T.M) (fun (_ : T.M.State) => T.lay) (fun s0 K C => T.Rel K C s0) j

/-- **one obligation per J instruction kind**: `StepLawsR` for `T.Rel` (fields `addi` … `blt`) -/
abbrev StepLaws : Prop := StepLawsR (Runs T.M) (fun (_ : T.M.State) => T.lay) (fun s0 K C => T.Rel K C s0)

/-- one safe J step is a machine run (the generic dispatch `StepLawsR.step_ok`) -/
theorem StepLaws.step_ok {T : JTarget} (h : T.StepLaws) {K : LayW} {C : List J} {s0 : T.M.State}
    {a b : Nat × CallProbe.St} {s : T.M.State} (hl : T.lay K C) (hR : T.Rel K C s0 a s) (hS : SafeX K C a)
    (hs : CallProbe.step C a = some b) : ∃ s', Runs T.M s s' ∧ T.Rel K C s0 b s' :=
  StepLawsR.step_ok h hl hR hS hs

/-- **the laws a target proves** (per instruction kind, against the generic `Rel`) -/
structure Laws : Prop where
  /-- at least one machine word per J instruction -/
  blk_pos : 0 < T.blockLen
  /-- every J instruction is `blockLen` machine words -/
  enc_len : ∀ j, (T.enc j).length = T.blockLen
  /-- the calling convention's registers, as J registers (a0..a4 = x10..x14, ra = x1, sp = x2) -/
  reg_map : T.reg 1 = T.M.mapping.returnAddress ∧ T.reg 2 = T.M.mapping.workTop ∧
    T.reg 10 = T.M.mapping.inputAddress ∧ T.reg 11 = T.M.mapping.inputLength ∧
    T.reg 12 = T.M.mapping.workAddress ∧ T.reg 13 = T.M.mapping.outputAddress ∧ T.reg 14 = T.M.mapping.outputRoom ∧
    T.M.mapping.status = T.reg 10 ∧ T.M.mapping.outputLength = T.reg 11
  /-- every kept register is a J register Gen keeps (`keepR`, or s0 = x8), or one no block touches -/
  kept_map : ∀ r ∈ T.M.mapping.kept, (∃ j, 0 < j ∧ j < 32 ∧ T.reg j = r ∧ (Templates.keepR j = true ∨ j = 8)) ∨
    ((∀ j, 0 < j → j < 32 → T.reg j ≠ r) ∧ r ∉ T.scratch)
  /-- the RAM window lies in [2048, 2^32) -/
  ram : 2048 ≤ T.M.ramStart ∧ T.M.ramEnd ≤ 2 ^ 32
  /-- the generic layout conditions give the target's -/
  lay_init : ∀ (K : LayW) (C : List J), LayOK T.M (4 * T.blockLen * C.length) K → T.valid C →
    T.lay K C
  /-- `m0` is what `observe` shows -/
  m0_obs : ∀ (s : T.M.State) a, a < 2 ^ 64 → (T.M.observe s).memory (UInt64.ofNat a) = (T.m0 s a).map UInt8.ofBitVec
  /-- the invariant holds at entry: a `StartCorrect` state with `C`'s code at `K.base`, the entry memory `m0`, and
  the layout's data inside the call's blocks (work cells in the work block, input, output bytes in the output block) -/
  inv_init : ∀ (K : LayW) (C : List J) (s : T.M.State) (call : Call) (code x : List UInt8),
    StartCorrect T.M s call code x → T.loader s call code x → code.length = 4 * T.blockLen * C.length →
    K.base = (T.M.observe s).programCounter.toNat → K.m0 = T.m0 s →
    K.lo = call.workAddress.toNat → K.hi ≤ call.workAddress.toNat + call.workLength →
    K.ib = call.inputAddress.toNat → K.il = x.length → K.ob = call.outputAddress.toNat → K.ol ≤ call.outputLength →
    T.inv K C s
  /-- one safe J step is a machine run, per instruction kind (`Laws.step_ok` is the dispatch) -/
  steps : T.StepLaws
  /-- addi with the machine's (wrapping) sum, no range condition on the result (the stubs' a0 = −12 / −105) -/
  addi_ok : ∀ {K : LayW} {C : List J} {s0 : T.M.State} {pc : Nat} {st : CallProbe.St} {s : T.M.State}
    {rd rs : Nat} {imm : Int}, T.lay K C → T.Rel K C s0 (pc, st) s → C[pc]? = some (.addi rd rs imm) →
    rd < 32 → rs < 32 → -2048 ≤ imm → imm < 2048 →
    ∃ s', Runs T.M s s' ∧ T.Rel K C s0 (pc + 1, CallProbe.wr st rd (st.x rs + UInt64.ofInt imm)) s'
  /-- the return to the host: `jalr x0, 0(x1)` with any 4-aligned `x1` runs to pc = `x1`, keeping registers, memory
  and the configuration -/
  ret_ok : ∀ {K : LayW} {C : List J} {s0 : T.M.State} {pc : Nat} {st : CallProbe.St} {s : T.M.State},
    T.lay K C → T.Rel K C s0 (pc, st) s → C[pc]? = some (.jalr 0 1) → (st.x 1).toNat % T.M.returnAlignment = 0 →
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = st.x 1 ∧
      (∀ r, (T.M.observe s').register r = (T.M.observe s).register r) ∧
      (T.M.observe s').memory = (T.M.observe s).memory ∧ T.M.configured s'

/-- one safe J step is a machine run -/
theorem Laws.step_ok {T : JTarget} (L : T.Laws) {K : LayW} {C : List J} {s0 : T.M.State} {a b : Nat × CallProbe.St}
    {s : T.M.State} (hl : T.lay K C) (hR : T.Rel K C s0 a s) (hS : SafeX K C a) (hs : CallProbe.step C a = some b) :
    ∃ s', Runs T.M s s' ∧ T.Rel K C s0 b s' := L.steps.step_ok hl hR hS hs

end JTarget

set_option hygiene false in
/-- in a `StepAt` proof: reduce `hS : SafeX K C (pc, st)` and `hs : step C (pc, st) = some b` at
`hc : C[pc]? = some j` to `j`'s clauses, and substitute the result state `b` -/
macro "jcase" : tactic =>
  `(tactic| (simp only [SimW.SafeX, hc] at hS; simp only [CallProbe.step, hc, Option.some.injEq] at hs; subst hs))

theorem Runs.trans {M : Machine} {a b c : M.State} (h1 : Runs M a b) (h2 : Runs M b c) : Runs M a c := by
  induction h1 with
  | stop => exact h2
  | step hs _ ih => exact .step hs (ih h2)

end JT
