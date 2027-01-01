/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One instruction of nano's code on the kernel's state, and how it agrees with the step that
nano's proof takes on the state with nano's region. -/
import Link.Machine

set_option maxRecDepth 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Proven.Top
open Proven (xregs xval xset getX Next Retires CfgFor)
open SimW (RelW LayRv)
open Restricted.Kernel (next_x next_xs xpresent_xset)

/-- an instruction word of the code at `pc`, and what it decodes to -/
structure Ins (s : St) (pc : BitVec 64) (w : BitVec 32) (i : instruction) : Prop where
  here : s.regs.get? .PC = some pc
  align : pc.toNat % 4 = 0
  low : 0x80000000 ≤ pc.toNat
  top : pc.toNat + 4 ≤ 0x100000000
  bytes : Proven.instrAt s pc w
  long : isRVC (w.setWidth 16) = false
  decode : ∀ u, Mach u 0x0000000A00000000#64 → ext_decode w u = .ok i u
  plain : is_lpad_instruction i = false

/-- the state after an instruction's `execute`: where to go on, one register, the memory -/
def eff (s : St) (pc npc : BitVec 64) (rd : Fin 32) (v : BitVec 64) (mem : Restricted.Bytes) : St :=
  { next s pc with regs := xset ((next s pc).regs.insert .nextPC npc) rd v, mem := mem }

/-- `t` is `s` after that instruction -/
structure Did (s t : St) (npc : BitVec 64) (rd : Fin 32) (v : BitVec 64) (mem : Restricted.Bytes) : Prop where
  step : ∀ n w, try_step n w s = .ok false t
  pc : t.regs.get? .PC = some npc
  x : ∀ j, xval t.regs j = if j = rd ∧ j ≠ 0 then v else xval s.regs j
  mem : t.mem = mem
  conf : Conf t
  keeps : Keeps s t

theorem free (s : St) (c : Conf s) (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload)
    (hw : w < 2 ^ 64) : PmpFree s a w acc := by
  obtain ⟨p, hp⟩ := c.pa
  refine free_off s _ p c.off hp (fun i hi => ?_) a w acc
  have : i < 64 := by omega
  simp [this]

theorem did {s : St} {pc w i} (c : Conf s) (a : Ins s pc w i) (npc : BitVec 64) (rd : Fin 32)
    (v : BitVec 64) (mem : Restricted.Bytes)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) (eff s pc npc rd v mem))
    (there : ∀ k : Nat, (s.mem[k]?).isSome = true → (mem[k]?).isSome = true) :
    ∃ t, Did s t npc rd v mem := by
  have h := c.mach
  obtain ⟨r, hr⟩ := h.minstret
  have code : Code s pc w :=
    ⟨a.align, a.low, a.top, a.bytes.1, a.bytes.2.1, a.bytes.2.2.1, a.bytes.2.2.2,
      free s c _ _ _ (by decide), a.long⟩
  have other : ∀ q, q ∉ xregs → q ≠ .nextPC → q ≠ .minstret_increment →
      (eff s pc npc rd v mem).regs.get? q = s.regs.get? q := fun q h1 h2 h3 => by
    show (xset _ rd v).get? q = _
    rw [get_xset _ _ _ _ h1, get_put _ _ _ _ (Ne.symm h2)]
    show (((s.regs.insert .minstret_increment true).insert .nextPC _).get? q) = _
    rw [get_put _ _ _ _ (Ne.symm h2), get_put _ _ _ _ (Ne.symm h3)]
  have hn : (eff s pc npc rd v mem).regs.get? .nextPC = some npc := by
    show (xset _ rd v).get? _ = _
    rw [get_xset _ _ _ _ (by decide)]; simp [Std.ExtDHashMap.get?_insert]
  have hi : (eff s pc npc rd v mem).regs.get? .minstret_increment = some true := by
    show (xset _ rd v).get? _ = _
    rw [get_xset _ _ _ _ (by decide)]; simp [next, Std.ExtDHashMap.get?_insert]
  have step := step_way (t := eff s pc npc rd v mem) h code a.here a.decode a.plain exec
    ((other _ (by decide) (by decide) (by decide)).trans h.hart) hn
    ((other _ (by decide) (by decide) (by decide)).trans hr) hi
  let t : St := { eff s pc npc rd v mem with
    regs := ((eff s pc npc rd v mem).regs.insert .PC npc).insert .minstret (r + 1) }
  have same : ∀ q, q ≠ .PC → q ≠ .minstret → t.regs.get? q = (eff s pc npc rd v mem).regs.get? q :=
    fun q h1 h2 => by
      show ((_ : Proven.Regs).insert .minstret _).get? q = _
      rw [get_put _ _ _ _ (Ne.symm h2), get_put _ _ _ _ (Ne.symm h1)]
  have csr : ∀ q, q ∉ xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret → q ≠ .minstret_increment →
      t.regs.get? q = s.regs.get? q :=
    fun q h1 h2 h3 h4 h5 => (same q h2 h4).trans (other q h1 h3 h5)
  have xt : ∀ j, xval t.regs j = if j = rd ∧ j ≠ 0 then v else xval s.regs j := fun j => by
    show xval (((eff s pc npc rd v mem).regs.insert .PC npc).insert .minstret (r + 1)) j = _
    rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide)]
    show xval (xset _ rd v) j = _
    rw [Proven.xval_xset, Proven.xval_insert_other (by decide), next_x]
  have pct : t.regs.get? .PC = some npc := by
    show ((_ : Proven.Regs).insert .minstret _).get? .PC = _
    simp [Std.ExtDHashMap.get?_insert]
  have xs : Proven.xpresent t.regs :=
    Proven.xpresent_insert (Proven.xpresent_insert (xpresent_xset
      (Proven.xpresent_insert (next_xs h.xs pc))))
  have keep : ∀ q : Register, q ∉ xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → ∀ {o : Option (RegisterType q)}, s.regs.get? q = o →
      t.regs.get? q = o := fun q h1 h2 h3 h4 h5 _ e => (csr q h1 h2 h3 h4 h5).trans e
  have conf : Conf t := by
    refine ⟨⟨keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.priv,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.hart,
      h.misa.of (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)),
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.mstatus,
      h.mie0, h.mprv, h.sxl,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.mcountinhibit,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.minstretcfg,
      ⟨r + 1, by show ((_ : Proven.Regs).insert .minstret _).get? _ = _
                 simp [Std.ExtDHashMap.get?_insert]⟩,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) h.mideleg,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) h.mip,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) h.mie,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) h.sig_meip,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) h.sig_seip,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.elp,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.mseccfg,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.htif,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) h.pma, xs⟩,
      keep _ (by decide) (by decide) (by decide) (by decide) (by decide) c.off,
      still (csr _ (by decide) (by decide) (by decide) (by decide) (by decide)) c.pa,
      ⟨npc, pct⟩⟩
  refine ⟨t, ⟨fun n w => (step_args s h n w).trans step, pct, xt, rfl, conf, ⟨csr, ?_, there⟩⟩⟩
  intro q hq
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at hq ⊢
  have some_of : ∀ {o : Option (RegisterType q)}, (∃ v, o = some v) → o.isSome = true :=
    fun ⟨_, e⟩ => by rw [e]; rfl
  by_cases x : q ∈ xregs
  · have := xs q x
    rwa [Std.ExtDHashMap.contains_eq_isSome_get?] at this
  by_cases e1 : q = .PC
  · subst e1; rw [pct]; rfl
  by_cases e2 : q = .minstret
  · subst e2; exact some_of conf.mach.minstret
  rw [same q e1 e2]
  by_cases e3 : q = .nextPC
  · subst e3; rw [hn]; rfl
  by_cases e4 : q = .minstret_increment
  · subst e4; rw [hi]; rfl
  rw [other q x e3 e4]; exact hq

/-- nano's step lemmas need C, M and S; the box has them -/
instance : Proven.Cms MisaOk := ⟨fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- nano's region gives nano's `Cfg` -/
theorem cfg_low {s : St} (c : Conf s) : CfgFor MisaOk (low s) := by
  have h := c.mach
  have g : ∀ q : Register, Register.pma_regions ≠ q → (low s).regs.get? q = s.regs.get? q :=
    fun q ne => get_put s.regs .pma_regions q [high] ne
  refine ⟨(g _ (by decide)).trans h.priv, (g _ (by decide)).trans h.hart,
    h.misa.of (g _ (by decide)), (g _ (by decide)).trans h.mstatus,
    (g _ (by decide)).trans h.mcountinhibit, (g _ (by decide)).trans h.minstretcfg,
    (g _ (by decide)).trans c.off, (g _ (by decide)).trans h.htif, (g _ (by decide)).trans h.elp,
    (g _ (by decide)).trans h.mseccfg,
    ⟨ram.attributes, ram.include_in_device_tree, ?_, rfl, rfl, rfl⟩, ?_⟩
  · show (s.regs.insert .pma_regions [high]).get? .pma_regions = _
    rw [Std.ExtDHashMap.get?_insert_self]; rfl
  · intro r hr
    have has : ∀ q : Register, Register.pma_regions ≠ q → (∃ v, s.regs.get? q = some v) →
        (low s).regs.contains q = true := fun q ne ⟨v, e⟩ => by
      rw [Std.ExtDHashMap.contains_eq_isSome_get?, g q ne, e]; rfl
    have x : ∀ q ∈ xregs, Register.pma_regions ≠ q → (low s).regs.contains q = true := fun q hq ne => by
      have := h.xs q hq
      rw [Std.ExtDHashMap.contains_eq_isSome_get?] at this ⊢
      rw [g q ne]; exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    · exact has _ (by decide) h.mideleg
    · exact has _ (by decide) h.mip
    · exact has _ (by decide) h.mie
    · exact has _ (by decide) h.sig_meip
    · exact has _ (by decide) h.sig_seip
    · exact has _ (by decide) c.pa
    · exact has _ (by decide) h.minstret
    · exact has _ (by decide) c.pc
    · refine x r ?_ ?_
      · simpa [xregs] using hr
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> decide

theorem low_x (s : St) (j : Fin 32) : getX (low s) j = xval s.regs j := by
  rw [Proven.getX_eq]
  exact Proven.xval_insert_other (by decide) j

theorem low_pc (s : St) : (low s).regs.get? .PC = s.regs.get? .PC := get_put _ _ _ _ (by decide)

theorem retires_one {s a b : St} (x : Retires s a) (y : Retires s b) : a = b := by
  have := x.2.symm.trans y.2
  cases this
  rfl

/-- GLUE: nano's step lemma says what `execute` did on the low state, ours on ours; if they did the
same, what nano's simulation says of its state holds of ours -/
theorem glue {K : LayRv} {b : Nat × CallProbe.St} {s t u0 u : St} {npc : BitVec 64} {rd : Fin 32}
    {v : BitVec 64} {mem : Restricted.Bytes} (sim : Retires (low s) u0) (rel : RelW K b u0 MisaOk)
    (theirs : Next (F := MisaOk) (low s) u npc rd v mem) (ours : Did s t npc rd v mem) : RelW K b (low t) MisaOk := by
  have e := retires_one sim theirs.ret
  subst e
  have m : (low t).mem = u0.mem := ours.mem.trans theirs.mem.symm
  have hx : ∀ j, getX (low t) j = getX u0 j := fun j => by
    rw [low_x, ours.x, theirs.x, low_x]
  have hi : ∀ a w, Proven.instrAt u0 a w → Proven.instrAt (low t) a w := fun a w h => by
    unfold Proven.instrAt at h ⊢; rw [m]; exact h
  refine ⟨cfg_low ours.conf, ?_, fun i h => hi _ _ (rel.code i h), rel.x0, rel.bb, rel.ww,
    fun j => (hx j).trans (rel.x j), fun a h k hk => by rw [m]; exact rel.w a h k hk,
    fun a h => by rw [m]; exact rel.bw a h, fun a h1 h2 => by rw [m]; exact rel.fr a h1 h2⟩
  rw [low_pc, ours.pc, ← rel.pc, theirs.pc]

end Link
