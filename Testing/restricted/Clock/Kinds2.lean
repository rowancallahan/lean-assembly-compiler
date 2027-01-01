/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The forms whose written value Restricted/ leaves existential (CSR writes, `mret`: the same value
on both states), and the ones that write different values into registers of `E`: the read of the
clock, the write of the timer, work on t1 while it is loose. -/
import Clock.Kinds
import Link.Exec

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted Box
open Restricted.Kernel
open Proven (xregs xval xset storeBytes le8)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `i` runs on both states and the results agree on `E'` -/
def Both (E' : List Register) (i : instruction) (u u' : St) : Prop :=
  ∃ t t', execute i u = .ok (.Retire_Success ()) t ∧ execute i u' = .ok (.Retire_Success ()) t' ∧
    Agree E' t t' ∧
    (∀ q, q ∈ [Register.hart_state, .minstret, .minstret_increment] → t.regs.get? q = u.regs.get? q) ∧
    (∀ r, u.regs.contains r = true → t.regs.contains r = true) ∧
    /- only a store to the timer's address moves `mtimecmp` -/
    ((∀ imm r2 r1, i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8)) →
        xval u'.regs r1.toFin + imm.signExtend 64 ≠ 0x2004000#64) →
      t'.regs.get? .mtimecmp = u'.regs.get? .mtimecmp)

theorem Same.both {E i u u'} (a : Agree E u u') (s : Same i u u') : Both E i u u' := by
  obtain ⟨F, M, f, e, e'⟩ := s
  exact ⟨_, _, e, e', a.put f M, fun q hq => f.kept _ q (List.mem_append_left [Register.mtimecmp] hq),
    fun r h => f.stays _ r h, fun _ => f.kept _ _ (by simp)⟩

/-- one step of our code, the loose set may change -/
theorem step_both {E E' s s' m pc w i} (a : Agree E s s') (sub : E ⊆ loose) (sub' : E' ⊆ loose)
    (h : Mach s m) (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (b : Both E' i (next s pc) (next s' pc)) (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧ Agree E' t t' := by
  obtain ⟨t, t', e, e', after, k, np, -⟩ := b
  exact step_of a sub sub' h code hpc decode plain e e' after k (np .nextPC (by unfold Restricted.next; simp))
    minstret

/-! ## the loose set -/

theorem Ag.insert_loose {E m m'} (h : Ag E m m') (r : Register) (hr : r ∈ E) (v w : RegisterType r) :
    Ag E (m.insert r v) (m'.insert r w) := by
  refine ⟨fun q hq => ?_, fun q c => ?_⟩
  · have ne : r ≠ q := fun e => hq (e ▸ hr)
    rw [get_put _ _ _ _ ne, get_put _ _ _ _ ne, h.same q hq]
  · rw [Std.ExtDHashMap.contains_insert, Bool.or_eq_true] at c ⊢
    exact c.imp_right (h.there q)

theorem Agree.more {E E' s s'} (a : Agree E s s') (h : E ⊆ E') : Agree E' s s' :=
  ⟨⟨fun r hr => a.regs.same r (fun x => hr (h x)), a.regs.there⟩, a.mem, a.rest⟩

/-- a register that reads the same again is not loose any more -/
theorem Agree.drop {E s s'} (a : Agree E s s') (r : Register) (e : s'.regs.get? r = s.regs.get? r) :
    Agree (E.filter (· != r)) s s' := by
  refine ⟨⟨fun q hq => ?_, a.regs.there⟩, a.mem, a.rest⟩
  by_cases h : q = r
  · subst h; exact e
  · exact a.regs.same q (fun x => hq (List.mem_filter.2 ⟨x, by simpa using h⟩))

/-- any work that ends in t1, while t1 is loose: the two values need not be equal -/
theorem t1_both {E u u' i} (a : Agree E u u') (t1 : Register.x6 ∈ E) (v w : BitVec 64)
    (e : execute i u = .ok (.Retire_Success ()) { u with regs := xset u.regs 6 v })
    (e' : execute i u' = .ok (.Retire_Success ()) { u' with regs := xset u'.regs 6 w }) :
    Both E i u u' := by
  have f := Write.xset 6 v
  exact ⟨_, _, e, e', ⟨a.regs.insert_loose .x6 t1 v w, a.mem, a.rest⟩,
    fun q hq => f.kept _ q (List.mem_append_left [Register.mtimecmp] hq), fun r h => f.stays _ r h,
    fun _ => (Write.xset 6 w).kept _ _ (by simp)⟩

variable {E : List Register} {u u' : St} {m : BitVec 64} (a : Agree E u u') (sub : E ⊆ loose)
  (h : Mach u m)
include a sub h

/-- box.S reads the clock into t1: from here t1 is loose too -/
theorem ld_mtime_both (imm : BitVec 12) (r1 : BitVec 5) (t t' : BitVec 64)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x200BFF8#64) (o : Rd E r1.toFin)
    (pm : PmpFree u 0x200BFF8#64 8 (.Load .Data)) (ht : u.regs.get? .mtime = some t)
    (ht' : u'.regs.get? .mtime = some t') :
    Both (.x6 :: E) (.Make_instruction_L (.LOAD (imm, reg r1, reg 6#5, false, 8))) u u' :=
  t1_both (a.more (List.subset_cons_self _ _)) (List.mem_cons_self ..) t t'
    (exec_ld_mtime h imm r1 6#5 t hx pm ht)
    (exec_ld_mtime (a.mach sub h) imm r1 6#5 t' (by rw [a.x sub _ o]; exact hx) (a.pmpFree sub pm) ht')

/-- box.S writes the timer from t1: `mtimecmp` and `mip` become loose -/
theorem sd_mtimecmp_both (imm : BitVec 12) (r2 r1 : BitVec 5)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = 0x2004000#64) (o : Rd E r1.toFin)
    (pm : PmpFree u 0x2004000#64 8 (.Store .Data))
    (old : ∃ v, u.regs.get? .mtimecmp = some v) (now : ∃ v, u.regs.get? .mtime = some v)
    (old' : ∃ v, u'.regs.get? .mtimecmp = some v) (now' : ∃ v, u'.regs.get? .mtime = some v)
    (menv : u.regs.get? .menvcfg = some 0#64) :
    Both (.mtimecmp :: .mip :: E) (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) u u' := by
  have hx' : xval u'.regs r1.toFin + imm.signExtend 64 = 0x2004000#64 := by
    rw [a.x sub _ o]; exact hx
  obtain ⟨x, e, _⟩ := exec_sd_mtimecmp h imm r2 r1 hx pm old now menv
  obtain ⟨x', e', _⟩ := exec_sd_mtimecmp (a.mach sub h) imm r2 r1 (by rw [a.x sub _ o]; exact hx)
    (a.pmpFree sub pm) old' now' ((a.fixed sub _ (by decide)).trans menv)
  refine ⟨_, _, e, e', ⟨?_, a.mem, a.rest⟩, fun q hq => ?_, fun r c => ?_,
    fun no => absurd hx' (no imm r2 r1 rfl)⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      (show ((u.regs.insert .mtimecmp _).insert .mip _).get? _ = _
       rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)])
  · show ((u.regs.insert .mtimecmp _).insert .mip _).contains r = true
    simp [Std.ExtDHashMap.contains_insert, c]
  have b : Agree (.mtimecmp :: .mip :: E) u u' :=
    a.more (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  exact (b.regs.insert_loose .mtimecmp (List.mem_cons_self ..) _ _).insert_loose .mip
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _

theorem sfence_same (v : Restricted.Tlb) (hv : u.regs.get? .tlb = some v) :
    Same (.Make_instruction_S (.SFENCE_VMA (reg 0#5, reg 0#5))) u u' :=
  writes a sub h _ (Write.insert .tlb (Vector.replicate _ none) (by decide)) (exec_sfence h v hv)
    (exec_sfence (a.mach sub h) v ((a.fixed sub _ (by decide)).trans hv))

theorem srli_same (k : BitVec 6) (r1 rd : BitVec 5) (o : Rd E r1.toFin) :
    Same (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SRLI))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin >>> k.toNat)) (Link.exec_srli h k r1 rd) ?_
  rw [Link.exec_srli (a.mach sub h), a.x sub _ o]

theorem mul_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_M (.MUL (reg r2, reg r1, reg rd, ⟨.Low, .Signed, .Signed⟩))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (xval u.regs r1.toFin * xval u.regs r2.toFin))
    (Link.exec_mul h r2 r1 rd) ?_
  rw [Link.exec_mul (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

theorem sll_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SLL))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (Link.shiftOfsll (xval u.regs r1.toFin) (xval u.regs r2.toFin)))
    (Link.exec_sll h r2 r1 rd) ?_
  rw [Link.exec_sll (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

theorem srl_same (r2 r1 rd : BitVec 5) (o1 : Rd E r1.toFin) (o2 : Rd E r2.toFin) :
    Same (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SRL))) u u' := by
  refine writes a sub h _ (Write.xset rd.toFin (Link.shiftOfsrl (xval u.regs r1.toFin) (xval u.regs r2.toFin)))
    (Link.exec_srl h r2 r1 rd) ?_
  rw [Link.exec_srl (a.mach sub h), a.x sub _ o1, a.x sub _ o2]

/-- the value written to `.mcounteren` does not depend on which of the two states -/
theorem csrw_mcounteren_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mcounteren = some v) : Same (csrw 0x306#12 r) u u' := by
  obtain ⟨v, hv⟩ := old
  have key : ∃ x, ∀ w : St, Mach w m → xval w.regs r.toFin = xval u.regs r.toFin →
      (∀ q, q ∉ loose → w.regs.get? q = u.regs.get? q) →
      execute (csrw 0x306#12 r) w = .ok (.Retire_Success ()) { w with regs := w.regs.insert .mcounteren x } := by
    refine ⟨?x, fun w hw hr hq => ?run⟩
    case run =>
      have := hw.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := hw.misa; have := hw.mstatus
      have hx := hw.xs
      have hzw : xval w.regs r.toFin = 0#64 := hr.trans hz
      have hwv : w.regs.get? .mcounteren = some v := (hq .mcounteren (by decide)).trans hv
      clear hq
      csr_run
  obtain ⟨x, e⟩ := key
  exact writes a sub h _ (Write.insert .mcounteren x (by decide)) (e u h rfl (fun _ _ => rfl))
    (e u' (a.mach sub h) (a.x sub _ o) (fun q hq => a.fixed sub q hq))

/-- the value written to `.mie` does not depend on which of the two states -/
theorem csrw_mie_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 128#64)
    (old : ∃ v, u.regs.get? .mie = some v) : Same (csrw 0x304#12 r) u u' := by
  obtain ⟨v, hv⟩ := old
  have key : ∃ x, ∀ w : St, Mach w m → xval w.regs r.toFin = xval u.regs r.toFin →
      (∀ q, q ∉ loose → w.regs.get? q = u.regs.get? q) →
      execute (csrw 0x304#12 r) w = .ok (.Retire_Success ()) { w with regs := w.regs.insert .mie x } := by
    refine ⟨?x, fun w hw hr hq => ?run⟩
    case run =>
      have := hw.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := hw.misa; have := hw.mstatus
      have hx := hw.xs
      have hzw : xval w.regs r.toFin = 128#64 := hr.trans hz
      have hwv : w.regs.get? .mie = some v := (hq .mie (by decide)).trans hv
      clear hq
      csr_run
  obtain ⟨x, e⟩ := key
  exact writes a sub h _ (Write.insert .mie x (by decide)) (e u h rfl (fun _ _ => rfl))
    (e u' (a.mach sub h) (a.x sub _ o) (fun q hq => a.fixed sub q hq))

/-- the value written to `.mstatus` does not depend on which of the two states -/
theorem csrw_mstatus_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64) : Same (csrw 0x300#12 r) u u' := by
  have key : ∃ x, ∀ w : St, Mach w m → xval w.regs r.toFin = xval u.regs r.toFin →
      (∀ q, q ∉ loose → w.regs.get? q = u.regs.get? q) →
      execute (csrw 0x300#12 r) w = .ok (.Retire_Success ()) { w with regs := w.regs.insert .mstatus x } := by
    refine ⟨?x, fun w hw hr hq => ?run⟩
    case run =>
      have := hw.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := hw.misa; have := hw.mstatus
      have hx := hw.xs
      have hzw : xval w.regs r.toFin = 0#64 := hr.trans hz
      clear hq
      csr_run
  obtain ⟨x, e⟩ := key
  exact writes a sub h _ (Write.insert .mstatus x (by decide)) (e u h rfl (fun _ _ => rfl))
    (e u' (a.mach sub h) (a.x sub _ o) (fun q hq => a.fixed sub q hq))

/-- the value written to `.senvcfg` does not depend on which of the two states -/
theorem csrw_senvcfg_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .senvcfg = some v) (menv : ∃ v, u.regs.get? .menvcfg = some v) : Same (csrw 0x10a#12 r) u u' := by
  obtain ⟨v, hv⟩ := old
  obtain ⟨me, hme⟩ := menv
  have key : ∃ x, ∀ w : St, Mach w m → xval w.regs r.toFin = xval u.regs r.toFin →
      (∀ q, q ∉ loose → w.regs.get? q = u.regs.get? q) →
      execute (csrw 0x10a#12 r) w = .ok (.Retire_Success ()) { w with regs := w.regs.insert .senvcfg x } := by
    refine ⟨?x, fun w hw hr hq => ?run⟩
    case run =>
      have := hw.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := hw.misa; have := hw.mstatus
      have hx := hw.xs
      have hzw : xval w.regs r.toFin = 0#64 := hr.trans hz
      have hwv : w.regs.get? .senvcfg = some v := (hq .senvcfg (by decide)).trans hv
      have hwme : w.regs.get? .menvcfg = some me := (hq .menvcfg (by decide)).trans hme
      clear hq
      csr_run
  obtain ⟨x, e⟩ := key
  exact writes a sub h _ (Write.insert .senvcfg x (by decide)) (e u h rfl (fun _ _ => rfl))
    (e u' (a.mach sub h) (a.x sub _ o) (fun q hq => a.fixed sub q hq))

theorem csrw_menvcfg_same (r : BitVec 5) (o : Rd E r.toFin) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ o, u.regs.get? .menvcfg = some o ∧ o &&& menvWpri = 0#64) : Same (csrw 0x30a#12 r) u u' := by
  have u'z : xval u'.regs r.toFin = 0#64 := (a.x sub _ o).trans hz
  have old' : ∃ o, u'.regs.get? .menvcfg = some o ∧ o &&& menvWpri = 0#64 := by
    obtain ⟨v, hv, z⟩ := old
    exact ⟨v, (a.fixed sub .menvcfg (by decide)).trans hv, z⟩
  exact writes a sub h _ (Write.insert .menvcfg 0#64 (by decide)) (exec_csrw_menvcfg h r hz old)
    (exec_csrw_menvcfg (a.mach sub h) r u'z old')

theorem cli_same (mpp : _get_Mstatus_MPP (m &&& 18446744073709551607#64) ≠ 2#2) :
    Same (.Make_instruction_C (.CSRImm (0x300#12, 8#5, Restricted.reg 0#5, .CSRRC))) u u' := by
  have key : ∃ x, ∀ w : St, Mach w m →
      execute (.Make_instruction_C (.CSRImm (0x300#12, 8#5, Restricted.reg 0#5, .CSRRC))) w =
        .ok (.Retire_Success ()) { w with regs := w.regs.insert .mstatus x } := by
    refine ⟨?x, fun w h => ?run⟩
    case run =>
      have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
      have hx := h.xs
      have priv := fun (b : BitVec 2) => nominal (b := b) h.misa
      have whole : ∀ x : BitVec 64, Sail.BitVec.extractLsb x (↑Functions.xlen - 1 : Int).toNat 0 = x :=
        fun x => by
          show x.extractLsb' 0 64 = x
          exact BitVec.extractLsb'_eq_self
      have mp : ¬ _get_Mstatus_MPP (Mk_Mstatus (m &&& 18446744073709551607#64)) = 2#2 := mpp
      have m1 := h.mprv; have m2 := h.sxl

      unfold Restricted.reg
      sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
          LeanRV64D.Functions.have_nominal_privLevel]
        [*, mp, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
      all_goals rfl
    
  obtain ⟨x, e⟩ := key
  exact writes a sub h _ (Write.insert .mstatus x (by decide)) (e u h) (e u' (a.mach sub h))

/-- `mret` leaves the program the same `mstatus`, privilege and pc on both states -/
theorem mret_both [SilentCancel] (e : BitVec 64) (mpp : _get_Mstatus_MPP m = 0#2)
    (he : u.regs.get? .mepc = some e) (al : e.toNat % 2 = 0) (menv : u.regs.get? .menvcfg = some 0#64)
    (sv : BitVec 64) (senv : u.regs.get? .senvcfg = some sv) (lpe : _get_SEnvcfg_LPE sv = 0#1) :
    Both E (.Make_instruction_M (.MRET ())) u u' := by
  have h' := a.mach sub h
  have he' := (a.fixed sub .mepc (by decide)).trans he
  have menv' := (a.fixed sub .menvcfg (by decide)).trans menv
  have senv' := (a.fixed sub .senvcfg (by decide)).trans senv
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have := h'.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h'.misa; have := h'.mstatus; have := h'.mseccfg
  have hc := SilentCancel.cancel
  have pp : _get_Mstatus_MPP (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m 3 3
      (_get_Mstatus_MPIE m)) 7 7 1#1) = 0#2 := by
    rw [mpp_kept _ 7 7 _ (by decide), mpp_kept _ 3 3 _ (by decide), mpp]
  have user : privLevel_bits_forwards (0#2, 0#1) = (pure Privilege.User : SailM Privilege) := by rfl
  have lp : _get_SEnvcfg_LPE (_update_SEnvcfg_SSE sv 0#1) = 0#1 := by
    rw [← lpe]
    simp only [_get_SEnvcfg_LPE, _update_SEnvcfg_SSE]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 := by omega
    subst this
    (simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange]) <;>
      (try simp (discharger := decide) [upd_elem, upd_bit])
  have two : ∃ t t', execute (.Make_instruction_M (.MRET ())) u = .ok (.Retire_Success ()) t ∧
      execute (.Make_instruction_M (.MRET ())) u' = .ok (.Retire_Success ()) t' ∧ Agree E t t' := by
    refine ⟨?t, ?t', ?r1, ?r2, ?ag⟩
    case r1 =>
      sail_eval [*, pp, user, lp, hartSupports, Functions.not]
      all_goals rfl
    case r2 =>
      sail_eval [*, pp, user, lp, hartSupports, Functions.not]
      all_goals rfl
    case ag =>
      refine ⟨?_, a.mem, a.rest⟩
      repeat' apply Ag.insert
      exact a.regs
  obtain ⟨t, t', r1, r2, ag⟩ := two
  obtain ⟨t0, e0, -, priv, np, ⟨ms, hms, -⟩, elp, frame⟩ := exec_mret h e mpp he al menv sv senv lpe
  have same : t = t0 := by
    have := r1.symm.trans e0
    injection this
  subst same
  obtain ⟨t1, e1, -, -, -, -, -, frame'⟩ := exec_mret h' e mpp he' al menv' sv senv' lpe
  have same' : t' = t1 := by
    have := r2.symm.trans e1
    injection this
  refine ⟨t, t', r1, r2, ag, fun q hq => ?kept, fun r c => ?there,
    fun _ => same' ▸ frame' _ (by decide) (by decide) (by decide) (by decide)⟩
  case there =>
    have there : ∀ v, t.regs.get? r = some v → t.regs.contains r = true := fun v e => by
      rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
    by_cases h1 : r = .mstatus
    · subst h1; exact there _ hms
    by_cases h2 : r = .cur_privilege
    · subst h2; exact there _ priv
    by_cases h3 : r = .elp
    · subst h3; exact there _ elp
    by_cases h4 : r = .nextPC
    · subst h4; exact there _ np
    rw [Std.ExtDHashMap.contains_eq_isSome_get?, frame r h1 h2 h3 h4,
      ← Std.ExtDHashMap.contains_eq_isSome_get?]
    exact c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact frame _ (by decide) (by decide) (by decide) (by decide)

omit a sub h in
/-- `csrw minstret, zero`: the one instruction that turns the count of itself off -/
theorem step_minstret {s s' : St} {pc w} (a : Agree E s s') (sub : E ⊆ loose) (h : Mach s m)
    (code : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok (csrw 0xB02#12 0#5) u)
    (plain : is_lpad_instruction (csrw 0xB02#12 0#5) = false) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧ Agree E t t' ∧
      t'.regs.get? .mtimecmp = s'.regs.get? .mtimecmp := by
  have e := exec_csrw_minstret (mach_next h pc)
  have e' := exec_csrw_minstret (mach_next (a.mach sub h) pc)
  let two := fun x : St => { next x pc with regs :=
    ((next x pc).regs.insert .minstret 0#64).insert .minstret_increment (false : Bool) }
  have after : Agree E (two s) (two s') :=
    ⟨((a.next pc).regs.insert _ _).insert _ _, a.mem, a.rest⟩
  have hh : (((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false).get?
      .hart_state = some (.HART_ACTIVE ()) := by
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
    exact (mach_next h pc).hart
  have hn : (((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false).get?
      .nextPC = some (BitVec.addInt pc 4) := by
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact next_npc s pc
  have hi : (((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false).get?
      .minstret_increment = some false := by simp [Std.ExtDHashMap.get?_insert]
  have st := step_quiet h code hpc decode plain e hh hn hi
  have st' := step_quiet (a.mach sub h) (a.code sub code) ((a.fixed sub _ (by decide)).trans hpc) decode
    plain e' ((after.fixed sub _ (by decide)).trans hh) ((after.fixed sub _ (by decide)).trans hn)
    ((after.fixed sub _ (by decide)).trans hi)
  refine ⟨_, _, st, st', ⟨after.regs.insert _ _, after.mem, after.rest⟩, ?_⟩
  show ((((next s' pc).regs.insert .minstret 0#64).insert .minstret_increment false).insert
    .PC _).get? .mtimecmp = _
  rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
  unfold Restricted.next
  rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]

end ClockSteps
