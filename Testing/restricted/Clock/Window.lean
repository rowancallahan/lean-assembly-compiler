/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- box.S words 40 to 51: t1 holds the clock there. What a `Did` step gives the simulation. -/
import Clock.Sim
import Clock.BoxTable
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open ClockSteps Restricted
open Proven (xval xset)

/-- the forms of the words 41..50, by their registers: t1 is read as data only -/
def t1fine : instruction → Bool
  | .Make_instruction_U (.UTYPE (_, _, .LUI)) => true
  | .Make_instruction_R (.RTYPE (_, _, .Regidx rd, .ADD)) => rd == 6#5
  | .Make_instruction_S (.STORE (i, .Regidx r2, .Regidx r1, 8)) => i == 0#12 && r2 == 6#5 && r1 == 5#5
  | .Make_instruction_L (.LOAD (_, .Regidx r1, .Regidx rd, false, 8)) => r1 != 6#5 && rd != 6#5
  | .Make_instruction_C (.CSRReg (c, .Regidx r, _, .CSRRW)) => c == 0x341#12 && r != 6#5
  | _ => false

theorem ne6 {r : BitVec 5} (h : r ≠ 6#5) : r.toFin ≠ 6 := fun e =>
  h (BitVec.eq_of_toFin_eq e)

/-- `Ready` with t1 not loose gives `Ready` with t1 loose, at the same state -/
theorem widen {E u m i E'} (r : ClockSteps.Ready E u m i E') (f : t1fine i = true) (E2 : List Register)
    (t1 : Register.x6 ∈ E2)
    /- at box.S's write of the timer, t0 holds the timer's address -/
    (timer : i = .Make_instruction_S (.STORE (0#12, reg 6#5, reg 5#5, 8)) →
      xval u.regs 5 = 0x2004000#64) : ∃ E3, ClockSteps.Ready E2 u m i E3 ∧ E3 ⊆ .mtimecmp :: .mip :: E2 ∧
      Register.x6 ∈ E3 := by
  have keep : ∀ {j}, ClockSteps.Ready E2 u m j E2 → ∃ E3, ClockSteps.Ready E2 u m j E3 ∧
      E3 ⊆ .mtimecmp :: .mip :: E2 ∧ Register.x6 ∈ E3 := fun r =>
    ⟨E2, r, fun x h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), t1⟩
  cases r
  case lui i rd => exact keep (.lui _ _)
  case add r2 r1 rd o1 o2 =>
    have e : rd = 6#5 := by simpa [t1fine, reg] using f
    subst e
    exact keep (.add_t1 _ _ t1)
  case add_t1 r2 r1 _ => exact keep (.add_t1 _ _ t1)
  case sd imm r2 r1 x hx d o1 o2 =>
    have e : (imm = 0#12 ∧ r2 = 6#5) ∧ r1 = 5#5 := by simpa [t1fine, reg] using f
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    have q : x = 0x2004000#64 := by
      rw [← hx, show (5#5 : BitVec 5).toFin = (5 : Fin 32) from rfl, timer rfl]
      simp [BitVec.signExtend]
    have := d.low
    rw [q] at this
    exact absurd this (by decide)
  case sd_mtimecmp imm r2 r1 hx o pm old now menv =>
    have e : (imm = 0#12 ∧ r2 = 6#5) ∧ r1 = 5#5 := by simpa [t1fine, reg] using f
    refine ⟨_, .sd_mtimecmp imm r2 r1 hx (.inl (ne6 (by rw [e.2]; decide))) pm old now menv,
      fun x h => h, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t1)⟩
  case ld imm r1 rd x v hx d word o =>
    have e : r1 ≠ 6#5 ∧ rd ≠ 6#5 := by simpa [t1fine, reg] using f
    exact keep (.ld imm r1 rd x v hx d word (.inl (ne6 e.1)))
  case csrw_mepc r o hz old =>
    have e : r ≠ 6#5 := by simpa [t1fine, reg, csrw] using f
    exact keep (.csrw_mepc r (.inl (ne6 e)) hz old)
  case ld_mtime imm r1 hx o pm ht t0 => exact absurd f (by simp [t1fine, reg])
  all_goals exact Bool.noConfusion f

/-- the words that can stand in box.S between the read of the clock and t1's reload -/
theorem window_forms : ∀ k < 136, 41 ≤ k → k ≤ 50 →
    (boxInstr[k]?.map t1fine) = some true := by decide +kernel

/-- only word 40 reads the clock into t1 -/
def isClockRead : instruction → Bool
  | .Make_instruction_L (.LOAD (_, .Regidx r1, .Regidx rd, false, 8)) => r1 == 5#5 && rd == 6#5
  | _ => false

theorem clockRead_at : ∀ k < 136, (boxInstr[k]?.map isClockRead) = some true → k = 40 := by
  decide +kernel

/-- only word 43 writes the timer -/
def isTimerStore : instruction → Bool
  | .Make_instruction_S (.STORE (i, .Regidx r2, .Regidx r1, 8)) => i == 0#12 && r2 == 6#5 && r1 == 5#5
  | _ => false

theorem timer_at : ∀ k < 136, 41 ≤ k → k ≤ 50 → (boxInstr[k]?.map isTimerStore) = some true →
    k = 43 := by decide +kernel

/-- box.S jumps only by its `mret` (word 77) and its `ret` (word 135) -/
theorem straight_words : ∀ k < 136, k ≠ 77 → k ≠ 135 → (boxInstr[k]?.map straight) = some true := by
  decide +kernel

theorem word51 : boxInstr[51]? = some (.Make_instruction_L (.LOAD (48#12, reg 10#5, reg 6#5,
    false, 8))) := by rfl

/-- word 51, `ld t1, 48(a0)`: t1 is the same after it -/
theorem ld_t1_both {E u u' m} (a : Agree (.x6 :: E) u u') (sub : (.x6 :: E) ⊆ ClockSteps.loose)
    (h : Mach u m) (imm : BitVec 12) (r1 : BitVec 5) (x v : BitVec 64)
    (hx : xval u.regs r1.toFin + imm.signExtend 64 = x) (d : Data u x (.Load .Data))
    (word : Word u.mem x.toNat v) (o : r1 ≠ 6#5) :
    Both E (.Make_instruction_L (.LOAD (imm, reg r1, reg 6#5, false, 8))) u u' := by
  have go : ∀ (w : St) (hw : Mach w m), xval w.regs r1.toFin + imm.signExtend 64 = x →
      Data w x (.Load .Data) → w.mem = u.mem →
      execute (.Make_instruction_L (.LOAD (imm, reg r1, reg 6#5, false, 8))) w
        = .ok (.Retire_Success ()) { w with regs := xset w.regs (6#5).toFin v } := fun w hw hx d e =>
    exec_ld hw imm r1 6#5 x v hx d (by rw [e]; exact word 0 (by decide))
      (by rw [e]; exact word 1 (by decide)) (by rw [e]; exact word 2 (by decide))
      (by rw [e]; exact word 3 (by decide)) (by rw [e]; exact word 4 (by decide))
      (by rw [e]; exact word 5 (by decide)) (by rw [e]; exact word 6 (by decide))
      (by rw [e]; exact word 7 (by decide))
  have f := Write.xset (6#5).toFin v
  refine ⟨_, _, go u h hx d rfl, go u' (a.mach sub h) (by rw [a.x sub _ (.inl (ne6 o))]; exact hx)
    (data a sub h d) a.mem, ⟨⟨fun q hq => ?_, (f.agree _ _ _ a.regs).there⟩, a.mem, a.rest⟩,
    fun q hq => f.kept _ q (List.mem_append_left [Register.mtimecmp] hq), fun r c => f.stays _ r c,
    fun _ => f.kept _ _ (by simp)⟩
  by_cases e : q = .x6
  · subst e
    show (u'.regs.insert .x6 v).get? .x6 = (u.regs.insert .x6 v).get? .x6
    simp [Std.ExtDHashMap.get?_insert]
  · exact (f.agree _ _ _ a.regs).same q (fun c => (List.mem_cons.1 c).elim e hq)

end ClockReal

namespace ClockReal
open ClockSteps Restricted
open Proven (xval xset)

theorem agree_refl (E : List Register) (u : St) : Agree E u u :=
  ⟨⟨fun _ _ => rfl, fun _ h => h⟩, rfl, rfl, rfl⟩

theorem loose_sub_ : loose ⊆ ClockSteps.loose := loose_sub
theorem x6_loose : (.x6 :: loose) ⊆ ClockSteps.loose := by
  intro x h; revert h x; decide +kernel

/-- What a step of box.S gives the simulation, by the word `k` it is at. Outside words 41..51 t1 is
equal before it; after word 40 it may not be; after word 51 it is equal again. -/
theorem box_step {B s t} (d : Did B s t) :
    ∃ k < 136,
    s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * k)) ∧
    (∃ E', Knows loose E' s ∧ E' ⊆ ClockSteps.loose ∧ (.x6 ∈ E' → k = 40)) ∧
    (41 ≤ k → k ≤ 50 →
      (s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * 43)) → xval s.regs 5 = 0x2004000#64) →
      ∃ E', Knows (.x6 :: loose) E' s ∧ E' ⊆ ClockSteps.loose ∧ .x6 ∈ E') ∧
    (k ≠ 77 → k ≠ 135 → t.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * (k + 1))) ∧
      t.regs.get? .cur_privilege = some .Machine) := by
  obtain ⟨k, hk, i, m, code, hpc, mach, fetch, dec, plain, fine, ahead, -⟩ := d.why
  have k136 : k < 136 := by simpa [boxCode] using hk
  have hb : k < boxInstr.length := by rw [boxInstr_length]; exact k136
  have mn := Restricted.Kernel.mach_next mach (BitVec.ofNat 64 (B + 4 * k))
  have ie : i = boxInstr[k] := by
    have h := (dec s mach).symm.trans (box_decodes k hk s m mach)
    injection h
  have some_ : boxInstr[k]? = some i := by rw [ie]; exact List.getElem?_eq_getElem hb
  have noX6 : Register.x6 ∉ loose := by decide +kernel
  obtain ⟨E', r⟩ := fine loose loose_sub_ noX6
  have know : ∀ {E E'}, ClockSteps.Ready E (next s (BitVec.ofNat 64 (B + 4 * k))) m i E' →
      Knows E E' s := fun r => ⟨_, _, _, _, hpc, mach, fetch, dec, plain, r⟩
  refine ⟨k, k136, hpc, ⟨E', know r, (ready_both r (agree_refl _ _) loose_sub_ mn).2, fun h => ?_⟩, fun lo hi t0 => ?_,
    fun n77 n135 => ?_⟩
  · refine clockRead_at k k136 ?_
    rw [some_]
    cases r
    case ld_mtime imm r1 hx o pm ht t0 => simp [isClockRead, reg, t0]
    case sd_mtimecmp => exact absurd h (by decide +kernel)
    all_goals exact absurd h noX6
  · have f := window_forms k k136 lo hi
    rw [some_] at f
    have timer : i = .Make_instruction_S (.STORE (0#12, reg 6#5, reg 5#5, 8)) →
        xval (next s (BitVec.ofNat 64 (B + 4 * k))).regs 5 = 0x2004000#64 := fun e => by
      have at43 : k = 43 := by
        refine timer_at k k136 lo hi ?_
        rw [some_, e]; rfl
      rw [show xval (next s (BitVec.ofNat 64 (B + 4 * k))).regs 5 = xval s.regs 5 by
        unfold next xval; simp [Std.ExtDHashMap.get?_insert]]
      exact t0 (by rw [hpc, at43])
    obtain ⟨E3, r3, sub, m6⟩ :=
      widen r (Option.some.inj f) (.x6 :: loose) (List.mem_cons_self ..) timer
    refine ⟨E3, know r3, fun x h => ?_, m6⟩
    have : ∀ x ∈ Register.mtimecmp :: .mip :: .x6 :: loose, x ∈ ClockSteps.loose := by
      decide +kernel
    exact this x (sub h)
  · have f := straight_words k k136 n77 n135
    rw [some_] at f
    refine ⟨?_, (ahead (Option.some.inj f)).2⟩
    rw [(ahead (Option.some.inj f)).1]
    congr 1
    show BitVec.ofNat 64 (B + 4 * k) + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add, Nat.mul_add, ← Nat.add_assoc]

end ClockReal

namespace ClockReal
open ClockSteps Restricted
open Proven (xval xset)

theorem det {s a b : St} {m} (h : Mach s m) (x : StepTo s a) (y : StepTo s b) : a = b := by
  obtain ⟨n, w, f, e⟩ := x
  obtain ⟨n', w', f', e'⟩ := y
  rw [Link.step_args s h] at e e'
  have q := e.symm.trans e'
  injection q

/-- the registers that the two machines may differ in, before word `k` -/
def apart (k : Nat) : List Register := if 41 ≤ k ∧ k ≤ 51 then .x6 :: loose else loose

/-- **box.S, one step.** `s` takes a step of today's machine, `y` agrees with `s` apart from the
clocks (and t1 inside the window), and `y` takes a step after its clocks moved. Then the two results
agree apart from the clocks, and t1 if the next word is in the window. -/
theorem box_sim {B s t y y' a b c k} (d : Did B s t) (k136 : k < 136)
    (pc : s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * k)))
    (t0 : k = 43 → xval s.regs 5 = 0x2004000#64)
    (ag : Agree (apart k) s y) (real : StepTo (ticked y a b c) y') :
    Agree (apart (k + 1)) t y' := by
  obtain ⟨j, j136, hpc, ⟨E0, k0, s0, x0⟩, win, _⟩ := box_step d
  have jk : j = k := by
    have q := congrArg BitVec.toNat (Option.some.inj (hpc.symm.trans pc))
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst jk
  obtain ⟨w, hk, i, m, _, hpc', mach, fetch, dec, plain, fine, _⟩ := d.why
  have wj : w = j := by
    have w136 : w < 136 := by simpa [boxCode] using hk
    have q := congrArg BitVec.toNat (Option.some.inj (hpc'.symm.trans hpc))
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst w
  have finish : ∀ {E E'}, Knows E E' s → E ⊆ ClockSteps.loose → loose ⊆ E → Agree E s y →
      E' ⊆ apart (j + 1) → Agree (apart (j + 1)) t y' := fun k sub l ag up => by
    obtain ⟨s', one, after, _⟩ := cpu_machine k sub l ag real
    rw [det mach d.step one]
    exact after.more up
  have four : ∀ {E : List Register}, E ⊆ ClockSteps.loose → .x6 ∉ E → E ⊆ loose :=
    fun sub no x h => by
      have : ∀ x ∈ ClockSteps.loose, x ≠ .x6 → x ∈ loose := by decide +kernel
      exact this x (sub h) (fun e => no (e ▸ h))
  have five : ClockSteps.loose ⊆ .x6 :: loose := by
    intro x h; revert h x; decide +kernel
  have up : loose ⊆ apart (j + 1) := by
    unfold apart; split
    · exact List.subset_cons_self _ _
    · exact fun _ h => h
  by_cases inside : 41 ≤ j ∧ j ≤ 51
  · have eqa : apart j = .x6 :: loose := if_pos inside
    rw [eqa] at ag
    by_cases last : j = 51
    · subst last
      have ii : i = .Make_instruction_L (.LOAD (48#12, reg 10#5, reg 6#5, false, 8)) := by
        have h := (dec s mach).symm.trans (box_decodes 51 hk s m mach)
        have h2 : i = boxInstr[51]'(by decide +kernel) := by injection h
        exact h2.trans (by rfl)
      have noX6 : Register.x6 ∉ loose := by decide +kernel
      obtain ⟨E', r⟩ := fine loose loose_sub_ noX6
      rw [ii] at r
      have mn := Restricted.Kernel.mach_next mach (BitVec.ofNat 64 (B + 4 * 51))
      have ag' := agree_tick ag (List.subset_cons_of_subset _ (fun _ h => h)) a b c
      have nx := (ag.next (BitVec.ofNat 64 (B + 4 * 51)))
      have nx' := (ag'.next (BitVec.ofNat 64 (B + 4 * 51)))
      cases r
      case ld =>
        have both := ld_t1_both (E := loose) nx' x6_loose mn 48#12 10#5 _ _ (by assumption) (by assumption) (by assumption) (by decide)
        rw [← ii] at both
        obtain ⟨s', u, one, two, after⟩ := step_both ag' x6_loose loose_sub_ mach fetch hpc' dec
          plain both mach.minstret
        have e : u = y' := by
          obtain ⟨n, w', f, h⟩ := real
          rw [Link.step_args _ (ag'.mach x6_loose mach), two] at h
          injection h
        subst e
        rw [det mach d.step ⟨0, false, _, one⟩]
        exact after.more up
      all_goals exact absurd ‹(10#5 : BitVec 5) = 5#5› (by decide)
    · obtain ⟨E', kn, sub, m6⟩ := win inside.1 (by omega) (fun p => t0 (by
        have q := congrArg BitVec.toNat (Option.some.inj (pc.symm.trans p))
        simp only [BitVec.toNat_ofNat] at q
        omega))
      refine finish kn x6_loose (List.subset_cons_self _ _) ag (fun x h => ?_)
      have : apart (j + 1) = .x6 :: loose := if_pos ⟨by omega, by omega⟩
      rw [this]; exact five (sub h)
  · have eqa : apart j = loose := if_neg inside
    rw [eqa] at ag
    refine finish k0 loose_sub_ (fun _ h => h) ag (fun x h => ?_)
    by_cases at40 : j = 40
    · have : apart (j + 1) = .x6 :: loose := if_pos ⟨by omega, by omega⟩
      rw [this]; exact five (s0 h)
    · exact up (four s0 (fun c => at40 (x0 c)) h)

end ClockReal

namespace ClockReal
open ClockSteps Restricted
open Proven (xval xset)

theorem word42 : boxInstr[42]? = some (.Make_instruction_U (.UTYPE (0x02004#20, reg 5#5, .LUI))) := by
  rfl

/-- word 42, `lui t0, 0x2004` -/
theorem after_lui {B s t} (d : Did B s t)
    (pc : s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * 42))) : xval t.regs 5 = 0x2004000#64 := by
  obtain ⟨k, hk, i, m, _, hpc, mach, fetch, dec, plain, _, _⟩ := d.why
  have e : k = 42 := by
    have k136 : k < 136 := by simpa [boxCode] using hk
    have q := congrArg BitVec.toNat (Option.some.inj (hpc.symm.trans pc))
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst e
  have ii : i = .Make_instruction_U (.UTYPE (0x02004#20, reg 5#5, .LUI)) := by
    have h := (dec s mach).symm.trans (box_decodes 42 hk s m mach)
    have h2 : i = boxInstr[42]'(by decide +kernel) := by injection h
    exact h2.trans (by rfl)
  have mn := Restricted.Kernel.mach_next mach (BitVec.ofNat 64 (B + 4 * 42))
  have ex := exec_lui mn 0x02004#20 5#5
  rw [← ii] at ex
  obtain ⟨r, hr⟩ := mach.minstret
  have keep : ∀ q : Register, q ∈ [Register.hart_state, .minstret, .minstret_increment, .nextPC] →
      ∀ v, (xset (next s (BitVec.ofNat 64 (B + 4 * 42))).regs (5#5).toFin v).get? q
        = (next s (BitVec.ofNat 64 (B + 4 * 42))).regs.get? q := fun q hq v =>
    get_xset _ _ _ _ (fun hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact absurd hx (by decide))
  have h1 := (keep .hart_state (by simp) (sign_extend (m := 64) (0x02004#20 ++ 0#12))).trans mn.hart
  have h2 : (next s (BitVec.ofNat 64 (B + 4 * 42))).regs.get? .nextPC
      = some (BitVec.addInt (BitVec.ofNat 64 (B + 4 * 42)) 4) := by
    unfold next; simp [Std.ExtDHashMap.get?_insert]
  have h3 : (next s (BitVec.ofNat 64 (B + 4 * 42))).regs.get? .minstret = some r := by
    unfold next; simp [Std.ExtDHashMap.get?_insert, hr]
  have h4 : (next s (BitVec.ofNat 64 (B + 4 * 42))).regs.get? .minstret_increment = some true := by
    unfold next; simp [Std.ExtDHashMap.get?_insert]
  have st := step_way mach fetch hpc dec plain ex h1
    ((keep .nextPC (by simp) _).trans h2) ((keep .minstret (by simp) _).trans h3)
    ((keep .minstret_increment (by simp) _).trans h4)
  rw [det mach d.step ⟨0, false, _, st⟩]
  show xval ((_ : Proven.Regs).insert _ _ |>.insert _ _) 5 = _
  simp [xval, xset, Std.ExtDHashMap.get?_insert, show (5#5 : BitVec 5).toFin = (5 : Fin 32) from rfl]

/-- the two machines at a word of box.S -/
def Tracks (B : Nat) (s y : St) : Prop :=
  ∃ k < 136, s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * k)) ∧ Agree (apart k) s y ∧
    (k = 43 → xval s.regs 5 = 0x2004000#64)

/-- from a word of box.S, not one of its two exits, to the next one -/
theorem box_tracks {B s t y y' a b c} (h : Tracks B s y) (d : Did B s t) (next_ : InBox B t)
    (n77 : s.regs.get? .PC ≠ some (BitVec.ofNat 64 (B + 4 * 77)))
    (n135 : s.regs.get? .PC ≠ some (BitVec.ofNat 64 (B + 4 * 135)))
    (real : StepTo (ticked y a b c) y') : Tracks B t y' := by
  obtain ⟨k, k136, pc, ag, t0⟩ := h
  have after := box_sim d k136 pc t0 ag real
  obtain ⟨j, j136, hpc, _, _, ahead⟩ := box_step d
  have jk : j = k := by
    have q := congrArg BitVec.toNat (Option.some.inj (hpc.symm.trans pc))
    simp only [BitVec.toNat_ofNat] at q
    omega
  subst jk
  obtain ⟨_, k', k'136, pc'⟩ := next_
  have p := ahead (fun e => n77 (by rw [← e]; exact pc)) (fun e => n135 (by rw [← e]; exact pc))
  have e : k' = j + 1 := by
    have q := congrArg BitVec.toNat (Option.some.inj (pc'.symm.trans p.1))
    simp only [BitVec.toNat_ofNat] at q
    omega
  refine ⟨k', k'136, pc', e ▸ after, fun e43 => ?_⟩
  exact after_lui d (by rw [hpc, show j = 42 by omega])

end ClockReal

#print axioms ClockReal.box_tracks
