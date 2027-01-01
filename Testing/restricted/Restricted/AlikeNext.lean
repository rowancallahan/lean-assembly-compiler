/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Lemma C: from the top of the loop, both next starts agree (`next_start`).
From the top of the loop to the program there are only cpu steps in Machine mode. `shape` says
what the first User state is, on every path; each register of it is a formula of registers and
memory that `Ready2` makes equal. -/
import Restricted.AlikeHalt
import Restricted.AlikeLemmas
import Restricted.KernelTrip
import Restricted.WayJoin
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

/-- a system path, taken apart at the front -/
theorem Sys.peel {I : Image} {v : Driver} {blocks : UInt64} {x y : Mc} (p : Sys I v blocks x y) :
    y = x ∨ (¬ User x.s ∧ ∃ w, Step I v blocks x w ∧ Sys I v blocks w y) := by
  induction p with
  | here => exact .inl rfl
  | @step y z _ nu st ih =>
    rcases ih with e | ⟨nx, w, one, rest⟩
    · subst e; exact .inr ⟨nu, z, st, .here⟩
    · exact .inr ⟨nx, w, one, .step rest nu st⟩

/-- the first User state after the top of the loop `z` -/
def Shape (z y : Mc) : Prop :=
  ∃ (s' : St) (a : A) (pc0 : BitVec 64) (v : Fin 32 → BitVec 64),
    AtDown z.s s' ∧
    MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 v ∧
    Entered y.s a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 ∧
    BoxStart (0x80400000#64 : BitVec 64).toNat (0x80410000#64 : BitVec 64).toNat y.s ∧
    (∀ j, xval y.s.regs j = v j) ∧ a.x = xval s'.regs ∧ a.mem = z.s.mem ∧
    (∀ r, Kept r → a.rest r = z.s.regs.get? r) ∧
    y.out = z.out ∧ y.round = z.round + 1 ∧ y.disk = z.disk

theorem shape [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver} {u : Setup}
    {d0 : Disk} {z y : Mc} (top : Top u d0 z) (p : Sys image v u.blocks z y) (user : User y.s) :
    Shape z y := by
  have closed : Closed v u.blocks u d0
      (fun c => ∀ y, Sys image v u.blocks c y → User y.s → Shape z y) := by
    intro c _ priv _ _ next y p uy
    rcases p.peel with e | ⟨_, w, st, rest⟩
    · subst e; exact absurd uy (not_user_of_priv priv.priv)
    · exact next w st y rest uy
  have down : ∀ s', AtDown z.s s' → ∀ y, Sys image v u.blocks
      { z with s := s', round := z.round + 1 } y → User y.s → Shape z y := by
    intro s' d
    obtain ⟨a, p, vals, _, _, start, ax, am, _, restc⟩ := at_start_of_box top d
    have ra : a.x 1 = ip 27 := by rw [ax]; exact d.ra
    obtain ⟨t, way, box, _, regs, entered, _, _⟩ :=
      box_trip_via start (by rw [ra]; decide +kernel)
    refine via_gen closed way { z with round := z.round + 1 } top.disk ?_
    intro y p uy
    rcases p.peel with e | ⟨nu, _⟩
    · subst e
      exact ⟨s', a, _, vals, d, start, entered, box, regs, ax, am, restc, rfl, rfl, rfl⟩
    · exact absurd box.user nu
  have all := (to_down_gen closed top down).2
  rcases p.peel with e | ⟨_, w, st, rest⟩
  · subst e; exact absurd user (not_user_of_priv top.here.2)
  · exact all w st y rest user

/-- a word is its eight bytes -/
theorem word_unique {m m' : Bytes} {a : Nat} {v w : BitVec 64} (h : Word m a v) (h' : Word m' a w)
    (same : ∀ i < 8, m[a + i]? = m'[a + i]?) : v = w := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have k : i / 8 < 8 := by omega
  have e := (h _ k).symm.trans ((same _ k).trans (h' _ k))
  have b := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (Option.some.inj e)
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
    Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at b
  exact b

/-- saving our registers at `P` does not reach the window -/
theorem saveOurs_window (m : Bytes) (x : Fin 32 → BitVec 64) (k : Nat) (hk : 0x80400000 ≤ k) :
    (saveOurs m at_P x)[k]? = m[k]? := by
  have skip : ∀ (m : Bytes) (n : Nat) (v : BitVec 64), n < 400 →
      (put8 m (at_P + BitVec.ofNat 64 n).toNat v)[k]? = m[k]? := by
    intro m n v hn
    have P : at_P.toNat = 0x80100028 := by decide +kernel
    have e : (at_P + BitVec.ofNat 64 n).toNat = 0x80100028 + n := by
      rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
    rw [get_put8, if_neg (by omega)]
  unfold saveOurs
  simp (discharger := decide) only [skip]

/-- the same x registers, present, the same `xval`: the same register -/
theorem x_same {m m' : Proven.Regs} (h : ∀ j, xval m j = xval m' j) (r : Register)
    (x : r ∈ Proven.xregs) (p : m.get? r ≠ none) (p' : m'.get? r ≠ none) :
    m.get? r = m'.get? r := by
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 p
  obtain ⟨b, e'⟩ := Option.ne_none_iff_exists'.1 p'
  rw [e, e']
  congr 1
  simp only [Proven.xregs, List.mem_cons, List.not_mem_nil, or_false] at x
  rcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · have q := h 1; simp only [xval, e, e'] at q; exact q
  · have q := h 2; simp only [xval, e, e'] at q; exact q
  · have q := h 3; simp only [xval, e, e'] at q; exact q
  · have q := h 4; simp only [xval, e, e'] at q; exact q
  · have q := h 5; simp only [xval, e, e'] at q; exact q
  · have q := h 6; simp only [xval, e, e'] at q; exact q
  · have q := h 7; simp only [xval, e, e'] at q; exact q
  · have q := h 8; simp only [xval, e, e'] at q; exact q
  · have q := h 9; simp only [xval, e, e'] at q; exact q
  · have q := h 10; simp only [xval, e, e'] at q; exact q
  · have q := h 11; simp only [xval, e, e'] at q; exact q
  · have q := h 12; simp only [xval, e, e'] at q; exact q
  · have q := h 13; simp only [xval, e, e'] at q; exact q
  · have q := h 14; simp only [xval, e, e'] at q; exact q
  · have q := h 15; simp only [xval, e, e'] at q; exact q
  · have q := h 16; simp only [xval, e, e'] at q; exact q
  · have q := h 17; simp only [xval, e, e'] at q; exact q
  · have q := h 18; simp only [xval, e, e'] at q; exact q
  · have q := h 19; simp only [xval, e, e'] at q; exact q
  · have q := h 20; simp only [xval, e, e'] at q; exact q
  · have q := h 21; simp only [xval, e, e'] at q; exact q
  · have q := h 22; simp only [xval, e, e'] at q; exact q
  · have q := h 23; simp only [xval, e, e'] at q; exact q
  · have q := h 24; simp only [xval, e, e'] at q; exact q
  · have q := h 25; simp only [xval, e, e'] at q; exact q
  · have q := h 26; simp only [xval, e, e'] at q; exact q
  · have q := h 27; simp only [xval, e, e'] at q; exact q
  · have q := h 28; simp only [xval, e, e'] at q; exact q
  · have q := h 29; simp only [xval, e, e'] at q; exact q
  · have q := h 30; simp only [xval, e, e'] at q; exact q
  · have q := h 31; simp only [xval, e, e'] at q; exact q

theorem next_start [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] : NextStart := by
  intro v _ u program x x' z z' t t' _ _ _ _ ready top top' sys user sys' user'
  obtain ⟨s, a, pc0, w, d, m, e, box, regs, ax, am, rest, out, round, disk⟩ := shape top sys user
  obtain ⟨s', a', pc0', w', d', m', e', box', regs', ax', am', rest', out', round', disk'⟩ :=
    shape top' sys' user'
  /- memory: the words at `P` -/
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have mem : ∀ i < 256, a.mem[at_P.toNat + i]? = a'.mem[at_P.toNat + i]? := by
    rw [am, am']; exact ready.saved
  have off : ∀ n < 400, (at_P + BitVec.ofNat 64 n).toNat = at_P.toNat + n := fun n hn => by
    rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
  have epc : pc0 = pc0' := word_unique m.word m'.word fun i hi => mem i (by omega)
  have ew : w = w' := by
    funext i
    by_cases h0 : i = 0
    · subst h0; rw [m.v0, m'.v0]
    have i1 : 1 ≤ i.val := by
      have : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      omega
    refine word_unique (m.words i i1 i.isLt) (m'.words i i1 i.isLt) fun k hk => ?_
    rw [off _ (by omega), Nat.add_assoc]
    exact mem _ (by omega)
  /- registers at the entry of box.S -/
  have down : ∀ r, r ∉ scratch → s.regs.get? r = s'.regs.get? r := by
    intro r h
    by_cases c : r = .mcause
    · subst c; rw [d.mcause, d'.mcause]
    by_cases tv : r = .mtval
    · subst tv; rw [d.mtval, d'.mtval]
    have nx : r ∉ Proven.xregs := fun q => h (List.mem_append_left _ q)
    have n : ∀ q ∈ scratch, r ≠ q := fun q hq e => h (e ▸ hq)
    rw [d.frame r nx (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) c tv,
      d'.frame r nx (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) c tv,
      ready.regs r h]
  have field : ∀ (r : Register) (v w : RegisterType r), r ∉ scratch → s.regs.get? r = some v →
      s'.regs.get? r = some w → v = w := fun r v w h e1 e2 =>
    Option.some.inj (e1.symm.trans ((down r h).trans e2))
  have em : a.m = a'.m := field .mstatus _ _ (by decide) m.rep.1.mach.mstatus m'.rep.1.mach.mstatus
  have esenv : a.senvcfg = a'.senvcfg :=
    field .senvcfg _ _ (by decide) m.rep.1.senvcfg m'.rep.1.senvcfg
  have emie : a.mie = a'.mie := field .mie _ _ (by decide) m.rep.1.mie m'.rep.1.mie
  have emip : a.mip = a'.mip := field .mip _ _ (by decide) m.rep.1.mip m'.rep.1.mip
  have etime : a.mtime = a'.mtime := field .mtime _ _ (by decide) m.rep.1.mtime m'.rep.1.mtime
  have ecause : a.mcause = a'.mcause :=
    field .mcause _ _ (by decide) m.rep.1.mcause m'.rep.1.mcause
  have etval : a.mtval = a'.mtval := field .mtval _ _ (by decide) m.rep.1.mtval m'.rep.1.mtval
  have ecfg : a.cfg = a'.cfg := field .pmpcfg_n _ _ (by decide) m.rep.1.cfg m'.rep.1.cfg
  have epa : a.pa = a'.pa := field .pmpaddr_n _ _ (by decide) m.rep.1.pa m'.rep.1.pa
  have ecount : a.minstret = a'.minstret :=
    Option.some.inj (m.rep.1.minstret.symm.trans d.minstret) |>.trans
      (Option.some.inj (m'.rep.1.minstret.symm.trans d'.minstret)).symm
  have eslice : a.x 13 = a'.x 13 := by rw [ax, ax', d.a3, d'.a3]
  have wr := e.written
  have wr' := e'.written
  have both : ∀ (r : Register) (v w : RegisterType r), t.s.regs.get? r = some v →
      t'.s.regs.get? r = some w → v = w → t.s.regs.get? r = t'.s.regs.get? r :=
    fun r v w h h' q => by rw [h, h', q]
  have present : ∀ r ∈ Proven.xregs, t.s.regs.get? r = t'.s.regs.get? r := fun r h =>
    x_same (fun j => by rw [regs j, regs' j, ew]) r h (e.here r (List.mem_append_right _ h))
      (e'.here r (List.mem_append_right _ h))
  have all : ∀ r, t.s.regs.get? r = t'.s.regs.get? r := by
    intro r
    by_cases k : Kept r
    · have h : r ∉ scratch := fun q => by
        have sub : ∀ q ∈ scratch, q ∈ written := by decide
        exact k (sub r q)
      rw [e.rest r k, e'.rest r k, rest r k, rest' r k, ready.regs r h]
    have h : r ∈ written := Classical.not_not.1 k
    rcases List.mem_append.1 h with h | h
    · exact present r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact both _ _ _ e.pc e'.pc epc
    · exact both _ _ _ wr.nextPC wr'.nextPC epc
    · exact both _ _ _ wr.minstret wr'.minstret (by rw [ecount])
    · exact both _ _ _ wr.counting wr'.counting rfl
    · exact both _ _ _ wr.mcounteren wr'.mcounteren rfl
    · exact both _ _ _ wr.mstatus wr'.mstatus (by rw [em])
    · exact both _ _ _ e.mscratch e'.mscratch rfl
    · exact both _ _ _ e.mtvec e'.mtvec rfl
    · exact both _ _ _ e.medeleg e'.medeleg rfl
    · exact both _ _ _ e.mideleg e'.mideleg rfl
    · exact both _ _ _ e.satp e'.satp rfl
    · exact both _ _ _ wr.senvcfg wr'.senvcfg (by rw [esenv])
    · exact both _ _ _ wr.mepc wr'.mepc epc
    · exact both _ _ _ wr.mcause wr'.mcause ecause
    · exact both _ _ _ wr.mtval wr'.mtval etval
    · exact both _ _ _ wr.mtime wr'.mtime etime
    · exact both _ _ _ e.timecmp e'.timecmp (by rw [etime, eslice])
    · exact both _ _ _ wr.mip wr'.mip (by rw [emip, etime, eslice])
    · exact both _ _ _ wr.mie wr'.mie (by rw [emie])
    · exact both _ _ _ e.menvcfg e'.menvcfg rfl
    · exact both _ _ _ e.cfg e'.cfg (by rw [ecfg])
    · exact both _ _ _ e.pa e'.pa (by rw [epa])
    · exact both _ _ _ wr.tlb wr'.tlb rfl
    · exact both _ _ _ e.priv e'.priv rfl
    · exact both _ _ _ e.hart e'.hart rfl
    · exact both _ _ _ e.elp e'.elp rfl
  refine ⟨⟨box.user, box.noMPRV, box.region, box.noSSE⟩, ⟨?_, rfl, rfl, fun k lo hi => ?_⟩,
    by rw [out, out', ready.out], by rw [round, round', ready.round],
    fun n h => by rw [disk, disk']; exact ready.disk n h⟩
  · exact Std.ExtDHashMap.ext_get? all
  have W : Kernel.window = 0x80400000 := rfl
  rw [e.mem, e'.mem, saveOurs_window _ _ k (by omega), saveOurs_window _ _ k (by omega), am, am']
  have q := ready.window (k - Kernel.window) (by omega)
  rwa [show Kernel.window + (k - Kernel.window) = k by omega] at q

end Restricted.Kernel
