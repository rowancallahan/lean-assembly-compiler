/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Into the box, the program's run, and back. -/
import Restricted.KernelRound
import Restricted.WayJoin
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

set_option maxHeartbeats 0 in
theorem box_words : (kernelText.drop 1376).take 136 = boxCode := by decide +kernel

theorem box_there {s : St} (loaded : Loaded s) : CodeAt s.mem at_decideEnd.toNat := by
  intro k hk i hi
  rw [length_box] at hk
  have e : at_decideEnd.toNat = 0x80000000 + 4 * 1376 := by decide +kernel
  have w : kernelText[1376 + k]? = some (boxCode[k]'(by rw [length_box]; exact hk)) := by
    have g : ((kernelText.drop 1376).take 136)[k]? = boxCode[k]? :=
      congrArg (fun l => l[k]?) box_words
    have t : ((kernelText.drop 1376).take 136)[k]? = kernelText[1376 + k]? :=
      (List.getElem?_take_of_lt hk).trans List.getElem?_drop
    exact t.symm.trans (g.trans (List.getElem?_eq_getElem (by rw [length_box]; exact hk)))
  obtain ⟨lt, v⟩ := List.getElem?_eq_some_iff.1 w
  have len : textBytes.length = 4 * kernelText.length := bytes4_length _
  have j : 4 * (1376 + k) + i < textBytes.length := by omega
  have g := bytes4_get kernelText (1376 + k) i lt hi
  rw [v] at g
  have m := loaded (0x80000000 + (4 * (1376 + k) + i), textBytes[4 * (1376 + k) + i])
    (by exact List.mem_mapIdx.2 ⟨4 * (1376 + k) + i, j, rfl⟩)
  rw [e, show 0x80000000 + 4 * 1376 + 4 * k + i = 0x80000000 + (4 * (1376 + k) + i) by omega, m]
  exact (List.getElem?_eq_getElem j).symm.trans g

/-- the way down can start -/
theorem at_start_of_box {u : Setup} {d0 : Disk} {c : Mc} (t : Top u d0 c) {s' : St}
    (d : AtDown c.s s') :
    ∃ (a : A) (p : List UInt64) (v : Fin 32 → BitVec 64), p.length = 50 ∧
      Holds c.s 0x80100000 (encode u p) ∧
      MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64
        (p.getD 0 0).toBitVec v ∧ a.x = xval s'.regs ∧ a.mem = c.s.mem := by
  obtain ⟨a, r, cfg, mpp⟩ := t.rep
  obtain ⟨p, hp, input, even⟩ := t.input
  obtain ⟨m, mh⟩ := d.own.mach
  have keep : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → ∀ v, c.s.regs.get? q = v → s'.regs.get? q = v :=
    fun q c1 c2 c3 c4 c5 v e => (d.frame q c1 c2 c3 c4 c5).trans e
  have me : m = a.m := by
    have e := keep .mstatus (by decide) (by decide) (by decide) (by decide) (by decide)
      _ r.1.mach.mstatus
    rw [mh.mstatus] at e
    exact Option.some.inj e
  subst me
  let a' : A := { a with pc := at_decideEnd, x := xval s'.regs, mem := c.s.mem }
  have k := fun q (c1 : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment) => keep q c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2
  have rep : Rep s' a' :=
    ⟨{ mach := mh, x := fun _ => rfl, mem := d.mem
       mscratch := k _ (by decide) _ r.1.mscratch
       mtvec := k _ (by decide) _ r.1.mtvec
       medeleg := k _ (by decide) _ r.1.medeleg
       mideleg := k _ (by decide) _ r.1.mideleg
       satp := k _ (by decide) _ r.1.satp
       senvcfg := k _ (by decide) _ r.1.senvcfg
       mepc := k _ (by decide) _ r.1.mepc
       mcause := k _ (by decide) _ r.1.mcause
       mtval := k _ (by decide) _ r.1.mtval
       mtime := k _ (by decide) _ r.1.mtime
       mtimecmp := k _ (by decide) _ r.1.mtimecmp
       cfg := k _ (by decide) _ r.1.cfg
       pa := k _ (by decide) _ r.1.pa
       menvcfg := k _ (by decide) _ r.1.menvcfg
       tlb := k _ (by decide) _ r.1.tlb
       mip := k _ (by decide) _ r.1.mip
       mie := k _ (by decide) _ r.1.mie
       mcounteren := by
         obtain ⟨v, e⟩ := r.1.mcounteren
         exact ⟨v, k _ (by decide) _ e⟩
       nextPC := d.own.npc }, d.here.1⟩
  have B : at_decideEnd.toNat = 0x80001580 := by decide +kernel
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have w0 : Word c.s.mem at_P.toNat (p.getD 0 0).toBitVec := by
    rw [P]; exact reg_word hp input 0 (by decide)
  have words : ∀ i : Fin 32, 1 ≤ i.val → i.val < 32 →
      Word c.s.mem (at_P + BitVec.ofNat 64 (8 * i.val)).toNat (p.getD i.val 0).toBitVec := by
    intro i _ h
    have e : (at_P + BitVec.ofNat 64 (8 * i.val)).toNat = 0x80100028 + 8 * i.val := by
      rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
    rw [e]; exact reg_word hp input i.val (by omega)
  refine ⟨a', p, fun i => if i = 0 then 0#64 else (p.getD i.val 0).toBitVec, hp, input, ?_, rfl, rfl⟩
  exact
    { rep := rep
      base := ⟨by rw [B], by rw [B]; decide, by rw [B, length_box]; decide⟩
      code := box_there t.loaded
      pc := by
        show at_decideEnd = BitVec.ofNat 64 at_decideEnd.toNat
        exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))
      area := ⟨by rw [P], by rw [P]; decide, by rw [P]; decide, Or.inl (by rw [P]; decide),
        Or.inr (by rw [B, P, length_box]; decide)⟩
      a0 := d.a0
      a1 := d.a1
      a2 := d.a2
      lo4 := by decide
      hi4 := by decide
      lt := by decide
      hi32 := by decide
      codeOut := Or.inl (by rw [B, length_box]; decide)
      off := cfg
      mpp := mpp
      word := w0
      pc02 := by
        show (p.getD 0 0).toBitVec.toNat % 2 = 0
        exact even
      words := fun i h1 h2 => by
        have ne : i ≠ 0 := fun e => by subst e; cases h1
        show Word c.s.mem _ (if i = 0 then 0#64 else (p.getD i.val 0).toBitVec)
        rw [if_neg ne]; exact words i h1 h2
      v0 := rfl
      away := ⟨Or.inr (by decide), Or.inr (by decide), fun b e => by
        rw [mh.htif] at e; cases e⟩ }

/-- the states of box.S, one after the other -/
theorem via_until {v blocks u d0} {P : Mc → Prop} {n : Nat} {s s'' : St}
    (way : Via at_decideEnd.toNat n s s'') (x : Mc) (disk : ∀ b, ¬ may u.write b → x.disk b = d0 b)
    (next_ : Until image v blocks (Good image v blocks u d0) P { x with s := s'' }) :
    Until image v blocks (Good image v blocks u d0) P { x with s := s } := by
  induction way with
  | nil s => exact next_
  | @cons k s t w here one _ ih =>
    obtain ⟨⟨priv, hart, inh, icfg⟩, j, hj, pc⟩ := here
    have B : at_decideEnd.toNat = 0x80001580 := by decide +kernel
    have where_ : (BitVec.ofNat 64 (at_decideEnd.toNat + 4 * j)).toNat = 0x80001580 + 4 * j := by
      rw [BitVec.toNat_ofNat, B]; omega
    have no : ∀ d : BitVec 64, d.toNat < 0x80001580 ∨ 0x800017a0 ≤ d.toNat → ¬ atM s d := by
      intro d out h
      have e : BitVec.ofNat 64 (at_decideEnd.toNat + 4 * j) = d :=
        Option.some.inj (pc.symm.trans h.1)
      rw [← e, where_] at out; omega
    have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM s d := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact no _ (by decide +kernel)
    have notrun := no image.run (by decide +kernel)
    obtain ⟨n', w', b, e⟩ := one
    have e0 : try_step 0 false s = .ok b t :=
      (try_step_any s priv hart inh icfg n' w').symm.trans e
    refine .step _ ⟨disk, no _ (by decide +kernel), fun _ => ⟨_, Step.cpu { x with s := s } t
      ⟨n', w', b, e⟩ nd x.round (fun h => absurd h notrun) (fun _ => rfl)⟩⟩ fun y h => ?_
    cases h with
    | cpu s2 h2 _ round _ keeps =>
      obtain ⟨n2, w2, b2, e2⟩ := h2
      have e3 := (try_step_any s priv hart inh icfg n2 w2).symm.trans e2
      rw [e0] at e3
      cases e3
      rw [keeps notrun]
      exact ih next_
    | init _ at_ _ => exact absurd at_ (nd _ (by simp))
    | io _ at_ _ => exact absurd at_ (nd _ (by simp))
    | put _ at_ _ => exact absurd at_ (nd _ (by simp))

end Restricted.Kernel
