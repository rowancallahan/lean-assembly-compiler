/- A whole trip with a program that runs: registers `x_i = i`, one instruction, `ecall`. -/
import Restricted.WayEcall
import Restricted.WayTwice
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval)
attribute [local irreducible] set8 vectorUpdate pmpKeep openCfg8 openPa

/-- What `P` holds of the program: its address, then `x_i = i`. -/
def prog (i : Fin 32) : BitVec 64 := if i = 0 then 0x80002000#64 else BitVec.ofNat 64 i.val

/-- The program's registers. -/
def progX (i : Fin 32) : BitVec 64 := BitVec.ofNat 64 i.val

def fill (l : List (Fin 32)) (m : Bytes) : Bytes :=
  l.foldl (fun m i => put8 m (0x80001000 + 8 * i.val) (prog i)) m

theorem fill_other (l : List (Fin 32)) (x : Nat) : ∀ (m : Bytes),
    (∀ i ∈ l, x < 0x80001000 + 8 * i.val ∨ 0x80001000 + 8 * i.val + 8 ≤ x) →
    (fill l m)[x]? = m[x]? := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro m h
    unfold fill at ih ⊢
    rw [List.foldl_cons, ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)), get_put8, if_neg]
    have := h i List.mem_cons_self
    omega

theorem fill_word (l : List (Fin 32)) (j : Fin 32) : ∀ (m : Bytes), l.Nodup → j ∈ l →
    Word (fill l m) (0x80001000 + 8 * j.val) (prog j) := by
  induction l with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons i l ih =>
    intro m nd mem k hk
    have nd' := List.nodup_cons.1 nd
    by_cases e : j = i
    · subst e
      change (fill l (put8 m _ _))[_]? = _
      rw [fill_other l _ _ (fun q hq => ?_), get_put8, if_pos (by omega)]
      · rw [Nat.add_sub_cancel_left]
      · have : q ≠ j := fun c => nd'.1 (c ▸ hq)
        have : q.val ≠ j.val := fun c => this (Fin.ext c)
        omega
    · exact ih _ nd'.2 ((List.mem_cons.1 mem).resolve_left e) k hk

def ecallMem : Bytes :=
  (fill (List.finRange 32) startMem)
    |>.insert 0x80002000 0x73#8 |>.insert 0x80002001 0#8
    |>.insert 0x80002002 0#8 |>.insert 0x80002003 0#8

theorem ecall_other (x : Nat) (h : x < 0x80002000 ∨ 0x80002004 ≤ x) :
    ecallMem[x]? = (fill (List.finRange 32) startMem)[x]? := by
  unfold ecallMem
  simp (discharger := omega) only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg]

theorem ecall_word (j : Fin 32) : Word ecallMem (0x80001000 + 8 * j.val) (prog j) := fun k hk => by
  have := j.isLt
  rw [ecall_other _ (by omega)]
  exact fill_word _ j _ (List.nodup_finRange 32) (List.mem_finRange j) k hk

theorem at_P (j : Nat) (h : j < 32) :
    (0x80001000#64 + BitVec.ofNat 64 (8 * j)).toNat = 0x80001000 + 8 * j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem ecall_start :
    MStart (called startState startA.x 0x80000000 ecallMem)
      { startA with pc := BitVec.ofNat 64 0x80000000, x := startA.x, mem := ecallMem } 0x80000000
      0x80001000#64 0x80002000#64 0x80003000#64 0x80002000#64 progX := by
  have w := start_witness
  have code : CodeAt ecallMem 0x80000000 := fun k hk i hi => by
    have len := length_box
    rw [ecall_other _ (by omega), fill_other _ _ _ (fun q _ => by omega)]
    exact w.code k hk i hi
  refine next_trip start_rep w.off (by decide) (by rw [x_start]; rfl) w.base code w.area w.a0 w.a1
    w.a2 w.lo4 w.hi4 w.lt w.hi32 w.codeOut ?_ w.pc02 (fun i h1 h2 => ?_) (by rfl) w.away.1
    w.away.2.1
  · exact ecall_word 0
  · rw [at_P _ h2]
    have : prog i = progX i := by
      unfold prog progX; rw [if_neg (by rintro rfl; simp at h1)]
    exact this ▸ ecall_word i

/-- The whole trip with the `ecall` program. The premise of `box_trip` is met: a User run of no
steps, then the `ecall`, which leaves User mode. At the end `P` holds the program's registers, its
address, the reason 8, and the memory outside the box and `P` is untouched. -/
theorem ecall_trip [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∃ t w z a', Steps 78 (called startState startA.x 0x80000000 ecallMem) t ∧ UserRun 0 t t ∧
      StepTo t w ∧ w.regs.get? .cur_privilege ≠ some .User ∧ Steps 58 w z ∧ Rep z a' ∧
      (∀ i : Fin 32, 1 ≤ i.val →
        Word a'.mem (0x80001000 + 8 * (if i = 31 then 31 else i.val)) (progX i)) ∧
      Word a'.mem 0x80001000 0x80002000#64 ∧ Word a'.mem (0x80001000 + 384) 8#64 ∧
      (∀ x, (x < 0x80002000 ∨ 0x80003000 ≤ x) → (x < 0x80001000 ∨ 0x80001190 ≤ x) →
        a'.mem[x]? = ecallMem[x]?) := by
  have m := ecall_start
  have ra : (startA.x 1).toNat % 4 = 0 := by rw [x_start]; rfl
  obtain ⟨t, down, box, _, regs, e, rest⟩ := box_trip m ra
  obtain ⟨ip, hip, mtip⟩ := e.mip
  obtain ⟨mi, hmi, _, m128⟩ := e.mie
  obtain ⟨ms, mstat, mprv, sxl, _⟩ := e.mstatus
  obtain ⟨sv, senv⟩ := e.senvcfg
  cases m128 (by rfl)
  have quiet : ip.getLsbD 7 = false := by
    have q : _get_Minterrupts_MTI ip = 0#1 := by
      rw [mtip]
      show bool_to_bit (zopz0zIzJ_u (0#64 + startA.x 13) 0#64) = 0#1
      rw [x_start]; rfl
    have := congrArg (fun z => z.getLsbD 0) q
    simpa [_get_Minterrupts_MTI, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb'] using this
  have off16 : ∀ i < 16, startA.cfg[i]! = 0#8 := fun i h => m.off i (by omega)
  have opened := set8_on _ (set8_zero startA.cfg)
  have bounds := pa_two startA.pa (0x80002000#64 >>> 2) (0x80003000#64 >>> 2)
  have free : ∀ u : St, u.regs.get? .pmpcfg_n = t.regs.get? .pmpcfg_n →
      u.regs.get? .pmpaddr_n = t.regs.get? .pmpaddr_n →
      pmpCheck (.Physaddr 0x80002000#64) 4 (.InstructionFetch ()) .User u = .ok none u := by
    intro u c p
    refine user_fetch_free u _ _ (c.trans e.cfg) (p.trans e.pa) ?_ ?_ (0x80002000#64 >>> 2)
      (0x80003000#64 >>> 2) ?_ ?_ (by decide) 0x80002000#64
      (by decide)
    · unfold openCfg8; exact opened.1
    · unfold openCfg8; exact opened.2
    · unfold openPa; exact bounds.1
    · unfold openPa; exact bounds.2
  have keep : ∀ x, 0x80002000 ≤ x → t.mem[x]? = ecallMem[x]? := fun x h => by
    rw [e.mem]
    unfold saveOurs
    simp (discharger := omega) only [get_put8, if_neg, BitVec.toNat_add, BitVec.toNat_ofNat]
  have byte : ∀ k, k < 4 → t.mem[0x80002000 + k]? = ecallMem[0x80002000 + k]? :=
    fun k _ => keep _ (by omega)
  obtain ⟨w, step, mach, cause, epc, tval, same⟩ := ecall_step t ip ms 0x80002000#64
    (BitVec.ofNat 64 (0x80000000 + 4 * 78)) sv _ _ quiet e.priv e.hart e.misa mstat mprv sxl
    e.mideleg e.medeleg hip hmi (e.held _ (by simp)) (e.held _ (by simp)) e.mcountinhibit
    e.minstretcfg (e.held _ (by simp)) e.elp e.mcause (e.held _ (by simp)) (e.held _ (by simp))
    (e.held _ (by simp)) e.pc e.mtvec
    (fun c => tvec_direct c (by decide) (by decide)) e.satp senv e.menvcfg e.mseccfg e.htif e.pma
    e.cfg e.pa free (by decide) (by decide) (by decide)
    ((byte 0 (by decide)).trans (by simp only [ecallMem, Std.ExtHashMap.getElem?_insert]; rfl))
    ((byte 1 (by decide)).trans (by simp only [ecallMem, Std.ExtHashMap.getElem?_insert]; rfl))
    ((byte 2 (by decide)).trans (by simp only [ecallMem, Std.ExtHashMap.getElem?_insert]; rfl))
    ((byte 3 (by decide)).trans (by simp only [ecallMem, Std.ExtHashMap.getElem?_insert]; rfl))
  have stepTo : StepTo t w := ⟨0, false, false, step⟩
  have left : w.regs.get? .cur_privilege ≠ some .User := by rw [mach]; simp
  obtain ⟨z, a', up, rz, _, _, _, _, _, _, _, _, ⟨c, ep, tv, hc, hep, htv, words⟩, out⟩ :=
    rest 0 t w (.nil box.user) stepTo left
  cases cause.symm.trans hc
  cases epc.symm.trans hep
  cases tval.symm.trans htv
  have reg : ∀ j, xval w.regs j = progX j := fun j => (same j).trans (regs j)
  have word : ∀ (off : Nat) (val : BitVec 64),
      (off, val) ∈ progWords (xval w.regs) 0x80002000#64 8#64 0#64 → off < 400 →
      Word a'.mem (0x80001000 + off) val := fun off val h lt => by
    have q := words off val h
    have n : (0x80001000#64 + BitVec.ofNat 64 off).toNat = 0x80001000 + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rwa [n] at q
  refine ⟨t, w, z, a', down, .nil box.user, stepTo, left, up, rz, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← reg i]
    have : ∀ i : Fin 32, 1 ≤ i.val →
        (8 * (if i = 31 then 31 else i.val), xval w.regs i) ∈
          progWords (xval w.regs) 0x80002000#64 8#64 0#64 ∧
        8 * (if i = 31 then 31 else i.val) < 400 := by
      intro i hi
      have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
          i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
          i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hi (by decide)
      all_goals
        refine ⟨?_, by decide⟩
        unfold progWords
        repeat' first
          | exact List.Mem.head _
          | apply List.Mem.tail
    exact word _ _ (this i hi).1 (this i hi).2
  · have h : (0, 0x80002000#64) ∈ progWords (xval w.regs) 0x80002000#64 8#64 0#64 := by
      have u : Sail.BitVec.update (0x80002000#64) 0 0#1 = 0x80002000#64 := by rfl
      simp [progWords, u]
    exact word 0 _ h (by decide)
  · exact word 384 _ (by simp [progWords]) (by decide)
  · intro x h1 h2
    rw [out x (by simpa using h1) (by rw [show (0x80001000#64).toNat = 0x80001000 by rfl]; omega)]
    rw [e.mem]
    unfold saveOurs
    simp (discharger := omega) only [get_put8, if_neg, BitVec.toNat_add, BitVec.toNat_ofNat]

/- Planted mistakes on this trip, each shown false. -/

/-- WRONG: the two saved registers `x1` and `x2` swapped. -/
theorem planted_swapped [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ (∀ t w z a', Steps 78 (called startState startA.x 0x80000000 ecallMem) t → StepTo t w →
      Steps 58 w z → Rep z a' → Word a'.mem (0x80001000 + 8 * 1) (progX 2)) := by
  intro wrong
  obtain ⟨t, w, z, a', down, _, step, _, up, r, regs, _⟩ := ecall_trip
  have a := wrong t w z a' down step up r 0 (by decide)
  have b := regs 1 (by decide) 0 (by decide)
  exact absurd (Option.some.inj (a.symm.trans b)) (by decide)

/-- WRONG: the saved address is the one after the `ecall`. -/
theorem planted_mepc [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ (∀ t w z a', Steps 78 (called startState startA.x 0x80000000 ecallMem) t → StepTo t w →
      Steps 58 w z → Rep z a' → Word a'.mem 0x80001000 0x80002004#64) := by
  intro wrong
  obtain ⟨t, w, z, a', down, _, step, _, up, r, _, pc, _⟩ := ecall_trip
  have a := wrong t w z a' down step up r 0 (by decide)
  exact absurd (Option.some.inj (a.symm.trans (pc 0 (by decide)))) (by decide)

/-- WRONG: a byte outside the box and `P` is changed. -/
theorem planted_outside [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ (∀ t w z a', Steps 78 (called startState startA.x 0x80000000 ecallMem) t → StepTo t w →
      Steps 58 w z → Rep z a' → a'.mem[0x80000000]? ≠ ecallMem[0x80000000]?) := by
  intro wrong
  obtain ⟨t, w, z, a', down, _, step, _, up, r, _, _, _, out⟩ := ecall_trip
  exact wrong t w z a' down step up r (out _ (by decide) (by decide))

end Restricted
