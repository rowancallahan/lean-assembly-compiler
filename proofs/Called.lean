-- SPDX-License-Identifier: GPL-2.0-only
import Does
import Short
/-! # The record that runs a program of nano: 3
What the machine code of sandbox/base.lean does around it: the registers for the program, what comes back, the length in cell 1; and for program 0, `sys` itself, that its output are the next records. Assumed is `Ran` (Does.lean): the program gives what its Lean text says, and it writes nowhere but to its output and its own place to work. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs]
def runCode : List Ins := [.cmpi 8 6, .jcc atLeast Code.stop, .cmpi 1 1048577, .jcc atLeast Code.stop, .st 11 8 8, .num 9 Code.TABLE, .mov 0 8, .shl 0 3, .add 9 0]
def startCode : List Ins := [.ld 9 9 0, .num 7 Code.W, .mov 6 1, .num 2 WORK, .num 4 Code.W, .mov 0 8, .num 8 (Code.W + 0x200000), .cmpi 0 0, .jcc unequal 203]
def code203 : List Ins := [.adr 15 Code.back, .num 0 Code.W, .jr 9]
def backCode : List Ins := List.flatten [Code.vars, [.ld 8 11 8, .num 3 (Code.W + 0x1200000), .cmpi 8 0, .jcc equal 204, .cmpi 7 0, .jcc unequal Code.stop, .st 3 8 6, .jmp Code.loop]]
def code204 : List Ins := [.cmpi 7 0, .jcc unequal Code.stop, .cmpi 6 0, .jcc equal Code.stop, .num 3 Code.REC, .st 11 0 3, .add 3 6, .st 11 216 3, .jmp Code.loop]
theorem at_run : behind Code.run = runCode ++ (startCode ++ ([.num 8 Code.REC, .lab 203] ++ behind 203)) := by decide +kernel
theorem at_203 : behind 203 = code203 ++ (behind 203).drop code203.length := by decide +kernel
theorem at_back : behind Code.back = backCode ++ (behind Code.back).drop backCode.length := by decide +kernel
theorem at_204 : behind 204 = code204 ++ (behind 204).drop code204.length := by decide +kernel
/-- **why the base stops behind a program**: it may fail on this input (`poor`), or it gives nothing (proofs/Gives.lean: only the one for the page tables can do that, and it runs at the start) -/
def Fails [P : Progs] (r : List UInt8) (m : Mem) : Prop := (nat4 r 12 = 3) ∧ ((P.poor (nat4 r 0) (slice (view m) 0 (nat4 r 4))) ∨ (P.sem (nat4 r 0) (slice (view m) 0 (nat4 r 4)) = []))
/-- the order that the base has taken last: the 16 bytes before the place of the next one say `run program k on the first n bytes` -/
def Order (m : Mem) (k n : Nat) : Prop := let q := slice m ((ld8 m Code.V).toNat - 16) 16; (nat4 q 12 = 3) ∧ (nat4 q 0 = k) ∧ (nat4 q 4 = n)
/-- what is to show for one record of kind 3: as `Done`; or it was `sys` that ran, and the records of its output come next -/
def Did (r : List UInt8) (p : Nat) (m : Mem) (l : List Ins) (c : Cpu) : Prop := (Done r p m l c) ∨ ((l = behind Code.stop) ∧ (Own m c.mem) ∧ (Fails r m) ∧ (view c.mem = view m) ∧ (Order c.mem (nat4 r 0) (nat4 r 4))) ∨
  ((l = behind Code.loop) ∧ (nat4 r 0 = 0) ∧ (At (Sys.m (slice (view m) 0 (nat4 r 4))) Code.REC c) ∧ (Own m c.mem) ∧
    (∀ (d : Nat → Nat → List UInt8) (x : List UInt8), Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, x⟩ ⟨view c.mem, d, slice (view m) 0 (nat4 r 4)⟩))
theorem halts {r p m c} (o : Own m c.mem) (w : Odd r) : Leads (Did r p m) (behind Code.stop) c := .now (.inl (.inl ⟨rfl, o, w⟩))
theorem fails {r p m c} (o : Own m c.mem) (w : Fails r m) (v : view c.mem = view m) (u : Order c.mem (nat4 r 0) (nat4 r 4)) : Leads (Did r p m) (behind Code.stop) c := .now (.inr (.inl ⟨rfl, o, w, v, u⟩))
theorem num_WORK : WORK = 2164260864 := rfl
/-- the bytes of a length -/
theorem word_byte (n i : Nat) (hn : n < 18446744073709551616) (hi : i < 8) : (word (UInt64.ofNat n)).getD i 0 = (n / 256 ^ i).toUInt8 := by
  apply UInt8.toNat_inj.1
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [word, four, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn] <;> omega
/-- what a program may change: number 1 of the base, its place to work, the memory of `sys` -/
theorem At.keep {r p c c'} (h : At r p c) (e : ∀ (i : Nat), (i < Code.V + 8 ∨ (Code.V + 16 ≤ i ∧ i < WORK)) → c'.mem i = c.mem i) : At r p c' := by
  obtain ⟨p1, p2, lo, hi, R, tb⟩ := h; nums at p1 p2 lo hi e; rw [num_WORK] at e
  exact ⟨by rw [← p1]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), by rw [← p2]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), lo, hi, by rw [← R]; simp only [R]; refine (slice_congr fun i h1 h2 => e i (by omega)).trans R, fun k hk => by rw [← tb k hk]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega)⟩
theorem slice_view (m : Mem) (n : Nat) : slice (view m) 0 n = slice m Code.W n := by unfold slice view; simp only [Nat.zero_add]
/-- from the return of the program on -/
theorem order_of {r p m c} {m' : Mem} (h : Got r p m c) (start : Code.REC ≤ p) (k : nat4 r 12 = 3) (e : ∀ (i : Nat), (Code.REC ≤ i ∧ i < Code.REC + 2097152) ∨ (Code.V ≤ i ∧ i < Code.V + 8) → m' i = c.mem i) : Order m' (nat4 r 0) (nat4 r 4) := by
  have A := h.at'; have lo := A.lo; have hi := A.hi; have pt := A.ptr; nums at lo hi pt; unfold Order; nums at e
  have q : ld8 m' 2159017984 = UInt64.ofNat (p + 16) := by rw [← pt]; exact ld_congr fun i h1 h2 => e i (by omega)
  have t : (ld8 m' 2159017984).toNat - 16 = p := by rw [q, UInt64.toNat_ofNat']; omega
  have b : slice m' p 16 = r.take 16 := by
    rw [← h.here]; refine slice_congr fun i h1 h2 => e i (.inl ?_); nums at start; omega
  nums; rw [t, b]; exact ⟨(nat4_take _ _ (by omega)).trans k, nat4_take _ _ (by omega), nat4_take _ _ (by omega)⟩
theorem back_ok {r p m c c'} (h : Got r p m c) (start : Code.REC ≤ p) (k : nat4 r 12 = 3) (lt : nat4 r 0 < 6) (le : nat4 r 4 ≤ 1048576) (c1 : Cpu) (m1 : c1.mem = write c.mem (Code.V + 8) (word (c.reg 8)))
    (R : Ran (nat4 r 0) (nat4 r 4) (if nat4 r 0 = 0 then Code.REC else Code.W + 2097152) c1 c') : Leads (Did r p m) (behind Code.back) c' := by
  have h' := h; obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h
  have la := nat4_lt r 0
  have ek : ∀ (i : Nat), (i < Code.V + 8 ∨ Code.V + 16 ≤ i) → c1.mem i = c.mem i := fun i hi => by rw [m1]; exact write_off _ _ _ _ (by rw [word_len]; omega)
  have inp : slice c1.mem Code.W (nat4 r 4) = slice (view m) 0 (nat4 r 4) := by rw [slice_congr fun i h1 h2 => ek i (by nums at h1 ⊢; omega), ← slice_view, M]
  have z8 : (c.reg 8 = 0) = (nat4 r 0 = 0) := propext ⟨fun e => by rw [← a, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [a, e]; rfl)⟩
  rw [at_back]; apply does; unfold backCode
  by_cases st : c'.reg 7 = 0
  case neg =>
    have o : Own m c'.mem := fun i hi => by nums at hi; rw [(R.1 st).2 i (by rw [num_WORK]; omega), ek i (by nums; omega)]; exact O i (by nums; omega)
    have w : Fails r m := by unfold Fails; rw [← inp]; exact ⟨k, (R.1 st).1⟩
    have v : view c'.mem = view m := by rw [← M]; funext i; unfold view; nums; rw [(R.1 st).2 _ (by nums; omega), ek _ (by nums; omega)]
    have u : Order c'.mem (nat4 r 0) (nat4 r 4) := order_of h' start k fun i hi => by nums at hi; rw [(R.1 st).2 _ (by rw [num_WORK]; omega), ek _ (by nums; omega)]
    walk [st]; refine ⟨fun _ => ⟨by decide +kernel, ?_⟩, fun _ => ⟨by decide +kernel, fails o w v u⟩⟩
    rw [at_204]; apply does; unfold code204; walk [st]; exact ⟨by decide +kernel, fails o w v u⟩
  obtain ⟨sm, n6, mm⟩ := R.2 st; rw [inp] at sm n6 mm
  have small : (P.sem (nat4 r 0) (slice (view m) 0 (nat4 r 4))).length ≤ (if nat4 r 0 = 0 then 2097152 else 16777216) := by
    split
    · rename_i q; rw [q, P.sys]; exact Nat.le_trans (Sys.m_short _) (by decide)
    · rename_i q; exact sm q
  generalize ho : P.sem (nat4 r 0) (slice (view m) 0 (nat4 r 4)) = out at *
  have h8 : ld8 c'.mem 2159017992 = c.reg 8 := by
    rw [show c.reg 8 = ld8 c1.mem 2159017992 by rw [m1]; exact (ld_same _ _ _).symm]; refine ld_congr fun i h1 h2 => ?_
    rw [mm i (by rw [num_WORK]; omega)]; refine write_off _ _ _ _ ?_; split at small <;> rename_i q
    · rw [if_pos q]; nums; omega
    · rw [if_neg q]; nums; omega
  by_cases z : nat4 r 0 = 0
  · rw [if_pos z] at small mm; nums at mm; rw [num_WORK] at mm
    have so : out = Sys.m (slice (view m) 0 (nat4 r 4)) := by rw [← ho, z]; exact P.sys _
    walk [st, h8, z8, z]; refine ⟨by decide +kernel, ?_⟩
    rw [at_204]; apply does; unfold code204; walk [st]
    have new : ∀ (v : UInt64) (i : Nat), (i < 2159017984 ∨ (2159017992 ≤ i ∧ i < 2159018200) ∨ 2159018208 ≤ i) → write (write c'.mem 2159017984 (word 2155872256)) 2159018200 (word v) i = c'.mem i := fun v i hi => by rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    refine ⟨fun e0 => ⟨by decide +kernel, fails (fun i hi => by nums at hi; rw [← O i (by nums; omega)]; dsimp only; rw [mm i (by omega), write_off _ _ _ _ (by omega), ek i (by nums; omega)]) ⟨k, .inr ?_⟩ ?_ ?_⟩, fun _ => ⟨by decide +kernel, .now (.inr (.inr ⟨rfl, z, ⟨?_, ?_, Nat.le_refl _, ?_, ?_, fun q hq => ?_⟩, fun i hi => ?_, fun d x => .inr (.inr (.inl ⟨k, z, rfl, ?_, rfl⟩))⟩))⟩⟩
    · rw [ho]; have e0 : c'.reg 6 = 0 := e0
      rw [n6] at e0; have e0 := congrArg UInt64.toNat e0; simp at e0; exact List.eq_nil_of_length_eq_zero (by omega)
    · dsimp only; rw [← M]; funext i; unfold view; nums; rw [mm _ (by omega), write_off _ _ _ _ (by omega), ek _ (by nums; omega)]
    · have e0 : c'.reg 6 = 0 := e0
      rw [n6] at e0; have e0 := congrArg UInt64.toNat e0; simp at e0
      exact order_of h' start k fun i hi => by nums at hi; dsimp only; rw [mm _ (by omega), write_off _ _ _ _ (by omega), ek _ (by nums; omega)]
    all_goals try dsimp only
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_same]; rfl
    · nums; rw [ld_same, n6, so]; simp
    · rw [← so]; nums; omega
    · rw [← so]; nums; rw [slice_other _ _ _ _ _ (by omega), slice_other _ _ _ _ _ (by omega)]
      exact (slice_congr fun i h1 h2 => mm i (by omega)).trans (slice_write _ _ _)
    · rw [← A.tab q hq]; refine ld_congr fun i h1 h2 => ?_; nums at h1 h2; rw [new _ i (by omega), mm i (by omega), write_off _ _ _ _ (by omega), ek i (by nums; omega)]
    · nums at hi; rw [← O i (by nums; omega), new _ i (by omega), mm i (by omega), write_off _ _ _ _ (by omega), ek i (by nums; omega)]
    · rw [← M]; funext i; unfold view; nums; rw [new _ _ (by omega), mm _ (by omega), write_off _ _ _ _ (by omega), ek _ (by nums; omega)]
  · rw [if_neg z] at small mm; nums at mm; rw [num_WORK] at mm
    have new : ∀ (i : Nat), (i < 2401239048 ∨ 2401239056 ≤ i) → write c'.mem 2401239048 (word (c'.reg 6)) i = c'.mem i := fun i hi => write_off _ _ _ _ (by rw [word_len]; omega)
    have old : ∀ (i : Nat), (i < 2159017992 ∨ (2159018000 ≤ i ∧ i < 2164260864)) → write c'.mem 2401239048 (word (c'.reg 6)) i = c.mem i := fun i hi => by rw [new i (by omega), mm i (by omega), write_off _ _ _ _ (by omega), ek i (by nums; omega)]
    walk [st, h8, z8, z]
    refine ⟨by decide +kernel, .now (.inl (.inr ⟨rfl, A.keep fun i hi => old i (by nums at hi; rw [num_WORK] at hi; omega), fun i hi => ?_, fun d x => .inr (.inr (.inr (.inl ⟨k, z, rfl, rfl, ⟨out, by omega, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩)))⟩))⟩
    · nums at hi; rw [← O i (by nums; omega)]; exact old i (by omega)
    · rw [← ho, e]; exact P.tables _
    · rw [← ho, e]; exact P.gates _
    · rw [← ho, e]; exact P.words _
    · rw [← ho, e]; exact P.fat _
    · unfold view; nums; try dsimp only
      rw [new _ (by omega), mm _ (by omega), show 2382364672 + (0x200000 + i) = 2384461824 + i by omega, write_in _ _ _ _ hi]
    · unfold view Sys.CEL; nums; try dsimp only
      rw [show 2382364672 + (0x1200000 + 8 + i) = 2401239048 + i by omega, write_in _ _ _ _ (by rw [word_len]; exact hi), n6]; exact word_byte _ _ (by omega) hi
    · rw [← M]; unfold view; nums; try dsimp only
      rw [new _ (by omega), mm _ (by omega), write_off _ _ _ _ (by omega), ek _ (by nums; omega)]
    · rw [← M]; unfold view; unfold Sys.CEL at h2; nums; try dsimp only
      rw [new _ (by omega), mm _ (by omega), write_off _ _ _ _ (by omega), ek _ (by nums; omega)]
/-- **record 3** -/
theorem run_ok {r p m c} (h : Got r p m c) (start : Code.REC ≤ p) (k : nat4 r 12 = 3) : Leads (Did r p m) (behind Code.run) c := by
  have h' := h; obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h'
  rw [at_run]; apply does; unfold runCode
  have e8 : nat4 r 0 < 6 → ((2147500032 : UInt64) + c.reg 8 <<< 3).toNat = 2147500032 + 8 * nat4 r 0 := fun h => by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  replace ba : c.reg 11 = 2159017984 := ba
  walk [ba]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a, b, UInt64.reduceToNat]
  refine ⟨fun h1 => ⟨by decide +kernel, halts O (.inr (.inr (.inr (.inr ⟨k, .inl h1⟩))))⟩, fun h1 => ⟨fun h2 => ⟨by decide +kernel, halts O (.inr (.inr (.inr (.inr ⟨k, .inr (by omega)⟩))))⟩, fun h2 => ?_⟩⟩
  have lt : nat4 r 0 < 6 := by omega
  have tb := A.tab _ lt; nums at tb; have e9 := e8 lt
  generalize hz : (2147500032 : UInt64) + c.reg 8 <<< 3 = z at *
  have go : ∀ (c1 : Cpu), c1.mem = write c.mem (Code.V + 8) (word (c.reg 8)) → c1.reg 9 = P.at' (nat4 r 0) → c1.reg 7 = 2382364672 → c1.reg 6 = c.reg 1 → c1.reg 2 = 2164260864 → c1.reg 4 = 2382364672 → c1.reg 8 = UInt64.ofNat (if nat4 r 0 = 0 then Code.REC else Code.W + 2097152) → Leads (Did r p m) (behind 203) c1 := by
    intro c1 m1 r9 r7 r6 r2 r4 r8
    rw [at_203]; apply does; unfold code203; walk []
    refine .run (nat4 r 0) (nat4 r 4) (if nat4 r 0 = 0 then Code.REC else Code.W + 2097152) lt (by omega) (by exact r9) (by exact r7) (by show c1.reg 6 = _; rw [r6]; exact ofNat_nat _ _ b) (by exact r2) (by exact r4) (by exact r8) rfl rfl fun c' R => ?_
    exact back_ok h start k lt (by omega) _ (by exact m1) R
  have tb' : ld8 (write c.mem 2159017992 (word (c.reg 8))) (2147500032 + 8 * nat4 r 0) = P.at' (nat4 r 0) := by rw [ld_other' _ _ _ _ (by omega)]; exact tb
  have z8 : (c.reg 8 = 0) = (nat4 r 0 = 0) := propext ⟨fun e => by rw [← a, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [a, e]; rfl)⟩
  apply does; unfold startCode; rw [num_WORK]
  by_cases q : nat4 r 0 = 0
  · walk [z8, q, e9]
    have nine : ld8 c.mem 2147500032 = P.at' (nat4 r 0) := by rw [q] at tb ⊢; exact tb
    refine .through (l := [.num 8 2155872256, .lab 203]) (rest := behind 203) rfl (go _ (by exact rfl) ?_ rfl rfl rfl rfl ?_)
    · exact nine
    · rw [if_pos q]; rfl
  · walk [z8, q, e9]
    refine ⟨fun _ => ⟨by decide +kernel, go _ (by exact rfl) ?_ rfl rfl rfl rfl ?_⟩, by omega⟩
    · first | exact tb | exact tb'
    · rw [if_neg q]; rfl
/-- **the records 1, 2, 3 and 11**: from the head of the loop the machine code comes to `stop`, or to the head again, and what it has done is what `Obey` says. After `sys` has run (3, program 0) its output are the next records -/
theorem does_these {r p c} (h : At r p c) (k : nat4 r 12 = 1 ∨ nat4 r 12 = 2 ∨ nat4 r 12 = 3 ∨ (nat4 r 12 = 11 ∧ nat4 r 8 % 8 = 0)) : Leads (Did r p c.mem) (behind Code.loop) c := by
  by_cases k3 : nat4 r 12 = 3
  · refine reads h (fun _ c' e => halts (fun i _ => by rw [e]) (.inl (by assumption))) fun c' lr g => ?_
    exact picks 3 Code.run (g.k.trans k3) (by decide +kernel) _ (by decide) rfl fun z => run_ok ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩ h.lo k3
  · exact (does_record h (by omega)).mono fun _ _ d => .inl d
end Sand
