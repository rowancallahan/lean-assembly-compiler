-- SPDX-License-Identifier: GPL-2.0-only
import SandCode
import Moves
import Rounds
import ProgramShow
/-! # The machine code of the sandbox's base does what `Obey` says: how it reads a record, and the records 1, 2 and 11
The processor is the short one of Machine.lean (`exec`), with the code of sandbox/base.lean. A piece of code that would read or write outside of its places has no meaning here (`bad`), so what is proved says also that it does not. Still to come: the records that call a program of nano, the firmware or around.S. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
/-- our functions in Lean, by the numbers of the programs in `names` of base.lean -/
def sixGive (k : Nat) (x : List UInt8) : List UInt8 := if k = 0 then Sys.m x else if k = 1 then Show.m x else if k = 2 then Words.m x else if k = 3 then Fat.m x else if k = 4 then Box.m x else if k = 5 then Gat.m x else []
theorem six_give (x : List UInt8) : (sixGive 0 x = Sys.m x) ∧ (sixGive 1 x = Show.m x) ∧ (sixGive 2 x = Words.m x) ∧ (sixGive 3 x = Fat.m x) ∧ (sixGive 4 x = Box.m x) ∧ (sixGive 5 x = Gat.m x) :=
  ⟨if_pos rfl, (if_neg (by decide)).trans (if_pos rfl), (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)), (if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))), (if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)))), (if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)))))⟩
/-- the programs of nano, by their numbers in `names` of base.lean: where each begins, and what it gives for an input. That its code gives what its Lean text says is the claim of nano's compiler -/
class Progs where
  at' : Nat → UInt64
  sem : Nat → List UInt8 → List UInt8
  sys : ∀ (x : List UInt8), sem 0 x = Sys.m x
  shows : ∀ (x : List UInt8), sem 1 x = Show.m x
  tables : ∀ (x : List UInt8), sem 4 x = Box.m x
  gates : ∀ (x : List UInt8), sem 5 x = Gat.m x
  words : ∀ (x : List UInt8), sem 2 x = Words.m x
  fat : ∀ (x : List UInt8), sem 3 x = Fat.m x
  /-- program `k` may fail on this input, for want of memory; if nothing is said: it always may -/
  poor : Nat → List UInt8 → Prop := fun _ _ => True
/-- there are such programs: nothing here contradicts itself -/
theorem progs_there : Nonempty Progs := ⟨⟨fun _ => 0, sixGive, fun x => (six_give x).1, fun x => (six_give x).2.1, fun x => (six_give x).2.2.2.2.1, fun x => (six_give x).2.2.2.2.2, fun x => (six_give x).2.2.1, fun x => (six_give x).2.2.2.1, fun _ _ => True⟩⟩
def WORK : Nat := 2164260864
/-- program `k` was started with `c`, on `n` bytes, its output goes to `o`; it is back with `c'`. If it says that all went well (0), then its output lies in its place, and that of the others than `sys` fits into theirs, 16 MiB (that the one of `sys` fits into its 2 MiB is proved: `m_short`), and nothing else has changed but its own place to work, from WORK up to the memory of `sys`. If not, nothing has changed but its place to work, and it is one that may fail on this input (`poor`), or its output is empty (nano's programs say 1 then): the base stops then -/
def Ran [P : Progs] (k n o : Nat) (c c' : Cpu) : Prop := (c'.reg 7 ≠ 0 → (P.poor k (slice c.mem Code.W n) ∨ P.sem k (slice c.mem Code.W n) = []) ∧ (∀ (i : Nat), (i < WORK ∨ Code.W ≤ i) → c'.mem i = c.mem i)) ∧ (c'.reg 7 = 0 → (k ≠ 0 → (P.sem k (slice c.mem Code.W n)).length ≤ 16777216) ∧ (c'.reg 6 = UInt64.ofNat (P.sem k (slice c.mem Code.W n)).length) ∧ (∀ (i : Nat), (i < WORK ∨ Code.W ≤ i) → c'.mem i = write c.mem o (P.sem k (slice c.mem Code.W n)) i))
/-- from here the code comes, some time, to a point where `T` holds -/
inductive Leads [P : Progs] (T : List Ins → Cpu → Prop) : List Ins → Cpu → Prop
  | now {l c} : T l c → Leads T l c
  | goes {l rest c n c'} : exec l c = .goes n c' → isPlace n → Leads T (behind n) c' → Leads T (l ++ rest) c
  | through {l rest c c'} : exec l c = .through c' → Leads T rest c' → Leads T (l ++ rest) c
  | back {r l c n} : c.reg r = place n → isPlace n → Leads T (behind n) c → Leads T (.jr r :: l) c
  | run {r l c} (k n o : Nat) : k < 6 → n ≤ 1048576 → c.reg r = P.at' k → c.reg 7 = UInt64.ofNat Code.W → c.reg 6 = UInt64.ofNat n → c.reg 2 = UInt64.ofNat WORK → c.reg 4 = UInt64.ofNat Code.W → c.reg 8 = UInt64.ofNat o →
      o = (if k = 0 then Code.REC else Code.W + 2097152) → c.reg 15 = place Code.back → (∀ (c' : Cpu), Ran k n o c c' → Leads T (behind Code.back) c') → Leads T (.jr r :: l) c
variable [P : Progs] {T : List Ins → Cpu → Prop}
theorem Leads.mono {T' : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (h : Leads T l c) (w : ∀ (l : List Ins) (c : Cpu), T l c → T' l c) : Leads T' l c := by
  induction h with
  | now h => exact .now (w _ _ h)
  | goes a b _ ih => exact .goes a b ih
  | through a _ ih => exact .through a ih
  | back a b _ ih => exact .back a b ih
  | run k n o a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ih => exact .run k n o a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ih
def Does (T : List Ins → Cpu → Prop) (rest : List Ins) : Out → Prop
  | .goes n c => (isPlace n) ∧ (Leads T (behind n) c)
  | .far r l c => Leads T (.jr r :: (l ++ rest)) c
  | .through c => Leads T rest c
  | .bad => False
theorem exec_far {l c r l' c'} : exec l c = .far r l' c' → ∃ l0, (l = l0 ++ .jr r :: l') ∧ (exec l0 c = .through c') := by
  induction l generalizing c with
  | nil => intro h; simp [exec] at h
  | cons i l ih =>
    intro h
    have step : ∀ c2, exec (i :: l) c = exec l c2 → (∀ l0, exec (i :: l0) c = exec l0 c2) → ∃ l0, (i :: l = l0 ++ .jr r :: l') ∧ (exec l0 c = .through c') := fun c2 e f => by
      obtain ⟨l0, e1, e2⟩ := ih (e.symm.trans h); exact ⟨i :: l0, by rw [e1]; rfl, (f l0).trans e2⟩
    cases i with
    | jmp n => simp [exec] at h
    | even => simp [exec] at h
    | jr q => simp only [exec, Out.far.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨[], rfl, rfl⟩
    | jcc k n =>
      simp only [exec] at h; split at h
      · rename_i a b e; split at h
        · simp at h
        · rename_i q; exact step c (by simp [exec, e, q]) (fun l0 => by simp [exec, e, q])
      · simp at h
    | ld d b n => simp only [exec] at h; split at h <;> rename_i q; exact step _ (by simp only [exec]; rw [if_pos q]) (fun l0 => by simp only [exec]; rw [if_pos q]); simp at h
    | ldb d b n => simp only [exec] at h; split at h <;> rename_i q; exact step _ (by simp only [exec]; rw [if_pos q]) (fun l0 => by simp only [exec]; rw [if_pos q]); simp at h
    | st d b n => simp only [exec] at h; split at h <;> rename_i q; exact step _ (by simp only [exec]; rw [if_pos q]) (fun l0 => by simp only [exec]; rw [if_pos q]); simp at h
    | stb d b n => simp only [exec] at h; split at h <;> rename_i q; exact step _ (by simp only [exec]; rw [if_pos q]) (fun l0 => by simp only [exec]; rw [if_pos q]); simp at h
    | _ => exact step _ rfl (fun _ => rfl)
theorem does {l rest c} (h : Does T rest (exec l c)) : Leads T (l ++ rest) c := by
  cases e : exec l c with
  | goes n c' => rw [e] at h; exact .goes e h.1 h.2
  | far r l' c' => rw [e] at h; obtain ⟨l0, rfl, e2⟩ := exec_far e; rw [List.append_assoc]; exact .through e2 h
  | through c' => rw [e] at h; exact .through e h
  | bad => rw [e] at h; exact h.elim
theorem does_if {p : Prop} [Decidable p] {rest a b} : Does T rest (if p then a else b) ↔ (p → Does T rest a) ∧ (¬p → Does T rest b) := by split <;> simp [*]
theorem does_goes {rest n c} : Does T rest (.goes n c) ↔ (isPlace n) ∧ (Leads T (behind n) c) := .rfl
theorem does_far {rest r l c} : Does T rest (.far r l c) ↔ Leads T (.jr r :: (l ++ rest)) c := .rfl
theorem does_through {rest c} : Does T rest (.through c) ↔ Leads T rest c := .rfl
theorem does_bad {rest} : Does T rest .bad ↔ False := .rfl
theorem num_V : Code.V = 2159017984 := rfl
theorem num_W : Code.W = 2382364672 := rfl
theorem num_SIZE : Code.SIZE = 301989888 := rfl
theorem num_REC : Code.REC = 2155872256 := rfl
theorem num_BUF : Code.BUF = 2157969408 := rfl
theorem num_TABLE : Code.TABLE = 2147500032 := rfl
theorem num_PROGRAMS : Code.PROGRAMS = 2147549184 := rfl
theorem num_LIMIT : LIMIT = 2684354560 := rfl
macro "nums" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [num_V, num_W, num_SIZE, num_REC, num_BUF, num_TABLE, num_PROGRAMS, num_LIMIT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] $[$loc]?)
/-- goes through a piece of code, instruction by instruction; `h ..`: what the memory holds -/
macro "walk" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [Code.vars, _root_.Code.low, Code.inside, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil]
  try nums
  simp only [exec, Cpu.set, Cpu.put, Cpu.addr, Nat.reduceEqDiff, reduceIte]
  simp [off, num_V, num_W, num_SIZE, num_REC, num_BUF, num_TABLE, num_PROGRAMS, num_LIMIT, canRead, canWrite, below, atLeast, equal, unequal, holds2, holds3, holds4, holds5,
    does_if, does_goes, does_far, does_through, does_bad, ld_same, ld_other', $ts,*]))
/-! ## The head of the loop -/
/-- the memory of `sys` in the window -/
def view (m : Mem) : Sys.Mem := fun i => m (Code.W + i)
/-- at the head of the loop, with the records `r` still to come, the first one at `p` -/
structure At [P : Progs] (r : List UInt8) (p : Nat) (c : Cpu) : Prop where
  ptr : ld8 c.mem Code.V = UInt64.ofNat p
  stop : ld8 c.mem (Code.V + 216) = UInt64.ofNat (p + r.length)
  lo : Code.REC ≤ p
  hi : p + r.length ≤ Code.REC + 2097152
  recs : slice c.mem p r.length = r
  tab : ∀ (k : Nat), k < 6 → ld8 c.mem (Code.TABLE + 8 * k) = P.at' k
/-- what one record must not touch of the base's own numbers: those of the machine, the firmware's functions, the disks -/
def Own (m m' : Mem) : Prop := ∀ (i : Nat), (Code.V + 16 ≤ i ∧ i < Code.V + 184) ∨ (Code.V + 4096 ≤ i ∧ i < Code.V + 8192) ∨ (Code.V + 131072 ≤ i ∧ i < Code.V + 169472) → m' i = m i
/-- a record is read: its four numbers, and the next one is next; the memory of `sys` is as before -/
structure Got [P : Progs] (r : List UInt8) (p : Nat) (m : Mem) (c : Cpu) : Prop where
  at' : At (r.drop 16) (p + 16) c
  mem : view c.mem = view m
  own : Own m c.mem
  a : (c.reg 8).toNat = nat4 r 0
  b : (c.reg 1).toNat = nat4 r 4
  n : (c.reg 2).toNat = nat4 r 8
  k : (c.reg 9).toNat = nat4 r 12
  next : c.reg 3 = UInt64.ofNat (p + 16)
  base : c.reg 11 = UInt64.ofNat Code.V
  here : slice c.mem p 16 = r.take 16
  keep : ∀ (i : Nat), (i < Code.V ∨ Code.V + 8 ≤ i) → c.mem i = m i
def readCode : List Ins := List.flatten [[.lab Code.loop], Code.vars, [.ld 3 11 0, .lea 9 3 16, .ld 0 11 216, .cmp 0 9, .jcc below Code.stop, .ld 8 3 0, .mov 1 8], _root_.Code.low 8, [.shr 1 32, .ld 2 3 8, .mov 9 2], _root_.Code.low 2, [.shr 9 32, .lea 3 3 16, .st 11 0 3]]
def pick : List (Nat × Nat) → List Ins | [] => [] | (k, l) :: t => .cmpi 9 k :: .jcc equal l :: pick t
theorem at_loop : behind Code.loop = readCode.tail ++ (pick Code.kinds ++ (behind Code.loop).drop (readCode.tail.length + (pick Code.kinds).length)) := by decide +kernel
theorem nat4_take (r : List UInt8) (i : Nat) (h : i + 4 ≤ 16) : nat4 (r.take 16) i = nat4 r i := by
  unfold nat4; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
theorem reads {r p c} (h : At r p c) (hs : r.length < 16 → ∀ (c' : Cpu), c'.mem = c.mem → Leads T (behind Code.stop) c')
    (hk : ∀ c', 16 ≤ r.length → Got r p c.mem c' → Leads T (pick Code.kinds ++ (behind Code.loop).drop (readCode.tail.length + (pick Code.kinds).length)) c') : Leads T (behind Code.loop) c := by
  obtain ⟨p1, p2, lo, hi, R, tb⟩ := h
  rw [at_loop]; apply does; unfold readCode; nums at p1 p2 lo hi
  have q1 := to_nat p1 (by omega); have q2 := to_nat p2 (by omega)
  generalize hx : ld8 c.mem 2159017984 = x at *; generalize hy : ld8 c.mem 2159018200 = y at *
  have a8 := add_nat q1 8 (by simp; omega); have a16 := add_nat q1 16 (by simp; omega); simp only [UInt64.reduceToNat] at a8 a16
  simp only [List.flatten_cons, Code.vars, List.cons_append, List.nil_append, List.tail_cons]
  walk [hx, hy, q1, a8]
  refine ⟨fun le => ⟨by decide +kernel, hs (by have := UInt64.lt_iff_toNat_lt.1 le; omega) _ rfl⟩, fun le => ⟨fun _ => ⟨fun _ => ?_, by omega⟩, by omega⟩⟩
  have ln : 16 ≤ r.length := by have := UInt64.le_iff_toNat_le.1 le; omega
  have r16 : slice c.mem p 16 = r.take 16 := by rw [← slice_take _ _ _ _ ln, R]
  have e1 : slice c.mem p 8 = (r.take 16).take 8 := by rw [← r16, slice_take _ _ _ _ (by omega)]
  have e2 : slice c.mem (p + 8) 8 = (r.take 16).drop 8 := by rw [← r16, slice_drop _ _ _ _ (by omega)]
  have h1 := ld_half _ _ _ e1; have h2 := ld_half _ _ _ e2
  have n4 : ∀ (l : List UInt8) i, i + 4 ≤ 8 → nat4 (l.take 8) i = nat4 l i := fun l i h => by unfold nat4; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  have n8 : ∀ (l : List UInt8) i, nat4 (l.drop 8) i = nat4 l (8 + i) := fun l i => by unfold nat4; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  rw [n4 _ _ (by omega), n4 _ _ (by omega), nat4_take _ _ (by omega), nat4_take _ _ (by omega)] at h1; rw [n8, n8, nat4_take _ _ (by omega), nat4_take _ _ (by omega)] at h2
  have wl := word_len (x + 16)
  have keep : ∀ i, 2159017992 ≤ i ∨ i < 2159017984 → write c.mem 2159017984 (word (x + 16)) i = c.mem i := fun i h => write_off _ _ _ _ (by omega)
  refine hk _ ln ⟨⟨?_, ?_, by nums; omega, by rw [List.length_drop]; nums; omega, ?_, fun k hk => ?_⟩, ?_, ?_, h1.1, h1.2, h2.1, h2.2, ofNat_nat _ _ a16, rfl, ?_, fun i hi => keep i (by nums at hi; omega)⟩
  · exact (ld_same _ _ _).trans (ofNat_nat _ _ a16)
  · nums; rw [ld_other' _ _ _ _ (by omega), hy, p2, List.length_drop]; congr 1; omega
  · dsimp only; rw [slice_other _ _ _ _ _ (by rw [List.length_drop]; omega), List.length_drop, ← slice_drop _ _ _ _ ln, R]
  · rw [← tb k hk]; exact ld_congr fun i h1 h2 => keep i (by nums at h1 h2; omega)
  · funext i; exact keep _ (by nums; omega)
  · intro i hi; nums at hi; exact keep _ (by omega)
  · exact (slice_other _ _ _ _ _ (by omega)).trans r16
/-- the kind of the record says where the code goes on -/
theorem picks {rest c} (k n : Nat) (hk : (c.reg 9).toNat = k) (p : isPlace n) : ∀ (l : List (Nat × Nat)), (∀ q ∈ l, q.1 < 100) → l.lookup k = some n → (∀ z, Leads T (behind n) { c with cmp := z }) → Leads T (pick l ++ rest) c := by
  intro l; induction l generalizing c with
  | nil => intro _ h; simp at h
  | cons q l ih =>
    intro hl h g; obtain ⟨j, m⟩ := q
    have j1 : j < 100 := hl (j, m) (by simp)
    have o : (off j).toNat = j := by unfold off; rw [if_pos (by omega)]; simp; omega
    show Leads T ([.cmpi 9 j, .jcc equal m] ++ (pick l ++ rest)) c
    apply does; simp only [exec]; rw [does_if]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> replace e : _ := e <;> simp only [equal, holds4] at e
    · have : k = j := by rw [← hk, e, o]
      subst this; simp at h; subst h; exact ⟨p, g _⟩
    · have : k ≠ j := fun e2 => e (UInt64.toNat_inj.1 (by rw [hk, o, e2]))
      rw [List.lookup_cons, show (k == j) = false by simpa using this] at h
      exact ih hk (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h (fun z => g z)
/-- **a record at which the base stops**, whatever the firmware says: none is there, or a place or a length does not fit into the memory of `sys`, or the two pieces of a copy meet, or there is no such program -/
def Odd (r : List UInt8) : Prop := (r.length < 16) ∨
  (nat4 r 12 = 1 ∧ ¬ ((nat4 r 0 + nat4 r 8 ≤ Code.SIZE) ∧ (nat4 r 4 + nat4 r 8 ≤ Code.SIZE) ∧ (nat4 r 0 + nat4 r 8 ≤ nat4 r 4 ∨ nat4 r 4 + nat4 r 8 ≤ nat4 r 0))) ∨
  (nat4 r 12 = 2 ∧ Code.SIZE < nat4 r 0 + 8) ∨ (nat4 r 12 = 11 ∧ Code.SIZE < nat4 r 0 + nat4 r 8) ∨ (nat4 r 12 = 3 ∧ (6 ≤ nat4 r 0 ∨ 1048576 < nat4 r 4))
/-- what is to show for one record: the base stops, at a record that is `Odd`, and its own numbers are as before, or it is at the head of the loop again, with the rest of the records, and `Obey` holds; its own numbers are as before -/
def Done [Progs] (r : List UInt8) (p : Nat) (m : Mem) (l : List Ins) (c : Cpu) : Prop := ((l = behind Code.stop) ∧ (Own m c.mem) ∧ (Odd r)) ∨
  ((l = behind Code.loop) ∧ (At (r.drop 16) (p + 16) c) ∧ (Own m c.mem) ∧ (∀ (d : Nat → Nat → List UInt8) (x : List UInt8), Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, x⟩ ⟨view c.mem, d, x⟩))
/-- a write into the memory of `sys` leaves the records and the base's numbers alone -/
theorem At.move {r p c c'} (h : At r p c) (m : ∀ (i : Nat), i < Code.W → c'.mem i = c.mem i) : At r p c' := by
  obtain ⟨p1, p2, lo, hi, R, tb⟩ := h; nums at p1 p2 lo hi
  exact ⟨by rw [← p1]; exact ld_congr fun i h1 h2 => m i (by nums at h1 h2 ⊢; omega), by rw [← p2]; exact ld_congr fun i h1 h2 => m i (by nums at h1 h2 ⊢; omega), lo, hi, by rw [← R]; simp only [R]; refine (slice_congr fun i h1 h2 => m i (by nums; omega)).trans R, fun k hk => by rw [← tb k hk]; exact ld_congr fun i h1 h2 => m i (by nums at h1 h2 ⊢; omega)⟩
def pokeCode : List Ins := [.cmpi 8 (Code.SIZE - 8 + 1), .jcc atLeast Code.stop, .ld 0 3 (4294967296 - 12), .num 1 Code.W, .add 1 8, .st 1 0 0, .jmp Code.loop]
theorem at_poke : behind Code.poke = pokeCode ++ (behind Code.poke).drop pokeCode.length := by decide +kernel
theorem stops {r p m c} (o : Own m c.mem) (w : Odd r) : Leads (Done r p m) (behind Code.stop) c := .now (.inl ⟨rfl, o, w⟩)
theorem write_in (m : Mem) (a : Nat) (l : List UInt8) (i : Nat) (h : i < l.length) : write m a l (a + i) = l.getD i 0 := by unfold write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
/-- the bytes that record 2 writes are its numbers b and c -/
theorem poke_bytes {m : Mem} {r : List UInt8} {p : Nat} (lr : 16 ≤ r.length) (h : slice m p 16 = r.take 16) (i : Nat) (hi : i < 8) : (word (ld8 m (p + 4))).getD i 0 = ((nat4 r 4 + 4294967296 * nat4 r 8) / 256 ^ i).toUInt8 := by
  have g : (word (ld8 m (p + 4))).getD i 0 = r.getD (4 + i) 0 := by
    have q : (r.take 16).getD (4 + i) 0 = r.getD (4 + i) 0 := by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega)]
    rw [word_ld, slice_get _ _ _ _ hi, ← q, ← h, slice_get _ _ _ _ (by omega), Nat.add_assoc]
  rw [g]; apply UInt8.toNat_inj.1; unfold nat4
  have l : ∀ j, (r.getD j 0).toNat < 256 := fun j => UInt8.toNat_lt _
  have l4 := l 4; have l5 := l 5; have l6 := l 6; have l7 := l 7; have l8 := l 8; have l9 := l 9; have l10 := l 10; have l11 := l 11
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reducePow, Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega
theorem poke_ok {r p m c} (h : Got r p m c) (lr : 16 ≤ r.length) (hr : slice c.mem p 16 = r.take 16) (hp : Code.REC ≤ p) (k : nat4 r 12 = 2) : Leads (Done r p m) (behind Code.poke) c := by
  obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h; have A' := A; obtain ⟨p1, p2, lo, hi, R, _⟩ := A'
  rw [at_poke]; apply does; unfold pokeCode; nums at lo hi hp
  have e : (p + 16 + 18446744073709551604) % 18446744073709551616 = p + 4 := by omega
  walk [nx, e]
  refine ⟨fun ge => ⟨by decide +kernel, stops O (.inr (.inr (.inl ⟨k, by have := UInt64.le_iff_toNat_le.1 ge; rw [a] at this; simp only [UInt64.reduceToNat] at this; rw [num_SIZE]; omega⟩)))⟩, fun le => ?_⟩
  have le' := UInt64.lt_iff_toNat_lt.1 le; simp only [UInt64.reduceToNat] at le'
  have e2 : (2382364672 + (c.reg 8).toNat) % 18446744073709551616 = Code.W + nat4 r 0 := by rw [a] at le' ⊢; nums; omega
  rw [a] at le'; rw [e2]
  refine ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, .now (.inr ⟨rfl, A.move fun i hi => write_off _ _ _ _ (by omega), fun i hi => ?_, fun d x => ?_⟩)⟩, by nums; omega⟩, by omega⟩
  · exact (write_off _ _ _ _ (by nums at hi ⊢; omega)).trans (O i hi)
  · have wl := word_len (ld8 c.mem (p + 4))
    refine .inr (.inl ⟨k, rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩)
    · dsimp only; rw [← M]; exact write_off _ _ _ _ (by omega)
    · show write c.mem _ _ (Code.W + (nat4 r 0 + i)) = _; rw [← poke_bytes lr hr i hi, ← Nat.add_assoc, write_in _ _ _ _ (by omega)]
/-! ## 11: zeros, eight at a time: so the length must be a multiple of 8, else up to 7 bytes more would become 0 -/
def zeroCode : List Ins := List.flatten [Code.inside 8 2, [.num 0 Code.W, .add 8 0, .mov 3 8, .add 3 2, .num 0 0]]
def fillCode : List Ins := [.cmp 8 3, .jcc atLeast Code.loop, .st 8 0 0, .lea 8 8 8, .jmp 215]
theorem at_zero : behind Code.zero = zeroCode ++ (.lab 215 :: behind 215) := by decide +kernel
theorem at_215 : behind 215 = fillCode ++ (behind 215).drop fillCode.length := by decide +kernel
/-- `n` words from `x` on -/
theorem fill_ok {n x c} (h0 : c.reg 0 = 0) (h8 : (c.reg 8).toNat = x) (h3 : (c.reg 3).toNat = x + 8 * n) (lo : Code.REC ≤ x) (hi : x + 8 * n ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (i : Nat), (x ≤ i ∧ i < x + 8 * n) → c'.mem i = 0) → (∀ (i : Nat), (i < x ∨ x + 8 * n ≤ i) → c'.mem i = c.mem i) → Leads T (behind Code.loop) c') : Leads T (behind 215) c := by
  induction n generalizing x c with
  | zero =>
    rw [at_215]; apply does; unfold fillCode; nums at lo hi
    have g : c.reg 3 ≤ c.reg 8 := UInt64.le_iff_toNat_le.2 (by omega)
    walk [h0, g]; exact ⟨by decide +kernel, q _ (fun i hi => by omega) (fun i _ => rfl)⟩
  | succ n ih =>
    rw [at_215]; apply does; unfold fillCode; nums at lo hi
    have g : ¬ c.reg 3 ≤ c.reg 8 := fun g => by have := UInt64.le_iff_toNat_le.1 g; omega
    walk [h0, g, h8]
    refine ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 8) (by exact h0) (add_nat h8 8 (by simp; omega)) (by show (c.reg 3).toNat = _; omega) (by nums; omega) (by nums; omega) fun c' z o => q c' (fun i hi => ?_) (fun i hi => ?_)⟩, by omega⟩
    · by_cases b : x + 8 ≤ i
      · exact z i (by omega)
      · rw [o i (by omega)]; have : i - x < 8 := by omega
        show write c.mem x (word 0) i = 0; rw [show i = x + (i - x) by omega, write_in _ _ _ _ (by rw [word_len]; omega)]
        generalize i - x = j at this; have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [o i (by omega)]; exact write_off _ _ _ _ (by rw [word_len]; omega)
theorem zero_ok {r p m c} (h : Got r p m c) (k : nat4 r 12 = 11) (d8 : nat4 r 8 % 8 = 0) : Leads (Done r p m) (behind Code.zero) c := by
  obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h
  have la := nat4_lt r 0; have ln := nat4_lt r 8
  rw [at_zero]; apply does; unfold zeroCode
  have s1 : (c.reg 8 + c.reg 2).toNat = nat4 r 0 + nat4 r 8 := by rw [UInt64.toNat_add, a, n]; omega
  walk []
  refine ⟨fun ge => ⟨by decide +kernel, stops O (.inr (.inr (.inr (.inl ⟨k, by have := UInt64.le_iff_toNat_le.1 ge; rw [s1] at this; simp only [UInt64.reduceToNat] at this; rw [num_SIZE]; omega⟩))))⟩, fun le => ?_⟩
  have le' := UInt64.lt_iff_toNat_lt.1 le; rw [s1] at le'; simp only [UInt64.reduceToNat] at le'
  refine .through (l := [.lab 215]) rfl (fill_ok (n := nat4 r 8 / 8) (x := Code.W + nat4 r 0) rfl ?_ ?_ (by nums; omega) (by nums; omega) fun c' z o => ?_)
  · simp only [↓reduceIte, Nat.reduceEqDiff]; rw [UInt64.toNat_add, a]; nums; simp; omega
  · simp only [↓reduceIte, Nat.reduceEqDiff]; rw [UInt64.toNat_add, UInt64.toNat_add, a, n]; nums; simp; omega
  · have o' : ∀ i, (i < Code.W + nat4 r 0 ∨ Code.W + nat4 r 0 + nat4 r 8 ≤ i) → c'.mem i = c.mem i := fun i hi => o i (by omega)
    refine .now (.inr ⟨rfl, A.move fun i hi => o' i (by omega), fun i hi => (o' i (by nums at hi ⊢; omega)).trans (O i hi), fun d x => ?_⟩)
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, rfl, rfl, fun _ => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩))))))))))) <;> dsimp only
    · rw [← M]; exact o' _ (by omega)
    · exact z _ (by omega)
/-! ## 1: a copy -/
def moveCode : List Ins := [.cmpi 14 8, .jcc below 220, .ld 0 12 0, .st 13 0 0, .lea 12 12 8, .lea 13 13 8, .num 0 8, .sub 14 0, .jmp Code.move]
def restCode : List Ins := [.cmpi 14 0, .jcc equal 221, .ldb 0 12 0, .stb 13 0 0, .lea 12 12 1, .lea 13 13 1, .num 0 1, .sub 14 0, .jmp 220]
theorem at_move : behind Code.move = moveCode ++ (behind Code.move).drop moveCode.length := by decide +kernel
theorem at_220 : behind 220 = restCode ++ (behind 220).drop restCode.length := by decide +kernel
theorem at_221 : behind 221 = [.jr 10] ++ (behind 221).drop 1 := by decide +kernel
theorem rest_ok {n x y L c} (h10 : c.reg 10 = place L) (hL : isPlace L) (hx : (c.reg 12).toNat = x) (hy : (c.reg 13).toNat = y) (hn : (c.reg 14).toNat = n) (r : canRead x n) (w : canWrite y n) (d : x + n ≤ y ∨ y + n ≤ x)
    (k : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → Leads T (behind L) c') : Leads T (behind 220) c := by
  induction n generalizing x y c with
  | zero =>
    have e : c.reg 14 = 0 := UInt64.toNat_inj.1 hn
    rw [at_220]; apply does; unfold restCode; walk [e]
    refine ⟨by decide +kernel, ?_⟩; rw [at_221]; apply does; walk []
    exact .back h10 hL (k _ (fun _ _ _ _ _ => rfl) (by show c.mem = _; simp [slice, write_nil]))
  | succ n ih =>
    have e : c.reg 14 ≠ 0 := fun e => by rw [e] at hn; simp at hn
    rw [at_220]; apply does; unfold restCode; unfold canRead canWrite at *; nums at r w; walk [e, hx, hy]
    refine ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, ?_⟩, by omega⟩, by omega⟩
    refine ih (x := x + 1) (y := y + 1) (by exact h10) (add_nat hx 1 (by simp; omega)) (add_nat hy 1 (by simp; omega)) ?_ (by nums; omega) (by nums; omega) (by omega) ?_
    · show (c.reg 14 - 1).toNat = n; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp)]; simp [hn]
    · intro c' l m; refine k c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega), Nat.add_comm n 1, slice_append, slice_one, ← write_append]; rfl
theorem move_ok {L c} (n x y : Nat) (h10 : c.reg 10 = place L) (hL : isPlace L) (hx : (c.reg 12).toNat = x) (hy : (c.reg 13).toNat = y) (hn : (c.reg 14).toNat = n) (r : canRead x n) (w : canWrite y n) (d : x + n ≤ y ∨ y + n ≤ x)
    (k : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → Leads T (behind L) c') : Leads T (behind Code.move) c := by
  induction n using Nat.strongRecOn generalizing x y c with
  | ind n ih =>
    have lt : (c.reg 14 < 8) = (n < 8) := by rw [UInt64.lt_iff_toNat_lt, hn]; rfl
    rw [at_move]; apply does; unfold moveCode; have r' := r; have w' := w; unfold canRead at r'; unfold canWrite at w'; nums at r' w'; walk [lt, hx, hy]
    refine ⟨fun h => ⟨by decide +kernel, rest_ok (by exact h10) hL hx hy hn r w d (fun c' l m => k c' l m)⟩, fun h => ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, ?_⟩, by omega⟩, by omega⟩⟩
    refine ih (n - 8) (by omega) (x := x + 8) (y := y + 8) (by exact h10) (add_nat hx 8 (by simp; omega)) (add_nat hy 8 (by simp; omega)) ?_ (by unfold canRead; nums; omega) (by unfold canWrite; nums; omega) (by omega) ?_
    · show (c.reg 14 - 8).toNat = n - 8; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp; omega)]; simp [hn]
    · intro c' l m; refine k c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by rw [word_len]; omega), word_ld, show n = 8 + (n - 8) by omega, slice_append, ← write_append, slice_len, show 8 + (n - 8) - 8 = n - 8 by omega]
/-! ## Writing into W -/

def copyCode : List Ins := List.flatten [Code.inside 8 2, Code.inside 1 2, [.mov 0 8, .add 0 2, .cmp 0 1, .jcc below 202, .jcc equal 202, .mov 0 1, .add 0 2, .cmp 8 0, .jcc below Code.stop]]
def setCode : List Ins := [.num 0 Code.W, .mov 12 8, .add 12 0, .mov 13 1, .add 13 0, .mov 14 2, .adr 10 Code.loop, .jmp Code.move]
theorem at_copy : behind Code.copy = copyCode ++ (.lab 202 :: behind 202) := by decide +kernel
theorem at_202 : behind 202 = setCode ++ (behind 202).drop setCode.length := by decide +kernel
theorem copy_ok {r p m c} (h : Got r p m c) (k : nat4 r 12 = 1) : Leads (Done r p m) (behind Code.copy) c := by
  obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h
  have la := nat4_lt r 0; have lb := nat4_lt r 4; have ln := nat4_lt r 8
  have s1 : (c.reg 8 + c.reg 2).toNat = nat4 r 0 + nat4 r 8 := by rw [UInt64.toNat_add, a, n]; omega
  have s2 : (c.reg 1 + c.reg 2).toNat = nat4 r 4 + nat4 r 8 := by rw [UInt64.toNat_add, b, n]; omega
  -- the second half: from label 202 on the pieces lie in the memory of `sys` and do not meet
  have go : ∀ (c1 : Cpu), c1.mem = c.mem → c1.reg 8 = c.reg 8 → c1.reg 1 = c.reg 1 → c1.reg 2 = c.reg 2 → nat4 r 0 + nat4 r 8 ≤ 301989888 → nat4 r 4 + nat4 r 8 ≤ 301989888 → (nat4 r 0 + nat4 r 8 ≤ nat4 r 4 ∨ nat4 r 4 + nat4 r 8 ≤ nat4 r 0) →
      Leads (Done r p m) (behind 202) c1 := by
    intro c1 e0 e8 e1 e2 i1 i2 apart
    rw [at_202]; apply does; unfold setCode; walk []
    refine ⟨by decide +kernel, move_ok (L := Code.loop) (nat4 r 8) (Code.W + nat4 r 0) (Code.W + nat4 r 4) rfl (by decide +kernel) ?_ ?_ ?_ (by unfold canRead; nums; omega) (by unfold canWrite; nums; omega) (by omega) fun c' _ w => ?_⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff]; rw [e8, UInt64.toNat_add, a]; nums; simp; omega
    · simp only [↓reduceIte, Nat.reduceEqDiff]; rw [e1, UInt64.toNat_add, b]; nums; simp; omega
    · simp only [↓reduceIte, Nat.reduceEqDiff]; rw [e2, n]
    · dsimp only at w; rw [e0] at w; have wl := slice_len c.mem (Code.W + nat4 r 0) (nat4 r 8)
      have o' : ∀ i, (i < Code.W + nat4 r 4 ∨ Code.W + nat4 r 4 + nat4 r 8 ≤ i) → c'.mem i = c.mem i := fun i hi => by rw [w]; exact write_off _ _ _ _ (by omega)
      refine .now (.inr ⟨rfl, A.move fun i hi => o' i (by omega), fun i hi => (o' i (by nums at hi ⊢; omega)).trans (O i hi), fun d x => ?_⟩)
      refine .inl ⟨k, rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩ <;> dsimp only <;> rw [← M]
      · exact o' _ (by omega)
      · show c'.mem (Code.W + (nat4 r 4 + i)) = c.mem (Code.W + (nat4 r 0 + i)); rw [w, ← Nat.add_assoc, write_in _ _ _ _ (by omega), slice_get _ _ _ _ hi, Nat.add_assoc]
  rw [at_copy]; apply does; unfold copyCode
  walk []
  have lt : ∀ {x y : UInt64}, x < y → x.toNat < y.toNat := UInt64.lt_iff_toNat_lt.1
  have le : ∀ {x y : UInt64}, x ≤ y → x.toNat ≤ y.toNat := UInt64.le_iff_toNat_le.1
  refine ⟨fun g => ⟨by decide +kernel, stops O (.inr (.inl ⟨k, fun q => by have := le g; rw [s1] at this; simp only [UInt64.reduceToNat] at this; rw [num_SIZE] at q; omega⟩))⟩, fun l1 => ⟨fun g => ⟨by decide +kernel, stops O (.inr (.inl ⟨k, fun q => by have := le g; rw [s2] at this; simp only [UInt64.reduceToNat] at this; rw [num_SIZE] at q; omega⟩))⟩, fun l2 => ?_⟩⟩
  have i1 := lt l1; have i2 := lt l2; rw [s1] at i1; rw [s2] at i2; simp only [UInt64.reduceToNat] at i1 i2
  refine does_if.2 ⟨fun q => ?_, fun n1 => does_if.2 ⟨fun q => ?_, fun n2 => does_if.2 ⟨fun q => ⟨by decide +kernel, stops O (.inr (.inl ⟨k, fun w => ?_⟩))⟩, fun q => ?_⟩⟩⟩
  · have q := lt q; rw [s1, b] at q; exact ⟨by decide +kernel, go _ rfl rfl rfl rfl (by omega) (by omega) (by omega)⟩
  · have q := congrArg UInt64.toNat q; rw [s1, b] at q; exact ⟨by decide +kernel, go _ rfl rfl rfl rfl (by omega) (by omega) (by omega)⟩
  · have q := lt q; rw [s2, a] at q; have n1 := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 n1); rw [s1, b] at n1
    have n2 : nat4 r 0 + nat4 r 8 ≠ nat4 r 4 := fun e => n2 (UInt64.toNat_inj.1 (by rw [s1, b, e]))
    omega
  · have q := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 q); rw [s2, a] at q
    exact .through (l := [.lab 202]) rfl (go _ rfl rfl rfl rfl (by omega) (by omega) (by omega))
/-- **the records 1, 2 and 11**: from the head of the loop the machine code comes to `stop`, or to the head again with the next record, and what it has done is what `Obey` says; a length for zeros must be a multiple of 8 -/
theorem does_record {r p c} (h : At r p c) (k : nat4 r 12 = 1 ∨ nat4 r 12 = 2 ∨ (nat4 r 12 = 11 ∧ nat4 r 8 % 8 = 0)) : Leads (Done r p c.mem) (behind Code.loop) c := by
  refine reads h (fun _ c' e => stops (fun i _ => by rw [e]) (.inl (by assumption))) fun c' lr g => ?_
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  rcases k with k | k | ⟨k, d⟩
  · refine picks 1 Code.copy (g.k.trans k) (by decide +kernel) _ small rfl fun z => copy_ok ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩ k
  · refine picks 2 Code.poke (g.k.trans k) (by decide +kernel) _ small rfl fun z => poke_ok ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩ lr g.here h.lo k
  · refine picks 11 Code.zero (g.k.trans k) (by decide +kernel) _ small rfl fun z => zero_ok ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩ k d
end Sand
