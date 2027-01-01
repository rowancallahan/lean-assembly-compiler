-- SPDX-License-Identifier: GPL-2.0-only
import Carry86
import Sandbox
/-! # An operation on the files in a partition, and a power cut: the old tree or the new one, and nothing outside has changed
Here the promise of the library (`safe`, proofs/Safe.lean), its machine code (`typed86`, Carry86.lean) and the rules of the sandbox (`serve`, spec/Sandbox.lean) come together. -/
namespace Carry
open Proven.Top Proven.Top.Alloc X86K Code Asm JT NanoMain
open Files hiding places
/-! ## The words of the theorem -/
/-- a partition as a disk of its own -/
def view (d : Nat → List UInt8) (p : Sandbox.Space) : Files.Disk := fun i => d (p.first + i)
/-- an order to it, on the whole disk -/
def out (p : Sandbox.Space) : Order → Order | .write b x => .write (p.first + b) x | .flush => .flush
/-- what the registers ask the system for: rax the request, rdi the block, rsi where its bytes are. `none`: another request -/
def request (s : X86KState) : Option Sandbox.Ask :=
  if (cpuOf s).reg 0 = 1 then some (.read ((cpuOf s).reg 7).toNat) else if (cpuOf s).reg 0 = 2 then some (.write ((cpuOf s).reg 7).toNat (Base.slice (cpuOf s).mem ((cpuOf s).reg 6).toNat 512)) else if (cpuOf s).reg 0 = 5 then some .flush else none
def ordered : Sandbox.Ask → List Order | .write b x => [.write b x] | .flush => [.flush] | _ => []
/-- **`int 0x80`.** rax is 0 only if `serve` says yes, and then the bytes of a read are those that it gives. Any other rax: refused, or an error of the disk; then nothing is said of the bytes. All else stays -/
structure Served (w : Sandbox.World) (s : X86KState) (a : Sandbox.Ask) (s' : X86KState) : Prop where
  code : s'.code = s.code
  pc : s'.core.pc = s.core.pc + 2
  regs : ∀ i, i ≠ 0 → (cpuOf s').reg i = (cpuOf s).reg i
  there : ∀ x : BitVec 64, (s'.core.data.dmem[x]?).isSome = (s.core.data.dmem[x]?).isSome
  read : ∀ b, a = .read b → But (cpuOf s).mem (cpuOf s').mem ((cpuOf s).reg 6).toNat 512
  other : (∀ b, a ≠ .read b) → (cpuOf s').mem = (cpuOf s).mem
  yes : (cpuOf s').reg 0 = 0 → match (Sandbox.serve w 0 a).2 with | .data x => Base.slice (cpuOf s').mem ((cpuOf s).reg 6).toNat 512 = x | .ok => True | _ => False
/-- **what the machine asks the disk for**, from the state `s` on, in at most so many steps, until some moment before the end: the orders, those on the way included. Each step is Kraken's, but for `int 0x80`, which is `Served`. After an answer that is not 0 the disk may be any (`u`). After another request than the three nothing is known: any orders -/
inductive Asked (E : Env) : Nat → Sandbox.World → X86KState → List Order → Prop
  | now {n w s} : Asked E n w s []
  | step {n w s s' os} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → x86K.step s = some s' → Asked E n w s' os → Asked E (n + 1) w s os
  | waits {n w s a} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → UInt64.ofBitVec s.core.pc.toBitVec = E.gate → request s = some a → Asked E (n + 1) w s (ordered a)
  | answer {n w u s s' a os} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → UInt64.ofBitVec s.core.pc.toBitVec = E.gate → request s = some a → Served w s a s' → ((cpuOf s').reg 0 = 0 → u = (Sandbox.serve w 0 a).1) →
      Asked E n u s' os → Asked E (n + 1) w s (ordered a ++ os)
  | unknown {n w s os} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → UInt64.ofBitVec s.core.pc.toBitVec = E.gate → request s = none → Asked E (n + 1) w s os
/-! ## `Goes` speaks of every run -/
/-- `int 0x80` is no step of Kraken's -/
theorem no_step {s : X86KState} {g : UInt64} (pc : UInt64.ofBitVec s.core.pc.toBitVec = g) (c : CodeAt s g [0xCD, 0x80]) : x86K.step s = none := by
  have e : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0xCD, 0x80] ++ fetchRest s.code g 2 := by rw [pc]; exact fetch_app (by decide) c
  show x86KStep s = none
  unfold x86KStep; dsimp only; rw [e]
  have : ∀ (q : Int64) (l : List UInt8), x86Decode q ([0xCD, 0x80] ++ l) = none := fun q l => by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> rfl
  rw [this]
theorem Goes.steps {E Good Q s o f k} (g : Goes E Good Q s o f k) (end' : ∀ s o f, Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (pc : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop) (hk : 0 < k) {t} (h : x86K.step s = some t) : ∃ k', k ≤ k' + 1 ∧ Goes E Good Q t o f k' := by
  induction g with
  | here q => exact absurd (end' _ _ _ q) pc
  | runs r g ih =>
    cases r with
    | stop => exact ih pc hk h
    | step a b => cases h.symm.trans a; exact ⟨_, Nat.le_succ _, .runs b g⟩
  | ask a b _ _ _ _ => rw [no_step a b] at h; cases h
  | last _ => cases hk
  | nano _ a b g _ => cases h.symm.trans a; exact ⟨_, Nat.le_refl _, .runs b g⟩
theorem Goes.asks {E Good Q s o f k} (g : Goes E Good Q s o f k) (end' : ∀ s o f, Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (pc : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop) (hk : 0 < k) (gate : UInt64.ofBitVec s.core.pc.toBitVec = E.gate) (int : CodeAt s E.gate [0xCD, 0x80]) :
    f = false ∧ ∃ a, Asks E (cpuOf s) a ∧ Good (o ++ a.orders) ∧ ∀ s', After E o s a s' → Goes E Good Q s' (if (cpuOf s').reg 0 = 0 then o ++ a.orders else o) ((cpuOf s').reg 0 ≠ 0) k := by
  induction g with
  | here q => exact absurd (end' _ _ _ q) pc
  | runs r g ih =>
    cases r with
    | stop => exact ih pc hk gate int
    | step a b => rw [no_step gate int] at a; cases a
  | ask _ _ c d e _ => exact ⟨rfl, _, c, d, e⟩
  | last _ => cases hk
  | nano _ a b g _ => rw [no_step gate int] at a; cases a
/-- the world of a process with the rights to read and to write `p`, and nothing else -/
def Alone (w : Sandbox.World) (p : Sandbox.Space) : Prop := w.procs = [⟨[p], [p], false, false, false⟩]
theorem may_in {p : Sandbox.Space} {b : Nat} (h : b < p.count) : Sandbox.may [p] (p.first + b) := ⟨p, by simp, by omega, by omega⟩
/-- a request in the partition: `serve` says yes, and does on the partition what the order does -/
theorem serve_in {w : Sandbox.World} {p : Sandbox.Space} {E : Env} {s : X86KState} {a : Ask} (A : Alone w p) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64) (h : Asks E (cpuOf s) a) :
    ∃ q, request s = some q ∧ ordered q = a.orders.map (out p) ∧ Alone (Sandbox.serve w 0 q).1 p ∧ view (Sandbox.serve w 0 q).1.disk p = done (view w.disk p) a.orders ∧
      ((∃ b, a = .read b ∧ q = .read (p.first + b) ∧ (Sandbox.serve w 0 q).2 = .data (view w.disk p b)) ∨ (∀ b, a ≠ .read b) ∧ ∀ b, q ≠ .read b) := by
  have P : w.procs[0]? = some ⟨[p], [p], false, false, false⟩ := by rw [A]; rfl
  cases h with
  | @read b _ r0 hb r7 r6 _ =>
    have n7 : ((cpuOf s).reg 7).toNat = p.first + b := by rw [r7, first]; exact un _ (by omega)
    have S : Sandbox.serve w 0 (.read (p.first + b)) = (w, .data (w.disk (p.first + b))) := by unfold Sandbox.serve; rw [P]; exact if_pos (may_in (by omega))
    refine ⟨.read (p.first + b), by unfold request; rw [if_pos r0, n7], rfl, by rw [S]; exact A, by rw [S]; rfl, .inl ⟨b, rfl, rfl, by rw [S]; rfl⟩⟩
  | @write b a' r0 hb r7 r6 c =>
    have n7 : ((cpuOf s).reg 7).toNat = p.first + b := by rw [r7, first]; exact un _ (by omega)
    have n6 : ((cpuOf s).reg 6).toNat = a' := by rw [r6]; exact un _ (by have := c.2; omega)
    generalize hx : Base.slice (cpuOf s).mem a' 512 = x
    have S : Sandbox.serve w 0 (.write (p.first + b) x) = ({ w with disk := fun c => if c = p.first + b then x else w.disk c }, .ok) := by unfold Sandbox.serve; rw [P]; exact if_pos (may_in (by omega))
    refine ⟨.write (p.first + b) x, by unfold request; rw [if_neg (by rw [r0]; decide), if_pos r0, n7, n6, hx], rfl, by rw [S]; exact A, ?_, .inr ⟨by simp, by simp⟩⟩
    rw [S]; funext i; show (if p.first + i = p.first + b then x else _) = (if i = b then x else _)
    by_cases e : i = b
    · rw [if_pos e, if_pos (by rw [e])]
    · rw [if_neg e, if_neg (by omega)]; rfl
  | flush r0 =>
    have S : Sandbox.serve w 0 .flush = (w, .ok) := by unfold Sandbox.serve; rw [P]; exact if_neg (by simp)
    exact ⟨.flush, by unfold request; rw [if_neg (by rw [r0]; decide), if_neg (by rw [r0]; decide), if_pos r0], rfl, by rw [S]; exact A, by rw [S]; rfl, .inr ⟨by simp, by simp⟩⟩
/-- **whatever is asked in a run, all orders until then are good ones** -/
theorem asked_good {E : Env} {comp : CompiledA} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} {p : Sandbox.Space} (end' : ∀ s o f, Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64)
    {n : Nat} {w : Sandbox.World} {s : X86KState} {os : List Order} (r : Asked E n w s os) : ∀ {o f k}, Loaded E comp s.code → Goes E Good Q s o f k → n ≤ k → Good o →
      (f = true → os = []) ∧ (f = false → Alone w p → view w.disk p = done E.disk o → ∃ l, os = l.map (out p) ∧ Good (o ++ l)) := by
  have int : ∀ {s : X86KState}, Loaded E comp s.code → CodeAt s E.gate [0xCD, 0x80] := fun {s} hP i hi => by
    have hi : i < 2 := hi
    have := hP.gate i (by omega); rw [this]; rcases i with _ | _ | i <;> first | rfl | omega
  induction r with
  | now => exact fun _ _ _ g => ⟨fun _ => rfl, fun _ _ _ => ⟨[], rfl, by simpa using g⟩⟩
  | step pc h _ ih =>
    intro o f k hP G hk g; obtain ⟨k', e, G'⟩ := G.steps end' pc (by omega) h
    exact ih (by rw [runs_code (runs_one h)]; exact hP) G' (by omega) g
  | waits pc gate q =>
    intro o f k hP G hk g; obtain ⟨rfl, a, A, g', _⟩ := G.asks end' pc (by omega) gate (int hP)
    refine ⟨fun z => (by cases z), fun _ al _ => ?_⟩
    obtain ⟨q', e1, e2, _⟩ := serve_in al first count fits A; cases q.symm.trans e1
    exact ⟨a.orders, e2, g'⟩
  | @answer n w u s s' q os pc gate hq V hu _ ih =>
    intro o f k hP G hk g; obtain ⟨rfl, a, A, g', G'⟩ := G.asks end' pc (by omega) gate (int hP)
    refine ⟨fun z => (by cases z), fun _ al hd => ?_⟩
    obtain ⟨q', e1, e2, e3, e4, e5⟩ := serve_in al first count fits A; cases hq.symm.trans e1
    have af : After E o s a s' := by
      refine ⟨V.code, V.pc, ⟨V.regs, fun b hb => ?_, fun hb => ?_⟩, V.there⟩
      · rcases e5 with ⟨b', rfl, rfl, sv⟩ | ⟨no, _⟩
        · cases hb; refine ⟨V.read _ rfl, fun z => ?_⟩
          have := V.yes z; rw [sv] at this; rw [this, hd]
        · exact absurd hb (no b)
      · rcases e5 with ⟨b', rfl, _⟩ | ⟨_, no⟩
        · exact absurd rfl (hb b')
        · exact V.other no
    have hP' : Loaded E comp s'.code := by rw [V.code]; exact hP
    by_cases z : (cpuOf s').reg 0 = 0
    · have G2 := G' s' af; rw [if_pos z] at G2; simp only [z, ne_eq, not_true_eq_false, decide_false] at G2
      have hu := hu z; subst hu
      obtain ⟨l, l1, l2⟩ := (ih hP' G2 (by omega) g').2 rfl e3 (by rw [e4, hd, done_append])
      exact ⟨a.orders ++ l, by rw [l1, e2, List.map_append], by rw [← List.append_assoc]; exact l2⟩
    · have G2 := G' s' af; rw [if_neg z] at G2; simp only [z, ne_eq, not_false_eq_true, decide_true] at G2
      rw [(ih hP' G2 (by omega) g).1 rfl, List.append_nil]; exact ⟨a.orders, e2, g'⟩
  | unknown pc gate hq =>
    intro o f k hP G hk g; obtain ⟨rfl, a, A, _⟩ := G.asks end' pc (by omega) gate (int hP)
    refine ⟨fun z => (by cases z), fun _ _ _ => ?_⟩
    exfalso; unfold request at hq; cases A with
    | read r0 => rw [if_pos r0] at hq; cases hq
    | write r0 => rw [if_neg (by rw [r0]; decide), if_pos r0] at hq; cases hq
    | flush r0 => rw [if_neg (by rw [r0]; decide), if_neg (by rw [r0]; decide), if_pos r0] at hq; cases hq
/-! ## The power goes -/
/-- a stop in the beginning of the orders is a stop in all of them -/
theorem stop_more {D D' : Files.Disk} {l : List Order} (h : Stop D l D') (r : List Order) : Stop D (l ++ r) D' := by
  induction h with
  | now => exact .now ..
  | some D ws rest D' a b => rw [List.append_assoc]; exact .some _ _ _ _ a b
  | later D ws rest D' a _ ih => rw [List.append_assoc]; exact .later _ _ _ _ a ih
theorem stop_nil {D D' : Files.Disk} (h : Stop D [] D') : D' = D := by
  generalize e : ([] : List Order) = l at h
  cases h with
  | now => rfl
  | some _ ws rest _ a _ => have : ws = [] := (List.append_eq_nil_iff.1 e.symm).1; subst this; exact funext fun b => (a b).resolve_right (by simp)
  | later _ ws rest _ _ _ => simp at e
/-- a flush before all writes changes nothing -/
theorem stop_flush {D D' : Files.Disk} {l : List Order} (h : Stop D (.flush :: l) D') : Stop D l D' := by
  generalize e : Order.flush :: l = k at h
  cases h with
  | now => exact .now ..
  | some _ ws rest _ a nf =>
    cases ws with
    | nil => have : D' = D := funext fun b => (a b).resolve_right (by simp)
             subst this; exact .now ..
    | cons o ws => simp only [List.cons_append, List.cons.injEq] at e; exact absurd (by simp [← e.1]) nf
  | later _ ws rest _ nf h =>
    cases ws with
    | nil => simp only [List.nil_append, List.cons.injEq, true_and] at e; subst e; exact h
    | cons o ws => simp only [List.cons_append, List.cons.injEq] at e; exact absurd (by simp [← e.1]) nf
theorem out_flush {p : Sandbox.Space} {l : List Order} : .flush ∈ l.map (out p) ↔ .flush ∈ l := by
  rw [List.mem_map]; constructor
  · rintro ⟨x, h, e⟩; cases x with
    | write b y => cases e
    | flush => exact h
  · exact fun h => ⟨_, h, rfl⟩
theorem done_view (p : Sandbox.Space) (l : List Order) : ∀ d : Nat → List UInt8, view (done d (l.map (out p))) p = done (view d p) l := by
  induction l with
  | nil => intro d; rfl
  | cons a l ih =>
    intro d; cases a with
    | flush => exact ih d
    | write b x =>
      refine (ih _).trans ?_; show done _ l = done _ l; congr 1; funext i; show (if p.first + i = p.first + b then x else _) = (if i = b then x else _)
      by_cases e : i = b
      · rw [if_pos e, if_pos (by rw [e])]
      · rw [if_neg e, if_neg (by omega)]; rfl
theorem done_out {p : Sandbox.Space} {l : List Order} (inside : ∀ b x, .write b x ∈ l → b < p.count) {b : Nat} (hb : ¬ p.has b) : ∀ d : Nat → List UInt8, done d (l.map (out p)) b = d b := by
  induction l with
  | nil => intro d; rfl
  | cons a l ih =>
    intro d; have ih := ih fun b x h => inside b x (.tail _ h)
    cases a with
    | flush => exact ih d
    | write c x => refine (ih _).trans (if_neg fun e => hb ?_); have := inside c x (.head _); subst e; exact ⟨by omega, by omega⟩
/-- a stop on the whole disk: on the partition it is one, too, and outside nothing has changed -/
theorem stop_view {p : Sandbox.Space} {d d' : Nat → List UInt8} {l' : List Order} (h : Stop d l' d') : ∀ {l : List Order}, l' = l.map (out p) → (∀ b x, .write b x ∈ l → b < p.count) → Stop (view d p) l (view d' p) ∧ ∀ b, ¬ p.has b → d' b = d b := by
  induction h with
  | now => exact fun _ _ => ⟨.now .., fun _ _ => rfl⟩
  | some d ws rest d' a nf =>
    intro l e inside; obtain ⟨l1, l2, rfl, rfl, rfl⟩ := List.append_eq_map_iff.1 e
    refine ⟨.some _ _ _ _ (fun i => (a (p.first + i)).imp id fun m => ?_) (fun h => nf (out_flush.2 h)), fun b hb => (a b).resolve_right fun m => ?_⟩
    · obtain ⟨x, h, e⟩ := List.mem_map.1 m; cases x with
      | flush => cases e
      | write c y => injection e with e1 e2; have : c = i := by omega
                     subst this; subst e2; exact h
    · obtain ⟨x, h, e⟩ := List.mem_map.1 m; cases x with
      | flush => cases e
      | write c y => injection e with e1 _; have := inside c y (List.mem_append_left _ h); exact hb ⟨by omega, by omega⟩
  | later d ws rest d' nf _ ih =>
    intro l e inside; obtain ⟨l1, l2, rfl, rfl, e2⟩ := List.append_eq_map_iff.1 e
    obtain ⟨x, l3, rfl, hx, rfl⟩ := List.map_eq_cons_iff.1 e2
    cases x with
    | write _ _ => cases hx
    | flush =>
      obtain ⟨i1, i2⟩ := ih rfl fun b x h => inside b x (List.mem_append_right _ (.tail _ h))
      rw [done_view] at i1
      exact ⟨.later _ _ _ _ (fun h => nf (out_flush.2 h)) i1, fun b hb => (i2 b hb).trans (done_out (fun b x h => inside b x (List.mem_append_left _ h)) hb d)⟩
/-- **the program file is loaded and `sys` has started it**, for the typed command `cmd` with its `words`, on the partition `p` of the disk `d`: rip is at its first instruction, the first two instructions are the number of the command and the jump to rounds.lean, and memory and registers are what `sys` gives -/
structure Handed (E : Env) (comp : CompiledA) (d : Nat → List UInt8) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (s : X86KState) : Prop where
  room : Room s
  loaded : Loaded E comp s.code
  pc : UInt64.ofBitVec s.core.pc.toBitVec = 0x80000000
  begins : CodeAt s 0x80000000 (head cmd.start.toNat)
  given : Fresh E p.count words (cpuOf s)
  first : E.first = p.first
  disk : E.disk = view d p
/-- **A command is typed, `save`, `add`, `rm`, `mv`, `mkdir`, `rmdir`, `touch` or `cp`, with `r:3 w:3`, and the power is cut at any moment: the tree of partition 3 is the old one, or the one after the operation that the typed words mean (`wanted` in spec/Wanted.lean), where `cp` copies what the first file has in this tree (`Copied`); and every block outside of it is as it was.** If the words are unclear, it is the old one.
`d`: the disk before. The process has the rights to read and to write the partition `p` and no others, and from the state `s` on, its first instruction, the machine code runs, for any number of steps. `os`: what it has asked the disk for until then, also what is not answered yet. `d'`: what the disk may have after the cut.
What it does NOT say:
- `Stop` is assumed of the disk: a sector is written wholly or not at all, and other blocks stay as they are. If a cut can damage the blocks beside the one that is written, in the same physical sector (`Dark` in proofs/Cut.lean), the first half is FALSE: the damaged neighbour may hold a file or the table. The second half holds then, too, if the partition begins and ends with a physical sector: `typed_only` in proofs/Settled.lean.
- That `sys` does what `serve` says for these requests (`Served`): this is in `joined`, Joined86.lean.
- That the state is `Handed`: that the program file is in the memory, and that `sys` has put the words, the rights and the registers where SANDBOX.md says.
- That the code comes to an end is not proved; nor is it said here that it writes at all. With `w:3` alone it cannot read, and changes nothing.
That there is such a beginning, and an answer to each request: `handed_some`, `served_some`. -/
theorem saved {E : Env} {comp : CompiledA} {d d' : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {s : X86KState} {w : Sandbox.World} {n : Nat} {os : List Order}
    (full : ∀ b, (d b).length = 512) (fits : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (handed : Handed E comp d p cmd words s) (rights : w.procs = [⟨[p], [p], false, false, false⟩]) (disk : w.disk = d)
    (asked : Asked E n w s os) (cut : Stop d os d') :
    ((tree (view d' p) = tree (view d p)) ∨ (∃ (old : List UInt8) (op : Op), Copied (tree (view d p)) cmd words old ∧ wanted old cmd words = .ok op ∧ tree (view d' p) = op.after (tree (view d p)))) ∧ (∀ (b : Nat), ¬ p.has b → d' b = d b) := by
  have fullE : Full E.disk := by rw [handed.disk]; exact fun i => full _
  have G := typed86 fullE range handed.room handed.loaded handed.pc handed.begins handed.given n
  obtain ⟨l, rfl, good⟩ := (asked_good (fun _ _ _ h => h.ended) handed.first handed.given.many fits asked handed.loaded G (Nat.le_refl _) (.inl rfl)).2 rfl rights (by rw [disk, handed.disk]; rfl)
  rw [List.nil_append] at good
  have still : d' = d → ((tree (view d' p) = tree (view d p)) ∨ (∃ (old : List UInt8) (op : Op), Copied (tree (view d p)) cmd words old ∧ wanted old cmd words = .ok op ∧ tree (view d' p) = op.after (tree (view d p)))) ∧ (∀ (b : Nat), ¬ p.has b → d' b = d b) := fun e => by subst e; exact ⟨.inl rfl, fun _ _ => rfl⟩
  rcases good with rfl | ⟨l, rfl, good⟩
  · exact still (stop_nil cut)
  have cut := stop_flush (show Stop d (.flush :: l.map (out p)) d' from cut)
  rcases good with rfl | ⟨os, ⟨old, op, cd, hw, h⟩, r, rfl⟩
  · exact still (stop_nil cut)
  · rw [handed.disk] at h cd
    obtain ⟨c1, c2⟩ := stop_view cut rfl fun b x m => (inside _ _ _ _ _ _ (fun i => full _) h (List.mem_append_left _ m)).2.1
    exact ⟨(safe _ _ _ _ _ (fun i => full _) h (stop_more c1 r)).imp id fun e => ⟨old, op, cd, hw, e⟩, c2⟩
/-! ## The assumptions can be met -/
/-- for each disk, partition and typed line of less than 1 MiB there is such a state, if nano's compiler takes the text and what it gives is not longer than 1 MiB -/
theorem handed_some (some_state : X86KState) (d : Nat → List UInt8) (p : Sandbox.Space) {cmd : Cmd} {words : List _root_.Text} {comp : CompiledA} (range : p.count < 2 ^ 32) (small : (spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) (made : compileNanoX86 (SrcC.mk text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (E : Env) (s : X86KState), Handed E comp d p cmd words s ∧ (s.code E.stop = none) ∧ Tight s comp.code.length := by
  obtain ⟨E, s, ⟨a, b⟩, r, l, pc, h, g, z, t⟩ := state_some some_state p.first (view d p) range small ends made short
  exact ⟨E, s, ⟨r, l, pc, h, g, a, b⟩, z, t⟩
/-- and each request that the code makes can be answered: with 0, and with anything else -/
theorem served_some {E : Env} {w : Sandbox.World} {p : Sandbox.Space} {s : X86KState} {a : Ask} (room : Room s) (rights : w.procs = [⟨[p], [p], false, false, false⟩]) (full : ∀ b, (w.disk b).length = 512) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64)
    (disk : E.disk = view w.disk p) (asks : Asks E (cpuOf s) a) (x : UInt64) : ∃ q s', request s = some q ∧ Served w s q s' ∧ (cpuOf s').reg 0 = x := by
  obtain ⟨q, e1, _, _, _, e5⟩ := serve_in (w := w) rights first count fits asks
  obtain ⟨s', A, r⟩ := after_some (o := []) room x asks fun b _ => by rw [disk]; exact full _
  refine ⟨q, s', e1, ⟨A.code, A.pc, A.does.regs, A.there, fun b hb => ?_, fun hb => ?_, fun z => ?_⟩, r⟩
  · rcases e5 with ⟨b', rfl, _⟩ | ⟨_, no⟩
    · exact (A.does.read b' rfl).1
    · exact absurd hb (no b)
  · rcases e5 with ⟨b', _, rfl, _⟩ | ⟨no, _⟩
    · exact absurd rfl (hb _)
    · exact A.does.other no
  · rcases e5 with ⟨b', rfl, rfl, sv⟩ | ⟨no, _⟩
    · rw [sv]; exact ((A.does.read b' rfl).2 z).trans (by rw [disk]; rfl)
    · cases asks with
      | read => exact absurd rfl (no _)
      | @write b _ r0 hb r7 r6 c =>
        unfold request at e1; rw [if_neg (by rw [r0]; decide), if_pos r0] at e1; cases e1
        have n7 : ((cpuOf s).reg 7).toNat = p.first + b := by rw [r7, first]; exact un _ (by omega)
        unfold Sandbox.serve; rw [show w.procs[0]? = some ⟨[p], [p], false, false, false⟩ by rw [rights]; rfl]; dsimp only; rw [n7, if_pos (may_in (by omega))]; trivial
      | flush r0 =>
        unfold request at e1; rw [if_neg (by rw [r0]; decide), if_neg (by rw [r0]; decide), if_pos r0] at e1; cases e1
        unfold Sandbox.serve; rw [show w.procs[0]? = some ⟨[p], [p], false, false, false⟩ by rw [rights]; rfl]; dsimp only; rw [if_neg (by simp)]; trivial
end Carry
