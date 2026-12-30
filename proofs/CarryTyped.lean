-- SPDX-License-Identifier: GPL-2.0-only
import CarryBegin
import NanoWanted
/-! # rounds.lean: from the typed words to the operation -/
namespace Files
/-! ## The nano program takes a line for a line -/
/-- the first byte of a line is no number of a round -/
theorem line_wanted {b : UInt8} {l : List UInt8} (h : 16 ≤ b.toNat) : Change.m (b :: l) = Wanted.wanted (b :: l) := by
  have g : 16 ≤ (Change.g (b :: l) 0).toNat := by
    have r0 : (rd (b :: l) 0).toNat = b.toNat := rfl
    have rs : ∀ p, (rd (b :: l) p).toNat < 256 := rd_small _
    have two : ∀ p, (Change.l2 (b :: l) p).toNat = (rd (b :: l) p).toNat + 256 * (rd (b :: l) (p + 1)).toNat := fun p => by
      have := rs p; have := rs (p + 1); unfold Change.l2; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have s := rs 0; have s1 := rs (0 + 1); have s2 := rs (0 + 2); have s3 := rs (0 + 2 + 1)
    unfold Change.g Change.l4; rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.mul_zero, two, two, r0]; simp only [UInt64.reduceToNat]; omega
  have k : ∀ i : UInt64, i.toNat < 16 → (Change.g (b :: l) 0 == i) = false := fun i hi => by rw [beq_eq_false_iff_ne]; rintro e; rw [e] at g; omega
  unfold Change.m; dsimp only
  rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 6 (by decide), show (Change.g (b :: l) 0 != 5) = true by rw [bne, k 5 (by decide)]; rfl]
  simp only [Bool.false_eq_true, if_false, if_true]
theorem Cmd.byte_big (c : Cmd) : 16 ≤ c.byte.toNat := by cases c <;> decide
/-! ## An operation that is meant can be done -/
theorem path_ok {f : Bool} {t : _root_.Text} {l : Path} (small : t.length + 2 < 2 ^ 20) (h : pathOf f t = .ok l) : l.length ≤ 255 ∧ l ≠ [] ∧ ∀ a ∈ l, a.length = 11 := by
  rw [pathOf_eq] at h
  cases e : path? f t with
  | none => rw [e] at h; cases h
  | some k =>
    rw [e] at h; dsimp only at h; split at h
    · cases h
    · cases h
      have A := Seg.all (0 :: (t ++ [0])) (by simp; omega)
      obtain ⟨_, _, B, b1⟩ := A.cons; obtain ⟨j, W, Z⟩ := B.append
      have := word_eq (by simp; omega) (by rw [b1]; simp) W Z f
      rw [e] at this; exact ⟨by omega, List.length_pos_iff.1 this.2.1, this.2.2.2.1⟩
theorem conv_len : ∀ l : List UInt8, (conv l).length = l.length | [] => rfl | _ :: l => by simp [conv, conv_len l]
theorem wanted_sent {old : List UInt8} {c : Cmd} {l : List _root_.Text} {op : Op} {n : Nat} (hl : ∀ w ∈ l, 0 ∉ w) (hx : (lineIn c.byte l).length < 2 ^ 20) (range : n < 2 ^ 32) (room : old.length ≤ 2097152) (h : wanted old c l = .ok op) :
    Sent n op ∧ op.data.length ≤ 2097152 ∧ (c = .cp → op.data = old ∧ op.code = 0) := by
  have len : ∀ w ∈ l, w.length + 2 < 2 ^ 20 := fun w m => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem m
    simp only [lineIn, List.length_cons, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_nil] at hx; omega
  have dat : ∀ a r, l = a :: r → (lineOf r).length ≤ 2097152 := fun a r e => by
    subst e; rw [← conv_line r fun w m => hl w (.tail _ m), conv_len]
    simp only [lineIn, List.length_cons, List.flatMap_cons, List.length_append] at hx; omega
  have mk : ∀ {p : Path} {o : Op}, (p.length ≤ 255 ∧ p ≠ [] ∧ ∀ a ∈ p, a.length = 11) → o.path = p → o.data.length ≤ 2097152 → (∀ p q, o ≠ .rename p q) → Sent n o := fun hp e d no => ⟨by rw [e]; exact hp.1, by rw [e]; exact hp.2.2, fun p q z => absurd z (no p q), by omega, range⟩
  cases l with
  | nil => cases c <;> cases h
  | cons a r =>
    have la := len a (by simp)
    cases c with
    | save | add =>
      simp only [wanted] at h; cases e : pathOf true a with
      | error => rw [e] at h; cases h
      | ok p => rw [e] at h; cases h; exact ⟨mk (path_ok la e) rfl (dat a r rfl) (by simp), dat a r rfl, by simp⟩
    | rm =>
      cases r with
      | cons => cases h
      | nil => simp only [wanted] at h; cases e : pathOf true a with
        | error => rw [e] at h; cases h
        | ok p => rw [e] at h; cases h; exact ⟨mk (path_ok la e) rfl (by simp [Op.data]) (by simp), by simp [Op.data], by simp⟩
    | touch =>
      cases r with
      | cons => cases h
      | nil => simp only [wanted] at h; cases e : pathOf true a with
        | error => rw [e] at h; cases h
        | ok p => rw [e] at h; cases h; exact ⟨mk (path_ok la e) rfl (by simp [Op.data]) (by simp), by simp [Op.data], by simp⟩
    | mkdir | rmdir =>
      cases r with
      | cons => cases h
      | nil => simp only [wanted] at h; cases e : pathOf false a with
        | error => rw [e] at h; cases h
        | ok p => rw [e] at h; cases h; exact ⟨mk (path_ok la e) rfl (by simp [Op.data]) (by simp), by simp [Op.data], by simp⟩
    | cp =>
      cases r with
      | nil => cases h
      | cons b r => cases r with
        | cons => cases h
        | nil => simp only [wanted] at h; cases e : pathOf true b with
          | error => rw [e] at h; cases h
          | ok p => rw [e] at h; cases h; exact ⟨mk (path_ok (len b (by simp)) e) rfl room (by simp), room, fun _ => ⟨rfl, rfl⟩⟩
    | mv =>
      cases r with
      | nil => cases h
      | cons b r => cases r with
        | cons => cases h
        | nil => simp only [wanted] at h; cases e : pathOf false a with
          | error => rw [e] at h; cases h
          | ok p => cases e' : pathOf false b with
            | error => rw [e, e'] at h; cases h
            | ok q =>
              rw [e, e'] at h; simp only [bind, Except.bind] at h; split at h
              · rename_i d; cases h; have P := path_ok la e; have Q := path_ok (len b (by simp)) e'
                refine ⟨⟨P.1, P.2.2, fun p' q' z => ?_, by simp [Op.data], range⟩, by simp [Op.data], by simp⟩
                cases z; refine ⟨d, Q.2.1, Q.2.2 _ ?_⟩
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast Q.2.1]; exact List.getLast_mem _
              · cases h
end Files
namespace Carry
open Code Base Asm Files
variable {E : Env} {n : Nat} {old : List UInt8} {cmd : Cmd} {words : List _root_.Text} {Good : List Order → Prop} {Q : World → Prop}
/-! ## The memory -/
/-- **what the first piece hands over** (`Fresh`, CarryStart.lean): the words with the number of the command at `INPUT`, their length in rsi; and at `V` the workspace, three addresses, and for `cp` the content of the first file, which is at `NEW` -/
structure Typed (E : Env) (n : Nat) (old : List UInt8) (cmd : Cmd) (words : List _root_.Text) (c : Cpu) : Prop where
  home : ∃ o, Home E old o c.mem
  count : E.count = n
  line : slice c.mem 2185232384 (lineIn cmd.byte words).length = lineIn cmd.byte words
  length : c.reg 6 = UInt64.ofNat (lineIn cmd.byte words).length
  small : (lineIn cmd.byte words).length < 2 ^ 20
  ends : ∀ w ∈ words, 0 ∉ w
theorem Home.op' {d o m} (h : Home E d o m) (o' : Nat) : Home E d o' (Base.write m 2196766824 (word (UInt64.ofNat o'))) := by
  have r := h.room
  have g : ∀ b x, ld8 m b = x → b + 8 ≤ 2196766824 → ld8 (Base.write m 2196766824 (word (UInt64.ofNat o'))) b = x := fun b x h s => by rw [← h]; exact ld_congr fun i i1 i2 => write_off _ _ _ _ (by rw [word_len]; omega)
  exact ⟨g _ _ h.first (by omega), g _ _ h.count (by omega), g _ _ h.long (by omega), g _ _ h.gate (by omega), g _ _ h.nano (by omega), g _ _ h.stop (by omega), by simp [ld_same], fun i hi => by rw [write_off _ _ _ _ (by rw [word_len]; omega)]; exact h.new i hi, h.room, h.all⟩
theorem Home.data' {d o m} (h : Home E d o m) (d' : List UInt8) (r : d'.length ≤ 2097152) : Home E d' o (Base.write (Base.write m 2196766736 (word (UInt64.ofNat d'.length))) 2188378112 d') := by
  have g : ∀ b x, ld8 m b = x → b + 8 ≤ 2196766736 ∨ 2196766744 ≤ b → 2190475264 ≤ b → ld8 (Base.write (Base.write m 2196766736 (word (UInt64.ofNat d'.length))) 2188378112 d') b = x := fun b x h s l => by
    rw [← h]; exact ld_congr fun i i1 i2 => by rw [write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  refine ⟨g _ _ h.first (by omega) (by omega), g _ _ h.count (by omega) (by omega), ?_, g _ _ h.gate (by omega) (by omega), g _ _ h.nano (by omega) (by omega), g _ _ h.stop (by omega) (by omega), g _ _ h.op (by omega) (by omega), fun i hi => ?_, r, h.all⟩
  · refine (ld_congr (m := Base.write m 2196766736 (word (UInt64.ofNat d'.length))) fun i i1 i2 => write_off _ _ _ _ (by omega)).trans ?_; simp [ld_same]
  · unfold Base.write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
/-! ## The code -/
def callCode : List Ins := [.num 3 Rounds.V, .num 7 Rounds.INPUT, .num 2 Rounds.WORK, .num 4 Rounds.TOP, .num 8 Rounds.OUTPUT, .adr 15 41, .ld 1 3 88, .jr 1]
def saidCode : List Ins := List.flatten [[.num 3 Rounds.V, .cmpi 7 2, .jcc atLeast Rounds.long, .num 5 Rounds.OUTPUT, .mov 14 5, .add 14 6, .ld 10 5 0, .mov 1 10], Code.low 10, [.shr 1 32, .mov 8 10, .cmpi 10 8, .jcc atLeast Rounds.ended]]
def namesCode : List Ins := [.lea 6 5 8, .num 7 Rounds.NAMES, .adr 15 42, .jmp Rounds.copy]
def whichCode : List Ins := [.num 8 0, .cmpi 10 7, .jcc equal Rounds.ended, .cmpi 10 6, .jcc unequal 43, .num 10 0, .jmp 44]
def newCode : List Ins := [.mov 1 14, .sub 1 6, .st 3 16 1, .num 7 Rounds.NEW, .adr 15 44, .jmp Rounds.copy]
def mayCode : List Ins := [.st 3 104 10, .num 2 5, .mov 0 2, .adr 15 45, .ld 1 3 80, .jr 1]
theorem at_47 : behind 47 = callCode ++ (behind 47).drop 8 := by decide +kernel
theorem at_41 : behind 41 = saidCode ++ (namesCode ++ (behind 41).drop 18) := by decide +kernel
theorem at_42 : behind 42 = whichCode ++ (behind 42).drop 7 := by decide +kernel
theorem at_43 : behind 43 = newCode ++ (behind 43).drop 6 := by decide +kernel
theorem at_44 : behind 44 = mayCode ++ (behind 44).drop 6 := by decide +kernel
theorem at_45 : behind 45 = [.num 8 15, .cmpi 0 0, .jcc unequal Rounds.ended, .lab Rounds.begin] ++ behind Rounds.begin := by decide +kernel
/-- the question before anything is written, and the operation -/
theorem may_ok {op : Op} {c : Cpu} {k o} (H : Home E op.data o c.mem) (h3 : c.reg 3 = 2196766720) (h10 : c.reg 10 = UInt64.ofNat op.code) (cn : E.count = n) (many : c.mem 2190475264 = UInt8.ofNat op.path.length) (names : slice c.mem 2190475265 op.names.length = op.names) (nl : op.names.length ≤ 2816)
    (g : Good [.flush]) (bad : ∀ w, Ended E w → w.cpu.reg 8 = 15 → w.log = [] → Q w) (go : ∀ c' : Cpu, Given E n op c'.mem → Leads E Good Q ⟨behind Rounds.begin, c', [.flush], false, k⟩) : Leads E Good Q ⟨behind 44, c, [], false, k⟩ := by
  have H' := H.op' op.code; have a := H'.gate
  have G : Given E n op (write c.mem 2196766824 (word (UInt64.ofNat op.code))) := ⟨H', cn, by rw [write_off _ _ _ _ (by omega)]; exact many, by rw [slice_other _ _ _ _ _ (by omega)]; exact names⟩
  rw [at_44]; apply does; unfold mayCode; steps [h3, h10, a]
  refine .ask (n := 45) (a := .flush) (by simp) (by simp) (by decide +kernel) (.flush (by simp)) g fun c' R => ?_
  have m := R.other (by simp); simp only at m
  have r3 : c'.reg 3 = 2196766720 := by rw [R.regs 3 (by decide)]; simpa using h3
  rw [at_45]; apply does; steps []
  refine ⟨fun z => ?_, fun z => ⟨by decide +kernel, ended_ok (data := op.data) (op := op.code) (by simp only; rw [m]; exact H') (by simpa using r3) fun w e r l _ => bad w e (by simpa using r) (by rw [l, if_neg z])⟩⟩
  simp only [z, reduceIte, decide_true, Bool.not_true, Ask.orders]; exact go _ (by simp only; rw [m]; exact G)
/-- **from the words to the operation**: it is the one that `wanted` says, or the end comes with the reason, and nothing was written -/
theorem typed_ok (P : Follows E.prog Change.m) {c : Cpu} {k : Nat} (T : Typed E n old cmd words c) (range : n < 2 ^ 32)
    (bad : ∀ w, Ended E w → (w.cpu.reg 8 = 8 ∨ (w.cpu.reg 8 = 15 ∧ ∃ op, wanted old cmd words = .ok op) ∨ ∃ u, wanted old cmd words = .error u ∧ w.cpu.reg 8 = UInt64.ofNat u.code) → w.log = [] → Q w)
    (g : ∀ op, wanted old cmd words = .ok op → Good [.flush]) (go : ∀ op c', wanted old cmd words = .ok op → Sent n op → Given E n op c'.mem → Leads E Good Q ⟨behind Rounds.begin, c', [.flush], false, k⟩) : Leads E Good Q ⟨behind 47, c, [], false, k + 1⟩ := by
  obtain ⟨o0, H⟩ := T.home; have a := H.nano; have h6 := T.length; have sm := T.small; have line := T.line
  rw [at_47]; apply does; unfold callCode; steps [a]
  refine .run (n := (lineIn cmd.byte words).length) (b := 41) (.inr rfl) (by simp) (by omega) (by simp; rfl) (by simpa using h6) (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp) fun c' R => ?_
  simp only [Rounds.INPUT, Rounds.OUTPUT] at R; rw [line] at R
  rw [at_41]; apply does; unfold saidCode
  cases hp : E.prog (lineIn cmd.byte words) with
  | none =>
    rw [hp] at R; obtain ⟨m, r7⟩ := R
    have big : (2 : UInt64) ≤ c'.reg 7 := by rcases r7 with r | r <;> rw [r] <;> decide
    steps [big]
    exact ⟨by decide +kernel, long_ok (data := old) (op := o0) (by simp only; rw [m]; exact H) (by simp) fun w e r l _ => bad w e (.inl r) l⟩
  | some out =>
    rw [hp] at R; obtain ⟨ol, m, r7, r6⟩ := R
    have small : ¬ (2 : UInt64) ≤ c'.reg 7 := by rw [r7]; split <;> decide
    have eo : out = outOf cmd (wanted old cmd words) := by rw [P _ _ hp, lineIn, line_wanted cmd.byte_big]; exact wanted_eq old cmd words T.ends T.small
    have H1 : Home E old o0 c'.mem := by rw [m]; exact H.write (.inl (by omega))
    -- how the output is made
    have shape : ∃ (r : Nat) (b d : List UInt8), out = Files.answer r b d ∧ r < 16 := by
      rw [eo]; cases wanted old cmd words with
      | error u => exact ⟨_, _, _, rfl, by cases u <;> decide⟩
      | ok op => cases cmd <;> refine ⟨_, _, _, rfl, ?_⟩ <;> first | decide | (have := code_lt op; omega)
    obtain ⟨r, b, d, e, r16⟩ := shape
    have ln : out.length = 8 + b.length + d.length := by rw [e]; simp [Files.answer, Files.num]; omega
    have part : ∀ i j, i + j ≤ out.length → slice c'.mem (2181038080 + i) j = (out.drop i).take j := fun i j h => by rw [m]; exact slice_part _ _ _ _ _ h
    have p8 : slice c'.mem 2181038080 8 = num 4 r ++ num 4 b.length := by
      have := part 0 8 (by omega); rw [this, e]; simp [Files.answer, Files.num]
    have w8 := ld_half c'.mem 2181038080 _ p8
    have v1 : nat4 (num 4 r ++ num 4 b.length) 0 = r := by simp [nat4, Files.num]; omega
    have v2 : nat4 (num 4 r ++ num 4 b.length) 4 = b.length := by simp [nat4, Files.num]; omega
    rw [v1, v2] at w8
    have e10 : ld8 c'.mem 2181038080 <<< 32 >>> 32 = UInt64.ofNat r := UInt64.toNat_inj.1 (by rw [w8.1, UInt64.toNat_ofNat']; omega)
    have e1 : ld8 c'.mem 2181038080 >>> 32 = UInt64.ofNat b.length := UInt64.toNat_inj.1 (by rw [w8.2, UInt64.toNat_ofNat']; omega)
    have ge : (8 : UInt64) ≤ UInt64.ofNat r ↔ 8 ≤ r := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
    have e14 : (2181038080 + c'.reg 6).toNat = 2181038080 + out.length := by rw [r6, UInt64.toNat_add]; simp; omega
    steps [small, e10, e1, ge]
    cases hw : wanted old cmd words with
    | error u =>
      rw [hw] at eo
      have ru : r = u.code := by
        have := congrArg (fun l => nat4 l 0) (e.symm.trans eo); have uc : u.code < 16 := by cases u <;> decide
        simp only [Files.answer, outOf, nat4, Files.num, List.cons_append] at this; simp at this; omega
      have big : 8 ≤ r := by rw [ru]; cases u <;> decide
      exact ⟨fun _ => ⟨by decide +kernel, ended_ok (data := old) (op := o0) (by exact H1) (by simp) fun w e r' l _ => bad w e (.inr (.inr ⟨u, hw, by rw [r', ← ru]; simp⟩)) l⟩, fun z => absurd z (by omega)⟩
    | ok op =>
      obtain ⟨s, dl, cp⟩ := wanted_sent T.ends T.small range H.room hw
      have nl := names_low s
      have facts : b = .ofNat op.path.length :: op.names ∧ ((r = 6 ∧ op.code = 0 ∧ op.data = old) ∨ (r < 6 ∧ r = op.code ∧ d = op.data)) := by
        have cl := code_lt op
        have inj : ∀ {r' b' d'}, r' < 16 → b'.length < 2 ^ 32 → Files.answer r b d = Files.answer r' b' d' → r = r' ∧ b = b' ∧ d = d' := by
          intro r' b' d' h1 h2 h
          have l1 := congrArg (fun l => nat4 l 0) h; have l2 := congrArg (fun l => nat4 l 4) h
          simp [Files.answer, nat4, Files.num] at l1 l2
          have rr : r = r' := by omega
          have bb : b.length = b'.length := by omega
          have h3 := congrArg (List.drop 8) h; simp only [Files.answer, Files.num, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero] at h3
          exact ⟨rr, List.append_inj h3 bb⟩
        have bl : (block op.path op.extra).length < 2 ^ 32 := by have : (block op.path op.extra).length = op.names.length + 1 := rfl
                                                                 omega
        have gen : out = Files.answer op.code (block op.path op.extra) op.data → _ := fun h => inj (by omega) bl (e.symm.trans h)
        rw [hw] at eo
        by_cases y : cmd = .cp
        · subst y; obtain ⟨a1, a2, _⟩ := inj (r' := 6) (by decide) bl (e.symm.trans eo); exact ⟨a2, .inl ⟨a1, (cp rfl).2, (cp rfl).1⟩⟩
        · have : out = Files.answer op.code (block op.path op.extra) op.data := by rw [eo]; cases cmd <;> first | rfl | exact absurd rfl y
          obtain ⟨a1, a2, a3⟩ := gen this; exact ⟨a2, .inr ⟨by omega, a1, a3⟩⟩
      obtain ⟨eb, kind⟩ := facts
      have bl : b.length = op.names.length + 1 := by rw [eb]; rfl
      refine ⟨fun z => absurd z (by omega), fun _ => ?_⟩
      apply does; unfold namesCode; steps []
      refine ⟨by decide +kernel, copy_both (n := b.length) (x := 2181038088) (y := 2190475264) (L := 42) (by simp) (by decide +kernel) (by simp) (by simp) (by simp; omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) fun c2 like m2 _ r6' => ?_⟩
      simp only at m2
      have pb : slice c'.mem 2181038088 b.length = b := by rw [show 2181038088 = 2181038080 + 8 from rfl, part 8 _ (by omega), e]; simp [Files.answer, Files.num]
      have pd : slice c'.mem (2181038088 + b.length) d.length = d := by
        rw [show 2181038088 + b.length = 2181038080 + (8 + b.length) by omega, part _ _ (by omega), e]
        rw [show Files.answer r b d = (num 4 r ++ num 4 b.length ++ b) ++ d from rfl, List.drop_left' (by simp [Files.num]; omega)]; simp
      rw [pb] at m2
      have r3 : c2.reg 3 = 2196766720 := by rw [like 3 (by decide) (by decide) (by decide) (by decide)]; simp
      have r10 : c2.reg 10 = UInt64.ofNat r := by rw [like 10 (by decide) (by decide) (by decide) (by decide)]; simp
      have r14 : (c2.reg 14).toNat = 2181038080 + out.length := by rw [like 14 (by decide) (by decide) (by decide) (by decide)]; simpa using e14
      have ne : ∀ i : Nat, i < 16 → (UInt64.ofNat r = UInt64.ofNat i ↔ r = i) := fun i hi => by rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega
      have n7 : ¬ UInt64.ofNat r = 7 := fun z => by have := (ne 7 (by decide)).1 z; omega
      have H2 : Home E old o0 c2.mem := by rw [m2]; exact H1.write (.inr (.inl ⟨by omega, by omega⟩))
      have mb : slice c2.mem 2190475264 (op.names.length + 1) = .ofNat op.path.length :: op.names := by rw [m2, ← bl, slice_write, eb]
      have many : c2.mem 2190475264 = UInt8.ofNat op.path.length := by have := congrArg (List.getD · 0 0) mb; simpa [slice, List.range_succ_eq_map] using this
      have names : slice c2.mem 2190475265 op.names.length = op.names := by
        have := slice_drop c2.mem 2190475264 (op.names.length + 1) 1 (by omega); rw [mb] at this; simpa using this.symm
      have cd := code_lt op
      have may : ∀ {c3 : Cpu} {o'}, Home E op.data o' c3.mem → c3.reg 3 = 2196766720 → c3.reg 10 = UInt64.ofNat op.code → (∀ i, 2190475264 ≤ i → i < 2196766720 → c3.mem i = c2.mem i) → Leads E Good Q ⟨behind 44, c3, [], false, k⟩ := fun H3 g3 g10 e3 =>
        may_ok H3 g3 g10 T.count ((e3 _ (by omega) (by omega)).trans many) ((slice_congr fun i _ _ => e3 i (by omega) (by omega)).trans names) nl (g op hw) (fun w e r l => bad w e (.inr (.inl ⟨r, op, hw⟩)) l) fun c' G => go op c' hw s G
      rw [at_42]; apply does; unfold whichCode; steps [r10, n7]
      rcases kind with ⟨k6, k0, ko⟩ | ⟨k6, kc, kd⟩
      · have y6 : UInt64.ofNat r = 6 := (ne 6 (by decide)).2 k6
        refine ⟨fun _ => ⟨by decide +kernel, may (o' := o0) (by rw [ko]; exact H2) (by simpa using r3) (by simp [k0]) fun _ _ _ => rfl⟩, fun z => absurd y6 z⟩
      · have n6 : ¬ UInt64.ofNat r = 6 := fun z => by have := (ne 6 (by decide)).1 z; omega
        refine ⟨fun z => absurd z n6, fun _ => ⟨by decide +kernel, ?_⟩⟩
        have e1 : (c2.reg 14 - c2.reg 6).toNat = op.data.length := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), ← kd]; omega
        have e2 : c2.reg 14 - c2.reg 6 = UInt64.ofNat op.data.length := UInt64.toNat_inj.1 (by rw [e1, UInt64.toNat_ofNat']; omega)
        rw [at_43]; apply does; unfold newCode; steps [r3]
        refine ⟨by decide +kernel, copy_ok (n := op.data.length) (x := 2181038088 + b.length) (y := 2188378112) (L := 44) (by simp) (by decide +kernel) (by simpa using r6') (by simp) (by simpa using e1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) fun c3 like' m3 _ => ?_⟩
        simp only at m3
        have ds : slice (Base.write c2.mem 2196766736 (word (c2.reg 14 - c2.reg 6))) (2181038088 + b.length) op.data.length = op.data := by
          rw [slice_other _ _ _ _ _ (by rw [word_len]; omega), m2, slice_other _ _ _ _ _ (by omega), ← kd]; exact pd
        rw [ds, e2] at m3
        refine may (o' := o0) (by rw [m3]; exact H2.data' _ dl) (by rw [like' 3 (by decide) (by decide) (by decide) (by decide)]; simpa using r3) (by rw [like' 10 (by decide) (by decide) (by decide) (by decide)]; simpa [kc] using r10) fun i i1 i2 => ?_
        rw [m3, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
/-! ## All of it -/
/-- a run behind the orders `pre`, which change nothing on the disk -/
theorem Leads.after {Good' : List Order → Prop} {Q' : World → Prop} {pre : List Order} (hd : ∀ l, done E.disk (pre ++ l) = done E.disk l) (hg : ∀ l, Good l → Good' (pre ++ l)) (hq : ∀ w : World, Q w → Q' { w with log := pre ++ w.log }) {w : World} (L : Leads E Good Q w) :
    Leads E Good' Q' { w with log := pre ++ w.log } := by
  induction L with
  | here q => exact .here (hq _ q)
  | through e _ ih => exact .through e ih
  | goes e p _ ih => exact .goes e p ih
  | far e _ ih => exact .far e ih
  | back e p _ ih => exact .back e p ih
  | ask e1 e2 p a g _ ih =>
    refine .ask e1 e2 p a (by rw [List.append_assoc]; exact hg _ g) fun c' R => ?_
    have := ih c' ⟨R.regs, fun b hb => by rw [← hd]; exact R.read b hb, R.other⟩
    simp only [List.append_assoc]; split
    · rename_i z; simp only [z, if_true] at this ⊢; exact this
    · rename_i z; simp only [z, if_false] at this ⊢; exact this
  | last e => exact .last e
  | run b e a1 a2 a3 a4 a5 a6 a7 _ ih => exact .run b e a1 a2 a3 a4 a5 a6 a7 ih
/-- the orders of the operation that is meant -/
def Meant (E : Env) (n : Nat) (old : List UInt8) (cmd : Cmd) (words : List _root_.Text) (os : List Order) : Prop := ∃ op, wanted old cmd words = .ok op ∧ change n E.disk op = .ok os
/-- what may have been asked for until now: nothing; or a flush and then a beginning of these orders -/
def Early (T : List Order → Prop) (l : List Order) : Prop := l = [] ∨ ∃ l', l = .flush :: l' ∧ Fine T l'
/-- **The machine code does what is typed.** It begins with the typed words where the first piece has put them (`Typed`), on a workspace with the blocks `E.disk`. Whatever the system answers, and however many runs of the nano program are looked at:
- it asks for no write if the words are unclear; else for a flush, and then for the orders of `change` for the operation that `wanted` says, in their order;
- if it ends with 0, the words mean an operation, and all of its orders are done; if with 1 to 6, nothing was written; if the words are unclear, it ends with the reason, or with 8 (too long for the nano program). -/
theorem typed (hD : Full E.disk) (P : Follows E.prog Change.m) (range : n < 2 ^ 32) {c : Cpu} (T : Typed E n old cmd words c) (k : Nat) :
    Leads E (Early (Meant E n old cmd words)) (fun w => Ended E w ∧ (w.cpu.reg 8 = 0 → ∃ os, w.log = .flush :: os ∧ Meant E n old cmd words os) ∧ (w.cpu.reg 8 ≠ 0 → (w.cpu.reg 8).toNat ≤ 6 → w.log = [.flush]) ∧
      ∀ u, wanted old cmd words = .error u → w.log = [] ∧ (w.cpu.reg 8 = UInt64.ofNat u.code ∨ w.cpu.reg 8 = 8)) ⟨behind 47, c, [], false, k⟩ := by
  cases k with
  | zero =>
    obtain ⟨o0, H⟩ := T.home; have a := H.nano
    rw [at_47]; apply does; unfold callCode; steps [a]
    exact .last (by simp)
  | succ k =>
    refine typed_ok P T range (fun w e r l => ⟨e, fun z => ?_, fun _ z => ?_, fun u hu => ⟨l, ?_⟩⟩) (fun op _ => .inr ⟨[], rfl, .inl rfl⟩) fun op c' hw s G => ?_
    · exfalso; rcases r with r | ⟨r, _⟩ | ⟨u, _, r⟩ <;> rw [r] at z
      · cases z
      · cases z
      · cases u <;> cases z
    · exfalso; rcases r with r | ⟨r, _⟩ | ⟨u, _, r⟩ <;> rw [r] at z
      · revert z; decide
      · revert z; decide
      · cases u <;> revert z <;> decide
    · rcases r with r | ⟨_, op, h⟩ | ⟨u', h, r⟩
      · exact .inr r
      · rw [hu] at h; cases h
      · rw [hu] at h; cases h; exact .inl r
    · have g : ∀ l, Fine (fun os => change n E.disk op = .ok os) l → Fine (Meant E n old cmd words) l := fun l h => h.imp id fun ⟨os, a, b⟩ => ⟨os, ⟨op, hw, a⟩, b⟩
      refine (carried hD s P G k).after (pre := [.flush]) (Q' := _) (fun l => rfl) (fun l h => .inr ⟨l, rfl, g l h⟩) fun w ⟨e, a, b, _⟩ => ⟨e, fun z => ⟨_, rfl, op, hw, a z⟩, fun z y => by rw [b z y]; rfl, fun u hu => by rw [hw] at hu; cases hu⟩
/-- there is such a beginning, for each line of less than 1 MiB -/
theorem typed_some (E : Env) (old : List UInt8) (cmd : Cmd) (words : List _root_.Text) (few : E.count < 2 ^ 63) (room : old.length ≤ 2097152) (small : (lineIn cmd.byte words).length < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) : ∃ c, Typed E E.count old cmd words c := by
  let m0 : Mem := write (write (fun _ => 0) 2188378112 old) 2185232384 (lineIn cmd.byte words)
  let m2 := write (write (write (write m0 2196766720 (word (UInt64.ofNat E.first))) 2196766728 (word (UInt64.ofNat E.count))) 2196766736 (word (UInt64.ofNat old.length))) 2196766800 (word E.gate)
  let m3 := write (write (write m2 2196766808 (word E.nano)) 2196766816 (word E.stop)) 2196766824 (word (UInt64.ofNat 0))
  have low : ∀ i, i < 2196766720 → m3 i = m0 i := fun i hi => by
    simp only [m3, m2]; repeat rw [write_off _ _ _ _ (by rw [word_len]; omega)]
  refine ⟨⟨fun _ => UInt64.ofNat (lineIn cmd.byte words).length, none, m3⟩, ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, room, few⟩, rfl, ?_, rfl, small, ends⟩
  iterate 7 simp only [m3, m2]; simp [ld_same, ld_other']
  · simp only; rw [low _ (by omega)]; simp only [m0]; rw [write_off _ _ _ _ (by omega)]; unfold Base.write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only; rw [slice_congr fun i _ _ => low i (by omega)]; exact slice_write ..
end Carry
