/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Two parts of `Simulates` (Real.lean): a driver call, and an instruction in Machine mode from a
state of today's machine whose needs are known (`Ready`). NOT here: a step of the program, and that
the needs are known at every reachable state. -/
import Clock.Real
import Clock.Words
import Link.Machine

namespace ClockReal
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)
open ClockSteps (Agree Ready)
open Proven (xregs)

theorem rel_agree {I x y} (r : Rel I x y) : Agree (.x6 :: loose) y.s x.s :=
  ⟨⟨fun q h => by
      simp only [List.mem_cons, not_or] at h
      exact r.regs q h.2 h.1, fun q => r.there q⟩, r.mem, r.rest⟩

/-- where t1 is the same, the loose registers are enough -/
theorem rel_agree_t1 {I x y} (r : Rel I x y) (t1 : x.s.regs.get? .x6 = y.s.regs.get? .x6) :
    Agree loose y.s x.s :=
  ⟨⟨fun q h => by
      by_cases e : q = .x6
      · subst e; exact t1
      · exact r.regs q h e, fun q => r.there q⟩, r.mem, r.rest⟩

theorem loose_sub : loose ⊆ ClockSteps.loose := by
  intro r h
  simp only [loose, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- the tick before a real step keeps the agreement -/
theorem agree_tick {E s t} (a : Agree E s t) (sub : loose ⊆ E) (x y z : BitVec 64) :
    Agree E s (clocked t x y z) := by
  refine ⟨⟨fun r h => ?_, fun r c => ?_⟩, a.mem, a.rest⟩
  · have ne : ∀ q : Register, q ∈ loose → q ≠ r := fun q m e => h (e ▸ sub m)
    show (((t.regs.insert .mtime x).insert .mcycle y).insert .mip z).get? r = _
    rw [get_put _ _ _ _ (ne .mip (by decide)), get_put _ _ _ _ (ne .mcycle (by decide)),
      get_put _ _ _ _ (ne .mtime (by decide))]
    exact a.regs.same r h
  · show (((t.regs.insert .mtime x).insert .mcycle y).insert .mip z).contains r = true
    simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true]
    exact .inr (.inr (.inr (a.regs.there r c)))

/-- what today's machine must know at `s` to follow a real instruction -/
structure Knows (E E' : List Register) (s : St) : Prop where
  known : ∃ pc_ w i m, s.regs.get? .PC = some pc_ ∧ Mach s m ∧ Code s pc_ w ∧
    (∀ u, Mach u m → ext_decode w u = .ok i u) ∧ is_lpad_instruction i = false ∧
    Ready E (next s pc_) m i E'

/-- a Machine-mode instruction of the real machine is one of today's, and the two results agree -/
theorem cpu_machine {E E' s t t' a b c} (k : Knows E E' s) (sub : E ⊆ ClockSteps.loose)
    (l : loose ⊆ E) (ag : Agree E s t) (real : StepTo (clocked t a b c) t') :
    ∃ s', StepTo s s' ∧ Agree E' s' t' ∧ E' ⊆ ClockSteps.loose := by
  obtain ⟨pc_, w, i, m, here, mach, code, decode, plain, ready⟩ := k.known
  have ag' := agree_tick ag l a b c
  obtain ⟨s', u, one, two, after, sub'⟩ := ClockSteps.ready_step decode ready ag' sub mach code here plain
    mach.minstret
  have e : u = t' := by
    obtain ⟨n, w', b', h⟩ := real
    rw [Link.step_args _ (ag'.mach sub mach), two] at h
    injection h
  subst e
  exact ⟨s', ⟨0, false, _, one⟩, after, sub'⟩

/-! ## the drivers -/

/-- the registers that a call may leave different from the state before it -/
def moved : List Register := xregs ++ [.PC, .nextPC, .minstret, .minstret_increment]

def put1 (from_ : St) (m : Proven.Regs) (r : Register) : Proven.Regs :=
  match from_.regs.get? r with
  | some v => m.insert r v
  | none => m

/-- today's state after a call: its own registers, but `moved` and memory as the real call left them -/
def after (s t' : St) : St := { t' with regs := moved.foldl (put1 t') s.regs }

theorem get_put1 (t : St) (m : Proven.Regs) (q r : Register) :
    (put1 t m q).get? r = if q = r then (t.regs.get? r).or (m.get? r) else m.get? r := by
  unfold put1
  by_cases e : q = r
  · subst e
    rw [if_pos rfl]
    split
    · next v h => rw [h]; simp [Std.ExtDHashMap.get?_insert]
    · next h => rw [h]; rfl
  · rw [if_neg e]
    split
    · exact get_put _ _ _ _ e
    · rfl

theorem get_fold (t : St) (r : Register) : ∀ (l : List Register) (m : Proven.Regs),
    (l.foldl (put1 t) m).get? r = if r ∈ l then (t.regs.get? r).or (m.get? r) else m.get? r
  | [], _ => by simp
  | q :: l, m => by
    rw [List.foldl_cons, get_fold t r l, get_put1]
    by_cases e : q = r
    · subst e
      simp only [List.mem_cons, true_or, if_true]
      split <;> cases t.regs.get? q <;> rfl
    · have e' : r ≠ q := fun h => e h.symm
      simp [e, e']

theorem get_after (s t' : St) (r : Register) : (after s t').regs.get? r =
    if r ∈ moved then (t'.regs.get? r).or (s.regs.get? r) else s.regs.get? r := get_fold t' r moved s.regs

theorem contains_after (s t' : St) (r : Register) :
    (after s t').regs.contains r = (decide (r ∈ moved) && t'.regs.contains r || s.regs.contains r) := by
  rw [Std.ExtDHashMap.contains_eq_isSome_get?, Std.ExtDHashMap.contains_eq_isSome_get?,
    Std.ExtDHashMap.contains_eq_isSome_get?, get_after]
  by_cases h : r ∈ moved
  · rw [if_pos h]
    cases t'.regs.get? r <;> simp [h]
  · rw [if_neg h]
    simp [h]

/-- the x registers of `after` are those of the real result, where that has them all -/
theorem after_reg (s t' : St) (has : ∀ r ∈ xregs, t'.regs.contains r = true) (j : Fin 32) :
    reg (after s t') j = reg t' j := by
  have g : ∀ r ∈ xregs, (after s t').regs.get? r = t'.regs.get? r := fun r h => by
    rw [get_after, if_pos (show r ∈ moved from List.mem_append_left _ h)]
    have c := has r h
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 c
    rw [e]; rfl
  obtain ⟨j, hj⟩ := j
  match j, hj with
  | 0, _ => rfl
  | 1, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x1 (by decide))
  | 2, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x2 (by decide))
  | 3, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x3 (by decide))
  | 4, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x4 (by decide))
  | 5, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x5 (by decide))
  | 6, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x6 (by decide))
  | 7, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x7 (by decide))
  | 8, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x8 (by decide))
  | 9, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x9 (by decide))
  | 10, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x10 (by decide))
  | 11, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x11 (by decide))
  | 12, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x12 (by decide))
  | 13, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x13 (by decide))
  | 14, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x14 (by decide))
  | 15, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x15 (by decide))
  | 16, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x16 (by decide))
  | 17, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x17 (by decide))
  | 18, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x18 (by decide))
  | 19, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x19 (by decide))
  | 20, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x20 (by decide))
  | 21, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x21 (by decide))
  | 22, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x22 (by decide))
  | 23, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x23 (by decide))
  | 24, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x24 (by decide))
  | 25, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x25 (by decide))
  | 26, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x26 (by decide))
  | 27, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x27 (by decide))
  | 28, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x28 (by decide))
  | 29, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x29 (by decide))
  | 30, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x30 (by decide))
  | 31, _ => exact congrArg (fun o : Option (BitVec 64) => o.getD 0) (g .x31 (by decide))
  | n + 32, h => exact absurd h (by omega)

/-- what is known of a call from both kinds of contract: to follow it today's machine takes `after` -/
structure Follows (x y x' : Mc) : Prop where
  csr : Kept x.s x'.s
  there : ∀ r, x.s.regs.contains r = true → x'.s.regs.contains r = true
  t1 : x.s.regs.get? .x6 = y.s.regs.get? .x6
  xs : ∀ r ∈ xregs, y.s.regs.contains r = true

def next_ (y x' : Mc) : Mc := { x' with s := after y.s x'.s }

section
variable {I : Image} {x y x' : Mc} (r : Rel I x y) (f : Follows x y x')
include r f

theorem has_x : ∀ q ∈ xregs, x'.s.regs.contains q = true :=
  fun q h => f.there q (r.there q (f.xs q h))

theorem args (j : Fin 32) : reg y.s j = reg x.s j :=
  ((rel_agree_t1 r f.t1).x loose_sub j (.inr (by decide))).symm

theorem kept_exact (q : Register) (h1 : q ∉ xregs) (h2 : q ≠ .PC) (h3 : q ≠ .nextPC)
    (h4 : q ≠ .minstret) (h5 : q ≠ .minstret_increment) :
    (after y.s x'.s).regs.get? q = y.s.regs.get? q := by
  rw [get_after, if_neg]
  simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem there_exact (q : Register) (h : y.s.regs.contains q = true) :
    (after y.s x'.s).regs.contains q = true := by
  rw [contains_after, h, Bool.or_true]

theorem moved_same (q : Register) (h : q ∈ moved) (c : x'.s.regs.contains q = true) :
    (after y.s x'.s).regs.get? q = x'.s.regs.get? q := by
  rw [get_after, if_pos h]
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 c
  rw [e]; rfl

/-- the two results are related again, t1 the same -/
theorem rel_next (kept : ∀ q ∈ moved, y.s.regs.contains q = true)
    (disk : x'.disk = x'.disk) : Rel I x' (next_ y x') ∧
      x'.s.regs.get? .x6 = (next_ y x').s.regs.get? .x6 := by
  have has : ∀ q ∈ moved, x'.s.regs.contains q = true := fun q h => f.there q (r.there q (kept q h))
  have same : ∀ q, q ∉ loose → x'.s.regs.get? q = (after y.s x'.s).regs.get? q := fun q h => by
    by_cases m : q ∈ moved
    · exact (moved_same r f q m (has q m)).symm
    have m' := m
    simp only [moved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at m'
    obtain ⟨h1, h2, h3, h4, h5⟩ := m'
    have t : q ∉ timed := fun k => h (by
      simp only [timed, loose, List.mem_cons, List.not_mem_nil, or_false] at k ⊢
      rcases k with k | k | k <;> simp [k])
    have ne : q ≠ .x6 := fun e => h1 (e ▸ by decide)
    rw [kept_exact r f q h1 h2 h3 h4 h5, f.csr q h1 h2 h3 h4 h5 t, r.regs q h ne]
  have t1 : x'.s.regs.get? .x6 = (after y.s x'.s).regs.get? .x6 := same .x6 (by decide)
  refine ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun q h _ => same q h, .inl t1, fun q c => ?_⟩, t1⟩
  change (after y.s x'.s).regs.contains q = true at c
  rw [contains_after, Bool.or_eq_true, Bool.and_eq_true] at c
  rcases c with c | c
  · exact c.2
  · exact f.there q (r.there q c)
end

/-! ## each contract of the real call gives today's contract of `next_` -/

section
variable {I : Image} {x y x' : Mc} (r : Rel I x y) (kept : ∀ q ∈ moved, y.s.regs.contains q = true)
  (t1 : x.s.regs.get? .x6 = y.s.regs.get? .x6)
include r kept t1

theorem follows (csr : Kept x.s x'.s) (there : ∀ q, x.s.regs.contains q = true → x'.s.regs.contains q = true) :
    Follows x y x' := ⟨csr, there, t1, fun q h => kept q (List.mem_append_left _ h)⟩

theorem reg_after (f : Follows x y x') (j : Fin 32) : reg (after y.s x'.s) j = reg x'.s j :=
  after_reg y.s x'.s (has_x r f) j

theorem pc_after (f : Follows x y x') : pc (after y.s x'.s) = pc x'.s :=
  moved_same r f .PC (by decide) (f.there _ (r.there _ (kept _ (by decide))))

theorem bytes_after (b : ∀ a : Nat, (x.s.mem[a]?).isSome = true → (x'.s.mem[a]?).isSome = true)
    (a : Nat) (h : (y.s.mem[a]?).isSome = true) : ((after y.s x'.s).mem[a]?).isSome = true :=
  b a (by rw [r.mem]; exact h)

theorem same_after {areas} (h : SameOutside x.s x'.s areas) : SameOutside y.s (after y.s x'.s) areas :=
  fun a out => by rw [← r.mem]; exact h a out

theorem init_follows {blocks : UInt64} (d : InitDoes2 I blocks x x') :
    InitDoes I blocks y (next_ y x') ∧ Rel I x' (next_ y x') ∧
      x'.s.regs.get? .x6 = (next_ y x').s.regs.get? .x6 := by
  have f : Follows x y x' := follows r kept t1 d.csr d.there
  refine ⟨?_, rel_next r f kept rfl⟩
  have ra := reg_after r kept t1 f
  exact
    { ret := fun j h => (ra j).trans ((d.ret j h).trans (args r f j).symm)
      back := (pc_after r kept t1 f).trans (d.back.trans (congrArg some (args r f 1).symm))
      csr := kept_exact r f
      there := there_exact r f
      bytes := bytes_after r kept t1 d.bytes
      blocks := (congrArg BitVec.toNat (ra 27)).trans d.blocks
      mem := same_after r kept t1 d.mem
      rest := ⟨d.rest.1.trans r.disk, d.rest.2.1.trans r.out, d.rest.2.2.trans r.round⟩ }

theorem returns_follows (f : Follows x y x') (d : Returns2 x.s x'.s) : Returns y.s (after y.s x'.s) :=
  { back := (pc_after r kept t1 f).trans (d.back.trans (congrArg some (args r f 1).symm))
    saved := fun j h => (reg_after r kept t1 f j).trans ((d.saved j h).trans (args r f j).symm)
    csr := kept_exact r f
    there := there_exact r f
    bytes := bytes_after r kept t1 d.bytes }

/-- `io` of the real machine; where nothing is assumed of a call today's machine assumes nothing -/
theorem io_follows {v : Driver} {blocks : UInt64} (d : IoDoes2 I v blocks x x') (asked : Asked blocks x)
    : IoDoes I v blocks y (next_ y x') ∧ Rel I x' (next_ y x') ∧
      x'.s.regs.get? .x6 = (next_ y x').s.regs.get? .x6 := by
  have g := d asked
  have f : Follows x y x' := follows r kept t1 g.ret.csr g.ret.there
  refine ⟨fun _ => ?_, rel_next r f kept rfl⟩
  have ra := reg_after r kept t1 f
  have a10 := args r f 10
  have a11 := args r f 11
  have holds : ∀ (n : Nat) (l : List UInt8), Holds x.s n l → Holds y.s n l := fun n l h i hi => by
    rw [← r.mem]; exact h i hi
  have holds' : ∀ (n : Nat) (l : List UInt8), Holds y.s n l → Holds x.s n l := fun n l h i hi => by
    rw [r.mem]; exact h i hi
  exact
    { ret := returns_follows r kept t1 f g.ret
      read := fun z => by
        obtain ⟨dk, same, m⟩ := g.read (a10.symm.trans z)
        refine ⟨dk.trans r.disk, same_after r kept t1 same, ?_⟩
        show match v.read (y.round - 1) y.disk (reg y.s 11).toNat.toUInt64 with
          | some b => reg (after y.s x'.s) 10 = 0 ∧ Holds (after y.s x'.s) I.blockbuf.toNat b.toList
          | none => reg (after y.s x'.s) 10 ≠ 0
        rw [← r.round, ← r.disk, a11, ra 10]
        exact m
      write := fun z => by
        obtain ⟨same, w⟩ := g.write (fun e => z (a10.trans e))
        refine ⟨same_after r kept t1 same, fun b h => ?_⟩
        have := w b (holds' _ _ h)
        show (next_ y x').disk = (v.write (y.round - 1) y.disk (reg y.s 11).toNat.toUInt64 b).1 ∧
          (reg (after y.s x'.s) 10 = 0 ↔ (v.write (y.round - 1) y.disk (reg y.s 11).toNat.toUInt64 b).2 = true)
        rw [← r.round, ← r.disk, a11, ra 10]
        exact this
      rest := ⟨g.rest.1.trans r.out, g.rest.2.trans r.round⟩ }

theorem put_follows (d : PutDoes2 x x') : PutDoes y (next_ y x') ∧ Rel I x' (next_ y x') ∧
    x'.s.regs.get? .x6 = (next_ y x').s.regs.get? .x6 := by
  have f : Follows x y x' := follows r kept t1 d.ret.csr d.ret.there
  refine ⟨?_, rel_next r f kept rfl⟩
  exact
    { ret := returns_follows r kept t1 f d.ret
      mem := by
        show x'.s.mem = y.s.mem
        rw [d.mem, r.mem]
      out := by
        obtain ⟨l, len, h, o⟩ := d.out
        refine ⟨l, ?_, fun i hi => ?_, o.trans (by rw [r.out])⟩
        · rw [args r f 11]; exact len
        · rw [args r f 10, ← r.mem]; exact h i hi
      rest := ⟨d.rest.1.trans r.disk, d.rest.2.trans r.round⟩ }
end

#print axioms cpu_machine
#print axioms init_follows
#print axioms io_follows
#print axioms put_follows

end ClockReal
