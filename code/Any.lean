-- SPDX-License-Identifier: GPL-2.0-only
import Rep
import Blind
/-! # Any instruction, not only those that somebody has modelled
Kraken knows no division, no x87, no `lock`. A process can run all of that. So here the processor in ring 3 is not Kraken's: it is ANY function `P`, and **`Keeps` is all that is assumed of it**. What an instruction computes is not asked.
`kraken_keeps`: Kraken's instructions satisfy `Keeps`, all of them, and also one with `rep` that is left half done; that is proved. For all others `Keeps` is what the manuals promise (Intel SDM 3A, 4.6 and 6: an access that the page tables forbid is not made, but is a fault). -/
set_option autoImplicit false
namespace Box.X64
/-- **a processor in ring 3**: `U` is all that a program can keep in it: registers, flags, the next instruction, x87, and what else there is. `X` is all that comes from outside: the time, random numbers, the kind of the processor.
One instruction: from what the page tables allow, from what comes from outside, from the state and from the bytes that the program can read, to the new state and the new bytes; `none`: it does not go on. So by its type it knows nothing else. An instruction that faults half way is one that changes a few bytes and then stands where it stood -/
def Processor (U X : Type _) := (allows : Way → Nat → Prop) → X → U → DataMem → Option (U × DataMem)
/-- **what is assumed of it**: a byte changes only if the page tables allow the program to write there -/
def Keeps {U X : Type _} (P : Processor U X) : Prop := ∀ (allows : Way → Nat → Prop) (x : X) (u u' : U) (m m' : DataMem), P allows x u m = some (u', m') → ∀ (a : BitVec 64), ¬ allows .write a.toNat → m'[a]? = m[a]?
/-- the machine around it: its state, and real memory, in which the page tables lie, too -/
structure Around (U : Type _) where
  user : U
  real : Nat → UInt8
variable {U X : Type _}
/-- one instruction: the program sees through the page tables at `cr3`, and what it has written goes where they say -/
noncomputable def one' (P : Processor U X) (cr3 : Nat) (x : X) (s : Around U) : Option (Around U) := (P (may s.real cr3) x s.user (view s.real cr3)).map fun r => ⟨r.1, back s.real cr3 r.2⟩
/-- `n` instructions, all of them -/
noncomputable def many (P : Processor U X) (cr3 : Nat) (x : Nat → X) : Nat → Around U → Option (Around U)
  | 0, s => some s
  | n + 1, s => (one' P cr3 (x n) s).bind (many P cr3 x n)
section
variable {p : Places} (hp : Room p) (g : p.Good) {P : Processor U X} (k : Keeps P)
include hp g k
/-- what lies outside of the areas to write stays -/
theorem one_safe {x : X} {s t : Around U} (hl : Loaded p s.real) (h : one' P p.tables x s = some t) (q : Nat) (hq : ¬ Writable p q) : t.real q = s.real q := by
  obtain ⟨⟨u', d⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have same := k _ _ _ _ _ _ h1
  show back s.real p.tables d q = s.real q
  by_cases e : ∃ b : UInt8, ∃ a < 2 ^ 64, ∃ y, translate s.real p.tables a = some y ∧ y.user = true ∧ y.place = q ∧ d[BitVec.ofNat 64 a]? = some b
  · obtain ⟨b, a, ha, y, ty, u, e, hb⟩ := e
    -- the program sees this byte, but may not write it
    have no : ¬ may s.real p.tables .write (BitVec.ofNat 64 a).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; rintro ⟨z, tz, _, w⟩; cases ty.symm.trans tz
      have al : allowed p a = some y := by rw [← box_tables p hp g _ hl a ha]; exact ty
      unfold Writable at hq; rcases place_eq p a y al u with r | r | r | r
      · exact absurd (r.2.2.symm.trans w) (by decide)
      · exact absurd (r.2.2.symm.trans w) (by decide)
      · omega
      · omega
    have sees := same _ no
    rw [hb, view_get, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, ty] at sees; simp only [u, if_true] at sees
    rw [← e, back_keeps hp g hl d a ha y ty u b hb]; exact Option.some.inj sees
  · unfold back; rw [dif_neg e]
theorem one_loaded {x : X} {s t : Around U} (hl : Loaded p s.real) (h : one' P p.tables x s = some t) : Loaded p t.real := fun i hi => by
  rw [one_safe hp g k hl h _ ?_]; exact hl i hi
  have o := g.output; have w := g.work; unfold Apart Writable at *; omega
theorem many_loaded {x : Nat → X} {n : Nat} : ∀ {s t : Around U}, Loaded p s.real → many P p.tables x n s = some t → Loaded p t.real := by
  induction n with
  | zero => intro s t hl h; cases h; exact hl
  | succ n ih => intro s t hl h; obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ih (one_loaded hp g k hl h1) h2
/-- **the box holds for any instruction**: whatever code runs, for as long as it likes, real memory outside of the areas to write stays as it was -/
theorem any_safe {x : Nat → X} {n : Nat} : ∀ {s t : Around U}, Loaded p s.real → many P p.tables x n s = some t → ∀ (q : Nat), ¬ Writable p q → t.real q = s.real q := by
  induction n with
  | zero => intro s t _ h q _; cases h; rfl
  | succ n ih => intro s t hl h q hq; obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h; rw [ih (one_loaded hp g k hl h1) h2 q hq, one_safe hp g k hl h1 q hq]
end
/-- two machines that the program cannot tell apart: the same state, and the same bytes in its areas -/
structure Akin (p : Places) (s t : Around U) : Prop where
  user : s.user = t.user
  real : ∀ (q : Nat), Mine p q → s.real q = t.real q
  left : Loaded p s.real
  right : Loaded p t.real
section
variable {p : Places} (hp : Room p) (g : p.Good) {P : Processor U X} (k : Keeps P)
include hp g
omit hp g in
/-- registers that are all 0 -/
def blank : MachineData := { regs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, zmms := {}, status := ⟨false, false, false, false, false, false⟩ }
theorem akin_view {s t : Around U} (h : Akin p s t) : view s.real p.tables = view t.real p.tables :=
  alike_view (s := ⟨blank, 0, s.real⟩) (t := ⟨blank, 0, t.real⟩) hp g ⟨rfl, rfl, h.real, h.left, h.right⟩
include k
theorem one_akin {x : X} {s t q : Around U} (h : Akin p s t) (e : one' P p.tables x s = some q) : ∃ (q' : Around U), (one' P p.tables x t = some q') ∧ (Akin p q q') := by
  have T := tables_same hp g h.left h.right
  have M : may s.real p.tables = may t.real p.tables := by unfold may; rw [T]
  obtain ⟨⟨u', d⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 e
  have e' : one' P p.tables x t = some ⟨u', back t.real p.tables d⟩ := by unfold one'; rw [← M, ← h.user, ← akin_view hp g h, h1]; rfl
  exact ⟨_, e', rfl, fun q hq => by show back _ _ d q = back _ _ d q; unfold back; rw [T, h.real q hq], one_loaded hp g k h.left e, one_loaded hp g k h.right e'⟩
/-- **nothing outside of its areas can be noticed, by any instruction** -/
theorem any_blind {x : Nat → X} {n : Nat} : ∀ {s t q : Around U}, Akin p s t → many P p.tables x n s = some q → ∃ (q' : Around U), (many P p.tables x n t = some q') ∧ (Akin p q q') := by
  induction n with
  | zero => intro s t q h e; cases e; exact ⟨t, rfl, h⟩
  | succ n ih =>
    intro s t q h e; obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m', b, h'⟩ := one_akin hp g k h e1; obtain ⟨q', b', h''⟩ := ih h' e2
    exact ⟨q', by unfold many; rw [b]; exact b', h''⟩
end
/-! ## Kraken's instructions keep to it -/
/-- Kraken as such a processor. From outside comes what Kraken leaves open, and whether an instruction with `rep` is made whole or only one round of it -/
noncomputable def kraken (fetch : Fetch) : Processor (MachineData × Int64) (Choice × Bool) := fun allows x u m => match fetch m u.2 with
  | none => none
  | some (l, i, n) =>
    let run (i : Instr) := (resolve allows x.1 (@Instr.interp l i { u.1 with dmem := m } ⟨u.2, u.2 + n⟩ (fun t => .done ⟨t, u.2 + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t => (({ t.data with dmem := ∅ }, t.pc), t.data.dmem)
    if x.2 then (match once i with
      | none => none
      | some (a, i') => if roundsLeft a u.1 = 0 then none else (run i').map fun r => ((@MachineData.stepString ⟨a⟩ r.1.1 .rcx (-1), u.2), r.2))
    else run i
theorem kraken_keeps (fetch : Fetch) : Keeps (kraken fetch) := by
  intro allows x u u' m m' h a no
  have near : ∀ (l : Labels) (i : Instr) (n : Int64) (r : (MachineData × Int64) × DataMem), ((resolve allows x.1 (@Instr.interp l i { u.1 with dmem := m } ⟨u.2, u.2 + n⟩ (fun t => .done ⟨t, u.2 + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t => (({ t.data with dmem := ∅ }, t.pc), t.data.dmem)) = some r → r.2[a]? = m[a]? := by
    intro l i n r h; obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact resolve_near _ _ _ _ _ _ _ (@instr_ok l i m _ _ _ rfl) (fun _ f => f.elim) h1 a no
  unfold kraken at h; split at h
  · cases h
  · rename_i l i n _; dsimp only at h; split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact near _ _ _ r h1
    · exact near _ _ _ _ h
/-- a machine of nano's layer, seen so -/
def around (s : Sys) : Around (MachineData × Int64) := ⟨(s.cpu, s.pc), s.real⟩
theorem kraken_step {cr3 : Nat} {fetch : Fetch} {c : Choice} {s t : Sys} (h : step cr3 fetch c s = some t) : one' (kraken fetch) cr3 (c, false) (around s) = some (around t) := by
  unfold step at h; unfold one' kraken around; dsimp only; split at h
  · cases h
  · rename_i l i n f; rw [f]; obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.1 h; dsimp only; rw [if_neg (by decide), h1]; rfl
theorem kraken_round {cr3 : Nat} {fetch : Fetch} {c : Choice} {s t : Sys} (h : round cr3 fetch c s = some t) : one' (kraken fetch) cr3 (c, true) (around s) = some (around t) := by
  obtain ⟨l, i, i', n, a, t', f, o, z, e, rfl⟩ := round_step h
  unfold step at e; obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold one' kraken around; dsimp only; rw [f]; dsimp only; rw [if_pos rfl, o]; dsimp only; rw [if_neg z, h1]; rfl
theorem many_same {P : Processor U X} {cr3 : Nat} {x y : Nat → X} {n : Nat} : (∀ (i : Nat), i < n → x i = y i) → ∀ (s : Around U), many P cr3 x n s = many P cr3 y n s := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro h s; unfold many; rw [h n (by omega)]; congr 1; funext t; exact ih (fun i hi => h i (by omega)) t
/-- **what Kraken does in ring 3 is what such a processor does** -/
theorem walk_many {cr3 : Nat} {fetch : Fetch} {s q : Sys} (w : Walk cr3 fetch s q) : ∃ (x : Nat → Choice × Bool) (n : Nat), many (kraken fetch) cr3 x n (around s) = some (around q) := by
  have more : ∀ {s t : Sys} {y : Choice × Bool}, one' (kraken fetch) cr3 y (around s) = some (around t) → (∃ (x : Nat → Choice × Bool) (n : Nat), many (kraken fetch) cr3 x n (around t) = some (around q)) → ∃ (x : Nat → Choice × Bool) (n : Nat), many (kraken fetch) cr3 x n (around s) = some (around q) := by
    rintro s t y e ⟨x, n, h⟩; refine ⟨fun i => if i = n then y else x i, n + 1, ?_⟩
    unfold many; rw [if_pos rfl, e]; exact (many_same (fun i hi => if_neg (by omega)) _).trans h
  induction w with
  | here => exact ⟨fun _ => (fun _ α _ => (NondetSupportingType.from_hash 0 : α), false), 0, rfl⟩
  | step h _ ih => exact more (kraken_step h) (ih more)
  | round h _ ih => exact more (kraken_round h) (ih more)
/-! ## `Keeps` can be met by an instruction that Kraken does not know, and it can fail -/
/-- the bytes `48 F7 F3` at the next instruction: `div rbx`, rdx:rax by rbx. If rbx is 0 or the result has more than 64 bits, the processor does not go on (fault 0) -/
def divides : Processor (MachineData × Int64) X := fun _ _ u m =>
  let at' (k : Nat) := m[u.2.toBitVec + BitVec.ofNat 64 k]?
  if at' 0 = some 0x48 ∧ at' 1 = some 0xF7 ∧ at' 2 = some 0xF3 then
    let a := u.1.regs.rdx.toNat * 2 ^ 64 + u.1.regs.rax.toNat; let b := u.1.regs.rbx.toNat
    if b = 0 ∨ 2 ^ 64 ≤ a / b then none else some (({ u.1 with regs := { u.1.regs with rax := UInt64.ofNat (a / b), rdx := UInt64.ofNat (a % b) } }, u.2 + 3), m)
  else none
theorem divides_keeps : Keeps (divides (X := X)) := by
  intro allows x u u' m m' h a _; unfold divides at h; dsimp only at h; split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h
/-- it divides: 7 by 2 is 3, and 1 is left -/
theorem divides_seven (allows : Way → Nat → Prop) (x : X) (u : MachineData × Int64) (m : DataMem) (h0 : m[u.2.toBitVec + BitVec.ofNat 64 0]? = some 0x48) (h1 : m[u.2.toBitVec + BitVec.ofNat 64 1]? = some 0xF7) (h2 : m[u.2.toBitVec + BitVec.ofNat 64 2]? = some 0xF3)
    (a : u.1.regs.rax = 7) (d : u.1.regs.rdx = 0) (b : u.1.regs.rbx = 2) : ∃ (u' : MachineData × Int64), (divides allows x u m = some (u', m)) ∧ (u'.1.regs.rax = 3) ∧ (u'.1.regs.rdx = 1) := by
  unfold divides; dsimp only; rw [if_pos ⟨h0, h1, h2⟩, a, d, b]; exact ⟨_, rfl, rfl, rfl⟩
/-- two processors that know different instructions, together one -/
def either (P Q : Processor U X) : Processor U X := fun allows x u m => (P allows x u m).orElse fun _ => Q allows x u m
theorem either_keeps {P Q : Processor U X} (p : Keeps P) (q : Keeps Q) : Keeps (either P Q) := by
  intro allows x u u' m m' h a no; unfold either at h
  cases e : P allows x u m with
  | some r => rw [e] at h; cases h; exact p _ _ _ _ _ _ e a no
  | none => rw [e] at h; exact q _ _ _ _ _ _ h a no
/-- Kraken's instructions and the division, together -/
theorem division_too (fetch : Fetch) : Keeps (either (kraken fetch) divides) := either_keeps (kraken_keeps fetch) divides_keeps
/-- a processor with a mistake: it writes a 7 to address 0, whether the page tables allow it or not. `Keeps` is false for it -/
theorem keeps_fails (u : U) (x : X) : ¬ Keeps (fun (_ : Way → Nat → Prop) (_ : X) (u : U) (m : DataMem) => some (u, m.insert 0 7)) := fun k => by
  have := k (fun _ _ => False) x u u ∅ _ rfl 0 (fun h => h); simp at this
end Box.X64
