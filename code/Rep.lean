-- SPDX-License-Identifier: GPL-2.0-only
import X64
/-! # Steps in ring 3, and the rounds of an instruction with `rep`
nano's `run` makes `n` whole steps of Kraken. Two things more: `go`, the same, but only if each step is really made; and `round`, for a processor that stops in the middle of an instruction with `rep`. What nano proves of a step (`step_safe`, `step_alike`) holds for a round, too. -/
namespace Box.X64
/-! ## Steps that are really made -/
/-- `n` steps, all of them; `run` stands still where there is none -/
noncomputable def go (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) : Nat → Sys → Option Sys
  | 0, s => some s
  | n + 1, s => (step cr3 fetch (c n) s).bind (go cr3 fetch c n)
theorem go_run {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s q : Sys}, go cr3 fetch c n s = some q → run cr3 fetch c n s = q := by
  induction n with
  | zero => intro s q h; exact Option.some.inj h
  | succ n ih => intro s q h; unfold go at h; unfold run; cases e : step cr3 fetch (c n) s with
    | none => rw [e] at h; cases h
    | some t => rw [e] at h; exact ih h
theorem go_same {cr3 : Nat} {fetch : Fetch} {c c' : Nat → Choice} {n : Nat} : (∀ (i : Nat), i < n → c i = c' i) → ∀ (s : Sys), go cr3 fetch c n s = go cr3 fetch c' n s := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro h s; unfold go; rw [h n (by omega)]; congr 1; funext t; exact ih (fun i hi => h i (by omega)) t
theorem go_alike {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s t q : Sys}, Alike p s t → go p.tables fetch c n s = some q → ∃ (q' : Sys), (go p.tables fetch c n t = some q') ∧ (Alike p q q') := by
  induction n with
  | zero => intro s t q h e; cases e; exact ⟨t, rfl, h⟩
  | succ n ih =>
    intro s t q h e; unfold go at e
    rcases step_alike (fetch := fetch) (c := c n) hp g h with ⟨a, _⟩ | ⟨s', t', a, b, k⟩
    · rw [a] at e; cases e
    · rw [a] at e; obtain ⟨q', e', k'⟩ := ih k e; exact ⟨q', by unfold go; rw [b]; exact e', k'⟩
theorem go_loaded {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s q : Sys}, Loaded p s.real → go p.tables fetch c n s = some q → Loaded p q.real := by
  induction n with
  | zero => intro s q h e; cases e; exact h
  | succ n ih => intro s q h e; unfold go at e; cases f : step p.tables fetch (c n) s with
    | none => rw [f] at e; cases e
    | some t => rw [f] at e; exact ih (step_loaded hp g h f) e
/-! ## An instruction with `rep`, left half done
`rep movsb` is one step of Kraken. A processor makes it in rounds, and takes an interrupt or a fault between two of them: the rounds made so far are in the memory, rcx, rsi and rdi have gone on, and the next instruction is still this one (Intel SDM 2B, REP). Kraken knows `rep` in front of `movs` and `stos` only. -/
/-- the same instruction without its `rep`, and the size of its addresses -/
def once : Instr → Option (Width × Instr)
  | .regular a o (.movs true) => some (a, .regular a o (.movs false))
  | .regular a o (.stos true) => some (a, .regular a o (.stos false))
  | _ => none
/-- how many rounds are left -/
def roundsLeft (a : Width) (s : MachineData) : Nat := (s.regs.get (.low .rcx a)).toNat
/-- **one round**: a step of the instruction without `rep`; then rcx is one less, and the instruction is still to come -/
noncomputable def round (cr3 : Nat) (fetch : Fetch) (c : Choice) (s : Sys) : Option Sys :=
  match fetch (view s.real cr3) s.pc with
  | none => none
  | some (l, i, n) => match once i with
    | none => none
    | some (a, i') => if roundsLeft a s.cpu = 0 then none else (step cr3 (fun _ _ => some (l, i', n)) c s).map fun t => ⟨@MachineData.stepString ⟨a⟩ t.cpu .rcx (-1), s.pc, t.real⟩
/-- `k` rounds, all of them -/
noncomputable def rounds (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) : Nat → Sys → Option Sys
  | 0, s => some s
  | k + 1, s => (round cr3 fetch (c k) s).bind (rounds cr3 fetch c k)
/-- where no instruction with `rep` stands, there is no round -/
theorem rounds_none {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {k : Nat} {s q : Sys} (h : ∀ (l : Labels) (i : Instr) (n : Int64), fetch (view s.real cr3) s.pc = some (l, i, n) → once i = none) (r : rounds cr3 fetch c k s = some q) : (k = 0) ∧ (q = s) := by
  cases k with
  | zero => exact ⟨rfl, (Option.some.inj r).symm⟩
  | succ k =>
    exfalso; have e : round cr3 fetch (c k) s = none := by
      unfold round; split
      · rfl
      · rename_i l i n f; rw [h l i n f]
    unfold rounds at r; rw [e] at r; cases r
/-- a round, seen as a step -/
theorem round_step {cr3 : Nat} {fetch : Fetch} {c : Choice} {s q : Sys} (h : round cr3 fetch c s = some q) :
    ∃ (l : Labels) (i i' : Instr) (n : Int64) (a : Width) (t : Sys), (fetch (view s.real cr3) s.pc = some (l, i, n)) ∧ (once i = some (a, i')) ∧ (roundsLeft a s.cpu ≠ 0) ∧ (step cr3 (fun _ _ => some (l, i', n)) c s = some t) ∧ (q = ⟨@MachineData.stepString ⟨a⟩ t.cpu .rcx (-1), s.pc, t.real⟩) := by
  unfold round at h; split at h
  · cases h
  · rename_i l i n f; split at h
    · cases h
    · rename_i a i' o; split at h
      · cases h
      · rename_i z; obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 h; exact ⟨l, i, i', n, a, t, f, o, z, h1, h2.symm⟩
/-- the memory that the program sees is the same in both machines -/
theorem alike_view {p : Places} (hp : Room p) (g : p.Good) {s t : Sys} (h : Alike p s t) : view s.real p.tables = view t.real p.tables := by
  refine Std.ExtHashMap.ext_getElem? fun x => ?_
  rw [view_get, view_get, tables_same hp g h.left h.right, box_tables p hp g _ h.right _ x.isLt]; split <;> try rfl
  rename_i y hy; split <;> try rfl
  rename_i u; rw [h.real y.place]; rcases place_eq p _ y hy u with k | k | k | k
  exacts [.inl ⟨k.1, k.2.1⟩, .inr (.inl ⟨k.1, k.2.1⟩), .inr (.inr (.inl ⟨k.1, k.2.1⟩)), .inr (.inr (.inr ⟨k.1, k.2.1⟩))]
theorem round_alike {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Choice} {s t q : Sys} (h : Alike p s t) (e : round p.tables fetch c s = some q) : ∃ (q' : Sys), (round p.tables fetch c t = some q') ∧ (Alike p q q') := by
  obtain ⟨l, i, i', n, a, s', f, o, z, e1, rfl⟩ := round_step e
  rcases step_alike (fetch := fun _ _ => some (l, i', n)) (c := c) hp g h with ⟨x, _⟩ | ⟨s2, t2, x, y, k⟩
  · rw [x] at e1; cases e1
  · rw [x] at e1; cases e1; rw [alike_view hp g h, h.pc] at f; rw [h.cpu] at z
    have b : round p.tables fetch c t = some ⟨@MachineData.stepString ⟨a⟩ t2.cpu .rcx (-1), t.pc, t2.real⟩ := by unfold round; rw [f]; dsimp only; rw [o]; dsimp only; rw [if_neg z, y]; rfl
    exact ⟨_, b, ⟨by dsimp only; rw [k.cpu], h.pc, k.real, k.left, k.right⟩⟩
theorem round_safe {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Choice} {s q : Sys} (hl : Loaded p s.real) (h : round p.tables fetch c s = some q) (x : Nat) (hx : ¬ Writable p x) : q.real x = s.real x := by
  obtain ⟨_, _, _, _, _, t, _, _, _, e, rfl⟩ := round_step h; exact step_safe hp g hl e x hx
theorem round_loaded {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Choice} {s q : Sys} (hl : Loaded p s.real) (h : round p.tables fetch c s = some q) : Loaded p q.real := by
  obtain ⟨_, _, _, _, _, t, _, _, _, e, rfl⟩ := round_step h; have := step_loaded hp g hl e; exact this
/-- **what ring 3 does between two traps**: `n` whole steps, then `k` rounds of one with `rep` that is left half done (mostly `k` is 0) -/
noncomputable def part (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) (n k : Nat) (s : Sys) : Option Sys := (go cr3 fetch c n s).bind (rounds cr3 fetch (fun i => c (n + i)) k)
/-- if no instruction with `rep` stands where the whole steps have led, then these steps were all -/
theorem part_whole {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {n k : Nat} {s q : Sys} (h : part cr3 fetch c n k s = some q)
    (no : ∀ (z : Sys), go cr3 fetch c n s = some z → ∀ (l : Labels) (i : Instr) (m : Int64), fetch (view z.real cr3) z.pc = some (l, i, m) → once i = none) : (k = 0) ∧ (go cr3 fetch c n s = some q) := by
  unfold part at h; obtain ⟨z, h1, h2⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨e, rfl⟩ := rounds_none (no z h1) h2; exact ⟨e, h1⟩
/-- **from `s` to `q` by whole steps and by rounds, in any order**, with whatever Kraken leaves open -/
inductive Walk (cr3 : Nat) (fetch : Fetch) : Sys → Sys → Prop
  | here {s : Sys} : Walk cr3 fetch s s
  | step {s t q : Sys} {c : Choice} (h : step cr3 fetch c s = some t) (r : Walk cr3 fetch t q) : Walk cr3 fetch s q
  | round {s t q : Sys} {c : Choice} (h : round cr3 fetch c s = some t) (r : Walk cr3 fetch t q) : Walk cr3 fetch s q
theorem Walk.trans {cr3 : Nat} {fetch : Fetch} {s t q : Sys} (a : Walk cr3 fetch s t) (b : Walk cr3 fetch t q) : Walk cr3 fetch s q := by
  induction a with
  | here => exact b
  | step h _ ih => exact .step h (ih b)
  | round h _ ih => exact .round h (ih b)
theorem part_walk {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {n k : Nat} {s q : Sys} (h : part cr3 fetch c n k s = some q) : Walk cr3 fetch s q := by
  have R : ∀ {k : Nat} {c : Nat → Choice} {s : Sys}, rounds cr3 fetch c k s = some q → Walk cr3 fetch s q := by
    intro k; induction k with
    | zero => intro c s h; cases h; exact .here
    | succ k ih => intro c s h; unfold rounds at h; obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact .round h1 (ih h2)
  have G : ∀ {n : Nat} {s z : Sys}, go cr3 fetch c n s = some z → Walk cr3 fetch s z := by
    intro n; induction n with
    | zero => intro s z h; cases h; exact .here
    | succ n ih => intro s z h; unfold go at h; obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact .step h1 (ih h2)
  unfold part at h; obtain ⟨z, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact (G h1).trans (R h2)
section
variable {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {s q : Sys} (w : Walk p.tables fetch s q)
include hp g w
theorem walk_loaded (hl : Loaded p s.real) : Loaded p q.real := by
  induction w with
  | here => exact hl
  | step h _ ih => exact ih (step_loaded hp g hl h)
  | round h _ ih => exact ih (round_loaded hp g hl h)
/-- **the box, with rounds**: what lies outside of output and work stays as it was -/
theorem walk_safe (hl : Loaded p s.real) (x : Nat) (hx : ¬ Writable p x) : q.real x = s.real x := by
  induction w with
  | here => rfl
  | step h _ ih => rw [ih (step_loaded hp g hl h), step_safe hp g hl h x hx]
  | round h _ ih => rw [ih (round_loaded hp g hl h), round_safe hp g hl h x hx]
theorem walk_alike {t : Sys} (h : Alike p s t) : ∃ (q' : Sys), (Walk p.tables fetch t q') ∧ (Alike p q q') := by
  induction w generalizing t with
  | here => exact ⟨t, .here, h⟩
  | @step _ _ _ c e _ ih =>
    rcases step_alike (fetch := fetch) (c := c) hp g h with ⟨a, _⟩ | ⟨s', t', a, b, k⟩
    · rw [a] at e; cases e
    · rw [a] at e; cases e; obtain ⟨q', w', k'⟩ := ih k; exact ⟨q', .step b w', k'⟩
  | round e _ ih => obtain ⟨t', b, k⟩ := round_alike hp g h e; obtain ⟨q', w', k'⟩ := ih k; exact ⟨q', .round b w', k'⟩
end
/-- **nothing outside can be noticed, with rounds**: the same choices, steps and rounds lead both machines the same way -/
theorem part_alike {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {n k : Nat} {s t q : Sys} (h : Alike p s t) (e : part p.tables fetch c n k s = some q) : ∃ (q' : Sys), (part p.tables fetch c n k t = some q') ∧ (Alike p q q') := by
  have R : ∀ {k : Nat} {c : Nat → Choice} {s t : Sys}, Alike p s t → rounds p.tables fetch c k s = some q → ∃ (q' : Sys), (rounds p.tables fetch c k t = some q') ∧ (Alike p q q') := by
    intro k; induction k with
    | zero => intro c s t h e; cases e; exact ⟨t, rfl, h⟩
    | succ k ih => intro c s t h e; unfold rounds at e; obtain ⟨s', e1, e2⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨t', b, m⟩ := round_alike hp g h e1; obtain ⟨q', b', m'⟩ := ih m e2; exact ⟨q', by unfold rounds; rw [b]; exact b', m'⟩
  unfold part at e; obtain ⟨z, e1, e2⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨z', b, m⟩ := go_alike hp g h e1; obtain ⟨q', b', m'⟩ := R m e2; exact ⟨q', by unfold part; rw [b]; exact b', m'⟩
end Box.X64
