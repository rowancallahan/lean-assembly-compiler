/- Shared by X64.lean and Arm.lean: a machine that runs Kraken's instructions in the box, and the theorems about it. -/
/-- registers and flags (their `dmem` is not used and empty), the next instruction, real memory -/
structure Sys where (cpu : MachineData) (pc : Int64) (real : Nat → UInt8)
/-- the code: any function from what the program can read and the place of the instruction to an instruction of Kraken, its length and what its labels mean. A fixed list of instructions is one, and a decoder that reads the bytes, too -/
abbrev Fetch := DataMem → Int64 → Option (Labels × Instr × Int64)
def step (cr3 : Nat) (fetch : Fetch) (c : Choice) (s : Sys) : Option Sys :=
  match fetch (view s.real cr3) s.pc with
  | none => none
  | some (l, i, n) => (resolve (may s.real cr3) c (@Instr.interp l i { s.cpu with dmem := view s.real cr3 } ⟨s.pc, s.pc + n⟩ (fun t => .done ⟨t, s.pc + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t =>
      ⟨{ t.data with dmem := ∅ }, t.pc, back s.real cr3 t.data.dmem⟩
/-- n steps, or fewer if the program is stopped -/
def run (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) : Nat → Sys → Sys
  | 0, s => s
  | n + 1, s => match step cr3 fetch (c n) s with | some t => run cr3 fetch c n t | none => s

/-! ## what the program sees and what it leaves -/
theorem place_eq (p : Places) (a : Nat) (y : Page) (h : allowed p a = some y) (u : y.user = true) :
    (p.code ≤ y.place ∧ y.place < p.code + 2 * MiB ∧ y.write = false) ∨ (p.input ≤ y.place ∧ y.place < p.input + 2 * MiB ∧ y.write = false) ∨
    (p.output ≤ y.place ∧ y.place < p.output + 16 * MiB ∧ y.write = true) ∨ (p.work ≤ y.place ∧ y.place < p.work + p.pages * (2 * MiB) ∧ y.write = true) := by
  unfold allowed at h; repeat' split at h
  all_goals same h
  · exact .inl ⟨by simp only; omega, by simp only; omega, rfl⟩
  · exact .inr (.inl ⟨by simp only; omega, by simp only; omega, rfl⟩)
  · exact .inr (.inr (.inl ⟨by simp only; omega, by simp only; omega, rfl⟩))
  · exact .inr (.inr (.inr ⟨by simp only; omega, by simp only; omega, rfl⟩))
  all_goals cases u
theorem place_inj (p : Places) (g : p.Good) (a b : Nat) (y z : Page) (h : allowed p a = some y) (k : allowed p b = some z) (u : y.user = true) (w : z.user = true) (e : y.place = z.place) : a = b := by
  obtain ⟨-, -, -, -, -, -, -⟩ := g.low; obtain ⟨-, -, i1⟩ := g.input; obtain ⟨-, -, o1, o2⟩ := g.output; obtain ⟨-, -, w1, w2, w3⟩ := g.work
  unfold Apart at *; unfold allowed at h k; repeat' split at h
  all_goals same h
  all_goals try cases u
  all_goals repeat' split at k
  all_goals same k
  all_goals try cases w
  all_goals simp only at e; omega
variable {p : Places} (hp : Room p) (g : p.Good)
include hp g
theorem tables_same {r1 r2 : Nat → UInt8} (h1 : Loaded p r1) (h2 : Loaded p r2) : translate r1 p.tables = translate r2 p.tables := by
  funext a; by_cases h : a < 2 ^ 64
  · rw [box_tables p hp g r1 h1 a h, box_tables p hp g r2 h2 a h]
  · unfold translate; rw [if_neg (by omega), if_neg (by omega)]
/-- the four areas, and the two of them that may change -/
def Mine (p : Places) (q : Nat) : Prop := (p.code ≤ q ∧ q < p.code + 2 * MiB) ∨ (p.input ≤ q ∧ q < p.input + 2 * MiB) ∨ (p.output ≤ q ∧ q < p.output + 16 * MiB) ∨ (p.work ≤ q ∧ q < p.work + p.pages * (2 * MiB))
def Writable (p : Places) (q : Nat) : Prop := (p.output ≤ q ∧ q < p.output + 16 * MiB) ∨ (p.work ≤ q ∧ q < p.work + p.pages * (2 * MiB))
theorem step_safe {fetch : Fetch} {c : Choice} {s t : Sys} (hl : Loaded p s.real) (h : step p.tables fetch c s = some t) (q : Nat) (hq : ¬ Writable p q) : t.real q = s.real q := by
  unfold step at h; split at h; cases h
  rename_i l i n _; obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  have near := resolve_near _ _ _ _ _ _ _ (@instr_ok l i _ { s.cpu with dmem := view s.real p.tables } ⟨s.pc, s.pc + n⟩ (s.pc + n) rfl) (fun _ k => k.elim) hm
  dsimp only; unfold back; split
  · rename_i k; obtain ⟨a, ha, y, hy, u, rfl, hb⟩ := k.choose_spec
    have y' := hy; rw [box_tables p hp g _ hl a ha] at y'
    have : ¬ may s.real p.tables .write a := by
      rintro ⟨z, hz, -, w⟩; rw [hy] at hz; cases hz
      rcases place_eq p a y y' u with k | k | k | k
      · exact absurd w (by simp [k.2.2])
      · exact absurd w (by simp [k.2.2])
      · exact hq (.inl ⟨k.1, k.2.1⟩)
      · exact hq (.inr ⟨k.1, k.2.1⟩)
    have e := near (BitVec.ofNat 64 a) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha])
    rw [hb, view_get, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hy] at e; simp only [u, if_true] at e; exact Option.some.inj e
  · rfl
theorem step_loaded {fetch : Fetch} {c : Choice} {s t : Sys} (hl : Loaded p s.real) (h : step p.tables fetch c s = some t) : Loaded p t.real := fun k hk => by
  rw [step_safe hp g hl h _ ?_, hl k hk]
  obtain ⟨o, -⟩ := g.output; obtain ⟨w, -⟩ := g.work; unfold Apart at *; rintro (q | q) <;> omega
/-- **Whatever code runs, for as long as it likes: real memory outside output and work stays as it was.** For every fetch, start, choice of what Kraken leaves open and number of steps; so the tables, the supervisor's page, the code and the input, too. -/
theorem box_safe (fetch : Fetch) (c : Nat → Choice) (n : Nat) : ∀ s : Sys, Loaded p s.real → ∀ q, ¬ Writable p q → (run p.tables fetch c n s).real q = s.real q := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih => intro s hl q hq; rw [run]; split
                 · rename_i t h; rw [ih t (step_loaded hp g hl h) q hq, step_safe hp g hl h q hq]
                 · rfl
/-- two machines that the program cannot tell apart: the same registers and the same bytes in the four areas -/
structure Alike (p : Places) (s t : Sys) : Prop where (cpu : s.cpu = t.cpu) (pc : s.pc = t.pc) (real : ∀ q, Mine p q → s.real q = t.real q) (left : Loaded p s.real) (right : Loaded p t.real)
theorem step_alike {fetch : Fetch} {c : Choice} {s t : Sys} (h : Alike p s t) : (step p.tables fetch c s = none ∧ step p.tables fetch c t = none) ∨ ∃ s' t', step p.tables fetch c s = some s' ∧ step p.tables fetch c t = some t' ∧ Alike p s' t' := by
  have T := tables_same hp g h.left h.right
  have V : view s.real p.tables = view t.real p.tables := by
    refine Std.ExtHashMap.ext_getElem? fun x => ?_
    rw [view_get, view_get, T, box_tables p hp g _ h.right _ x.isLt]; split <;> try rfl
    rename_i y hy; split <;> try rfl
    rename_i u; rw [h.real y.place]; rcases place_eq p _ y hy u with k | k | k | k
    exacts [.inl ⟨k.1, k.2.1⟩, .inr (.inl ⟨k.1, k.2.1⟩), .inr (.inr (.inl ⟨k.1, k.2.1⟩)), .inr (.inr (.inr ⟨k.1, k.2.1⟩))]
  have M : may s.real p.tables = may t.real p.tables := by unfold may; rw [T]
  have B : ∀ d q, Mine p q → back s.real p.tables d q = back t.real p.tables d q := fun d q k => by unfold back; rw [T, h.real q k]
  cases f : fetch (view t.real p.tables) t.pc with
  | none => left; unfold step; rw [V, h.pc, f]; exact ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨l, i, n⟩ := x
    cases m : resolve (may t.real p.tables) c (@Instr.interp l i { t.cpu with dmem := view t.real p.tables } ⟨t.pc, t.pc + n⟩ (fun u => .done ⟨u, t.pc + n⟩) (fun a u => .done ⟨u, a⟩)) 0 with
    | none => left; unfold step; rw [V, M, h.cpu, h.pc, f]; dsimp only; rw [m]; exact ⟨rfl, rfl⟩
    | some m' =>
      have e0 : step p.tables fetch c s = some ⟨{ m'.data with dmem := ∅ }, m'.pc, back s.real p.tables m'.data.dmem⟩ := by unfold step; rw [V, M, h.cpu, h.pc, f]; dsimp only; rw [m]; rfl
      have e1 : step p.tables fetch c t = some ⟨{ m'.data with dmem := ∅ }, m'.pc, back t.real p.tables m'.data.dmem⟩ := by unfold step; rw [f]; dsimp only; rw [m]; rfl
      exact .inr ⟨_, _, e0, e1, rfl, rfl, fun q k => by dsimp only; exact B _ q k, step_loaded hp g h.left e0, step_loaded hp g h.right e1⟩
/-- **Nothing outside the four areas can be noticed:** two machines that differ only there do the same in every step. -/
theorem box_blind (fetch : Fetch) (c : Nat → Choice) (n : Nat) : ∀ s t : Sys, Alike p s t → Alike p (run p.tables fetch c n s) (run p.tables fetch c n t) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => intro s t h; rw [run, run]; rcases step_alike (fetch := fetch) (c := c n) hp g h with ⟨a, b⟩ | ⟨s', t', a, b, k⟩ <;> rw [a, b]; exacts [h, ih _ _ k]
/-- and no byte that the program has written gets lost: it lies where the tables say -/
theorem back_keeps {real : Nat → UInt8} (hl : Loaded p real) (d : DataMem) (a : Nat) (ha : a < 2 ^ 64) (y : Page) (h : translate real p.tables a = some y) (u : y.user = true) (b : UInt8) (hb : d[BitVec.ofNat 64 a]? = some b) :
    back real p.tables d y.place = b := by
  have k : ∃ b : UInt8, ∃ a < 2 ^ 64, ∃ g, translate real p.tables a = some g ∧ g.user = true ∧ g.place = y.place ∧ d[BitVec.ofNat 64 a]? = some b := ⟨b, a, ha, y, h, u, rfl, hb⟩
  unfold back; rw [dif_pos k]; obtain ⟨a', ha', y', h', u', e, hb'⟩ := k.choose_spec
  rw [box_tables p hp g _ hl _ ha'] at h'; rw [box_tables p hp g _ hl _ ha] at h; cases place_inj p g _ _ _ _ h' h u' u e; rw [hb] at hb'; exact (Option.some.inj hb').symm
