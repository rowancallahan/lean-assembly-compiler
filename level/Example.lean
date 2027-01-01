-- SPDX-License-Identifier: GPL-2.0-only
import Down
/-! # The five statements say something
`good_there`: tables that meet `Good`; `demo_own`: a processor that meets `Own`, with an instruction that reads and one that writes. So the theorems of Down.lean speak of something. And each of the five statements is false for tables with ONE mistake (`up_bad` .. `back_bad`): the same tables but for one number of 8 bytes, or, for the fourth, page tables that ring 3 can write. -/
set_option autoImplicit false
namespace Level
/-! ## A memory -/
/-- a gate: address, how it is open (0x8E: ring 0, 0xEE: ring 3 too) -/
def gateWord (place kind : Nat) : Nat := place % 2 ^ 16 + 8 * 2 ^ 16 + kind * 2 ^ 40 + place / 2 ^ 16 % 2 ^ 16 * 2 ^ 48
/-- numbers of 8 bytes at their addresses. Segments from 0x800, task state from 0xA04 (its stack at 0xA08), gates from 0x1000, their pieces from 0x4000, page tables 0x6000 to 0xA000, the stack ends at 0xB000. Memory below 1 GiB is for ring 0 and lies at its own address; the GiB behind it is for ring 3 -/
def words : List (Nat × Nat) := [(0x808, 0x00AF9B000000FFFF), (0x818, 0x00CFF3000000FFFF), (0x820, 0x00AFFB000000FFFF), (0x828, 0x890000000067 + 0xA04 * 2 ^ 16), (0xA08, 0xB000), (0x6000, 0x7067), (0x7000, 0xE3), (0x7008, 0x400000E7)]
/-- the memory; `l`: what is different from it -/
def memory (l : List (Nat × Nat)) : Mem := fun q =>
  let a := q / 8 * 8
  UInt8.ofNat (((l ++ words).lookup a).getD (if 0x1000 ≤ a ∧ a < 0x2000 ∧ a % 16 = 0 then gateWord (0x4000 + (a - 0x1000)) (if a = 0x1800 then 0xEE else 0x8E) else 0) / 256 ^ (q % 8))
def example' : Ours := ⟨0x4000, 0xB000, 0, 0x10000, 0x6000, 0xA000, 0x800, 0x1000, 0xA04, 0xAFD0, 0x4000, 36⟩
def rights : Rights := ⟨0x80010033, 0x6000, 0x340624, 0xD00, 0, 0x800, 55, 0x1000, 4095, 0xA04, 103, 0, 0x400, 36⟩
/-- a program in ring 3; `U`: it has one more register, of one byte -/
def machine (l : List (Nat × Nat)) (rsp : Nat) (b : UInt8) : State UInt8 := ⟨⟨0x40001000, 0x23, 0x202, rsp, 0x1B⟩, b, rights, memory l, ⟨⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩⟩⟩
/-- the page tables, if the two numbers that matter are as above: below 1 GiB each address is its own, for ring 0 -/
theorem low {m : Mem} (h6 : word m 0x6000 = 0x7067) (h7 : word m 0x7000 = 0xE3) {a : Nat} (h : a < 2 ^ 30) : translate m 0x6000 a = some ⟨a, false, true, true⟩ := by
  have c : canonical a = true := by unfold canonical; simp; omega
  have b1 : bits 39 9 a = 0 := by unfold bits; rw [Nat.div_eq_of_lt (by omega)]
  have b2 : bits 30 9 a = 0 := by unfold bits; rw [Nat.div_eq_of_lt (by omega)]
  unfold translate; rw [ite_eq_left c, show bits 12 40 0x6000 * 4096 = 0x6000 by decide]
  unfold walk; simp only [show 12 + 9 * 3 = 39 from rfl, b1, Nat.zero_mul, Nat.add_zero, h6]
  rw [show (!bit 0 0x7067) = false by decide, show bit 7 0x7067 = false by decide, show bits 12 40 0x7067 * 4096 = 0x7000 by decide]; simp only [Bool.false_eq_true, ite_false, false_and, or_false, Nat.reduceEqDiff]
  unfold walk; simp only [show 12 + 9 * 2 = 30 from rfl, b2, Nat.zero_mul, Nat.add_zero, h7]
  rw [show (!bit 0 0xE3) = false by decide, show bit 7 0xE3 = true by decide]; simp [show bit 2 0x7067 = true by decide, show bit 2 0xE3 = false by decide, show bit 1 0x7067 = true by decide, show bit 1 0xE3 = true by decide, show bit 63 0x7067 = false by decide, show bit 63 0xE3 = false by decide, show bits 0 52 0xE3 = 227 by decide]; omega
/-- what the changes `l` must leave alone for that -/
def tidy (l : List (Nat × Nat)) : Bool := decide (word (memory l) 0x6000 = 0x7067) && decide (word (memory l) 0x7000 = 0xE3)
theorem low_of {l : List (Nat × Nat)} (h : tidy l = true) {a : Nat} (ha : a < 2 ^ 30) : translate (memory l) 0x6000 a = some ⟨a, false, true, true⟩ := by
  unfold tidy at h; rw [Bool.and_eq_true] at h; exact low (of_decide_eq_true h.1) (of_decide_eq_true h.2) ha
theorem flat_of {l : List (Nat × Nat)} (h : tidy l = true) (rsp : Nat) (b : UInt8) {a size : Nat} (ha : a + size ≤ 2 ^ 30) : Flat (machine l rsp b) a size a := fun i hi => by
  show (translate (memory l) 0x6000 (a + i)).map _ = _; rw [low_of h (by omega)]; rfl
/-- **there are tables as `Good` wants them** -/
theorem good_there (rsp : Nat) (b : UInt8) : Good example' (machine [] rsp b) := by
  have t : tidy [] = true := by decide +kernel
  have F := fun {a size : Nat} (h : a + size ≤ 2 ^ 30) => flat_of t rsp b h
  refine ⟨show closed 36 0x6000 0xA000 example'.free (memory []) 4 (bits 12 40 0x6000 * 4096) ⟨0, true, true, true⟩ = true by decide +kernel, F (show 0x800 + 56 ≤ 2 ^ 30 by decide), F (show 0x1000 + 4096 ≤ 2 ^ 30 by decide), F (show 0xA04 + 104 ≤ 2 ^ 30 by decide), F (by decide), fun i hi => ⟨_, low_of t (show 0x4000 + i < 2 ^ 30 by omega), rfl, rfl⟩, fun n hn => ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, show 0x340624 ∈ cr4s by decide, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, List.all_eq_true.2 fun i hi => by have hi := List.mem_range.1 hi; exact (congrArg (Option.any _) (low_of t (show 0xAFD0 + i < 2 ^ 30 by omega))).trans rfl⟩
  · have g : ∀ (n : Nat), n < 256 → let a := word (memory []) (0x1000 + 16 * n); let b := word (memory []) (0x1000 + (16 * n + 8))
      (⟨bits 0 16 a + bits 48 16 a * 2 ^ 16 + bits 0 32 b * 2 ^ 32, bits 16 16 a, bits 32 3 a, bits 40 5 a, bits 45 2 a, bit 47 a⟩ : Gate) = ⟨0x4000 + 16 * n, 8, 0, 14, if n = 128 then 3 else 0, true⟩ := by decide +kernel
    have I : Flat (machine [] rsp b) 0x1000 4096 0x1000 := F (by decide)
    unfold gate; rw [show (machine [] rsp b).rights.idt = 0x1000 from rfl, Nat.add_assoc, I.read (by omega), I.read (by omega)]; exact g n hn
  · exact ((F (a := 0x800) (size := 56) (by decide)).read (k := 8) (by decide)).trans (show word (memory []) (0x800 + 8) = 0x00AF9B000000FFFF by decide +kernel)
  · exact ((F (a := 0x800) (size := 56) (by decide)).read (k := 24) (by decide)).trans (show word (memory []) (0x800 + 24) = 0x00CFF3000000FFFF by decide +kernel)
  · exact ((F (a := 0x800) (size := 56) (by decide)).read (k := 32) (by decide)).trans (show word (memory []) (0x800 + 32) = 0x00AFFB000000FFFF by decide +kernel)
  · exact ((F (a := 0xA04) (size := 104) (by decide)).read (k := 4) (by decide)).trans (show word (memory []) (0xA04 + 4) = 0xB000 by decide +kernel)
/-! ## A processor -/
/-- two instructions: for an even `x` the byte at rsp goes into the register, for an odd one the register goes to the byte at rsp; where the page tables forbid it nothing happens. (A real one would fault: that is `Step.other`) -/
def demo (x : Nat) (s : State UInt8) : State UInt8 :=
  match translate s.mem s.rights.cr3 s.at'.rsp with
  | none => s
  | some p => if x % 2 = 0 then (if p.user then { s with others := s.mem p.place } else s) else if p.user && p.write then { s with mem := fun q => if q = p.place then s.others else s.mem q } else s
/-- **it is one that `Own` allows** -/
theorem demo_own : Own demo := by
  have same : ∀ (x : Nat) (s : State UInt8), ((demo x s).at' = s.at') ∧ ((demo x s).rights = s.rights) := fun x s => by
    unfold demo; split; exact ⟨rfl, rfl⟩; split <;> split <;> exact ⟨rfl, rfl⟩
  refine ⟨fun x s h => by unfold State.ring; rw [(same x s).1]; exact h, fun x s _ _ => by rw [(same x s).1]; exact ⟨rfl, rfl⟩, fun x s _ => by rw [(same x s).1], fun x s _ => (same x s).2, fun x s _ q no => ?_, fun x s t _ A => ?_⟩
  · unfold demo; split; rfl; rename_i p e; split
    · split <;> rfl
    · split
      · rename_i c; rw [Bool.and_eq_true] at c; show (if q = p.place then _ else _) = _; rw [ite_eq_right]
        intro z; exact no ⟨_, ⟨p, e, c.1, c.2⟩, p, e, z.symm⟩
      · rfl
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A; refine ⟨by rw [(same x t).1, (same x s).1, a1], ?_⟩
    unfold demo; rw [a4, a1]; cases e : translate s.mem s.rights.cr3 s.at'.rsp with
    | none => exact ⟨a2, a5, a6⟩
    | some p =>
      dsimp only; split
      · split
        · rename_i u; exact ⟨a5 _ p e u, a5, a6⟩
        · exact ⟨a2, a5, a6⟩
      · split
        · refine ⟨a2, fun a r h u => ?_, a6⟩; show (if _ then _ else _) = (if _ then _ else _); rw [a2, a5 a r h u]
        · exact ⟨a2, a5, a6⟩
/-- so all five hold for something that is there -/
theorem all_there (rsp : Nat) (b : UInt8) : (Good example' (machine [] rsp b)) ∧ (Own demo) ∧ ((machine [] rsp b).ring = 3) := ⟨good_there rsp b, demo_own, show 0x23 % 4 = 3 by decide⟩
/-! ## One mistake -/
/-- it goes on, and `f` is true of the new state -/
def Answer.has {U : Type} (a : Answer U) (f : State U → Bool) : Bool := match a with | .goes t => f t | _ => false
theorem has_goes {U : Type} {a : Answer U} {f : State U → Bool} (h : a.has f = true) : ∃ t, (a = .goes t) ∧ (f t = true) := by
  cases a with
  | goes t => exact ⟨t, rfl, h⟩
  | fault n c => cases h
  | unsaid => cases h
/-- a run of one step -/
theorem run_one {U : Type} {P : Nat → State U → State U} {s t : State U} (r : s.ring = 3) (h : Step P s t) : Run P 1 (fun k => if k = 0 then s else t) := fun k hk => by
  obtain rfl : k = 0 := by omega
  exact ⟨r, h⟩
/-- gate 14 leads to 0x40000000, a page of ring 3 -/
def wild : State UInt8 := machine [(0x10E0, gateWord 0x40000000 0x8E)] 0x40002000 0
/-- **1 is false** for these tables: a page fault, and the program's own code runs in ring 0 -/
theorem up_bad : ¬ ClaimUp (fun s => s = wild) example' demo := fun claim => by
  obtain ⟨t, h, g⟩ := has_goes (show (trap wild .other 14 0x40001000 (some 4)).has (fun t => decide (t.ring = 0) && decide (t.at'.rip = 0x40000000)) = true by decide +kernel)
  rw [Bool.and_eq_true] at g; have g1 := of_decide_eq_true g.1; have g2 := of_decide_eq_true g.2
  rcases (claim 1 _ rfl (show wild.ring = 3 by decide) (run_one (P := demo) (by decide) (.other 14 (some 4) (by decide) (by decide) h))).2.1 with r | ⟨_, ⟨n, hn, e⟩, _⟩
  · have r : t.ring = 3 := r; omega
  · have e : t.at'.rip = 0x4000 + 16 * n := e; omega
/-- gate 14 is not there; and a machine in which `int 13` is open to ring 3 -/
def shut : State UInt8 := machine [(0x10E0, gateWord 0x40E0 0x0E)] 0x40002000 0
def wide : State UInt8 := machine [(0x10D0, gateWord 0x40D0 0xEE)] 0x40002000 0
/-- **2 is false** for both: a page fault does not find its way; a program can play the fault 13 -/
theorem lands_bad : (¬ ClaimLands (fun s => s = shut) example') ∧ (¬ ClaimLands (fun s => s = wide) example') := by
  constructor
  · intro claim; obtain ⟨t, h, _⟩ := (claim shut 14 0x40001000 rfl rfl (by decide)).1 (some 4)
    have : (trap shut .other 14 0x40001000 (some 4)).has (fun _ => true) = false := by decide +kernel
    rw [h] at this; cases this
  · intro claim; have h := (claim wide 13 0x40001002 rfl rfl (by decide)).2; rw [ite_eq_right (by decide)] at h
    have : (trap wide .asked 13 0x40001002 none).has (fun _ => true) = true := by decide +kernel
    rw [h] at this; cases this
/-- the task state has another stack: 0x3000 -/
def astray : State UInt8 := machine [(0xA08, 0x3000)] 0x40002000 0
/-- **3 is false**: the trap writes there -/
theorem writes_bad : ¬ ClaimWrites (fun s => s = astray) example' demo := fun claim => by
  obtain ⟨t, h, g⟩ := has_goes (show (trap astray .other 14 0x40001000 (some 4)).has (fun t => decide (t.mem 0x2FF8 = 0x1B)) = true by decide +kernel)
  have g := of_decide_eq_true g; have ti : tidy [(0xA08, 0x3000)] = true := by decide +kernel
  have cl : closed 36 0x6000 0xA000 example'.free astray.mem 4 (bits 12 40 astray.rights.cr3 * 4096) ⟨0, true, true, true⟩ = true := by decide +kernel
  have := claim 1 _ rfl (show astray.ring = 3 by decide) (run_one (P := demo) (by decide) (.other 14 (some 4) (by decide) (by decide) h)) 0x2FF8 fun ⟨a, p, w, e, c⟩ => by
    rcases c with ⟨u, _⟩ | ⟨c1, c2⟩
    · obtain ⟨b, size, f, h1, h2⟩ := (translate_closed cl (m' := astray.mem) (fun _ _ _ => rfl) a).2 p w u; unfold Ours.free at f; rw [Bool.and_eq_true] at f
      have f : b + size ≤ 0 ∨ 0x10000 ≤ b := of_decide_eq_true f.1; omega
    · have c1 : 0xB000 - 48 ≤ a := c1; have c2 : a < 0xB000 := c2; have w : translate (memory [(0xA08, 0x3000)]) 0x6000 a = some p := w
      rw [low_of ti (by omega)] at w; cases w; dsimp only at e; omega
  have : t.mem 0x2FF8 = memory [(0xA08, 0x3000)] 0x2FF8 := this
  rw [g] at this; revert this; decide +kernel
/-- a page of ring 3 is the page at 0x7000, in which its own page tables lie. `b`: a secret at 0x5000 -/
def leaky (b : Nat) : State UInt8 := machine [(0x7008, 0x8067), (0x8000, 0x9067), (0x9000, 0x7067), (0x5000, b)] 0x40000010 0xE7
/-- **4 is false**: two machines that differ only in the byte at 0x5000, which ring 3 cannot see. It writes one byte into its page tables, and then it sees it, at 0x80005000 -/
theorem blind_bad : ¬ ClaimBlind (fun s => s = leaky 0 ∨ s = leaky 1) demo := fun claim => by
  have cl : closed 36 0x6000 0xA000 (fun a size => decide (a + size ≤ 0x5000 ∨ 0x5001 ≤ a)) (leaky 0).mem 4 (bits 12 40 (leaky 0).rights.cr3 * 4096) ⟨0, true, true, true⟩ = true := by decide +kernel
  have eq : ∀ (q : Nat), q < 0x5000 ∨ 0x5001 ≤ q → (leaky 1).mem q = (leaky 0).mem q := fun q h => by
    show memory _ q = memory _ q; unfold memory; dsimp only
    by_cases e : q / 8 * 8 = 0x5000
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ q = 0x5001 + k := ⟨q - 0x5001, by omega, by omega⟩
      have : ∀ (k : Nat), k < 7 → memory [(0x7008, 0x8067), (0x8000, 0x9067), (0x9000, 0x7067), (0x5000, 1)] (0x5001 + k) = memory [(0x7008, 0x8067), (0x8000, 0x9067), (0x9000, 0x7067), (0x5000, 0)] (0x5001 + k) := by decide +kernel
      exact this k hk
    · simp only [List.cons_append, List.nil_append, List.lookup_cons, show (q / 8 * 8 == 0x5000) = false by simpa using e]
  have T := fun (a : Nat) => translate_closed cl (m' := (leaky 1).mem) (fun q h1 h2 => eq q (by omega)) a
  have A : Alike (leaky 0) (leaky 1) := ⟨rfl, rfl, rfl, fun a => (T a).1, fun a p h u => eq _ (by obtain ⟨b, size, f, _, _⟩ := (T a).2 p h u; have f := of_decide_eq_true f; omega), rfl⟩
  have B := claim 1 (fun _ => 1) _ _ (.inl rfl) (.inr rfl) (by decide) A
  have w : translate (demo 1 (leaky 0)).mem (demo 1 (leaky 0)).rights.cr3 0x80005000 = some ⟨0x5000, true, true, true⟩ := by decide +kernel
  have := B.2.2.2.2.1 _ _ w rfl; revert this; decide +kernel
/-- the stack segment of ring 3 cannot be written -/
def stiff : State UInt8 := machine [(0x818, 0x00CFF1000000FFFF)] 0x40002000 0
/-- **5 is false**: `iretq` is a fault, the program never goes on -/
theorem back_bad : ¬ ClaimBack (fun s => s = stiff) := fun claim => by
  obtain ⟨t, u, h1, h2, _⟩ := claim stiff 14 0x40001000 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have : (match trap stiff .other 14 0x40001000 none with | .goes t => (iretq t).has (fun _ => true) | _ => true) = false := by decide +kernel
  rw [h1] at this; dsimp only at this; rw [h2] at this; cases this
end Level
