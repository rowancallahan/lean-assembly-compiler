-- SPDX-License-Identifier: GPL-2.0-only
import Trip
/-! # An NMI stops the machine, whenever it comes
The pieces 2 (NMI), 8 (double fault) and 18 (machine check) are `hlt` and a `jmp` back to it. **`stop_inside`**: at any `Moment` in our code such a trap leads there and changes at most the 224 bytes below the end of our stack; **`stop_outside`**: out of ring 3, too. And from there nothing else ever runs, no `iretq`: `Halted`. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
/-- the machine has stopped at piece `n`: after any number of steps it is still there, in ring 0, at `hlt` or at the `jmp` back to it; no byte of memory changes any more, no register of `Rights`, and no interrupt can come -/
def Halted (o : Ours) (n : Nat) (t : State MachineData) : Prop := ∀ (c : Nat → Choice) (k : Nat), ∃ u, (steps (ours' o.stubs) c k t = some u) ∧ (u.at'.rip = o.stubs + 16 * n ∨ u.at'.rip = o.stubs + 16 * n + 1) ∧ (u.ring = 0) ∧ (u.mem = t.mem) ∧ (u.rights = t.rights) ∧ (bit 9 u.at'.flags = false)
section
variable {W : Nat → Bool} {o : Ours} {s : State MachineData}
theorem stops_lt {n : Nat} (h : stops n = true) : n < 256 := by unfold stops at h; have := of_decide_eq_true h; omega
theorem back6 : x86Imm32 (.ofNat (4294967296 - 6)) (.ofNat ((4294967296 - 6) / 256)) (.ofNat ((4294967296 - 6) / 65536)) (.ofNat ((4294967296 - 6) / 16777216)) = -6 := by decide +kernel
theorem dec_jmp6 (pc : Int64) : decode pc (0xE9 :: le4 (4294967296 - 6)) = some (dW (.jmp (.rel (.int64 (-6)))) 5) := by rw [← back6]; rfl
/-- the loop -/
theorem halted {t : State MachineData} {n : Nat} (st : stops n = true) (I : Ident (translate t.mem t.rights.cr3) W) (tab : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = t.mem q) → translate m t.rights.cr3 = translate t.mem t.rights.cr3) (A : Lies W o.stubs t.mem)
    (ip : t.at'.rip = o.stubs + 16 * n) (r : t.ring = 0) (off : bit 9 t.at'.flags = false) (sp : t.at'.rsp < 2 ^ 64) : Halted o n t := by
  have hn := stops_lt st; have cr := A.room
  have at0 : ∀ (x : Nat), x < 16 → wayLines (16 * n + x) = if x = 0 then some [0xF4] else if x = 1 then some (0xE9 :: le4 (4294967296 - 6)) else none := fun x h => by
    unfold wayLines; rw [if_pos (by omega), show (16 * n + x) / 16 = n by omega, show (16 * n + x) % 16 = x by omega]; unfold piece; rw [if_pos st]
  have l0 : wayLines (16 * n) = some [0xF4] := at0 0 (by decide)
  have l1 : wayLines (16 * n + 1) = some (0xE9 :: le4 (4294967296 - 6)) := at0 1 (by decide)
  intro c k
  suffices h : ∃ u, (steps (ours' o.stubs) c k t = some u) ∧ (u.at'.rip = o.stubs + 16 * n ∨ u.at'.rip = o.stubs + 16 * n + 1) ∧ (u.ring = 0) ∧ (u.mem = t.mem) ∧ (u.rights = t.rights) ∧ (bit 9 u.at'.flags = false) ∧ (u.at'.rsp < 2 ^ 64) from by
    obtain ⟨u, h1, h2, h3, h4, h5, h6, _⟩ := h; exact ⟨u, h1, h2, h3, h4, h5, h6⟩
  induction k with
  | zero => exact ⟨t, rfl, .inl ip, r, rfl, rfl, off, sp⟩
  | succ k ih =>
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    have go : ∀ {v : State MachineData}, step (ours' o.stubs) (c k) u = some v → steps (ours' o.stubs) c (k + 1) t = some v := fun h => by show (steps _ c k t).bind _ = _; rw [h1]; exact h
    have Au : Lies W o.stubs u.mem := h4 ▸ A
    rcases h2 with h2 | h2
    · refine ⟨halt u, go (step_special h2 (by show o.stubs + 16 * n < _; omega) l0 h3 (fun i hi => ?_) (fun _ => rfl) rfl rfl _), .inr (by rw [← h2]; rfl), h3, h4, h5, h6, h7⟩
      obtain ⟨g1, g2⟩ := (Au.next l0).there i hi; obtain ⟨p, p1, p2, _, p4⟩ := I.here _ g1; rw [h2, h4, h5]; exact ⟨p, p1, p4, by rw [p2, ← h4]; exact g2⟩
    · obtain ⟨d', g1, g2, _⟩ := f_jmp (c := c k) (d := dOf u) (o' := 16 * n) (Au.next l1) (dec_jmp6 _) (by
        show Int64.ofNat (o.stubs + (16 * n + 1 + 5)) + -6 = Int64.ofNat (o.stubs + 16 * n)
        rw [show o.stubs + (16 * n + 1 + 5) = o.stubs + 16 * n + 6 by omega, Int64.ofNat_add, show Int64.ofNat 6 = 6 from rfl, Int64.add_assoc, show (6 : Int64) + -6 = 0 by decide, Int64.add_zero])
      obtain ⟨v, v1, L⟩ := ours_steps (c := fun _ => c k) (n := 1) (t := u) (o := 16 * n + 1) (by rw [h4, h5]; exact I) (fun m hm => by rw [h5, h4]; exact tab m fun q hq => by rw [hm q hq, h4]) (by rw [h2, Nat.add_assoc]) (by omega) h7 g1
      exact ⟨v, go v1, .inl (by rw [L.rip]; omega), by unfold State.ring; rw [L.kept.cs]; exact h3, (funext fun q => by by_cases w : W q = true; exact L.mem q w; exact L.kept.mem q (by simpa using w)).trans h4, L.kept.rights.trans h5, (same_bit (by decide) L.kept.flags).trans h6,
        by rw [L.rsp, g2 4 (by decide), dOf_rsp u h7]; exact h7⟩
/-- what a trap does that comes in ring 0: it stays on the stack, rounds rsp down to a multiple of 16 and puts its numbers below it -/
theorem trap_ring0 (M : Moment W o s) {n rip : Nat} {code : Option Nat} (hn : n < 256) :
    trap s .other n rip code = .goes { s.write (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length)) (pushed s rip code) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length), s.at'.ss⟩ } := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ : (isCode 0x00AF9B000000FFFF = true) ∧ (conforming 0x00AF9B000000FFFF = false) ∧ (present 0x00AF9B000000FFFF = true) ∧ (long 0x00AF9B000000FFFF = true) ∧ (marked 0x00AF9B000000FFFF = true) ∧ (ringOf 0x00AF9B000000FFFF = 0) := by decide
  have G := M.good; obtain ⟨e1, e2, e3⟩ := G.ends; obtain ⟨k1, k2, _, k4⟩ := G.round; obtain ⟨b1, b2, b3⟩ := M.ready.stack; have lo := M.low; have hi := M.high
  have nm : named s 8 = true := by unfold named; rw [e1]; decide
  have can : canonical (o.stubs + 16 * n) = true := by unfold canonical; simp; omega
  have t1 : s.there (s.rights.idt + 16 * n) 16 = true := G.idt.there (by omega)
  have t2 : s.there (s.rights.gdt + 8) 8 = true := G.gdt.there (by decide)
  have t4 : s.writable (s.at'.rsp / 16 * 16 - 48) 48 = true := by
    unfold State.writable; refine List.all_eq_true.2 fun i hi => ?_; have hi := List.mem_range.1 hi
    obtain ⟨p, p1, _, p3, _⟩ := M.ready.ident.here _ (b3.2 (s.at'.rsp / 16 * 16 - 48 + i) (by omega) (by omega)).1; rw [p1]; exact p3
  unfold trap; simp only [G.gates n hn, e2, t1, G.code, nm, c1, c2, c3, c4, c5, c6, M.ring, can]
  rw [ite_eq_right (by omega)]; simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, false_and, and_false, or_false, false_or, t2]
  have t6 : canonical s.at'.rsp = true := by have := G.round.2.2.1; unfold canonical; simp; omega
  have five : 1 + (1 + (1 + (1 + (1 + code.toList.length)))) = 5 + code.toList.length := by omega
  simp [State.write, pushed]; simp [t4, t6, show ¬ s.at'.rsp / 16 * 16 < 48 by omega, Nat.add_comm, Nat.add_left_comm, five]
/-- **an NMI (or 8, or 18) in our code**, at any moment of it: the machine goes to the loop and stays there; nothing has changed in memory but in the 224 bytes below the end of our stack, and there only between `S - 224` and where rsp was -/
theorem stop_inside (M : Moment W o s) {n rip : Nat} {code : Option Nat} (st : stops n = true) :
    ∃ t, (trap s .other n rip code = .goes t) ∧ (Halted o n t) ∧ (∀ (q : Nat), (q < o.stack - 224 ∨ s.at'.rsp ≤ q) → t.mem q = s.mem q) := by
  have hn := stops_lt st; refine ⟨_, trap_ring0 M hn, ?_⟩
  obtain ⟨k1, _⟩ := M.good.round; obtain ⟨b1, b2, b3⟩ := M.ready.stack; have lo := M.low; have hi := M.high; have lc : code.toList.length ≤ 1 := by cases code <;> simp
  have len : (pushed s rip code).length = 8 * (5 + code.toList.length) := by cases code <;> simp [pushed, bytes]
  have F : Flat s (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length)) (pushed s rip code).length (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length)) := fun i hi => by
    rw [len] at hi; obtain ⟨p, p1, p2, _⟩ := M.ready.ident.here _ (b3.2 (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length) + i) (by omega) (by omega)).1; rw [p1, ← p2]; rfl
  have m := F.write; rw [len] at m
  have same : ∀ (q : Nat), (q < o.stack - 224 ∨ s.at'.rsp ≤ q) → (s.write (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length)) (pushed s rip code)).mem q = s.mem q := fun q hq => (m q).trans (if_neg (by omega))
  obtain ⟨G', R'⟩ := M.keep (t := { s.write (s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length)) (pushed s rip code) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, s.at'.rsp / 16 * 16 - 8 * (5 + code.toList.length), s.at'.ss⟩ }) rfl fun q hq => same q (by omega)
  exact ⟨halted st R'.ident (R'.same G') R'.code rfl (show 8 % 4 = 0 by decide) (entered_off _) (by dsimp only; omega), same⟩
/-- **and out of ring 3**: the program has ended, and all others with it -/
theorem stop_outside (R : Ready W o s) (G : Good o s) (r : s.ring = 3) {n rip : Nat} {code : Option Nat} (st : stops n = true) :
    ∃ t, (trap s .other n rip code = .goes t) ∧ (Halted o n t) ∧ (∀ (q : Nat), (q < o.stack - 48 ∨ o.stack ≤ q) → t.mem q = s.mem q) := by
  have hn := stops_lt st; refine ⟨_, trap_good G r .other n rip code hn (fun e => by cases e), ?_⟩
  obtain ⟨b1, b2, b3⟩ := R.stack; have sa := R.stackAt G; have lc : code.toList.length ≤ 1 := by cases code <;> simp
  have len : (pushed s rip code).length = 8 * (5 + code.toList.length) := by cases code <;> simp [pushed, bytes]
  have F : Flat s (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code).length (o.stack - 8 * (5 + code.toList.length)) := fun i hi => by
    rw [len] at hi; obtain ⟨p, p1, p2, _⟩ := R.ident.here _ (b3.2 (o.stack - 8 * (5 + code.toList.length) + i) (by omega) (by omega)).1; rw [p1, ← p2]; rfl
  have m := F.write; rw [len] at m
  have same : ∀ (q : Nat), (q < o.stack - 48 ∨ o.stack ≤ q) → (s.write (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code)).mem q = s.mem q := fun q hq => (m q).trans (if_neg (by omega))
  have M := trap_moment (t := { s.write (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩ }) (n := n) (code := code) R G rfl rfl same
  exact ⟨halted st M.ready.ident (M.ready.same M.good) M.ready.code rfl M.ring M.off (by dsimp only; omega), same⟩
end
end Level
