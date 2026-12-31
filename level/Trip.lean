-- SPDX-License-Identifier: GPL-2.0-only
import Slice
/-! # Up and down, in the machine
**`up_way`**: a trap out of ring 3, whatever the reason, and then our bytes in ring 0: the program lies on our stack, with all of its registers (`Stopped`), and nothing else has changed. **`down_way`**: a program lies there; our bytes and `iretq`: it runs in ring 3 with these registers. The trap and `iretq` are those of Level.lean, all other instructions are Kraken's, and every address goes through the page tables. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
/-- the window `W` in which our code works, with the tables `o`: its addresses lead to themselves, the page tables are not in it, our bytes lie there, and below the end of the stack there are 176 bytes that belong to nothing else -/
structure Ready (W : Nat → Bool) (o : Ours) (s : State MachineData) : Prop where
  ident : Ident (translate s.mem s.rights.cr3) W
  tables : ∀ (q : Nat), o.tlo ≤ q → q < o.thi → W q = false
  code : Lies W o.stubs s.mem
  stack : (176 ≤ o.stack) ∧ (o.stack < 2 ^ 64) ∧ (Room W o.stubs (o.stack - 176) o.stack)
  apart : ∀ (q : Nat), o.stack - 176 ≤ q → q < o.stack → (q < o.gdtAt ∨ o.gdtAt + 56 ≤ q) ∧ (q < o.idtAt ∨ o.idtAt + 4096 ≤ q) ∧ (q < o.tssAt ∨ o.tssAt + 104 ≤ q)
/-- the registers as Kraken sees them -/
def dOf (t : State MachineData) : MachineData := (shape.get t.at'.rip (t.at'.flags &&& free) t.at'.rsp t.others).1
theorem dOf_rsp (t : State MachineData) (h : t.at'.rsp < 2 ^ 64) : (rg (dOf t) 4).toNat = t.at'.rsp := by
  unfold rg; show (UInt64.ofNat t.at'.rsp).toNat = _; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
theorem dOf_other (t : State MachineData) {k : Nat} (h : k < 16) (n : k ≠ 4) : rg (dOf t) k = rg t.others k := by
  unfold rg; revert n; cases16 h <;> intro n <;> first | rfl | exact absurd rfl n
/-- the memory of our tables: page tables, segments, gates, task state. If nothing of it has changed, they are as good as before -/
theorem Good.keep2 {U : Type} {o : Ours} {s t : State U} (G : Good o s) (r : t.rights = s.rights) (same : ∀ (q : Nat), ((o.tlo ≤ q ∧ q < o.thi) ∨ (o.gdtAt ≤ q ∧ q < o.gdtAt + 56) ∨ (o.idtAt ≤ q ∧ q < o.idtAt + 4096) ∨ (o.tssAt ≤ q ∧ q < o.tssAt + 104)) → t.mem q = s.mem q) :
    (Good o t) ∧ (∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a) := by
  have tab : ∀ (q : Nat), o.tlo ≤ q → q < o.thi → t.mem q = s.mem q := fun q h1 h2 => same q (.inl ⟨h1, h2⟩)
  have e : ∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a := fun a => by rw [r]; exact (translate_closed G.closed tab a).1
  have rd : ∀ {a size b : Nat}, Flat s a size b → (∀ (q : Nat), b ≤ q → q < b + size → t.mem q = s.mem q) → ∀ {k : Nat}, k + 8 ≤ size → t.read (a + k) = s.read (a + k) := fun F h k l => by
    rw [F.read l, (F.keep e).read l]; exact word_congr fun i hi => h _ (by omega) (by omega)
  have g1 := fun q (h1 : o.gdtAt ≤ q) h2 => same q (.inr (.inl ⟨h1, h2⟩)); have g2 := fun q (h1 : o.idtAt ≤ q) h2 => same q (.inr (.inr (.inl ⟨h1, h2⟩))); have g3 := fun q (h1 : o.tssAt ≤ q) h2 => same q (.inr (.inr (.inr ⟨h1, h2⟩)))
  have ln : ∀ {sel : Nat}, sel / 8 * 8 + 8 ≤ 56 → line t sel = line s sel := fun h => by unfold line; rw [r]; exact rd G.gdt g1 h
  refine ⟨⟨by rw [r]; exact closed_same tab _ _ _ G.closed, by rw [r]; exact G.gdt.keep e, by rw [r]; exact G.idt.keep e, by rw [r]; exact G.tss.keep e, G.stack.keep e, fun i hi => by rw [e]; exact G.pieces i hi, fun n hn => ?_, by rw [ln (by decide)]; exact G.code, by rw [ln (by decide)]; exact G.data3, by rw [ln (by decide)]; exact G.code3,
    by rw [r, rd G.tss g3 (by decide)]; exact G.task, by rw [r]; exact G.ends, G.round, G.inside, G.apart⟩, e⟩
  rw [← G.gates n hn]; unfold gate; rw [r, rd G.idt g2 (k := 16 * n) (by omega), Nat.add_assoc, rd G.idt g2 (k := 16 * n + 8) (by omega)]
/-- after a step the address and rsp are numbers of 64 bits -/
theorem steps0_small {fetch : Fetch} {c : Nat → Choice × Bool} {t : State MachineData} (h1 : t.at'.rip < 2 ^ 64) (h2 : t.at'.rsp < 2 ^ 64) : ∀ {n : Nat} {u : State MachineData}, steps0 fetch c n t = some u → (u.at'.rip < 2 ^ 64) ∧ (u.at'.rsp < 2 ^ 64) := by
  intro n; cases n with
  | zero => intro u h; cases h; exact ⟨h1, h2⟩
  | succ n =>
    intro u h; obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h; unfold step0 at h; obtain ⟨⟨w, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨w.2.toUInt64.toNat_lt, w.1.regs.rsp.toNat_lt⟩
/-- **what our code does on the flat memory it does in the machine** -/
theorem ours_run {W : Nat → Bool} {base o : Nat} {t : State MachineData} (I : Ident (translate t.mem t.rights.cr3) W) (tab : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = t.mem q) → translate m t.rights.cr3 = translate t.mem t.rights.cr3)
    (e : t.at'.rip = base + o) (h1 : base + o < 2 ^ 64) (h2 : t.at'.rsp < 2 ^ 64) {Q : MachineData → Nat → Mem → Prop} (G : Goes W (ours' base) (dOf t) o t.mem Q) (c : Nat → Choice) :
    ∃ (n : Nat) (u : State MachineData) (d' : MachineData) (o' : Nat) (m' : Mem), (steps0 (ours' base).fetch (fun i => (c i, false)) n t = some u) ∧ (Q d' o' m') ∧ (u.at'.rip = (base + o') % 2 ^ 64) ∧ (u.at'.rsp = (rg d' 4).toNat) ∧
      (∀ (k : Nat), k < 16 → k ≠ 4 → rg u.others k = rg d' k) ∧ (u.others.zmms = d'.zmms) ∧ (∀ (q : Nat), W q = true → u.mem q = m' q) ∧ (Kept W t u) := by
  obtain ⟨n, d', o', m', g1, g2⟩ := G c
  have A : Agree W (At W (ours' base) (dOf t) o t.mem) t := ⟨by show (_, Int64.ofNat (base + o)) = _; rw [← e]; rfl, rfl⟩
  obtain ⟨u, u1, ⟨u2, u3⟩, u4⟩ := flat_steps (fetch_steady (ours' base)) I A tab g1
  obtain ⟨s1, s2⟩ := steps0_small (by rw [e]; exact h1) h2 u1
  have p1 : { d' with dmem := ∅ } = dOf u := congrArg Prod.fst u2
  have p2 : Int64.ofNat (base + o') = Int64.ofNat u.at'.rip := congrArg Prod.snd u2
  have r : ∀ (k : Nat), rg d' k = rg (dOf u) k := fun k => by rw [← p1]; unfold rg; rfl
  refine ⟨n, u, d', o', m', u1, g2, ?_, ?_, fun k k1 k2 => ?_, ?_, fun q hq => ?_, u4⟩
  · have := congrArg (fun x : Int64 => x.toBitVec.toNat) p2; simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this; rw [this]; exact (Nat.mod_eq_of_lt s1).symm
  · rw [r, dOf_rsp u s2]
  · rw [r, dOf_other u k1 k2]
  · exact (congrArg MachineData.zmms p1).symm
  · have z : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (I.high q hq)
    have := (window_at W m' (BitVec.ofNat 64 q)).symm.trans ((congrArg (fun d : DataMem => d[BitVec.ofNat 64 q]?) u3).trans (window_at W u.mem _)); unfold bytesOf at this; rw [z, if_pos hq, if_pos hq] at this; exact (Option.some.inj this).symm
theorem eight {Q : Nat → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) (h5 : Q 5) (h6 : Q 6) (h7 : Q 7) : ∀ (i : Nat), i < 8 → Q i := fun i hi => by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
section
variable {W : Nat → Bool} {o : Ours} {s : State MachineData}
/-- the page tables do not change if only the window does -/
theorem Ready.same (R : Ready W o s) (G : Good o s) (m : Mem) (h : ∀ (q : Nat), W q = false → m q = s.mem q) : translate m s.rights.cr3 = translate s.mem s.rights.cr3 := funext fun a => (translate_closed G.closed (fun q h1 h2 => h q (R.tables q h1 h2)) a).1
theorem Ready.stackAt (R : Ready W o s) (G : Good o s) : o.stackAt = o.stack - 48 := by
  have h := G.stack 0 (by decide); obtain ⟨b1, _, b3⟩ := R.stack; obtain ⟨p, h1, h2, _⟩ := R.ident.here (o.stack - 48) (b3.2 _ (by omega) (by omega)).1
  rw [Nat.add_zero, h1] at h; have h : p.place = _ := Option.some.inj h; omega
/-- what a trap has put on the stack -/
theorem trap_words (R : Ready W o s) (G : Good o s) (r : s.ring = 3) {why : Cause} {n rip : Nat} {code : Option Nat} {t : State MachineData} (hn : n < 256) (h : trap s why n rip code = .goes t)
    (small : (rip < 2 ^ 64) ∧ (s.at'.cs < 2 ^ 64) ∧ (s.at'.flags < 2 ^ 64) ∧ (s.at'.rsp < 2 ^ 64) ∧ (s.at'.ss < 2 ^ 64) ∧ (∀ x, code = some x → x < 2 ^ 64)) :
    (t.at' = ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩) ∧ (t.others = s.others) ∧ (t.rights = s.rights) ∧ (word t.mem (o.stack - 40) = rip) ∧ (word t.mem (o.stack - 32) = s.at'.cs) ∧ (word t.mem (o.stack - 24) = s.at'.flags) ∧ (word t.mem (o.stack - 16) = s.at'.rsp) ∧ (word t.mem (o.stack - 8) = s.at'.ss) ∧
      (∀ x, code = some x → word t.mem (o.stack - 48) = x) ∧ (∀ (q : Nat), (q < o.stack - 48 ∨ o.stack ≤ q) → t.mem q = s.mem q) := by
  have op : why = .asked → (n = 128) ∧ (code = none ∨ True) := fun e => by
    refine ⟨?_, .inr trivial⟩; subst e; by_cases q : n = 128; exact q
    exfalso; obtain ⟨_, e2, _⟩ := G.ends; have t1 : s.there (s.rights.idt + 16 * n) 16 = true := G.idt.there (by omega)
    unfold trap at h; simp only [G.gates n hn, e2, t1, r, if_neg q] at h; rw [if_neg (by omega)] at h; simp at h
  have h := (trap_good G r why n rip code hn fun e => (op e).1).symm.trans h; have h := Answer.goes.inj h; subst h
  obtain ⟨b1, b2, b3⟩ := R.stack; have sa := R.stackAt G; obtain ⟨x1, x2, x3, x4, x5, x6⟩ := small
  have len : (pushed s rip code).length = 8 * (5 + code.toList.length) := by cases code <;> simp [pushed, bytes]
  have lc : code.toList.length ≤ 1 := by cases code <;> simp
  have F : Flat s (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code).length (o.stack - 8 * (5 + code.toList.length)) := fun i hi => by
    rw [len] at hi; have := G.stack (48 - 8 * (5 + code.toList.length) + i) (by omega); rw [sa, show o.stack - 48 + (48 - 8 * (5 + code.toList.length) + i) = o.stack - 8 * (5 + code.toList.length) + i by omega] at this; exact this
  have m := F.write; rw [len] at m
  have wd : ∀ (j x : Nat), j < 5 + code.toList.length → x < 2 ^ 64 → (∀ (i : Nat), i < 8 → (pushed s rip code).getD (8 * j + i) 0 = UInt8.ofNat (x / 256 ^ i)) → word (s.write (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code)).mem (o.stack - 8 * (5 + code.toList.length) + 8 * j) = x := fun j x hj hx h =>
    word_bytes hx fun i hi => by rw [m, if_pos (by omega), show o.stack - 8 * (5 + code.toList.length) + 8 * j + i - (o.stack - 8 * (5 + code.toList.length)) = 8 * j + i by omega]; exact h i hi
  refine ⟨rfl, rfl, rfl, ?_⟩; dsimp only
  cases code with
  | none =>
    have w0 := wd 0 rip (by simp) x1 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w1 := wd 1 s.at'.cs (by simp) x2 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w2 := wd 2 s.at'.flags (by simp) x3 (eight rfl rfl rfl rfl rfl rfl rfl rfl)
    have w3 := wd 3 s.at'.rsp (by simp) x4 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w4 := wd 4 s.at'.ss (by simp) x5 (eight rfl rfl rfl rfl rfl rfl rfl rfl)
    simp only [Option.toList_none, List.length_nil, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at w0 w1 w2 w3 w4 m ⊢
    refine ⟨w0, by rw [show o.stack - 32 = o.stack - 40 + 8 by omega]; exact w1, by rw [show o.stack - 24 = o.stack - 40 + 16 by omega]; exact w2, by rw [show o.stack - 16 = o.stack - 40 + 24 by omega]; exact w3, by rw [show o.stack - 8 = o.stack - 40 + 32 by omega]; exact w4, fun x h => (by cases h), fun q h => (m q).trans (if_neg (by omega))⟩
  | some x =>
    have w5 := wd 0 x (by simp) (x6 x rfl) (eight rfl rfl rfl rfl rfl rfl rfl rfl)
    have w0 := wd 1 rip (by simp) x1 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w1 := wd 2 s.at'.cs (by simp) x2 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w2 := wd 3 s.at'.flags (by simp) x3 (eight rfl rfl rfl rfl rfl rfl rfl rfl)
    have w3 := wd 4 s.at'.rsp (by simp) x4 (eight rfl rfl rfl rfl rfl rfl rfl rfl); have w4 := wd 5 s.at'.ss (by simp) x5 (eight rfl rfl rfl rfl rfl rfl rfl rfl)
    simp only [Option.toList_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at w0 w1 w2 w3 w4 w5 m ⊢
    refine ⟨by rw [show o.stack - 40 = o.stack - 48 + 8 by omega]; exact w0, by rw [show o.stack - 32 = o.stack - 48 + 16 by omega]; exact w1, by rw [show o.stack - 24 = o.stack - 48 + 24 by omega]; exact w2, by rw [show o.stack - 16 = o.stack - 48 + 32 by omega]; exact w3, by rw [show o.stack - 8 = o.stack - 48 + 40 by omega]; exact w4,
      fun y h => by cases h; exact w5, fun q h => (m q).trans (if_neg (by omega))⟩
/-- **Up**: a trap out of ring 3, and then the first bytes of our code: the program lies on our stack, all of it; we are in ring 0 behind `save`, with the same registers but rsp; nothing else in memory has changed. `code`: there is one if and only if the processor gives one for `n` -/
theorem up_way (R : Ready W o s) (G : Good o s) (r : s.ring = 3) {why : Cause} {n rip : Nat} {code : Option Nat} {t : State MachineData} (hn : n < 256) (hc : code.isSome = coded n) (h : trap s why n rip code = .goes t)
    (small : (rip < 2 ^ 64) ∧ (s.at'.cs < 2 ^ 64) ∧ (s.at'.flags < 2 ^ 64) ∧ (s.at'.rsp < 2 ^ 64) ∧ (s.at'.ss < 2 ^ 64) ∧ (∀ x, code = some x → x < 2 ^ 64)) (c : Nat → Choice) :
    ∃ (k : Nat) (u : State MachineData), (steps0 (ours' o.stubs).fetch (fun i => (c i, false)) k t = some u) ∧ (Stopped o.stack u.mem { s.at' with rip := rip } (rg s.others) n code) ∧
      (u.at'.rip = o.stubs + 0x1017) ∧ (u.at'.cs = 8) ∧ (u.at'.rsp = o.stack - 176) ∧ (bit 9 u.at'.flags = false) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg u.others i = rg s.others i) ∧ (u.others.zmms = s.others.zmms) ∧
      (u.rights = s.rights) ∧ (∀ (q : Nat), (q < o.stack - 176 ∨ o.stack ≤ q) → u.mem q = s.mem q) := by
  obtain ⟨t1, t2, t3, w0, w1, w2, w3, w4, w5, tm⟩ := trap_words R G r hn h small; obtain ⟨b1, b2, b3⟩ := R.stack; have cr := R.code.room
  have T : translate t.mem t.rights.cr3 = translate s.mem s.rights.cr3 := by rw [t3]; exact R.same G _ fun q hq => tm q (by by_cases z : o.stack - 176 ≤ q ∧ q < o.stack; (have := (b3.2 q z.1 z.2).1; rw [hq] at this; cases this); omega)
  have A : Lies W o.stubs t.mem := R.code.keep fun q h1 h2 => tm q (by by_cases z : o.stack - 176 ≤ q ∧ q < o.stack; (have := (b3.2 q z.1 z.2).2; omega); omega)
  have t4 : t.at'.rsp = if coded n then o.stack - 48 else o.stack - 40 := by rw [t1, ← hc]; cases code <;> simp
  have t5 : t.at'.rsp < 2 ^ 64 := by rw [t4]; split <;> omega
  obtain ⟨k, u, d', o', m', u1, ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, v1, v2, v3, v4, v5, v6⟩ := ours_run (o := 16 * n) (by rw [T]; exact R.ident)
    (fun m hm => by rw [T, t3]; exact R.same G m fun q hq => (hm q hq).trans (tm q (by by_cases z : o.stack - 176 ≤ q ∧ q < o.stack; (have := (b3.2 q z.1 z.2).1; rw [hq] at this; cases this); omega)))
    (by rw [t1]) (by omega) t5 (save_flat (d := dOf t) hn A b1 b3 (by rw [dOf_rsp t t5]; exact t4)) c
  have um : ∀ (q : Nat), o.stack - 176 ≤ q → q < o.stack → u.mem q = m' q := fun q h1 h2 => v5 q (b3.2 q h1 h2).1
  have hi : ∀ (a : Nat), o.stack - 40 ≤ a → a + 8 ≤ o.stack → word u.mem a = word t.mem a := fun a h1 h2 => word_congr fun j hj => (um _ (by omega) (by omega)).trans (q8 _ (.inr (by omega)))
  have rs : ∀ (i : Nat), i < 16 → i ≠ 4 → rg (dOf t) i = rg s.others i := fun i h1 h2 => by rw [dOf_other t h1 h2, t2]
  refine ⟨k, u, u1, ⟨(hi _ (by omega) (by omega)).trans w4, (hi _ (by omega) (by omega)).trans w3, (hi _ (by omega) (by omega)).trans w2, (hi _ (by omega) (by omega)).trans w1, (hi _ (by omega) (by omega)).trans w0, ?_, ?_, fun i hi => ?_⟩, ?_, ?_, ?_, ?_, fun i h1 h2 => ?_, ?_, v6.rights.trans t3, fun q hq => ?_⟩
  · refine (word_congr fun j hj => um _ (by omega) (by omega)).trans (q5.trans ?_)
    cases code with
    | none => rw [← hc]; rfl
    | some x => rw [← hc]; exact w5 x rfl
  · exact (word_congr fun j hj => um _ (by omega) (by omega)).trans q6
  · have hi' : i < order.length := hi; have z := (by decide : ∀ (r : Nat), r ∈ order → (r < 16) ∧ (r ≠ 4)) _ (List.getElem_mem hi')
    exact (read_congr fun j hj => um _ (by omega) (by omega)).trans ((q7 i hi).trans (rs _ z.1 z.2))
  · rw [v1, q1]; omega
  · rw [v6.cs, t1]
  · rw [v2, q2]
  · have h1 := congrArg (Nat.testBit · 9) v6.flags; simp only [Nat.testBit_and] at h1
    rw [show Nat.testBit 0x3E7300 9 = true by decide, Bool.and_true, Bool.and_true, t1] at h1; have h2 := entered_off s.at'.flags; unfold bit at h2 ⊢; rw [← Nat.testBit_eq_decide_div_mod_eq] at h2 ⊢; exact h1.trans h2
  · exact (v3 i h1 h2).trans ((q3 i h1 h2).trans (rs i h1 h2))
  · exact v4.trans (q4.trans (by rw [← t2]; rfl))
  · by_cases w : W q = true
    · exact (v5 q w).trans ((q8 q (by omega)).trans (tm q (by omega)))
    · exact (v6.mem q (by simpa using w)).trans (tm q (by omega))
/-- `iretq` in ring 0 to a frame of ring 3, with our tables -/
theorem iretq_good (R : Ready W o s) (G : Good o s) (cs : s.at'.cs = 8) (nt : bit 14 s.at'.flags = false) (sp : s.at'.rsp = o.stack - 40) {f : Frame} (w0 : word s.mem (o.stack - 40) = f.rip) (w1 : word s.mem (o.stack - 32) = f.cs) (w2 : word s.mem (o.stack - 24) = f.flags) (w3 : word s.mem (o.stack - 16) = f.rsp) (w4 : word s.mem (o.stack - 8) = f.ss)
    (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) : iretq s = .goes { s with at' := f } := by
  obtain ⟨b1, b2, b3⟩ := R.stack; have sa := R.stackAt G; obtain ⟨e1, _, _⟩ := G.ends
  have rd : ∀ (k : Nat), k + 8 ≤ 48 → s.read (o.stack - 48 + k) = word s.mem (o.stack - 48 + k) := fun k h => by have := G.stack.read h; rwa [sa] at this
  have fr : frameAt s s.at'.rsp = f := by
    unfold frameAt; rw [sp, show o.stack - 40 = o.stack - 48 + 8 by omega, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, rd _ (by decide), rd _ (by decide), rd _ (by decide), rd _ (by decide), rd _ (by decide)]
    rw [show o.stack - 48 + 8 = o.stack - 40 by omega, show o.stack - 48 + (8 + 8) = o.stack - 32 by omega, show o.stack - 48 + (8 + 16) = o.stack - 24 by omega, show o.stack - 48 + (8 + 24) = o.stack - 16 by omega, show o.stack - 48 + (8 + 32) = o.stack - 8 by omega, w0, w1, w2, w3, w4, hc, hs, ← hc, ← hs, show f.cs % 65536 = f.cs by rw [hc], show f.ss % 65536 = f.ss by rw [hs]]
  have t0 : s.there s.at'.rsp 40 = true := by rw [sp]; have := G.stack.there (k := 8) (n := 40) (by decide); rwa [show o.stack - 48 + 8 = o.stack - 40 by omega] at this
  have t1 : s.there (s.rights.gdt + 0x20) 8 = true := G.gdt.there (by decide)
  have t2 : s.there (s.rights.gdt + 0x18) 8 = true := G.gdt.there (by decide)
  have n1 : named s 0x23 = true := by unfold named; rw [e1]; decide
  have n2 : named s 0x1B = true := by unfold named; rw [e1]; decide
  have rg' : s.ring = 0 := by unfold State.ring; rw [cs]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ : (isCode 0x00AFFB000000FFFF = true) ∧ (conforming 0x00AFFB000000FFFF = false) ∧ (present 0x00AFFB000000FFFF = true) ∧ (long 0x00AFFB000000FFFF = true) ∧ (marked 0x00AFFB000000FFFF = true) ∧ (ringOf 0x00AFFB000000FFFF = 3) := by decide
  obtain ⟨c1, c2, c3, c4⟩ : (isData 0x00CFF3000000FFFF = true) ∧ (present 0x00CFF3000000FFFF = true) ∧ (marked 0x00CFF3000000FFFF = true) ∧ (ringOf 0x00CFF3000000FFFF = 3) := by decide
  unfold iretq; simp only [rg', fr, t0, nt, hc, hs, G.code3, G.data3, n1, n2, a1, a2, a3, a4, a5, a6, c1, c2, c3, c4, hp, hf]; simp [t1, t2]; rw [← hc, ← hs]
/-- **Down**: a program lies on our stack; `rdi` leads to it; our code at `load`, and `iretq`: it runs in ring 3 with the registers that lay there; no byte of memory has changed -/
theorem down_way (R : Ready W o s) (G : Good o s) (cs : s.at'.cs = 8) (nt : bit 14 s.at'.flags = false) (sp : s.at'.rsp < 2 ^ 64) (ip : s.at'.rip = o.stubs + 0x1040) (di : (rg s.others 7).toNat = o.stack - 176)
    {f : Frame} {regs : Nat → UInt64} {n : Nat} {code : Option Nat} (P : Stopped o.stack s.mem f regs n code) (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) (c : Nat → Choice) :
    ∃ (k : Nat) (u v : State MachineData), (steps0 (ours' o.stubs).fetch (fun i => (c i, false)) k s = some u) ∧ (u.at'.rip = o.stubs + 0x1066) ∧ (iretq u = .goes v) ∧
      (v.at' = f) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regs i) ∧ (v.others.zmms = s.others.zmms) ∧ (v.rights = s.rights) ∧ (v.mem = s.mem) := by
  obtain ⟨b1, b2, b3⟩ := R.stack; have cr := R.code.room
  obtain ⟨k, u, d', o', m', u1, ⟨q1, q2, q3, q4, q5⟩, v1, v2, v3, v4, v5, v6⟩ := ours_run (o := 0x1040) R.ident (R.same G) ip (by omega) sp (load_flat (d := dOf s) R.code b1 b3 b2 (by rw [dOf_other s (by decide) (by decide)]; exact di)) c
  subst q5
  have um : u.mem = s.mem := funext fun q => by by_cases w : W q = true; exact v5 q w; exact v6.mem q (by simpa using w)
  have Gu := (G.keep2 (t := u) v6.rights fun q _ => by rw [um]).1
  have Ru : Ready W o u := ⟨by rw [um, v6.rights]; exact R.ident, R.tables, by rw [um]; exact R.code, R.stack, R.apart⟩
  have ntu : bit 14 u.at'.flags = false := by
    have h1 := congrArg (Nat.testBit · 14) v6.flags; simp only [Nat.testBit_and] at h1
    rw [show Nat.testBit 0x3E7300 14 = true by decide, Bool.and_true, Bool.and_true] at h1; unfold bit at nt ⊢; rw [← Nat.testBit_eq_decide_div_mod_eq] at nt ⊢; exact h1.trans nt
  refine ⟨k, u, { u with at' := f }, u1, by rw [v1, q1]; omega, iretq_good Ru Gu (v6.cs.trans cs) ntu (v2.trans q2) (by rw [um]; exact P.rip) (by rw [um]; exact P.cs) (by rw [um]; exact P.flags) (by rw [um]; exact P.rsp) (by rw [um]; exact P.ss) hc hs hp hf, rfl, fun i h1 h2 => ?_, v4.trans q4, v6.rights, um⟩
  obtain ⟨j, hj, e⟩ : ∃ (j : Nat) (h : j < 15), order[j]'h = i := by
    have : ∀ (i : Nat), i < 16 → i ≠ 4 → ∃ (j : Fin 15), order[j.val]'j.isLt = i := by decide
    obtain ⟨j, e⟩ := this i h1 h2; exact ⟨j.val, j.isLt, e⟩
  subst e; exact (v3 _ h1 h2).trans ((q3 j hj).trans (P.regs j hj))
end
end Level
