-- SPDX-License-Identifier: GPL-2.0-only
import Ring0
/-! # Up and down, in the machine
**`up_way`**: a trap out of ring 3, whatever the reason, and then our bytes in ring 0: the program lies on our stack, with all of its registers (`Stopped`), and nothing else has changed. **`down_way`**: a program lies there; our bytes and `iretq`: it runs in ring 3 with these registers. At each moment of both `Moment` holds. The trap, `iretq` and `mov` to a segment are those of Level.lean, all other instructions are Kraken's, and every address goes through the page tables. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
/-- the window `W` in which our code works, with the tables `o`: its addresses lead to themselves, the page tables are not in it, our bytes lie there, and below the end of the stack there are 224 bytes that belong to nothing else: 176 for a stopped program, 48 for an NMI -/
structure Ready (W : Nat → Bool) (o : Ours) (s : State MachineData) : Prop where
  ident : Ident (translate s.mem s.rights.cr3) W
  tables : ∀ (q : Nat), o.tlo ≤ q → q < o.thi → W q = false
  code : Lies W o.stubs s.mem
  stack : (224 ≤ o.stack) ∧ (o.stack < 2 ^ 64) ∧ (Room W o.stubs (o.stack - 224) o.stack)
  apart : ∀ (q : Nat), o.stack - 224 ≤ q → q < o.stack → (q < o.gdtAt ∨ o.gdtAt + 56 ≤ q) ∧ (q < o.idtAt ∨ o.idtAt + 4096 ≤ q) ∧ (q < o.tssAt ∨ o.tssAt + 104 ≤ q)
/-- **a moment in our code**, in ring 0 between a trap and `iretq`: our tables are as they should be, no interrupts, and rsp lies in the 176 bytes for the stopped program -/
structure Moment (W : Nat → Bool) (o : Ours) (s : State MachineData) : Prop where
  good : Good o s
  ready : Ready W o s
  ring : s.ring = 0
  off : bit 9 s.at'.flags = false
  nt : bit 14 s.at'.flags = false
  low : o.stack - 176 ≤ s.at'.rsp
  high : s.at'.rsp ≤ o.stack - 40
  eight : (o.stack - 40 - s.at'.rsp) % 8 = 0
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
    by rw [r, rd G.tss g3 (by decide)]; exact G.task, by rw [r]; exact G.ends, by rw [r]; exact G.switches, G.round, G.inside, G.apart, by have := G.pen; unfold State.writable at this ⊢; simp only [e]; exact this⟩, e⟩
  rw [← G.gates n hn]; unfold gate; rw [r, rd G.idt g2 (k := 16 * n) (by omega), Nat.add_assoc, rd G.idt g2 (k := 16 * n + 8) (by omega)]
/-- after a step the address and rsp are numbers of 64 bits -/
theorem steps0_small {fetch : Fetch} {c : Nat → Choice × Bool} {t : State MachineData} (h1 : t.at'.rip < 2 ^ 64) (h2 : t.at'.rsp < 2 ^ 64) : ∀ {n : Nat} {u : State MachineData}, steps0 fetch c n t = some u → (u.at'.rip < 2 ^ 64) ∧ (u.at'.rsp < 2 ^ 64) := by
  intro n; cases n with
  | zero => intro u h; cases h; exact ⟨h1, h2⟩
  | succ n =>
    intro u h; obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h; unfold step0 at h; obtain ⟨⟨w, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨w.2.toUInt64.toNat_lt, w.1.regs.rsp.toNat_lt⟩
/-- Kraken's registers, distance and flat memory, and the machine `u`, which was `t` before -/
structure Link (W : Nat → Bool) (base : Nat) (t u : State MachineData) (d : MachineData) (o : Nat) (m : Mem) : Prop where
  rip : u.at'.rip = (base + o) % 2 ^ 64
  rsp : u.at'.rsp = (rg d 4).toNat
  regs : ∀ (k : Nat), k < 16 → k ≠ 4 → rg u.others k = rg d k
  zmms : u.others.zmms = d.zmms
  mem : ∀ (q : Nat), W q = true → u.mem q = m q
  kept : Kept W t u
/-- **what our code does on the flat memory it does in the machine**: `n` steps -/
theorem ours_steps {W : Nat → Bool} {base o : Nat} {t : State MachineData} (I : Ident (translate t.mem t.rights.cr3) W) (tab : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = t.mem q) → translate m t.rights.cr3 = translate t.mem t.rights.cr3)
    (e : t.at'.rip = base + o) (h1 : base + o < 2 ^ 64) (h2 : t.at'.rsp < 2 ^ 64) {c : Nat → Choice} {n : Nat} {d' : MachineData} {o' : Nat} {m' : Mem}
    (g1 : flats W (ours' base).fetch (fun i => (c i, false)) n (At W (ours' base) (dOf t) o t.mem) = some (At W (ours' base) d' o' m')) : ∃ u, (steps (ours' base) c n t = some u) ∧ (Link W base t u d' o' m') := by
  have A : Agree W (At W (ours' base) (dOf t) o t.mem) t := ⟨by show (_, Int64.ofNat (base + o)) = _; rw [← e]; rfl, rfl⟩
  obtain ⟨u, u1, ⟨u2, u3⟩, u4⟩ := flat_steps (fetch_steady (ours' base)) I A tab g1
  obtain ⟨s1, s2⟩ := steps0_small (by rw [e]; exact h1) h2 u1
  have p1 : { d' with dmem := ∅ } = dOf u := congrArg Prod.fst u2
  have p2 : Int64.ofNat (base + o') = Int64.ofNat u.at'.rip := congrArg Prod.snd u2
  have r : ∀ (k : Nat), rg d' k = rg (dOf u) k := fun k => by rw [← p1]; unfold rg; rfl
  refine ⟨u, steps_of u1, ?_, ?_, fun k k1 k2 => ?_, ?_, fun q hq => ?_, u4⟩
  · have := congrArg (fun x : Int64 => x.toBitVec.toNat) p2; simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this; rw [this]; exact (Nat.mod_eq_of_lt s1).symm
  · rw [r, dOf_rsp u s2]
  · rw [r, dOf_other u k1 k2]
  · exact (congrArg MachineData.zmms p1).symm
  · have z : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (I.high q hq)
    have := (window_at W m' (BitVec.ofNat 64 q)).symm.trans ((congrArg (fun d : DataMem => d[BitVec.ofNat 64 q]?) u3).trans (window_at W u.mem _)); unfold bytesOf at this; rw [z, if_pos hq, if_pos hq] at this; exact (Option.some.inj this).symm
theorem ours_run {W : Nat → Bool} {base o : Nat} {t : State MachineData} (I : Ident (translate t.mem t.rights.cr3) W) (tab : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = t.mem q) → translate m t.rights.cr3 = translate t.mem t.rights.cr3)
    (e : t.at'.rip = base + o) (h1 : base + o < 2 ^ 64) (h2 : t.at'.rsp < 2 ^ 64) {J Q : MachineData → Nat → Mem → Prop} (G : GoesJ W (ours' base) J (dOf t) o t.mem Q) :
    Comes (ours' base) (fun u => ∃ (d : MachineData) (x : Nat) (y : Mem), (J d x y) ∧ (Link W base t u d x y)) t fun u => ∃ (d : MachineData) (x : Nat) (y : Mem), (Q d x y) ∧ (Link W base t u d x y) := fun c => by
  obtain ⟨n, d', o', m', g1, g2, g3⟩ := G c; obtain ⟨u, u1, u2⟩ := ours_steps I tab e h1 h2 g1
  exact ⟨n, u, u1, ⟨d', o', m', g2, u2⟩, fun j hj => by obtain ⟨e', x, y, f1, f2⟩ := g3 j hj; obtain ⟨v, v1, v2⟩ := ours_steps I tab e h1 h2 f1; exact ⟨v, v1, e', x, y, f2, v2⟩⟩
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
    (t.at' = ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩) ∧ (t.others = s.others) ∧ (t.rights = s.rights) ∧ (t.segs = s.segs) ∧ (word t.mem (o.stack - 40) = rip) ∧ (word t.mem (o.stack - 32) = s.at'.cs) ∧ (word t.mem (o.stack - 24) = s.at'.flags) ∧ (word t.mem (o.stack - 16) = s.at'.rsp) ∧ (word t.mem (o.stack - 8) = s.at'.ss) ∧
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
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; dsimp only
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
/-- `iretq` in ring 0 to a frame of ring 3, with our tables -/
theorem iretq_good (R : Ready W o s) (G : Good o s) (rg' : s.ring = 0) (nt : bit 14 s.at'.flags = false) (sp : s.at'.rsp = o.stack - 40) {f : Frame} (w0 : word s.mem (o.stack - 40) = f.rip) (w1 : word s.mem (o.stack - 32) = f.cs) (w2 : word s.mem (o.stack - 24) = f.flags) (w3 : word s.mem (o.stack - 16) = f.rsp) (w4 : word s.mem (o.stack - 8) = f.ss)
    (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) (hg : s.segs.fit 3 = true) : iretq s = .goes { s with at' := f } := by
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
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ : (isCode 0x00AFFB000000FFFF = true) ∧ (conforming 0x00AFFB000000FFFF = false) ∧ (present 0x00AFFB000000FFFF = true) ∧ (long 0x00AFFB000000FFFF = true) ∧ (marked 0x00AFFB000000FFFF = true) ∧ (ringOf 0x00AFFB000000FFFF = 3) := by decide
  obtain ⟨c1, c2, c3, c4⟩ : (isData 0x00CFF3000000FFFF = true) ∧ (present 0x00CFF3000000FFFF = true) ∧ (marked 0x00CFF3000000FFFF = true) ∧ (ringOf 0x00CFF3000000FFFF = 3) := by decide
  unfold iretq; simp only [rg', fr, t0, nt, hc, hs, G.code3, G.data3, n1, n2, a1, a2, a3, a4, a5, a6, c1, c2, c3, c4, hp, hf, hg]; simp [t1, t2]; rw [← hc, ← hs]
/-- a moment stays one if nothing has changed but these 224 bytes -/
theorem Moment.keep {t : State MachineData} (M : Moment W o s) (r : t.rights = s.rights) (m : ∀ (q : Nat), (q < o.stack - 224 ∨ o.stack ≤ q) → t.mem q = s.mem q) : (Good o t) ∧ (Ready W o t) := by
  obtain ⟨b1, b2, b3⟩ := M.ready.stack; have R := M.ready
  have G := M.good.keep2 r fun q hq => m q (by
    by_cases z : o.stack - 224 ≤ q ∧ q < o.stack
    · have a := R.apart q z.1 z.2; have b := (b3.2 q z.1 z.2).1
      rcases hq with h | h | h | h
      · rw [R.tables q h.1 h.2] at b; cases b
      all_goals omega
    · omega)
  refine ⟨G.1, ⟨by rw [funext G.2]; exact R.ident, R.tables, R.code.keep fun q h1 h2 => m q ?_, R.stack, R.apart⟩⟩
  by_cases z : o.stack - 224 ≤ q ∧ q < o.stack
  · have := (b3.2 q z.1 z.2).2; omega
  · omega
theorem same_bit {a b : Nat} {k : Nat} (hk : Nat.testBit 0x3E7300 k = true) (h : a &&& 0x3E7300 = b &&& 0x3E7300) : bit k a = bit k b := by
  have h1 := congrArg (Nat.testBit · k) h; simp only [Nat.testBit_and] at h1; rw [hk, Bool.and_true, Bool.and_true] at h1; unfold bit; rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq]; exact h1
theorem Link.moment {t u : State MachineData} {d : MachineData} {x : Nat} {y : Mem} (L : Link W o.stubs t u d x y) (M : Moment W o t) (K : Calm (o.stack - 176) (o.stack - 40) t.mem d x y) : (Moment W o u) ∧ (∀ (q : Nat), (q < o.stack - 176 ∨ o.stack - 40 ≤ q) → u.mem q = t.mem q) := by
  obtain ⟨k1, k2, k3, k4⟩ := K
  have m : ∀ (q : Nat), (q < o.stack - 176 ∨ o.stack - 40 ≤ q) → u.mem q = t.mem q := fun q hq => by by_cases w : W q = true; exact (L.mem q w).trans (k4 q hq); exact L.kept.mem q (by simpa using w)
  obtain ⟨G, R⟩ := M.keep L.kept.rights fun q hq => m q (by omega)
  exact ⟨⟨G, R, by unfold State.ring; rw [L.kept.cs]; exact M.ring, (same_bit (by decide) L.kept.flags).trans M.off, (same_bit (by decide) L.kept.flags).trans M.nt, by rw [L.rsp]; exact k1, by rw [L.rsp]; exact k2, by rw [L.rsp]; exact k3⟩, m⟩
/-- the first moment: a trap out of ring 3 -/
theorem trap_moment (R : Ready W o s) (G : Good o s) {t : State MachineData} {n : Nat} {code : Option Nat} (e : t.at' = ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩) (r : t.rights = s.rights) (m : ∀ (q : Nat), (q < o.stack - 48 ∨ o.stack ≤ q) → t.mem q = s.mem q) : Moment W o t := by
  obtain ⟨b1, b2, b3⟩ := R.stack; have lc : code.toList.length ≤ 1 := by cases code <;> simp
  have G' := G.keep2 r fun q hq => m q (by
    by_cases z : o.stack - 224 ≤ q ∧ q < o.stack
    · have a := R.apart q z.1 z.2; have b := (b3.2 q z.1 z.2).1
      rcases hq with h | h | h | h
      · rw [R.tables q h.1 h.2] at b; cases b
      all_goals omega
    · omega)
  refine ⟨G'.1, ⟨by rw [funext G'.2]; exact R.ident, R.tables, R.code.keep fun q h1 h2 => m q ?_, R.stack, R.apart⟩, (congrArg (fun a : Frame => a.cs % 4) e).trans (by decide : 8 % 4 = 0), by rw [e]; exact entered_off _, by rw [e]; exact entered_nt _, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩
  by_cases z : o.stack - 224 ≤ q ∧ q < o.stack
  · have := (b3.2 q z.1 z.2).2; omega
  · omega
theorem Room.less {a b lo hi : Nat} (R : Room W o.stubs lo hi) (h1 : lo ≤ a) (h2 : b ≤ hi) : Room W o.stubs a b := ⟨by have := R.1; omega, fun q g1 g2 => R.2 q (by omega) (by omega)⟩
/-- **Up**: a trap out of ring 3 (state `t`), then the first bytes of our code: the program lies on our stack, all of it; we are in ring 0 behind `save`, with the same registers but rsp; nothing else in memory has changed. `code`: there is one if and only if the processor gives one for `n`. Not for the three traps that stop the machine (Stop.lean) -/
theorem up_way (R : Ready W o s) (G : Good o s) (r : s.ring = 3) {why : Cause} {n rip : Nat} {code : Option Nat} {t : State MachineData} (hn : n < 256) (ns : stops n = false) (hc : code.isSome = coded n) (h : trap s why n rip code = .goes t)
    (small : (rip < 2 ^ 64) ∧ (s.at'.cs < 2 ^ 64) ∧ (s.at'.flags < 2 ^ 64) ∧ (s.at'.rsp < 2 ^ 64) ∧ (s.at'.ss < 2 ^ 64) ∧ (∀ x, code = some x → x < 2 ^ 64)) :
    Comes (ours' o.stubs) (Moment W o) t fun u => (Moment W o u) ∧ (Stopped o.stack u.mem { s.at' with rip := rip } (rg s.others) n code) ∧
      (u.at'.rip = o.stubs + 0x1017) ∧ (u.at'.rsp = o.stack - 176) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg u.others i = rg s.others i) ∧ (u.others.zmms = s.others.zmms) ∧
      (u.rights = s.rights) ∧ (u.segs = s.segs) ∧ (∀ (q : Nat), (q < o.stack - 176 ∨ o.stack ≤ q) → u.mem q = s.mem q) := by
  obtain ⟨t1, t2, t3, t0, w0, w1, w2, w3, w4, w5, tm⟩ := trap_words R G r hn h small; obtain ⟨b1, b2, b3⟩ := R.stack; have cr := R.code.room
  have M := trap_moment R G t1 t3 tm
  have t4 : t.at'.rsp = if coded n then o.stack - 48 else o.stack - 40 := by rw [t1, ← hc]; cases code <;> simp
  have t5 : t.at'.rsp < 2 ^ 64 := by rw [t4]; split <;> omega
  refine (ours_run (o := 16 * n) M.ready.ident (M.ready.same M.good) (by rw [t1]) (by omega) t5 (save_flat (d := dOf t) hn ns M.ready.code (by omega) (b3.less (by omega) (Nat.le_refl _)) (by rw [dOf_rsp t t5]; exact t4))).wide (fun u ⟨_, _, _, K, L⟩ => (L.moment M K).1) fun u ⟨d', o', m', ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, L⟩ => ?_
  have um : ∀ (q : Nat), o.stack - 176 ≤ q → q < o.stack → u.mem q = m' q := fun q h1 h2 => L.mem q (b3.2 q (by omega) h2).1
  have Mu := (L.moment M ⟨by omega, by omega, by omega, fun q hq => q8 q (by omega)⟩).1
  have hi : ∀ (a : Nat), o.stack - 40 ≤ a → a + 8 ≤ o.stack → word u.mem a = word t.mem a := fun a h1 h2 => word_congr fun j hj => (um _ (by omega) (by omega)).trans (q8 _ (.inr (by omega)))
  have rs : ∀ (i : Nat), i < 16 → i ≠ 4 → rg (dOf t) i = rg s.others i := fun i h1 h2 => by rw [dOf_other t h1 h2, t2]
  refine ⟨Mu, ⟨(hi _ (by omega) (by omega)).trans w4, (hi _ (by omega) (by omega)).trans w3, (hi _ (by omega) (by omega)).trans w2, (hi _ (by omega) (by omega)).trans w1, (hi _ (by omega) (by omega)).trans w0, ?_, ?_, fun i hi => ?_⟩, ?_, ?_, fun i h1 h2 => ?_, ?_, L.kept.rights.trans t3, L.kept.segs.trans t0, fun q hq => ?_⟩
  · refine (word_congr fun j hj => um _ (by omega) (by omega)).trans (q5.trans ?_)
    cases code with
    | none => rw [← hc]; rfl
    | some x => rw [← hc]; exact w5 x rfl
  · exact (word_congr fun j hj => um _ (by omega) (by omega)).trans q6
  · have hi' : i < order.length := hi; have z := (by decide : ∀ (r : Nat), r ∈ order → (r < 16) ∧ (r ≠ 4)) _ (List.getElem_mem hi')
    exact (read_congr fun j hj => um _ (by omega) (by omega)).trans ((q7 i hi).trans (rs _ z.1 z.2))
  · rw [L.rip, q1]; omega
  · rw [L.rsp, q2]
  · exact (L.regs i h1 h2).trans ((q3 i h1 h2).trans (rs i h1 h2))
  · exact L.zmms.trans (q4.trans (by rw [← t2]; rfl))
  · by_cases w : W q = true
    · exact (L.mem q w).trans ((q8 q (by omega)).trans (tm q (by omega)))
    · exact (L.kept.mem q (by simpa using w)).trans (tm q (by omega))
/-- what ds, es, fs and gs have in ring 3: our data segment, from the address 0 on -/
def data3 : Seg := ⟨0x1B, 0, 3⟩
/-- one `mov` of 0x1B to a segment register -/
theorem seg_step (M : Moment W o s) {x : Nat} {w : Which} {l : List UInt8} (ip : s.at'.rip = o.stubs + x) (line : wayLines x = some l) (ln : l.length = 2) (no : ∀ (pc : Int64), decode pc l = none) (e : special l = some (.seg w)) (ax : rg s.others 0 = 0x1B) (c : Choice) :
    step (ours' o.stubs) c s = some (State.on { s with segs := s.segs.put w data3 } 2) := by
  have G := M.good; have N := (M.ready.code.next line); have cr := M.ready.code.room; have we := way_end line
  refine step_special ip (by show o.stubs + x < _; omega) line M.ring (fun i hi => ?_) no e ?_ c
  · obtain ⟨h1, h2⟩ := N.there i hi; obtain ⟨p, p1, p2, _, p4⟩ := M.ready.ident.here _ h1; rw [ip]; exact ⟨p, p1, p4, by rw [p2]; exact h2⟩
  · have n2 : named s 0x1B = true := by unfold named; rw [G.ends.1]; decide
    have t2 : s.there (s.rights.gdt + 0x18) 8 = true := G.gdt.there (by decide)
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ : (isCode 0x00CFF3000000FFFF = false) ∧ (present 0x00CFF3000000FFFF = true) ∧ (marked 0x00CFF3000000FFFF = true) ∧ (ringOf 0x00CFF3000000FFFF = 3) ∧ (bit 44 0x00CFF3000000FFFF = true) ∧ (baseOf 0x00CFF3000000FFFF = 0) := by decide
    show (loadSeg w (rg s.others 0).toNat s).state.map _ = _
    rw [ax, show (0x1B : UInt64).toNat = 0x1B by decide]; unfold loadSeg; simp only [M.ring, G.data3, n2, show 0x1B % 65536 = 0x1B by decide, c1, c2, c3, c4, c5, c6]; simp [t2, Answer.state, data3]
/-- after it the moment is one, too -/
theorem Moment.on (M : Moment W o s) (g : Segs) (k : Nat) : Moment W o (State.on { s with segs := g } k) := by
  have K := M.keep (t := State.on { s with segs := g } k) rfl fun _ _ => rfl
  exact ⟨K.1, K.2, M.ring, M.off, M.nt, M.low, M.high, M.eight⟩
/-- **Down**: a program lies on our stack; `rdi` leads to it; our code at `load`: ds, es, fs, gs get our data segment, the registers what lies there, and then its last instruction, `iretq`: the program runs in ring 3 with these registers; no byte of memory has changed -/
theorem down_way (M : Moment W o s) (ip : s.at'.rip = o.stubs + 0x1040) (di : (rg s.others 7).toNat = o.stack - 176)
    {f : Frame} {regs : Nat → UInt64} {n : Nat} {code : Option Nat} (P : Stopped o.stack s.mem f regs n code) (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) :
    Comes (ours' o.stubs) (Moment W o) s fun u => (u.at'.rip = o.stubs + 0x1078) ∧ (∃ (v : State MachineData), (∀ (c : Choice), step (ours' o.stubs) c u = some v) ∧
      (v.at' = f) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regs i) ∧ (v.others.zmms = s.others.zmms) ∧ (v.segs = ⟨data3, data3, data3, data3⟩) ∧ (v.rights = s.rights) ∧ (v.mem = s.mem)) := by
  obtain ⟨b1, b2, b3⟩ := M.ready.stack; have cr := M.ready.code.room; have mh := M.high
  have sp : s.at'.rsp < 2 ^ 64 := by omega
  have now : ∀ {t : State MachineData} (x : Nat), Moment W o t → Calm (o.stack - 176) (o.stack - 40) t.mem (dOf t) x t.mem := fun {t} x N => by
    have h1 := N.low; have h2 := N.high; have h3 := N.eight; have e := dOf_rsp t (by omega); exact ⟨by omega, by omega, by rw [e]; exact h3, fun _ _ => rfl⟩
  -- the number for the four
  refine ((ours_run (o := 0x1040) M.ready.ident (M.ready.same M.good) ip (by omega) sp (load_first (d := dOf s) (J := Calm (o.stack - 176) (o.stack - 40) s.mem) M.ready.code (now _ M) fun d' g _ => by
    have h := now 0 M; unfold Calm at h ⊢; rw [g 4 (by decide), show set (rg (dOf s)) 0 0x1B 4 = rg (dOf s) 4 from if_neg (by decide)]; exact h)).wide (Q' := fun u => (Moment W o u) ∧ (u.at'.rip = o.stubs + 0x104A) ∧ (rg u.others 0 = 0x1B) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → k ≠ 0 → rg u.others k = rg s.others k) ∧ (u.others.zmms = s.others.zmms) ∧ (u.rights = s.rights) ∧ (u.mem = s.mem))
    (fun u ⟨_, _, _, K, L⟩ => (L.moment M K).1) fun u ⟨d', o', m', ⟨q1, q2, q3, q4⟩, L⟩ => ?_).after fun a ⟨A, a1, a2, a3, a4, a5, a6⟩ => ?_
  · subst q4
    have K : Calm (o.stack - 176) (o.stack - 40) s.mem d' o' s.mem := by have h := now 0 M; unfold Calm at h ⊢; rw [q2 4 (by decide), show set (rg (dOf s)) 0 0x1B 4 = rg (dOf s) 4 from if_neg (by decide)]; exact h
    exact ⟨(L.moment M K).1, by rw [L.rip, q1]; omega, (L.regs 0 (by decide) (by decide)).trans ((q2 0 (by decide)).trans (if_pos rfl)), fun k h1 h2 h3 => (L.regs k h1 h2).trans ((q2 k h1).trans ((if_neg h3).trans (dOf_other s h1 h2))), L.zmms.trans q3, L.kept.rights,
      funext fun q => by by_cases w : W q = true; exact L.mem q w; exact L.kept.mem q (by simpa using w)⟩
  -- ds, es, fs, gs
  have B := A.on (a.segs.put .ds data3) 2; have C := B.on (a.segs.put .ds data3 |>.put .es data3) 2; have D := C.on (a.segs.put .ds data3 |>.put .es data3 |>.put .fs data3) 2; have E := D.on ⟨data3, data3, data3, data3⟩ 2
  refine (Comes.one (Q := (· = _)) (fun c => seg_step A (w := .ds) a1 (show wayLines 0x104A = some [0x8E, 0xD8] by decide +kernel) rfl (fun _ => rfl) rfl a2 c) A B rfl).after fun _ e => e ▸ ?_
  refine (Comes.one (Q := (· = _)) (fun c => seg_step B (w := .es) (show _ = o.stubs + 0x104C from congrArg (· + 2) a1) (show wayLines 0x104C = some [0x8E, 0xC0] by decide +kernel) rfl (fun _ => rfl) rfl a2 c) B C rfl).after fun _ e => e ▸ ?_
  refine (Comes.one (Q := (· = _)) (fun c => seg_step C (w := .fs) (show _ = o.stubs + 0x104E from congrArg (· + 2 + 2) a1) (show wayLines 0x104E = some [0x8E, 0xE0] by decide +kernel) rfl (fun _ => rfl) rfl a2 c) C D rfl).after fun _ e => e ▸ ?_
  refine (Comes.one (Q := (· = _)) (fun c => seg_step D (w := .gs) (show _ = o.stubs + 0x1050 from congrArg (· + 2 + 2 + 2) a1) (show wayLines 0x1050 = some [0x8E, 0xE8] by decide +kernel) rfl (fun _ => rfl) rfl a2 c) D E rfl).after fun z e => ?_
  replace e : z = (((a.on 2).on 2).on 2 |>.on 2 |> fun x => { x with segs := ⟨data3, data3, data3, data3⟩ }) := e
  -- the registers
  subst e; revert E; generalize hz : (((a.on 2).on 2).on 2 |>.on 2 |> fun x => ({ x with segs := ⟨data3, data3, data3, data3⟩ } : State MachineData)) = z; intro E
  replace E : Moment W o z := hz ▸ E
  have z1 : z.at'.rip = o.stubs + 0x1052 := by rw [← hz]; exact congrArg (· + 2 + 2 + 2 + 2) a1
  have z2 : z.others = a.others := by rw [← hz]; rfl
  have z3 : z.rights = s.rights := by rw [← hz]; exact a5
  have z4 : z.mem = s.mem := by rw [← hz]; exact a6
  have z5 : z.segs = ⟨data3, data3, data3, data3⟩ := by rw [← hz]
  have zh := E.high
  refine (ours_run (o := 0x1052) E.ready.ident (E.ready.same E.good) z1 (by omega) (by omega) (load_flat (d := dOf z) E.ready.code (by omega) (b3.less (by omega) (Nat.le_refl _)) b2 (now _ E) (by rw [dOf_other z (by decide) (by decide), z2, a3 7 (by decide) (by decide) (by decide)]; exact di))).wide (fun u ⟨_, _, _, K, L⟩ => (L.moment E K).1) fun u ⟨d', o', m', ⟨q1, q2, q3, q4, q5⟩, L⟩ => ?_
  subst q5
  have um : u.mem = s.mem := (funext fun q => by by_cases w : W q = true; exact L.mem q w; exact L.kept.mem q (by simpa using w)).trans z4
  have U := (L.moment E ⟨by omega, by omega, by omega, fun _ _ => rfl⟩).1
  have ip' : u.at'.rip = o.stubs + 0x1078 := by rw [L.rip, q1]; omega
  have li : wayLines 0x1078 = some [0x48, 0xCF] := by decide +kernel
  refine ⟨ip', { u with at' := f }, fun c => step_special ip' (by show o.stubs + 0x1078 < _; omega) li U.ring (fun i hi => ?_) (fun _ => rfl) rfl ?_ c, rfl, fun i h1 h2 => ?_, L.zmms.trans (q4.trans (by show z.others.zmms = _; rw [z2]; exact a4)), L.kept.segs.trans z5, L.kept.rights.trans z3, um⟩
  · obtain ⟨h1, h2⟩ := (U.ready.code.next li).there i hi; obtain ⟨p, p1, p2, _, p4⟩ := U.ready.ident.here _ h1; rw [ip']; exact ⟨p, p1, p4, by rw [p2]; exact h2⟩
  · show (iretq u).state = _
    rw [iretq_good U.ready U.good U.ring U.nt (L.rsp.trans q2) (by rw [um]; exact P.rip) (by rw [um]; exact P.cs) (by rw [um]; exact P.flags) (by rw [um]; exact P.rsp) (by rw [um]; exact P.ss) hc hs hp hf (by rw [L.kept.segs, z5]; decide)]; rfl
  · obtain ⟨j, hj, e⟩ : ∃ (j : Nat) (h : j < 15), order[j]'h = i := by
      have : ∀ (i : Nat), i < 16 → i ≠ 4 → ∃ (j : Fin 15), order[j.val]'j.isLt = i := by decide
      obtain ⟨j, e⟩ := this i h1 h2; exact ⟨j.val, j.isLt, e⟩
    subst e; exact (L.regs _ h1 h2).trans ((q3 j hj).trans (by rw [z4]; exact P.regs j hj))
/-- **there and back**: a trap out of ring 3 leads to a moment `u` with the program on our stack; and from any moment `w` with rdi at the program, at `load`, whose 176 bytes are still those of `u`: the program goes on as if nothing had been, with the same registers and at `rip` (behind `int n`, or at the instruction that failed). Its memory is what the code in between has left -/
theorem round_trip (R : Ready W o s) (G : Good o s) (r : s.ring = 3) (user : (s.at'.cs = 0x23) ∧ (s.at'.ss = 0x1B) ∧ (loaded s.at'.flags = s.at'.flags) ∧ (s.at'.rsp < 2 ^ 64)) {why : Cause} {n rip : Nat} {code : Option Nat} (hp : plain { s.at' with rip := rip } = true) (h64 : rip < 2 ^ 64) (hn : n < 256) (ns : stops n = false) (hc : code.isSome = coded n) (hx : ∀ x, code = some x → x < 2 ^ 64) {t : State MachineData} (h : trap s why n rip code = .goes t) :
    Comes (ours' o.stubs) (Moment W o) t fun u => (Moment W o u) ∧ (u.at'.rip = o.stubs + 0x1017) ∧ (∀ (w : State MachineData), Moment W o w → w.at'.rip = o.stubs + 0x1040 → (rg w.others 7).toNat = o.stack - 176 → (∀ (q : Nat), o.stack - 176 ≤ q → q < o.stack → w.mem q = u.mem q) →
      Comes (ours' o.stubs) (Moment W o) w fun x => ∃ (v : State MachineData), (∀ (c : Choice), step (ours' o.stubs) c x = some v) ∧ (v.at' = { s.at' with rip := rip }) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = rg s.others i) ∧ (v.others.zmms = w.others.zmms) ∧ (v.segs = ⟨data3, data3, data3, data3⟩) ∧ (v.rights = w.rights) ∧ (v.mem = w.mem)) := by
  obtain ⟨u1, u2, u3, u4⟩ := user; have b1 := R.stack.1
  have fs : s.at'.flags < 2 ^ 64 := by rw [← u3]; unfold loaded; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  refine (up_way R G r hn ns hc h ⟨h64, by rw [u1]; decide, fs, u4, by rw [u2]; decide, hx⟩).wide (fun _ h => h) fun u ⟨Mu, S, ip, _⟩ => ⟨Mu, ip, fun w Mw iw dw same => ?_⟩
  have wd : ∀ (k : Nat), 8 ≤ k → k ≤ 176 → word w.mem (o.stack - k) = word u.mem (o.stack - k) := fun k h1 h2 => word_congr fun j hj => same _ (by omega) (by omega)
  have S' : Stopped o.stack w.mem { s.at' with rip := rip } (rg s.others) n code := ⟨(wd _ (by decide) (by decide)).trans S.ss, (wd _ (by decide) (by decide)).trans S.rsp, (wd _ (by decide) (by decide)).trans S.flags, (wd _ (by decide) (by decide)).trans S.cs, (wd _ (by decide) (by decide)).trans S.rip, (wd _ (by decide) (by decide)).trans S.code, (wd _ (by decide) (by decide)).trans S.number,
    fun i hi => (read_congr fun j hj => same _ (by omega) (by omega)).trans (S.regs i hi)⟩
  exact (down_way Mw iw dw S' u1 u2 hp u3).wide (fun _ h => h) fun x ⟨_, v, h⟩ => ⟨v, h⟩
end
end Level
