-- SPDX-License-Identifier: GPL-2.0-only
import Level
/-! # The step into ring 3 and back: what is proved
Five statements, each a definition with the tables `G` as a parameter; for our tables (`Good`) all five are proved (`.._ours`). That there are such tables, and that each statement is false for tables with one mistake, is in Example.lean; that nano's programs make such tables, but for a few marks, is in Tool.lean. -/
set_option autoImplicit false
namespace Level
variable {U : Type}
/-! ## Our tables -/
/-- **what cr4 may be while ring 3 runs**: PAE, TSD (no clock for ring 3), OSFXSR, OSXMMEXCPT and OSXSAVE (x87, SSE, AVX); and, as the processor has them: MCE, UMIP, SMEP, SMAP. 16 numbers; PGE, PCIDE, FSGSBASE, CET, PKE and all others are off in each -/
def cr4s : List Nat := (List.range 16).map fun i => 0x40624 + 0x40 * (i % 2) + 0x800 * (i / 2 % 2) + 0x100000 * (i / 4 % 2) + 0x200000 * (i / 8)
/-- where our things lie. As the processor names them: the 256 pieces of 16 bytes at which the gates point, and the end of the stack for the way up. In real memory: `lo` to `hi`, and the page tables, `tlo` to `thi`: both are ours, and ring 3 must not see them; between `lo` and `hi` the tables of segments and gates, the task state, the 48 bytes of the stack, and the 256 pieces. `phys`: how many bits a real address has on this processor -/
structure Ours where
  (stubs stack lo hi tlo thi gdtAt idtAt tssAt stackAt stubsAt phys : Nat)
/-- `size` bytes from the address `a` on are the bytes from `b` on in real memory, one after the other -/
def Flat (s : State U) (a size b : Nat) : Prop := ∀ (i : Nat), i < size → (translate s.mem s.rights.cr3 (a + i)).map (·.place) = some (b + i)
/-- `size` bytes from `a` on are none of ours -/
def Ours.free (o : Ours) (a size : Nat) : Bool := decide (a + size ≤ o.lo ∨ o.hi ≤ a) && decide (a + size ≤ o.tlo ∨ o.thi ≤ a)
/-- the page tables from `t` on, all of them, lie between `tlo` and `thi`; each page that ring 3 may see is `free`; and for no entry has the processor something to write (`quiet`) -/
def closed (phys tlo thi : Nat) (free : Nat → Nat → Bool) (m : Mem) : Nat → Nat → Page → Bool
  | 0, _, _ => true
  | l + 1, t, p => (tlo ≤ t ∧ t + 4096 ≤ thi) && (List.range 512).all fun i =>
    let e := word m (t + i * 8)
    let q : Page := ⟨0, p.user && bit 2 e, p.write && bit 1 e, p.exec && !bit 63 e⟩
    let size := 2 ^ (12 + 9 * l)
    let place := bits 0 52 e / size * size
    !bit 0 e || (if l = 0 ∨ (bit 7 e ∧ l ≤ 2) then quiet phys l true q.write e && (!q.user || free place size)
      else quiet phys l false q.write e && closed phys tlo thi free m l (bits 12 40 e * 4096) q)
/-- **the tables as our code has made them.** Gate `n` leads to piece `n`, only 128 is open to ring 3; the segments 8, 0x18, 0x20 are code of ring 0, data and code of ring 3; the task state has our stack; the switches are as in README.md, 1 (so `syscall`, `sysenter` and `wrfsbase` are faults); all of it lies where ring 3 sees nothing. (nano's `boxgates` and `boxtables` make such tables, but for the marks that the processor would write: Tool.lean) -/
structure Good (o : Ours) (s : State U) : Prop where
  closed : closed o.phys o.tlo o.thi o.free s.mem 4 (bits 12 40 s.rights.cr3 * 4096) ⟨0, true, true, true⟩ = true
  gdt : Flat s s.rights.gdt 56 o.gdtAt
  idt : Flat s s.rights.idt 4096 o.idtAt
  tss : Flat s s.rights.tss 104 o.tssAt
  stack : Flat s (o.stack - 48) 48 o.stackAt
  pieces : ∀ (i : Nat), i < 4096 → ∃ p, (translate s.mem s.rights.cr3 (o.stubs + i) = some p) ∧ (p.place = o.stubsAt + i) ∧ (p.exec = true)
  gates : ∀ (n : Nat), n < 256 → gate s n = ⟨o.stubs + 16 * n, 8, 0, 14, if n = 128 then 3 else 0, true⟩
  code : line s 8 = 0x00AF9B000000FFFF
  data3 : line s 0x1B = 0x00CFF3000000FFFF
  code3 : line s 0x23 = 0x00AFFB000000FFFF
  task : s.read (s.rights.tss + 4) = o.stack
  ends : (s.rights.gdtLast = 55) ∧ (s.rights.idtLast = 4095) ∧ (s.rights.tssLast = 103)
  switches : (s.rights.cr0 = 0x80010033) ∧ (s.rights.cr4 ∈ cr4s) ∧ (s.rights.efer = 0xD00) ∧ (s.rights.sysenter = 0) ∧ (s.rights.ldt = 0) ∧ (s.rights.dr7 = 0x400) ∧ (s.rights.phys = o.phys)
  round : (o.stack % 16 = 0) ∧ (48 ≤ o.stack) ∧ (o.stack < 2 ^ 47) ∧ (o.stubs + 4096 ≤ 2 ^ 47)
  inside : (o.lo ≤ o.gdtAt) ∧ (o.gdtAt + 56 ≤ o.hi) ∧ (o.lo ≤ o.idtAt) ∧ (o.idtAt + 4096 ≤ o.hi) ∧ (o.lo ≤ o.tssAt) ∧ (o.tssAt + 104 ≤ o.hi) ∧ (o.lo ≤ o.stackAt) ∧ (o.stackAt + 48 ≤ o.hi) ∧ (o.lo ≤ o.stubsAt) ∧ (o.stubsAt + 4096 ≤ o.hi)
  apart : (o.stackAt + 48 ≤ o.tlo ∨ o.thi ≤ o.stackAt) ∧ (o.stackAt + 48 ≤ o.gdtAt ∨ o.gdtAt + 56 ≤ o.stackAt) ∧ (o.stackAt + 48 ≤ o.stubsAt ∨ o.stubsAt + 4096 ≤ o.stackAt)
  pen : s.writable (o.stack - 48) 48 = true
/-! ## The statements -/
/-- the machine is in our code: ring 0, at the piece for some number, interrupts off, on our stack -/
def Landed (o : Ours) (t : State U) : Prop := (t.at'.cs = 8) ∧ (∃ n, (n < 256) ∧ (t.at'.rip = o.stubs + 16 * n)) ∧ (bit 9 t.at'.flags = false) ∧ (t.at'.rsp = o.stack - 40 ∨ t.at'.rsp = o.stack - 48)
/-- a run of `n` steps that began in ring 3 and has not been in ring 0 before its end -/
def Run {X : Type _} (P : X → State U → State U) (n : Nat) (f : Nat → State U) : Prop := ∀ (k : Nat), k < n → ((f k).ring = 3) ∧ (Step P (f k) (f (k + 1)))
/-- **1. Ring 3 stays ring 3 until a trap, and a trap lands only at our addresses.** At each moment of any run no register of `Rights` has changed, nor a byte of the 256 pieces of code at these addresses, and the machine is in ring 3 or has just landed in our code -/
def ClaimUp {X : Type _} (G : State U → Prop) (o : Ours) (P : X → State U → State U) : Prop := ∀ (n : Nat) (f : Nat → State U), G (f 0) → (f 0).ring = 3 → Run P n f → ((f n).rights = (f 0).rights) ∧ (((f n).ring = 3) ∨ (Landed o (f n))) ∧ (∀ (i : Nat), i < 4096 → (f n).mem (o.stubsAt + i) = (f 0).mem (o.stubsAt + i))
/-- **2. The way up is always open**: whatever the reason, the processor finds its way to our code; and `int n` does so with 128 only: with any other number it is the fault 13 -/
def ClaimLands (G : State U → Prop) (o : Ours) : Prop := ∀ (s : State U) (n rip : Nat), G s → s.ring = 3 → n < 256 →
  (∀ (code : Option Nat), ∃ t, (trap s .other n rip code = .goes t) ∧ (Landed o t)) ∧ (if n = 128 then ∃ t, (trap s .asked n rip none = .goes t) ∧ (Landed o t) else trap s .asked n rip none = .fault 13 (8 * n + 2))
/-- the byte `q` of real memory is one that ring 3 may write, or one of the 48 of our stack -/
def Open (o : Ours) (s : State U) (q : Nat) : Prop := ∃ a p, (translate s.mem s.rights.cr3 a = some p) ∧ (p.place = q) ∧ (((p.user = true) ∧ (p.write = true)) ∨ (o.stack - 48 ≤ a ∧ a < o.stack))
/-- **3. No byte outside of its pages changes**, in any run: only what the page tables let ring 3 write, as they were at the start, and 48 bytes of our stack -/
def ClaimWrites {X : Type _} (G : State U → Prop) (o : Ours) (P : X → State U → State U) : Prop := ∀ (n : Nat) (f : Nat → State U), G (f 0) → (f 0).ring = 3 → Run P n f → ∀ (q : Nat), ¬ Open o (f 0) q → (f n).mem q = (f 0).mem q
/-- `n` instructions of ring 3; `x`: what each of them gets from outside -/
def own {X : Type _} (P : X → State U → State U) (x : Nat → X) : Nat → State U → State U
  | 0, s => s
  | n + 1, s => P (x n) (own P x n s)
/-- **4. It can read nothing outside of them**: two machines that differ only in bytes that ring 3 may not read are, after the same number of instructions with the same `x` from outside, again two such machines -/
def ClaimBlind {X : Type _} (G : State U → Prop) (P : X → State U → State U) : Prop := ∀ (n : Nat) (x : Nat → X) (s t : State U), G s → G t → s.ring = 3 → Alike s t → Alike (own P x n s) (own P x n t)
/-- **5. There and back**: a trap out of ring 3 and then `iretq`: the program is where it was, with the same flags, stack pointer and segments, but goes on at `rip`, the address that the trap was given; and all else is the same. (The flags are such that `iretq` can load, and there was no error code on the stack) -/
def ClaimBack (G : State U → Prop) : Prop := ∀ (s : State U) (n rip : Nat), G s → s.at'.cs = 0x23 → s.at'.ss = 0x1B → s.at'.rsp < 2 ^ 64 → loaded s.at'.flags = s.at'.flags → plain { s.at' with rip := rip } = true → s.segs.fit 3 = true → n < 256 →
  ∃ t u, (trap s .other n rip none = .goes t) ∧ (iretq t = .goes u) ∧ (u.at' = { s.at' with rip := rip }) ∧ (u.others = s.others) ∧ (u.rights = s.rights) ∧ (u.segs = s.segs)
/-! ## Bytes and numbers -/
theorem word_congr {m m' : Mem} {a b : Nat} (h : ∀ (i : Nat), i < 8 → m' (b + i) = m (a + i)) : word m' b = word m a := by
  unfold word; have : ∀ (l : List Nat), (∀ i ∈ l, i < 8) → l.foldr (fun i r => (m' (b + i)).toNat + 256 * r) 0 = l.foldr (fun i r => (m (a + i)).toNat + 256 * r) 0 := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons i l ih => intro g; rw [List.foldr_cons, List.foldr_cons, ih fun j hj => g j (List.mem_cons_of_mem _ hj), h i (g i List.mem_cons_self)]
  exact this _ fun i hi => List.mem_range.1 hi
theorem word_bytes {m : Mem} {a v : Nat} (hv : v < 2 ^ 64) (h : ∀ (i : Nat), i < 8 → m (a + i) = UInt8.ofNat (v / 256 ^ i)) : word m a = v := by
  unfold word; simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
/-! ## The page tables -/
/-- what the walk finds depends only on the bytes from `tlo` to `thi`; and what ring 3 may see is `free` -/
theorem walk_closed {phys tlo thi : Nat} {free : Nat → Nat → Bool} {m m' : Mem} (a : Nat) (same : ∀ (q : Nat), tlo ≤ q → q < thi → m' q = m q) : ∀ (l t : Nat) (p : Page), closed phys tlo thi free m l t p = true →
    (walk m' l t a p = walk m l t a p) ∧ (∀ (r : Page), walk m l t a p = some r → r.user = true → ∃ a size, (free a size = true) ∧ (a ≤ r.place) ∧ (r.place < a + size)) := by
  intro l; induction l with
  | zero => intro t p _; exact ⟨rfl, fun r h => by cases h⟩
  | succ l ih =>
    intro t p h; unfold closed at h; rw [Bool.and_eq_true] at h; obtain ⟨b, h⟩ := h; have b := of_decide_eq_true b
    have lt : bits (12 + 9 * l) 9 a < 512 := Nat.mod_lt _ (by decide)
    have h := List.all_eq_true.1 h _ (List.mem_range.2 lt); dsimp only at h
    have w : word m' (t + bits (12 + 9 * l) 9 a * 8) = word m (t + bits (12 + 9 * l) 9 a * 8) := word_congr fun i hi => same _ (by omega) (by omega)
    unfold walk; dsimp only; rw [w]; generalize word m (t + bits (12 + 9 * l) 9 a * 8) = e at h
    by_cases p0 : bit 0 e = true
    · simp only [p0, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at h ⊢
      split
      · rename_i c; rw [ite_eq_left c] at h; refine ⟨rfl, fun r hr u => ?_⟩
        have hr := Option.some.inj hr; subst hr; dsimp only at u ⊢; rw [u] at h
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h; obtain ⟨_, h⟩ := h
        have := Nat.mod_lt a (Nat.two_pow_pos (12 + 9 * l)); exact ⟨_, _, h, by omega, by omega⟩
      · rename_i c; rw [ite_eq_right c, Bool.and_eq_true] at h; exact ih _ _ h.2
    · simp only [Bool.not_eq_true] at p0; simp only [p0, Bool.not_false, ite_true]; exact ⟨trivial, fun r h => by cases h⟩
theorem translate_closed {phys tlo thi : Nat} {free : Nat → Nat → Bool} {m m' : Mem} {cr3 : Nat} (h : closed phys tlo thi free m 4 (bits 12 40 cr3 * 4096) ⟨0, true, true, true⟩ = true) (same : ∀ (q : Nat), tlo ≤ q → q < thi → m' q = m q) (a : Nat) :
    (translate m' cr3 a = translate m cr3 a) ∧ (∀ (r : Page), translate m cr3 a = some r → r.user = true → ∃ a size, (free a size = true) ∧ (a ≤ r.place) ∧ (r.place < a + size)) := by
  unfold translate; split
  · exact walk_closed a same 4 _ _ h
  · exact ⟨rfl, fun r h => by cases h⟩
theorem closed_same {phys tlo thi : Nat} {free : Nat → Nat → Bool} {m m' : Mem} (same : ∀ (q : Nat), tlo ≤ q → q < thi → m' q = m q) : ∀ (l t : Nat) (p : Page), closed phys tlo thi free m l t p = true → closed phys tlo thi free m' l t p = true := by
  intro l; induction l with
  | zero => intro t p _; rfl
  | succ l ih =>
    intro t p h; unfold closed at h ⊢; rw [Bool.and_eq_true] at h ⊢; obtain ⟨b, h⟩ := h; refine ⟨b, List.all_eq_true.2 fun i hi => ?_⟩; have b := of_decide_eq_true b
    have h := List.all_eq_true.1 h i hi; dsimp only at h ⊢; have hi := List.mem_range.1 hi
    rw [word_congr (m' := m') (m := m) (a := t + i * 8) (b := t + i * 8) fun j hj => same _ (by omega) (by omega)]
    generalize word m (t + i * 8) = e at h ⊢; simp only [Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_; split
    · rename_i c; rw [ite_eq_left c] at h; exact h
    · rename_i c; rw [ite_eq_right c, Bool.and_eq_true] at h; rw [Bool.and_eq_true]; exact ⟨h.1, ih _ _ h.2⟩
/-! ## Bytes that lie one after the other -/
theorem Flat.there {s : State U} {a size b : Nat} (h : Flat s a size b) {k n : Nat} (l : k + n ≤ size) : s.there (a + k) n = true := by
  unfold State.there; refine List.all_eq_true.2 fun i hi => ?_; have hi := List.mem_range.1 hi
  have := h (k + i) (by omega); rw [← Nat.add_assoc] at this
  cases e : translate s.mem s.rights.cr3 (a + k + i) with
  | none => rw [e] at this; cases this
  | some p => rfl
theorem Flat.read {s : State U} {a size b : Nat} (h : Flat s a size b) {k : Nat} (l : k + 8 ≤ size) : s.read (a + k) = word s.mem (b + k) := by
  unfold State.read; refine word_congr fun i hi => ?_
  have := h (k + i) (by omega); rw [← Nat.add_assoc] at this
  cases e : translate s.mem s.rights.cr3 (a + k + i) with
  | none => rw [e] at this; cases this
  | some p => rw [e] at this; have this : p.place = _ := Option.some.inj this; dsimp only [Option.map_some, Option.getD_some]; rw [this, Nat.add_assoc]
theorem Flat.keep {s t : State U} {a size b : Nat} (h : Flat s a size b) (e : ∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a) : Flat t a size b := fun i hi => by rw [e]; exact h i hi
/-- `l` was written from `a` on: in real memory it lies from `b` on -/
theorem Flat.write {s : State U} {a b : Nat} {l : List UInt8} (h : Flat s a l.length b) (q : Nat) : (s.write a l).mem q = if b ≤ q ∧ q < b + l.length then l.getD (q - b) 0 else s.mem q := by
  have key : ∀ (l : List UInt8) (k : Nat), (∀ (i : Nat), i < l.length → (translate s.mem s.rights.cr3 (a + (k + i))).map (·.place) = some (b + (k + i))) →
      ((l.zipIdx k).map fun (x, i) => ((translate s.mem s.rights.cr3 (a + i)).map (·.place), x)).lookup (some q) = if b + k ≤ q ∧ q < b + k + l.length then l[q - (b + k)]? else none := fun l => by
    induction l with
    | nil =>
      intro k _; have : ¬ (b + k ≤ q ∧ q < b + k + 0) := by omega
      rw [List.length_nil, ite_eq_right this]; rfl
    | cons x l ih =>
      intro k g; rw [List.zipIdx_cons, List.map_cons]; dsimp only
      have g0 := g 0 (by simp); rw [Nat.add_zero] at g0; rw [g0, List.lookup_cons]
      by_cases e : q = b + k
      · subst e; simp
      · rw [show (some q == some (b + k)) = false by simpa using e]; dsimp only
        rw [ih (k + 1) fun i hi => by have := g (i + 1) (by simpa using hi); rwa [show k + 1 + i = k + (i + 1) by omega]]
        by_cases c : b + (k + 1) ≤ q ∧ q < b + (k + 1) + l.length
        · rw [ite_eq_left c, ite_eq_left (by simp; omega), show q - (b + k) = q - (b + (k + 1)) + 1 by omega, List.getElem?_cons_succ]
        · rw [ite_eq_right c, ite_eq_right (by simp; omega)]
  show (List.lookup _ _).getD _ = _
  rw [key l 0 fun i hi => by rw [Nat.zero_add]; exact h i hi, Nat.add_zero]; split
  · rename_i c; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rfl
/-! ## Our tables stay -/
variable {o : Ours} {X : Type _}
/-- if nothing of ours has changed, nor a register of `Rights`, the tables are as good as before -/
theorem Good.keep {s t : State U} (G : Good o s) (r : t.rights = s.rights) (same : ∀ (q : Nat), ((o.lo ≤ q ∧ q < o.hi) ∨ (o.tlo ≤ q ∧ q < o.thi)) → t.mem q = s.mem q) : (Good o t) ∧ (∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a) := by
  obtain ⟨i3, i4, i5, i6, i7, i8, i9, i10, _⟩ := G.inside
  have tab : ∀ (q : Nat), o.tlo ≤ q → q < o.thi → t.mem q = s.mem q := fun q h1 h2 => same q (.inr ⟨h1, h2⟩)
  have e : ∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a := fun a => by rw [r]; exact (translate_closed G.closed tab a).1
  have rd : ∀ {a size b : Nat}, Flat s a size b → o.lo ≤ b → b + size ≤ o.hi → ∀ {k : Nat}, k + 8 ≤ size → t.read (a + k) = s.read (a + k) := fun F h1 h2 k l => by
    rw [F.read l, (F.keep e).read l]; exact word_congr fun i hi => same _ (.inl ⟨by omega, by omega⟩)
  have ln : ∀ {sel : Nat}, sel / 8 * 8 + 8 ≤ 56 → line t sel = line s sel := fun h => by unfold line; rw [r]; exact rd G.gdt i3 i4 h
  refine ⟨⟨by rw [r]; exact closed_same tab _ _ _ G.closed, by rw [r]; exact G.gdt.keep e, by rw [r]; exact G.idt.keep e, by rw [r]; exact G.tss.keep e, G.stack.keep e, fun i hi => by rw [e]; exact G.pieces i hi, fun n hn => ?_, by rw [ln (by decide)]; exact G.code, by rw [ln (by decide)]; exact G.data3, by rw [ln (by decide)]; exact G.code3,
    by rw [r, rd G.tss i7 i8 (by decide)]; exact G.task, by rw [r]; exact G.ends, by rw [r]; exact G.switches, G.round, G.inside, G.apart, by have := G.pen; unfold State.writable at this ⊢; simp only [e]; exact this⟩, e⟩
  rw [← G.gates n hn]; unfold gate; rw [r, rd G.idt i5 i6 (k := 16 * n) (by omega), Nat.add_assoc, rd G.idt i5 i6 (k := 16 * n + 8) (by omega)]
/-- an instruction of ring 3 changes nothing that is ours -/
theorem Good.own {P : X → State U → State U} (k : Own P) {s : State U} (G : Good o s) (r : s.ring = 3) (x : X) : (Good o (P x s)) ∧ (∀ (a : Nat), translate (P x s).mem (P x s).rights.cr3 a = translate s.mem s.rights.cr3 a) :=
  G.keep (k.rights x s r) fun q h => k.writes x s r q fun ⟨a, ⟨p, w, u, _⟩, p', w', e⟩ => by
    cases w.symm.trans w'; have := (translate_closed G.closed (m' := s.mem) (fun _ _ _ => rfl) a).2 p w u; obtain ⟨b, size, f, _, _⟩ := this; unfold Ours.free at f; rw [Bool.and_eq_true] at f; have f1 := of_decide_eq_true f.1; have f2 := of_decide_eq_true f.2; omega
/-! ## The way up -/
/-- the bytes that a trap puts on our stack -/
def pushed (s : State U) (rip : Nat) (code : Option Nat) : List UInt8 := ([s.at'.ss, s.at'.rsp, s.at'.flags, s.at'.cs, rip] ++ code.toList).reverse.flatMap bytes
/-- what a trap does with our tables -/
theorem trap_good {s : State U} (G : Good o s) (r : s.ring = 3) (why : Cause) (n rip : Nat) (code : Option Nat) (hn : n < 256) (open' : why = .asked → n = 128) :
    trap s why n rip code = .goes { s.write (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩ } := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ : (isCode 0x00AF9B000000FFFF = true) ∧ (conforming 0x00AF9B000000FFFF = false) ∧ (present 0x00AF9B000000FFFF = true) ∧ (long 0x00AF9B000000FFFF = true) ∧ (marked 0x00AF9B000000FFFF = true) ∧ (ringOf 0x00AF9B000000FFFF = 0) := by decide
  obtain ⟨e1, e2, e3⟩ := G.ends; obtain ⟨k1, k2, _, k4⟩ := G.round
  have ga : ¬ (why = .asked ∧ (if n = 128 then 3 else 0) < 3) := fun ⟨a, b⟩ => by rw [ite_eq_left (open' a)] at b; omega
  have nm : named s 8 = true := by unfold named; rw [e1]; decide
  have can : canonical (o.stubs + 16 * n) = true := by unfold canonical; simp; omega
  have top : o.stack / 16 * 16 = o.stack := by omega
  have t1 : s.there (s.rights.idt + 16 * n) 16 = true := G.idt.there (by omega)
  have t2 : s.there (s.rights.gdt + 8) 8 = true := G.gdt.there (by decide)
  have t3 : s.there (s.rights.tss + 4) 8 = true := G.tss.there (by decide)
  have t4 := G.pen
  have t5 := G.task
  have t6 : canonical o.stack = true := by have := G.round.2.2.1; unfold canonical; simp; omega
  unfold trap; simp only [G.gates n hn, e2, t1, G.code, nm, c1, c2, c3, c4, c5, c6, r, can]
  rw [ite_eq_right (by omega)]; simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, false_and, and_false, or_false, false_or, ite_eq_right ga, t2]
  have five : 1 + (1 + (1 + (1 + (1 + code.toList.length)))) = 5 + code.toList.length := by omega
  simp [State.write, pushed, e3]; simp [t3, t5, t6, top, t4, Nat.not_lt.2 k2, Nat.add_comm, Nat.add_left_comm, five]
theorem entered_nt (f : Nat) : bit 14 (entered f) = false := by
  unfold entered bit; rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_and, show Nat.testBit 0x3CBCFF 14 = false by decide, Bool.and_false]
theorem entered_off (f : Nat) : bit 9 (entered f) = false := by
  have h : (f &&& 0x3CBCFF).testBit 9 = false := by rw [Nat.testBit_and, show Nat.testBit 0x3CBCFF 9 = false by decide, Bool.and_false]
  unfold entered bit; rw [Nat.testBit_eq_decide_div_mod_eq] at h; exact h
theorem trap_lands {s : State U} (G : Good o s) (r : s.ring = 3) (why : Cause) (n rip : Nat) (code : Option Nat) (hn : n < 256) (open' : why = .asked → n = 128) : ∃ t, (trap s why n rip code = .goes t) ∧ (Landed o t) ∧ (t.rights = s.rights) :=
  ⟨_, trap_good G r why n rip code hn open', ⟨rfl, ⟨n, hn, rfl⟩, entered_off _, by cases code <;> simp⟩, rfl⟩
/-- `int n` with another number than 128 -/
theorem trap_refused {s : State U} (G : Good o s) (r : s.ring = 3) {n : Nat} (rip : Nat) (hn : n < 256) (h : n ≠ 128) : trap s .asked n rip none = .fault 13 (8 * n + 2) := by
  obtain ⟨_, e2, _⟩ := G.ends; have t1 : s.there (s.rights.idt + 16 * n) 16 = true := G.idt.there (by omega)
  unfold trap; simp only [G.gates n hn, e2, t1, r, ite_eq_right h]; rw [ite_eq_right (by omega)]; simp
/-- one step: an instruction, or a trap that lands -/
theorem step_ours {P : X → State U → State U} (k : Own P) {s t : State U} (G : Good o s) (r : s.ring = 3) (h : Step P s t) :
    (t.rights = s.rights) ∧ (((t.ring = 3) ∧ (Good o t) ∧ (∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a)) ∨ (Landed o t)) ∧ (∀ (q : Nat), ¬ Open o s q → t.mem q = s.mem q) := by
  have up : ∀ {why : Cause} {n rip : Nat} {code : Option Nat}, n < 256 → (why = .asked → n = 128) → trap s why n rip code = .goes t → (code.toList.length ≤ 1) → (t.rights = s.rights) ∧ (Landed o t) ∧ (∀ (q : Nat), ¬ Open o s q → t.mem q = s.mem q) := fun {why n rip code} hn a e l => by
    obtain ⟨t', e', L, R⟩ := trap_lands G r why n rip code hn a; cases e'.symm.trans e; refine ⟨R, L, fun q no => ?_⟩
    have e := (trap_good G r why n rip code hn a).symm.trans e; have e := Answer.goes.inj e; subst e
    have len : (pushed s rip code).length = 8 * (5 + code.toList.length) := by cases code <;> simp [pushed, bytes]
    have F : Flat s (o.stack - 8 * (5 + code.toList.length)) (pushed s rip code).length (o.stackAt + (48 - 8 * (5 + code.toList.length))) := fun i hi => by
      have b := G.round; have := G.stack (48 - 8 * (5 + code.toList.length) + i) (by omega); rw [show o.stack - 8 * (5 + code.toList.length) + i = o.stack - 48 + (48 - 8 * (5 + code.toList.length) + i) by omega, Nat.add_assoc]; exact this
    show (s.write _ _).mem q = _; rw [F.write, ite_eq_right]; intro c; apply no
    have b := G.round; have g := G.stack (q - o.stackAt) (by omega)
    cases w : translate s.mem s.rights.cr3 (o.stack - 48 + (q - o.stackAt)) with
    | none => rw [w] at g; cases g
    | some p => rw [w] at g; have g : p.place = _ := Option.some.inj g; exact ⟨_, p, w, by omega, .inr (by omega)⟩
  cases h with
  | own x _ => obtain ⟨G', e⟩ := G.own k r x; exact ⟨k.rights x s r, .inl ⟨k.ring x s r, G', e⟩, fun q no => k.writes x s r q fun ⟨a, ⟨p, h, u, w⟩, p', h', e⟩ => by cases h.symm.trans h'; exact no ⟨a, p, h, e, .inl ⟨u, w⟩⟩⟩
  | asked n _ hn h =>
    by_cases e : n = 128
    · obtain ⟨a, b, c⟩ := up hn (fun _ => e) h (by simp); exact ⟨a, .inr b, c⟩
    · rw [trap_refused G r _ hn e] at h; cases h
  | other n code _ hn h => obtain ⟨a, b, c⟩ := up hn (fun e => by cases e) h (by cases code <;> simp); exact ⟨a, .inr b, c⟩
/-- and any number of them -/
theorem run_ours {P : X → State U → State U} (k : Own P) (f : Nat → State U) (G : Good o (f 0)) (r : (f 0).ring = 3) : ∀ (n : Nat), Run P n f →
    ((f n).rights = (f 0).rights) ∧ ((((f n).ring = 3) ∧ (Good o (f n)) ∧ (∀ (a : Nat), translate (f n).mem (f n).rights.cr3 a = translate (f 0).mem (f 0).rights.cr3 a)) ∨ (Landed o (f n))) ∧ (∀ (q : Nat), ¬ Open o (f 0) q → (f n).mem q = (f 0).mem q) := by
  intro n; induction n with
  | zero => exact fun _ => ⟨rfl, .inl ⟨r, G, fun _ => rfl⟩, fun _ _ => rfl⟩
  | succ n ih =>
    intro R; obtain ⟨a, b, c⟩ := ih fun k hk => R k (by omega); obtain ⟨r', h⟩ := R n (by omega)
    rcases b with ⟨_, G', e⟩ | L
    · obtain ⟨a', b', c'⟩ := step_ours k G' r' h
      refine ⟨a'.trans a, b'.imp (fun ⟨x, y, z⟩ => ⟨x, y, fun q => (z q).trans (e q)⟩) id, fun q no => (c' q fun ⟨x, p, h, g⟩ => no ⟨x, p, (e x).symm.trans h, g⟩).trans (c q no)⟩
    · have := L.1; unfold State.ring at r'; rw [this] at r'; cases r'
/-! ## Proved for our tables -/
/-- no byte of the 256 pieces is one that ring 3 may write, or one of our stack -/
theorem Good.shut {s : State U} (G : Good o s) {i : Nat} (hi : i < 4096) : ¬ Open o s (o.stubsAt + i) := fun ⟨a, p, w, e, h⟩ => by
  obtain ⟨_, _, _, _, _, _, _, _, j1, j2⟩ := G.inside; obtain ⟨_, _, p3⟩ := G.apart; have b := G.round
  rcases h with ⟨u, _⟩ | h
  · obtain ⟨b, size, f, _, _⟩ := (translate_closed G.closed (m' := s.mem) (fun _ _ _ => rfl) a).2 p w u
    unfold Ours.free at f; rw [Bool.and_eq_true] at f; have := of_decide_eq_true f.1; omega
  · have g := G.stack (a - (o.stack - 48)) (by omega); rw [show o.stack - 48 + (a - (o.stack - 48)) = a by omega, w] at g
    have g : p.place = _ := Option.some.inj g; omega
theorem up_ours {P : X → State U → State U} (k : Own P) : ClaimUp (Good o) o P := fun n f G r R => by
  obtain ⟨a, b, c⟩ := run_ours k f G r n R; exact ⟨a, b.imp (·.1) id, fun i hi => c _ (G.shut hi)⟩
theorem lands_ours : ClaimLands (U := U) (Good o) o := fun s n rip G r hn => by
  refine ⟨fun code => ?_, ?_⟩
  · obtain ⟨t, a, b, _⟩ := trap_lands G r .other n rip code hn (fun e => by cases e); exact ⟨t, a, b⟩
  · split
    · rename_i e; obtain ⟨t, a, b, _⟩ := trap_lands G r .asked n rip none hn fun _ => e; exact ⟨t, a, b⟩
    · rename_i e; exact trap_refused G r rip hn e
theorem writes_ours {P : X → State U → State U} (k : Own P) : ClaimWrites (Good o) o P := fun n f G r R => (run_ours k f G r n R).2.2
theorem blind_ours {P : X → State U → State U} (k : Own P) : ClaimBlind (Good o) P := fun n x s t Gs Gt r A => by
  suffices h : (Alike (own P x n s) (own P x n t)) ∧ (Good o (own P x n s)) ∧ (Good o (own P x n t)) ∧ ((own P x n s).ring = 3) from h.1
  induction n with
  | zero => exact ⟨A, Gs, Gt, r⟩
  | succ n ih =>
    obtain ⟨A, Gs, Gt, r⟩ := ih; have r' : (own P x n t).ring = 3 := by unfold State.ring; rw [A.1]; exact r
    obtain ⟨h1, h2, h3, h4⟩ := k.reads (x n) _ _ r A; obtain ⟨Gs', es⟩ := Gs.own k r (x n); obtain ⟨Gt', et⟩ := Gt.own k r' (x n)
    refine ⟨⟨h1, h2, (k.rights _ _ r').trans (A.2.2.1.trans (k.rights _ _ r).symm), fun a => (et a).trans ((A.2.2.2.1 a).trans (es a).symm), fun a p h u => h3 a p ((es a).symm.trans h) u, h4⟩, Gs', Gt', k.ring _ _ r⟩
theorem back_ours : ClaimBack (U := U) (Good o) := fun s n rip G hc hs hr hf hp hg hn => by
  have r : s.ring = 3 := by unfold State.ring; rw [hc]
  refine ⟨_, { s.write (o.stack - 40) (pushed s rip none) with at' := { s.at' with rip := rip } }, trap_good G r .other n rip none hn (fun e => by cases e), ?_, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, _⟩ := G.round; obtain ⟨e1, _, _⟩ := G.ends; obtain ⟨i3, i4, _, _, _, _, i9, i10, _⟩ := G.inside; obtain ⟨p1, p2, _⟩ := G.apart
  have fl : s.at'.flags < 2 ^ 64 := by
    rw [← hf]; unfold loaded; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  have ri : rip < 2 ^ 64 := by unfold plain canonical at hp; simp at hp; omega
  have F : Flat s (o.stack - 40) (pushed s rip none).length (o.stackAt + 8) := fun i hi => by
    have hi : i < 40 := hi; have := G.stack (8 + i) (by omega); rw [show o.stack - 40 + i = o.stack - 48 + (8 + i) by omega, Nat.add_assoc]; exact this
  show iretq (U := U) { s.write (o.stack - 40) (pushed s rip none) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 40, 0⟩ } = _
  have m := F.write; change ∀ (q : Nat), _ = if _ ∧ q < _ + 40 then _ else _ at m
  generalize ht : ({ s.write (o.stack - 40) (pushed s rip none) with at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 40, 0⟩ } : State U) = t
  have tm : t.mem = (s.write (o.stack - 40) (pushed s rip none)).mem := by rw [← ht]
  have tr : t.rights = s.rights := by rw [← ht]; rfl
  have ta : t.at' = ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 40, 0⟩ := by rw [← ht]
  have e : ∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a := fun a => by
    rw [tr, tm]; exact (translate_closed G.closed (fun q h1 h2 => by rw [m, ite_eq_right (by omega)]) a).1
  have rd : ∀ (j : Nat) (v : Nat), j < 5 → v < 2 ^ 64 → (∀ (i : Nat), i < 8 → (pushed s rip none).getD (8 * j + i) 0 = UInt8.ofNat (v / 256 ^ i)) → t.read (o.stack - 40 + 8 * j) = v := fun j v hj hv h => by
    have := (G.stack.keep e).read (k := 8 + 8 * j) (by omega); rw [show o.stack - 40 + 8 * j = o.stack - 48 + (8 + 8 * j) by omega, this]
    refine word_bytes hv fun i hi => ?_; rw [tm, m, ite_eq_left (by omega), show o.stackAt + (8 + 8 * j) + i - (o.stackAt + 8) = 8 * j + i by omega]; exact h i hi
  have eight : ∀ {Q : Nat → Prop}, Q 0 → Q 1 → Q 2 → Q 3 → Q 4 → Q 5 → Q 6 → Q 7 → ∀ (i : Nat), i < 8 → Q i := fun h0 h1 h2 h3 h4 h5 h6 h7 i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have fr : frameAt t t.at'.rsp = { s.at' with rip := rip } := by
    unfold frameAt; rw [ta]; dsimp only
    rw [show t.read (o.stack - 40) = rip from rd 0 rip (by omega) ri (eight rfl rfl rfl rfl rfl rfl rfl rfl), show t.read (o.stack - 40 + 8) = s.at'.cs from rd 1 _ (by omega) (by rw [hc]; decide) (eight rfl rfl rfl rfl rfl rfl rfl rfl),
      show t.read (o.stack - 40 + 16) = s.at'.flags from rd 2 _ (by omega) fl (eight rfl rfl rfl rfl rfl rfl rfl rfl), show t.read (o.stack - 40 + 24) = s.at'.rsp from rd 3 _ (by omega) hr (eight rfl rfl rfl rfl rfl rfl rfl rfl),
      show t.read (o.stack - 40 + 32) = s.at'.ss from rd 4 _ (by omega) (by rw [hs]; decide) (eight rfl rfl rfl rfl rfl rfl rfl rfl), hc, hs]
  have ln : ∀ {sel : Nat}, sel / 8 * 8 + 8 ≤ 56 → line t sel = line s sel := fun {sel} h => by
    unfold line; rw [tr, G.gdt.read h, (G.gdt.keep e).read h]; exact word_congr fun i hi => by rw [tm, m, ite_eq_right (by omega)]
  have nt : bit 14 (entered s.at'.flags) = false := by
    have h : (s.at'.flags &&& 0x3CBCFF).testBit 14 = false := by rw [Nat.testBit_and, show Nat.testBit 0x3CBCFF 14 = false by decide, Bool.and_false]
    unfold entered bit; rw [Nat.testBit_eq_decide_div_mod_eq] at h; exact h
  have t0 : t.there t.at'.rsp 40 = true := by rw [ta]; dsimp only; have := (G.stack.keep e).there (k := 8) (n := 40) (by decide); rwa [show o.stack - 48 + 8 = o.stack - 40 by omega] at this
  have t1 : t.there (s.rights.gdt + 0x20) 8 = true := (G.gdt.keep e).there (by decide)
  have t2 : t.there (s.rights.gdt + 0x18) 8 = true := (G.gdt.keep e).there (by decide)
  have n1 : named t 0x23 = true := by unfold named; rw [tr, e1]; decide
  have n2 : named t 0x1B = true := by unfold named; rw [tr, e1]; decide
  have l1 := (ln (sel := 0x23) (by decide)).trans G.code3; have l2 := (ln (sel := 0x1B) (by decide)).trans G.data3
  have rg : t.ring = 0 := by unfold State.ring; rw [ta]; show 8 % 4 = 0; decide
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ : (isCode 0x00AFFB000000FFFF = true) ∧ (conforming 0x00AFFB000000FFFF = false) ∧ (present 0x00AFFB000000FFFF = true) ∧ (long 0x00AFFB000000FFFF = true) ∧ (marked 0x00AFFB000000FFFF = true) ∧ (ringOf 0x00AFFB000000FFFF = 3) := by decide
  obtain ⟨b1, b2, b3, b4⟩ : (isData 0x00CFF3000000FFFF = true) ∧ (present 0x00CFF3000000FFFF = true) ∧ (marked 0x00CFF3000000FFFF = true) ∧ (ringOf 0x00CFF3000000FFFF = 3) := by decide
  have pl : plain { rip := rip, cs := 0x23, flags := s.at'.flags, rsp := s.at'.rsp, ss := 0x1B } = true := by have := hp; dsimp only at this; rw [hc, hs] at this; exact this
  have ts : t.segs = s.segs := by rw [← ht]; rfl
  unfold iretq; simp only [rg, fr, t0, ts, hg, hc, hs, l1, l2, n1, n2, tr, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, pl, hf]
  rw [show bit 14 t.at'.flags = false by rw [ta]; exact nt]; simp [t1, t2]; rw [← ht]; exact ⟨rfl, rfl, rfl, rfl⟩
end Level
