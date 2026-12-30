-- SPDX-License-Identifier: GPL-2.0-only
import Settled
import Files
/-! # `sys` in the place of `serve`
`saved` (code/Saved86.lean) is about a process whose requests `serve` answers, in one step. On the machine a request goes through rounds of `sys` (sandbox/sys.lean). Here stands what these rounds have to do, so that the process cannot tell the difference, and the disk gets the same orders. The statement is `Answers`, proved at the end (`answers`).
What a record does is assumed (`Obeys`); that a process does nothing but its own steps in ring 3 is not said here. There is no example of a state with `Runs` here: they are those that `sys` comes to from the start (`runs_on`, Blind.lean), and sandbox/obey.py compares each record with `Obey` in QEMU. -/
namespace Sys
/-! ## The process in the memory of `sys` -/
/-- register `k` of process `j`: 0 to 15 as in Intel's order, 16 the next instruction, 17 the flags, 18 why it left ring 3 -/
def kept (m : Mem) (j k : Nat) : Nat := n8 m (PRC j + 832 + 8 * k)
/-- where byte `a` of its four areas lies: code, typed words, data, data -/
def lay (j a : Nat) : Nat := if a < 0x81000000 then MEM j + (a - 0x80000000) else if a < 0x82000000 then MEM j + 0x200000 + (a - 0x81000000) else if a < 0x83000000 then MEM j + 0x400000 + (a - 0x82000000) else MEM j + 0x1400000 + (a - 0x88000000)
/-- what the registers ask for; `none`: nothing about the disk -/
def request (m : Mem) (j : Nat) : Option Sandbox.Ask :=
  if kept m j 0 = 1 then some (.read (kept m j 7)) else if kept m j 0 = 2 then some (.write (kept m j 7) (slice m (lay j (kept m j 6)) 512)) else if kept m j 0 = 5 then some .flush else none
/-! ## The orders that a disk gets -/
/-- `Obey`, and of record 6 what `does_disk` (Disks.lean) proves besides: if the cell says 0, the block holds the bytes that `sys` gave -/
def Obeys (k a b c : Nat) (s t : State) : Prop := (Obey k a b c s t) ∧ (k = 6 → said t = 0 → t.disk a (b + 4294967296 * c) = slice s.mem BLK 512)
/-- what a record tells disk `d`: 6 a block, 14 a flush -/
def order (d k a b c : Nat) (s : State) : List Files.Order :=
  if (k = 6) ∧ (a = d) then [.write (b + 4294967296 * c) (slice s.mem BLK 512)] else if (k = 14) ∧ (a = d) then [.flush] else []
/-- records, one after the other, and the orders in them -/
inductive Log (d : Nat) : List UInt8 → State → State → List Files.Order → Prop where
  | nil (s) : Log d [] s s []
  | snoc {o c s t u l} : Log d o s t l → c.length = 16 → Obeys (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → Log d (o ++ c) s u (l ++ order d (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t)
def ordered : Sandbox.Ask → List Files.Order | .write b x => [.write b x] | .flush => [.flush] | _ => []
/-! ## What a round does for the process that runs -/
/-- nothing has changed for process `j`: its registers and its memory; and nothing on the disk -/
structure Quiet (j : Nat) (s t : State) : Prop where
  regs : ∀ (i : Nat), PRC j ≤ i → i < PRC j + 1024 → t.mem i = s.mem i
  mem : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → t.mem i = s.mem i
  disk : t.disk = s.disk
/-- **the request `q` of process `j` is answered as `serve` answers it**: only rax changes, and for a read the 512 bytes. If rax is 0, `serve` says yes, the bytes are those that it gives, and the disk is as it leaves it. `l`: the orders to the disk; if rax is not 0 it may have got the order or not -/
structure Answered (d j : Nat) (w : Sandbox.World) (q : Sandbox.Ask) (s t : State) (l : List Files.Order) : Prop where
  regs : ∀ (i : Nat), PRC j ≤ i → i < PRC j + 1024 → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → t.mem i = s.mem i
  mem : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → ((∃ b, q = .read b) → (i < lay j (kept s.mem j 6) ∨ lay j (kept s.mem j 6) + 512 ≤ i)) → t.mem i = s.mem i
  yes : kept t.mem j 0 = 0 → (match (Sandbox.serve w j q).2 with | .data x => slice t.mem (lay j (kept s.mem j 6)) 512 = x | .ok => True | .refused => False) ∧ (t.disk d = (Sandbox.serve w j q).1.disk) ∧ (l = ordered q)
  no : kept t.mem j 0 ≠ 0 → l = [] ∨ l = ordered q
/-- the last record 9 of a round: process `j` goes on; behind it `sys` only asks to be called again -/
def Again (d j : Nat) (s v : State) (l : List Files.Order) : Prop := ∃ (o r : List UInt8), (m s.next = o ++ enc (9, UInt64.ofNat (PRC j), UInt64.ofNat (TAB j), 0) ++ r) ∧ (Log d o s v l)
/-- **The statement.** A command runs with the rights `K` (`Runs`, Blind.lean), and its first process, 0, has left ring 3; it has started no other. Whatever this round does (`Log`), one of five holds:
- it had asked for a block or a flush, and goes on with the answer that `serve` gives;
- it goes on, and nothing has changed for it: an interrupt;
- it waits, nothing has changed for it: `sys` first looks for a key; the next round is one of these five again. In phase 12 it waits for an answer, and only then;
- it does not go on: the command ends (a key, the time, a fault, or it asked for the end), and the disk is told to flush, nothing else;
- it had asked for something else. -/
def Answers : Prop := ∀ (E : Mem → Prop) (L K : Sandbox.Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s t : State) (l : List Files.Order) (w : Sandbox.World),
  Runs E L K D d s → d < 4294967296 → n8 s.mem (CEL + 112) = 0 → (phase s = 8 ∨ phase s = 11 ∨ phase s = 12) → (∀ (b : Nat), (s.disk d b).length = 512) →
  (w.disk = s.disk d) → (w.procs[0]? = some (table s.mem (ROW 0))) → Log d (m s.next) s t l →
  (∃ (q : Sandbox.Ask) (v : State), (request s.mem 0 = some q) ∧ (phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (Again d 0 s v l) ∧ (Answered d 0 w q s v l)) ∨
  (∃ (v : State), ((phase s = 11 ∨ kept s.mem 0 18 ≠ 128)) ∧ (Again d 0 s v []) ∧ (Quiet 0 s v) ∧ (l = [])) ∨
  ((phase t = 11 ∨ phase t = 12) ∧ (phase t = 12 → kept s.mem 0 18 = 128) ∧ (Quiet 0 s t) ∧ (l = [])) ∨
  ((phase t = 19) ∧ (l = [.flush]) ∧ (t.disk = s.disk)) ∨
  ((phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none))
/-! ## The records, one by one -/
section
variable {d : Nat} {s t : State} {x o : List UInt8} {l : List Files.Order}
theorem log_exec (h : Log d o s t l) : Exec o s t := by
  induction h with
  | nil => exact .nil _
  | snoc _ e g ih => exact .snoc ih e g.1
theorem log_nil (h : Log d [] s t l) : t = s ∧ l = [] := by
  generalize e : ([] : List UInt8) = w at h; cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ h2 _ => have := congrArg List.length e; rw [List.length_append, h2] at this; simp at this
theorem log_rcd {k a b c : UInt64} (h : Log d (rcd x k a b c o) s t l) : ∃ v l', Log d o s v l' ∧ Obeys (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t ∧ l = l' ++ order d (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v := by
  rw [rcd_eq] at h; generalize e : o ++ enc (k, a, b, c) = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2
    obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c; rw [f1, f2, f3, f4] at h3 ⊢; exact ⟨_, _, h1, h3, rfl⟩
theorem obey_disk {k a b c : Nat} (h : Obey k a b c s t) (hk : k ≠ 6) : t.disk = s.disk := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h.2.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.1
  · exact h.2.1
  · exact h.2.1
  · exact absurd h.1 hk
  · rw [h.2]
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1
/-- a record that is no order -/
theorem log_plain {k a b c : UInt64} (h : Log d (rcd x k a b c o) s t l) (h6 : k.toNat % 4294967296 ≠ 6) (h14 : k.toNat % 4294967296 ≠ 14) : ∃ v, Log d o s v l ∧ Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t ∧ t.disk = v.disk := by
  obtain ⟨v, l', h1, h2, h3⟩ := log_rcd h; refine ⟨v, ?_, h2.1, obey_disk h2.1 h6⟩
  rw [h3, order, if_neg (fun e => h6 e.1), if_neg (fun e => h14 e.1), List.append_nil]; exact h1
/-- nothing but the cells of `sys` and the first 2 MiB has changed -/
def Far (s t : State) : Prop := (∀ (i : Nat), 0x200000 ≤ i → (i < CEL ∨ CEL + 512 ≤ i) → t.mem i = s.mem i) ∧ t.disk = s.disk
theorem Far.quiet (h : Far s t) : Quiet 0 s t := ⟨fun i h1 h2 => h.1 i (by unfold PRC at h1; omega) (by unfold PRC at h1; unfold CEL; omega), fun i h1 h2 => h.1 i (by unfold MEM at h1; omega) (by unfold MEM at h1; unfold CEL; omega), h.2⟩
theorem Far.trans {u : State} (h : Far s t) (g : Far t u) : Far s u := ⟨fun i a b => (g.1 i a b).trans (h.1 i a b), g.2.trans h.2⟩
theorem cell_far {i v : UInt64} (hi : i.toNat < 64) (h : Log d (ce x i v o) s t l) : ∃ u, Log d o s u l ∧ Far u t := by
  unfold ce pk at h; obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j a b => ?_, h3⟩
  have e : (cEL x + 8 * i).toNat = CEL + 8 * i.toNat := by unfold cEL CEL; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [e] at h2; simp [Obey] at h2; exact h2.2.2.1 j (by unfold CEL at *; omega)
theorem key_far {a b c : UInt64} (h : Log d (rcd x 12 a b c o) s t l) : ∃ u, Log d o s u l ∧ Far u t := by
  obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j e f => ?_, h3⟩
  simp [Obey] at h2; exact h2.2.2 j (by unfold CEL at *; omega)
theorem inter_far {a b c : UInt64} (h : Log d (rcd x 10 a b c o) s t l) : ∃ u, Log d o s u l ∧ Far u t := by
  obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j e f => ?_, h3⟩
  simp [Obey] at h2; rw [h2]
/-- the end of a round: only the cells and the first 2 MiB -/
theorem nxt_far {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : Log d (nxt x f a n o) s t l) : ∃ u, Log d o s u l ∧ Far u t := by
  unfold nxt run cp at h
  obtain ⟨u1, h1, o1, d1⟩ := log_plain h (by decide) (by decide); obtain ⟨u2, h2, o2, d2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨u3, h3, o3, d3⟩ := log_plain h2 (by decide) (by decide)
  obtain ⟨u4, h4, F⟩ := cell_far (by decide) h3
  simp [Obey] at o1 o2 o3
  refine ⟨u4, h4, F.trans ⟨fun i a b => ?_, by rw [d1, d2, d3]⟩⟩
  rw [o1.2.1, o2.2.2.1 i (by omega), o3.2.2.1 i (by omega)]
/-- process 0 goes on -/
theorem go_log (h : Log d (go x 0 o) s t l) : ∃ r v, go x 0 o = o ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log d o s v l := by
  unfold go at h; obtain ⟨u, h1, _⟩ := nxt_far (by decide) h; obtain ⟨v, h2, _⟩ := log_plain h1 (by decide) (by decide)
  obtain ⟨r, e⟩ : ∃ r, nxt x 8 (pRC x 0 + 832) 464 (rcd x 9 (pRC x 0) (tAB x 0) 0 o) = rcd x 9 (pRC x 0) (tAB x 0) 0 o ++ r := by
    generalize rcd x 9 (pRC x 0) (tAB x 0) 0 o = w; unfold nxt run cp ce pk; simp only [rcd_eq, List.append_assoc]; exact ⟨_, rfl⟩
  exact ⟨r, v, by unfold go; rw [e, rcd_eq]; rfl, h2⟩
/-- the command ends -/
theorem leave_log (h9 : (g x 9).toNat % 4294967296 = d) (h : Log d (leave x o) s t l) : phase t = 19 ∧ ∃ v l', Log d o s v l' ∧ t.disk = v.disk ∧ l = l' ++ [.flush] := by
  refine ⟨nxt_f (by decide) t (log_exec h), ?_⟩
  unfold leave at h; obtain ⟨u, h1, F⟩ := nxt_far (by decide) h; obtain ⟨v, l', h2, h3, h4⟩ := log_rcd h1
  refine ⟨v, l', h2, F.2.trans (obey_disk h3.1 (by decide)), ?_⟩; rw [h4, h9]; simp [order]
/-- a text on the screen -/
theorem say_log {k a c : UInt64} (h : Log d (say x k a c o) s t l) : ∃ v, Log d o s v l ∧ t.disk = v.disk := by
  unfold say run pk at h
  obtain ⟨u1, h1, _, d1⟩ := log_plain h (by decide) (by decide); obtain ⟨u2, h2, _, d2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨u3, h3, _, d3⟩ := log_plain h2 (by decide) (by decide); obtain ⟨u4, h4, _, d4⟩ := log_plain h3 (by decide) (by decide)
  exact ⟨u4, h4, by rw [d1, d2, d3, d4]⟩
end
/-! ## What `sys` sees -/
section
variable {E : Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State}
theorem rg_kept (G : Good E False L D d s) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) (k : UInt64) (hk : k.toNat < 58) : (rg s.next k).toNat = kept s.mem 0 k.toNat := by
  have e : (512 + 8 * k).toNat = 512 + 8 * k.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC 0 + 832, 464) := by rw [h0]; unfold shows; exact if_pos f
  unfold rg kept; rw [l8_look _ _ (by omega), e]
  refine n8_congr fun i hi => ?_
  have := G.shown (8 * k.toNat + i) (by rw [sh]; show _ < 464; omega); rw [sh] at this
  rw [show 512 + 8 * k.toNat + i = 512 + (8 * k.toNat + i) by omega, this]; congr 1; show PRC 0 + 832 + (8 * k.toNat + i) = _; omega
theorem rights_row (R : Runs E L K D d s) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) : rights' s.next = table s.mem (ROW 0) ∧ (l8 s.next 704).toNat ≤ 8 ∧ (l8 s.next 712).toNat ≤ 8 := by
  have G := R.1
  have sh : shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC 0 + 832, 464) := by rw [h0]; unfold shows; exact if_pos f
  have h : ∀ j, j < 272 → look s.next (704 + j) = s.mem (ROW 0 + j) := fun j hj => by
    have := G.shown (192 + j) (by rw [sh]; show _ < 464; omega); rw [sh] at this
    rw [show 704 + j = 512 + (192 + j) by omega, this]; congr 1; show PRC 0 + 832 + (192 + j) = _; unfold ROW; omega
  obtain ⟨r1, _⟩ := G.inv.rows 0 (by decide)
  obtain ⟨e, f'⟩ := table_congr (fun i hi => (h i hi).symm) r1
  have n1 : (l8 s.next 704).toNat ≤ 8 := by rw [l8_look s.next 704 (by decide)]; exact f'.1
  have n2 : (l8 s.next 712).toNat ≤ 8 := by rw [l8_look s.next 712 (by decide)]; exact f'.2
  exact ⟨(table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1.trans e.symm, n1, n2⟩
/-- an address that `sys` takes, and where it lies -/
theorem spot_lay {x : List UInt8} {a w : UInt64} (h : spot x 0 a 512 w ≠ 0) : (spot x 0 a 512 w).toNat = lay 0 a.toNat ∧ MEM 0 ≤ lay 0 a.toNat ∧ lay 0 a.toNat + 512 ≤ MEM 0 + 0x4000000 := by
  have li : ∀ p z : UInt64, z.toNat < 4294967296 → (lies x a 512 p z == 1) = true → p.toNat ≤ a.toNat ∧ a.toNat - p.toNat + 512 ≤ z.toNat := by
    intro p z hz h; unfold lies at h; split at h
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c; obtain ⟨⟨c1, c2⟩, c3⟩ := c
      have e : (a - p).toNat = a.toNat - p.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 c1)
      rw [e] at c2; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e]; exact c2)), e] at c3; simp only [UInt64.reduceToNat] at c3; omega
    · simp at h
  have at' : ∀ (p m : UInt64), p.toNat ≤ a.toNat → m.toNat + (a.toNat - p.toNat) < 18446744073709551616 → (m + (a - p)).toNat = m.toNat + (a.toNat - p.toNat) := fun p m h1 h2 => by
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h1)]; omega
  have m0 : mEM x 0 = 0x2000000 := rfl
  unfold spot at h ⊢; rw [m0] at h ⊢; unfold lay MEM
  split at h
  · rename_i c; obtain ⟨c1, c2⟩ := li _ _ (by decide) c; simp only [UInt64.reduceToNat] at c1 c2
    rw [if_pos c, at' 0x82000000 (0x2000000 + 0x400000) c1 (by simp only [UInt64.reduceAdd, UInt64.reduceToNat]; omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp only [UInt64.reduceAdd, UInt64.reduceToNat, true_and]; omega
  rename_i n1; rw [if_neg n1]; split at h
  · rename_i c; obtain ⟨c1, c2⟩ := li _ _ (by decide) c; simp only [UInt64.reduceToNat] at c1 c2
    rw [if_pos c, at' 0x88000000 (0x2000000 + 0x1400000) c1 (by simp only [UInt64.reduceAdd, UInt64.reduceToNat]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp only [UInt64.reduceAdd, UInt64.reduceToNat, true_and]; omega
  rename_i n2; rw [if_neg n2]; split at h
  · exact absurd rfl h
  rename_i n3; rw [if_neg n3]; split at h
  · rename_i c; obtain ⟨c1, c2⟩ := li _ _ (by decide) c; simp only [UInt64.reduceToNat] at c1 c2
    rw [if_pos c, at' 0x80000000 (0x2000000) c1 (by simp only [UInt64.reduceToNat]; omega), if_pos (by omega)]; simp only [UInt64.reduceToNat, true_and]; omega
  rename_i n4; rw [if_neg n4]; split at h
  · rename_i c; obtain ⟨c1, c2⟩ := li _ _ (by decide) c; simp only [UInt64.reduceToNat] at c1 c2
    rw [if_pos c, at' 0x81000000 (0x2000000 + 0x200000) c1 (by simp only [UInt64.reduceAdd, UInt64.reduceToNat]; omega), if_neg (by omega), if_pos (by omega)]; simp only [UInt64.reduceAdd, UInt64.reduceToNat, true_and]; omega
  · exact absurd rfl h
variable {t : State} {l : List Files.Order} {o : List UInt8} {w : Sandbox.World} {q : Sandbox.Ask}
theorem slice_ext {m m' : Mem} {a a' n : Nat} (h : ∀ i, i < n → m (a + i) = m' (a' + i)) : slice m a n = slice m' a' n := by
  unfold slice; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem two_words (a : UInt64) : a.toNat % 4294967296 + 4294967296 * ((a >>> 32).toNat % 4294967296) = a.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := a.toNat_lt; omega
theorem two_words' (a : UInt64) : a.toNat % 4294967296 + 4294967296 * (a.toNat >>> 32 % 4294967296) = a.toNat := by
  rw [Nat.shiftRight_eq_div_pow]; have := a.toNat_lt; omega
/-- refused: rax is 1 and nothing else has changed -/
theorem answer_log {x : List UInt8} (h14 : g x 14 = 0) (pre : ∀ v l', Log d o s v l' → Far s v ∧ l' = []) (h : Log d (answer x 1 o) s t l) :
    ∃ r v, answer x 1 o = go x 0 (reg x 0 0 1 o) ∧ go x 0 (reg x 0 0 1 o) = reg x 0 0 1 o ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log d (reg x 0 0 1 o) s v l ∧ Answered d 0 w q s v l := by
  have e : answer x 1 o = go x 0 (reg x 0 0 1 o) := by unfold answer; rw [h14]
  rw [e] at h; obtain ⟨r, v, e1, h1⟩ := go_log h
  refine ⟨r, v, e, e1, h1, ?_⟩
  unfold reg pk at h1; obtain ⟨u, h2, g1, g2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h2
  have pl : (pRC x 0 + 832 + 8 * 0).toNat = PRC 0 + 832 := rfl
  rw [pl] at g1; simp [Obey] at g1; obtain ⟨_, _, g3, g4⟩ := g1
  have z : kept v.mem 0 0 = 1 := n8_poke (fun i hi => by have := g4 i hi; rw [show PRC 0 + 832 = (PRC 0 + 832) % 4294967296 by decide]; simpa using this) (by decide)
  have k : (PRC 0 + 832) % 4294967296 = PRC 0 + 832 := by decide
  refine ⟨fun i a b c => ?_, fun i a b _ => ?_, fun y => ?_, fun _ => .inl rfl⟩
  · rw [g3 i (by unfold PRC at *; omega)]; exact F.quiet.regs i a b
  · rw [g3 i (by unfold PRC MEM at *; omega)]; exact F.quiet.mem i a b
  · rw [z] at y; cases y
/-- **a request of process 0**: what `asks` does with it -/
theorem asks_log (R : Runs E L K D d s) (hd : d < 4294967296) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) (full : ∀ (b : Nat), (s.disk d b).length = 512) (wd : w.disk = s.disk d) (wp : w.procs[0]? = some (table s.mem (ROW 0)))
    (pre : ∀ v l', Log d o s v l' → Far s v ∧ l' = []) (h : Log d (asks s.next o) s t l) :
    (∃ q, request s.mem 0 = some q ∧ ∃ (o' r : List UInt8) (v : State), asks s.next o = o' ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log d o' s v l ∧ Answered d 0 w q s v l) ∨ request s.mem 0 = none := by
  have G := R.1; obtain ⟨er, n1, n2⟩ := rights_row R f h0
  have h14 : g s.next 14 = 0 := UInt64.toNat_inj.1 ((cell G 14 (by decide)).trans h0)
  have h9 : (g s.next 9).toNat % 4294967296 = d := by rw [(cell G 9 (by decide)).trans G.inv.ours, Nat.mod_eq_of_lt hd]
  have k0 := rg_kept G f h0 0 (by decide); have k6 := rg_kept G f h0 6 (by decide); have k7 := rg_kept G f h0 7 (by decide)
  simp only [UInt64.reduceToNat] at k0 k6 k7
  rw [← er] at wp
  generalize hx : s.next = x at *
  have num : ∀ k : UInt64, rg x 0 = k ↔ kept s.mem 0 0 = k.toNat := fun k => by rw [← k0, UInt64.toNat_inj]
  -- the answer that the disk gives, in rax
  have tolds : ∀ {o1 : List UInt8}, Log d (told x o1) s t l → ∃ r v u, told x o1 = cp x (cEL x + 24) (pRC x 0 + 832) 8 o1 ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log d (cp x (cEL x + 24) (pRC x 0 + 832) 8 o1) s v l ∧ Log d o1 s u l ∧
      (∀ i, (i < PRC 0 + 832 ∨ PRC 0 + 840 ≤ i) → v.mem i = u.mem i) ∧ kept v.mem 0 0 = said u ∧ v.disk = u.disk := by
    intro o1 h; unfold told at h ⊢; rw [h14] at h ⊢; obtain ⟨r, v, e1, h1⟩ := go_log h
    have h1' := h1; unfold cp at h1'; obtain ⟨u, h2, g1, g2⟩ := log_plain h1' (by decide) (by decide)
    have a1 : (cEL x + 24).toNat % 4294967296 = CEL + 24 := rfl
    have a2 : (pRC x 0 + 832).toNat % 4294967296 = PRC 0 + 832 := rfl
    rw [a1, a2] at g1; simp [Obey] at g1; obtain ⟨_, _, g3, g4⟩ := g1
    exact ⟨r, v, u, e1, h1, h2, fun i hi => g3 i (by omega), n8_congr fun i hi => by have := g4 i hi; simpa using this, g2⟩
  by_cases c1 : kept s.mem 0 0 = 1
  · -- a block to read
    left; refine ⟨.read (kept s.mem 0 7), by unfold request; rw [if_pos c1], ?_⟩
    have a1 := asks_1 x o ((num 1).2 c1); rw [h14] at a1; rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c; obtain ⟨p0, m0⟩ := c
      obtain ⟨p1, p2, p3⟩ := spot_lay p0; rw [k6] at p1 p2 p3
      have yes : Sandbox.may (rights' x).read (kept s.mem 0 7) := by rw [← k7]; exact (may_iff x 720 (l8 x 704) (rg x 7) (by omega)).1 m0
      obtain ⟨r, v, u, e1, h1, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, e1, h1, ?_⟩
      unfold cp at h2; obtain ⟨y, h3, g1, g2⟩ := log_plain h2 (by decide) (by decide)
      unfold fetch at h3; obtain ⟨z, h4, g3, g4⟩ := log_plain h3 (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h4
      have b1 : (bLK x).toNat % 4294967296 = BLK := rfl
      have b2 : (spot x 0 (rg x 6) 512 1).toNat % 4294967296 = lay 0 (kept s.mem 0 6) := by rw [p1]; unfold MEM at p3; omega
      rw [b1, b2] at g1; simp [Obey] at g1; obtain ⟨_, _, g5, g6⟩ := g1
      rw [h9] at g3; simp [Obey] at g3; obtain ⟨_, _, g7, g8⟩ := g3
      have bl : ∀ i, i < 512 → v.mem (lay 0 (kept s.mem 0 6) + i) = y.mem (BLK + i) := fun i hi => by rw [u1 _ (by unfold PRC MEM at *; omega)]; exact g6 i hi
      have same : ∀ i, (i < BLK ∨ BLK + 512 ≤ i) → (i < CEL + 24 ∨ CEL + 32 ≤ i) → (i < lay 0 (kept s.mem 0 6) ∨ lay 0 (kept s.mem 0 6) + 512 ≤ i) → (i < PRC 0 + 832 ∨ PRC 0 + 840 ≤ i) → v.mem i = z.mem i := fun i a b c e => by
        rw [u1 i e, g5 i (by omega)]; exact g7 i a b
      have sr : Sandbox.serve w 0 (.read (kept s.mem 0 7)) = (w, .data (w.disk (kept s.mem 0 7))) := by unfold Sandbox.serve; rw [wp]; exact if_pos yes
      refine ⟨fun i a b c => ?_, fun i a b c => ?_, fun e => ?_, fun _ => .inl rfl⟩
      · rw [same i (by unfold PRC BLK at *; omega) (by unfold PRC CEL at *; omega) (by unfold PRC MEM at *; omega) c]; exact F.quiet.regs i a b
      · rw [same i (by unfold MEM BLK at *; omega) (by unfold MEM CEL at *; omega) (c ⟨_, rfl⟩) (by unfold PRC MEM at *; omega)]; exact F.quiet.mem i a b
      · rw [u2] at e
        have sy : n8 y.mem (CEL + 24) = 0 := by rw [← e]; unfold said; exact (n8_same fun i h1 h2 => g5 i (by unfold CEL MEM at *; omega)).symm
        rcases g8 with ⟨_, g8⟩ | ⟨g8, _⟩
        · rw [sr]; refine ⟨?_, by rw [u3, g2, g4, F.2, wd], rfl⟩
          show slice _ _ _ = _; rw [wd]
          refine List.ext_getElem (by rw [full]; simp [slice]) fun i a b => ?_
          rw [full] at b; simp only [slice, List.getElem_map, List.getElem_range]
          rw [bl i b, g8 i b, F.2, two_words', k7, List.getElem?_eq_getElem (by rw [full]; exact b)]; rfl
        · rw [sy] at g8; cases g8
    · rename_i c; rw [if_neg c]; obtain ⟨r, v, e1, e2, h1, A⟩ := answer_log h14 pre h; exact ⟨_, r, v, e1.trans e2, h1, A⟩
  by_cases c2 : kept s.mem 0 0 = 2
  · -- a block to write
    left; refine ⟨.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512), by unfold request; rw [if_neg c1, if_pos c2], ?_⟩
    have a1 := asks_2 x o ((num 2).2 c2); rw [h14] at a1; rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c; obtain ⟨p0, m0⟩ := c
      obtain ⟨p1, p2, p3⟩ := spot_lay p0; rw [k6] at p1 p2 p3
      have yes : Sandbox.may (rights' x).write (kept s.mem 0 7) := by rw [← k7]; exact (may_iff x 848 (l8 x 712) (rg x 7) (by omega)).1 m0
      obtain ⟨r, v, u, e1, h1, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, e1, h1, ?_⟩
      unfold store at h2; obtain ⟨y, l1, h3, ⟨g1, g2⟩, g3⟩ := log_rcd h2
      unfold cp at h3; obtain ⟨z, h4, g4, g5⟩ := log_plain h3 (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h4
      have b1 : (bLK x).toNat % 4294967296 = BLK := rfl
      have b2 : (spot x 0 (rg x 6) 512 0).toNat % 4294967296 = lay 0 (kept s.mem 0 6) := by rw [p1]; unfold MEM at p3; omega
      rw [b1, b2] at g4; simp [Obey] at g4; obtain ⟨_, _, g6, g7⟩ := g4
      rw [h9, two_words, k7] at g2; rw [h9] at g1 g3
      have data : slice y.mem BLK 512 = slice s.mem (lay 0 (kept s.mem 0 6)) 512 := slice_ext fun i hi => by rw [g7 i hi]; exact F.quiet.mem _ (by omega) (by omega)
      have ol : l = [.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512)] := by rw [g3, order, if_pos ⟨by decide, rfl⟩, two_words, k7, data]; rfl
      simp [Obey] at g1; obtain ⟨g8, _, g9⟩ := g1
      have same : ∀ i, (i < BLK ∨ BLK + 512 ≤ i) → (i < CEL + 24 ∨ CEL + 32 ≤ i) → (i < PRC 0 + 832 ∨ PRC 0 + 840 ≤ i) → v.mem i = z.mem i := fun i a b e => by rw [u1 i e, g8 i (by omega), g6 i (by omega)]
      have sr : Sandbox.serve w 0 (.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512)) = ({ w with disk := fun c => if c = kept s.mem 0 7 then slice s.mem (lay 0 (kept s.mem 0 6)) 512 else w.disk c }, .ok) := by unfold Sandbox.serve; rw [wp]; exact if_pos yes
      refine ⟨fun i a b c => ?_, fun i a b _ => ?_, fun e => ?_, fun _ => .inr ol⟩
      · rw [same i (by unfold PRC BLK at *; omega) (by unfold PRC CEL at *; omega) c]; exact F.quiet.regs i a b
      · rw [same i (by unfold MEM BLK at *; omega) (by unfold MEM CEL at *; omega) (by unfold PRC MEM at *; omega)]; exact F.quiet.mem i a b
      · rw [sr]; refine ⟨trivial, ?_, ol⟩
        rw [u2] at e; funext b; show v.disk d b = if b = _ then _ else _; rw [u3]
        by_cases eb : b = kept s.mem 0 7
        · rw [if_pos eb, eb, g2 (by decide) e, data]
        · rw [if_neg eb, g9 d b (.inr (by rw [two_words', k7]; exact eb)), g5, F.2, wd]
    · rename_i c; rw [if_neg c]; obtain ⟨r, v, e1, e2, h1, A⟩ := answer_log h14 pre h; exact ⟨_, r, v, e1.trans e2, h1, A⟩
  by_cases c5 : kept s.mem 0 0 = 5
  · -- a flush
    left; refine ⟨.flush, by unfold request; rw [if_neg c1, if_neg c2, if_pos c5], ?_⟩
    have a1 : asks x o = if (l8 x 712 == 0) = true then answer x 1 o else told x (rcd x 14 (g x 9) 0 0 o) := by
      delta asks; extract_lets i k a b; have e : k = 5 := (num 5).2 c5
      rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_pos (by rw [e]; decide)]
    rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; obtain ⟨r, v, e1, e2, h1, A⟩ := answer_log h14 pre h; exact ⟨_, r, v, e1.trans e2, h1, A⟩
    · rename_i c; rw [if_neg c]
      obtain ⟨r, v, u, e1, h1, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, e1, h1, ?_⟩
      obtain ⟨y, l1, h3, ⟨g1, _⟩, g3⟩ := log_rcd h2; obtain ⟨F, rfl⟩ := pre _ _ h3
      have ol : l = [.flush] := by rw [g3, h9]; simp [order]
      have dk := obey_disk g1 (by decide)
      simp [Obey] at g1; obtain ⟨_, _, g4⟩ := g1
      have ne : (rights' x).write ≠ [] := by
        intro z; have : spaces (l8 x 712).toNat x 848 = [] := z
        cases e : (l8 x 712).toNat with
        | zero => exact c (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
        | succ n => rw [e] at this; simp [spaces] at this
      have sr : Sandbox.serve w 0 .flush = (w, .ok) := by unfold Sandbox.serve; rw [wp]; exact if_neg ne
      refine ⟨fun i a b c => ?_, fun i a b _ => ?_, fun e => ?_, fun _ => .inr ol⟩
      · rw [u1 i c, g4 i (by unfold PRC CEL at *; omega)]; exact F.quiet.regs i a b
      · rw [u1 i (by unfold PRC MEM at *; omega), g4 i (by unfold MEM CEL at *; omega)]; exact F.quiet.mem i a b
      · rw [sr]; exact ⟨trivial, by rw [u3, dk, F.2, wd], ol⟩
  · right; unfold request; rw [if_neg c1, if_neg c2, if_neg c5]
/-- the command ends: the disk gets one flush -/
theorem quit_log {k : UInt64} (h9 : (g s.next 9).toNat % 4294967296 = d) (pre : ∀ v l', Log d o s v l' → Far s v ∧ l' = []) (h : Log d (quit s.next k o) s t l) : phase t = 19 ∧ l = [.flush] ∧ t.disk = s.disk := by
  unfold quit at h; obtain ⟨p, v, l1, h1, d1, rfl⟩ := leave_log h9 h; obtain ⟨u, h2, d2⟩ := say_log h1; obtain ⟨F, rfl⟩ := pre _ _ h2
  exact ⟨p, rfl, by rw [d1, d2, F.2]⟩
end
/-- **`sys` answers as `serve`**, whatever its records do as long as they keep to `Obeys` -/
theorem answers : Answers := by
  intro E L K D d s t l w R hd h0 f full wd wp h
  have G := R.1
  have h14 : g s.next 14 = 0 := UInt64.toNat_inj.1 ((cell G 14 (by decide)).trans h0)
  have h9 : (g s.next 9).toNat % 4294967296 = d := by rw [(cell G 9 (by decide)).trans G.inv.ours, Nat.mod_eq_of_lt hd]
  have c4 : (g s.next 4).toNat = phase s := cell G 4 (by decide)
  have still : ∀ v l', Log d [] s v l' → Far s v ∧ l' = [] := fun v l' h => by obtain ⟨rfl, rfl⟩ := log_nil h; exact ⟨⟨fun _ _ _ => rfl, rfl⟩, rfl⟩
  have goes : ∀ {o : List UInt8}, (∀ v l', Log d o s v l' → Far s v ∧ l' = []) → Log d (go s.next (g s.next 14) o) s t l → m s.next = go s.next (g s.next 14) o → ∃ v, Again d 0 s v [] ∧ Quiet 0 s v ∧ l = [] := by
    intro o pre h e; rw [h14] at h e; obtain ⟨r, v, e1, h1⟩ := go_log h; obtain ⟨F, rfl⟩ := pre _ _ h1
    exact ⟨v, ⟨o, r, e.trans e1, h1⟩, F.quiet, rfl⟩
  have asks : ∀ {o : List UInt8}, (phase s = 8 ∨ phase s = 12) → (phase s = 12 ∨ kept s.mem 0 18 = 128) → (∀ v l', Log d o s v l' → Far s v ∧ l' = []) → Log d (asks s.next o) s t l → m s.next = asks s.next o → _ := fun f' k pre h e =>
    show (∃ (q : Sandbox.Ask) (v : State), (request s.mem 0 = some q) ∧ (phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (Again d 0 s v l) ∧ (Answered d 0 w q s v l)) ∨ ((phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none)) from
    (asks_log R hd f' h0 full wd wp pre h).imp (fun ⟨q, a, o', r, v, e', h1, A⟩ => ⟨q, v, a, k, ⟨o', r, e.trans e', h1⟩, A⟩) fun a => ⟨k, a⟩
  have quits : ∀ {k : UInt64} {o : List UInt8}, (∀ v l', Log d o s v l' → Far s v ∧ l' = []) → Log d (quit s.next k o) s t l → phase t = 19 ∧ l = [.flush] ∧ t.disk = s.disk := fun pre h => quit_log h9 pre h
  rcases f with f | f | f
  · -- it has just left ring 3
    have e := m_8 (c4.trans f); rw [e] at h
    have k18 := rg_kept G (.inl f) h0 18 (by decide); simp only [UInt64.reduceToNat] at k18
    have q : ∀ v l', Log d (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else []) s v l' → Far s v ∧ l' = [] := by
      intro v l' h; split at h
      · obtain ⟨u, h1, F1⟩ := cell_far (by decide) h; obtain ⟨u', h2, F2⟩ := cell_far (by decide) h1; obtain ⟨F, rfl⟩ := still _ _ h2; exact ⟨(F.trans F2).trans F1, rfl⟩
      · exact still _ _ h
    have qi : ∀ v l', Log d (rcd s.next 10 (rg s.next 18) 0 0 (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else [])) s v l' → Far s v ∧ l' = [] := by
      intro v l' h; obtain ⟨u, h1, F1⟩ := inter_far h; obtain ⟨F, rfl⟩ := q _ _ h1; exact ⟨F.trans F1, rfl⟩
    have e' := e; unfold left at h e'; dsimp only at h e'; split at h
    · obtain ⟨u, _, g, _⟩ := log_plain h (by decide) (by decide); simp [Obey] at g
    rename_i c1; rw [if_neg c1] at e'; split at h
    · rename_i c2; rw [if_pos c2] at e'; obtain ⟨v, a, b, c⟩ := goes still h e'
      exact .inr (.inl ⟨v, .inr (by rw [← k18, beq_iff_eq.1 c2]; decide), a, b, c⟩)
    rename_i c2; rw [if_neg c2] at e'; split at h
    · unfold over at h; dsimp only at h; rw [h14, if_pos (by decide)] at h; obtain ⟨p, v, l1, h1, d1, rfl⟩ := leave_log h9 h
      rw [if_pos (by decide)] at h1; obtain ⟨u, h2, d2⟩ := say_log h1; obtain ⟨F, rfl⟩ := still _ _ h2
      exact .inr (.inr (.inr (.inl ⟨p, rfl, by rw [d1, d2, F.2]⟩)))
    rename_i c3; rw [if_neg c3] at e'; split at h
    · refine .inr (.inr (.inr (.inl (quits ?_ h)))); split
      · exact q
      · exact qi
    rename_i c4; rw [if_neg c4] at e'; split at h
    · have p := nxt_f (by decide) t (log_exec h); obtain ⟨u, h1, F1⟩ := nxt_far (by decide) h; obtain ⟨u', h2, F2⟩ := key_far h1; obtain ⟨F, rfl⟩ := qi _ _ h2
      exact .inr (.inr (.inl ⟨.inl p, (fun z => by rw [p] at z; cases z), ((F.trans F2).trans F1).quiet, rfl⟩))
    rename_i c5; rw [if_neg c5] at e'
    have v128 : kept s.mem 0 18 = 128 := by rw [← k18]; have : rg s.next 18 = 128 := by simpa using c5
                                            rw [this]; rfl
    split at h
    · have p := nxt_f (by decide) t (log_exec h); obtain ⟨u, h1, F1⟩ := nxt_far (by decide) h; obtain ⟨u', h2, F2⟩ := key_far h1; obtain ⟨u2, h3, F3⟩ := cell_far (by decide) h2; obtain ⟨F, rfl⟩ := q _ _ h3
      exact .inr (.inr (.inl ⟨.inr p, fun _ => v128, (((F.trans F3).trans F2).trans F1).quiet, rfl⟩))
    · rename_i c6; rw [if_neg c6] at e'
      exact (asks (.inl f) (.inr v128) q h e').imp id fun a => .inr (.inr (.inr a))
  · -- it goes on after a look for a key
    have e := m_11 (c4.trans f); rw [e] at h; unfold resume at h e; split at h
    · exact .inr (.inr (.inr (.inl (quits still h))))
    · rename_i c; rw [if_neg c] at e; obtain ⟨v, a, b, c⟩ := goes still h e; exact .inr (.inl ⟨v, .inl f, a, b, c⟩)
  · -- it waits for an answer
    have e := m_12 (c4.trans f); rw [e] at h; split at h
    · exact .inr (.inr (.inr (.inl (quits still h))))
    · rename_i c; rw [if_neg c] at e; exact (asks (.inr f) (.inl f) still h e).imp id fun a => .inr (.inr (.inr a))
end Sys
