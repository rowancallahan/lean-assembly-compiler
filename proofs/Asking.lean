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
/-- `Obey`, and of record 6 what `does_disk` (Disks.lean) proves besides: if the cell says 0, the block holds the bytes that `sys` gave; and it stays 512 bytes long, whatever the cell says. `N`: what is known of record 9 besides, with the context at `a`; for code/Saved86.lean's process it is `Crossed` (code/Crossing.lean) -/
def Obeys (N : Nat → State → State → Prop) (k a b c : Nat) (s t : State) : Prop := (Obey k a b c s t) ∧ (k = 6 → said t = 0 → t.disk a (b + 4294967296 * c) = slice s.mem BLK 512) ∧ (k = 9 → N a s t) ∧ (k = 6 → (s.disk a (b + 4294967296 * c)).length = 512 → (t.disk a (b + 4294967296 * c)).length = 512)
/-- what a record tells disk `d`: 6 a block, 14 a flush -/
def order (d k a b c : Nat) (s : State) : List Files.Order :=
  if (k = 6) ∧ (a = d) then [.write (b + 4294967296 * c) (slice s.mem BLK 512)] else if (k = 14) ∧ (a = d) then [.flush] else []
/-- records, one after the other, and the orders in them -/
inductive Log (N : Nat → State → State → Prop) (d : Nat) : List UInt8 → State → State → List Files.Order → Prop where
  | nil (s) : Log N d [] s s []
  | snoc {o c s t u l} : Log N d o s t l → c.length = 16 → Obeys N (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → Log N d (o ++ c) s u (l ++ order d (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t)
def ordered : Sandbox.Ask → List Files.Order | .write b x => [.write b x] | .flush => [.flush] | _ => []
/-! ## What a round does for the process that runs -/
/-- what `sys` leaves alone while a command runs, but for the answers: the cells 7, 8 and 14, contexts, rights and page tables, the memory of the processes -/
def Fixed (i : Nat) : Prop := (CEL + 56 ≤ i ∧ i < CEL + 72) ∨ (CEL + 112 ≤ i ∧ i < CEL + 120) ∨ (0x1330000 ≤ i ∧ i < 0x1350000) ∨ (0x2000000 ≤ i ∧ i < 0x12000000)
/-- nothing has changed for a process: its registers, its memory, its page tables and rights; and nothing on the disk -/
structure Quiet (s t : State) : Prop where
  mem : ∀ (i : Nat), Fixed i → t.mem i = s.mem i
  disk : t.disk = s.disk
/-- **the request `q` of process `j` is answered as `serve` answers it**: only rax changes, and for a read the 512 bytes. If rax is 0, `serve` says yes, the bytes are those that it gives, and the disk is as it leaves it. `l`: the orders to the disk; if rax is not 0 it may have got the order or not -/
structure Answered (d j : Nat) (w : Sandbox.World) (q : Sandbox.Ask) (s t : State) (l : List Files.Order) : Prop where
  mem : ∀ (i : Nat), Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ((∃ b, q = .read b) → (i < lay j (kept s.mem j 6) ∨ lay j (kept s.mem j 6) + 512 ≤ i)) → t.mem i = s.mem i
  yes : kept t.mem j 0 = 0 → (match (Sandbox.serve w j q).2 with | .data x => (slice t.mem (lay j (kept s.mem j 6)) 512 = x) ∧ (MEM j ≤ lay j (kept s.mem j 6)) ∧ (lay j (kept s.mem j 6) + 512 ≤ MEM j + 0x4000000) | .ok => True | _ => False) ∧ (t.disk d = (Sandbox.serve w j q).1.disk) ∧ (l = ordered q)
  no : kept t.mem j 0 ≠ 0 → l = [] ∨ l = ordered q
/-- record 9 for process `j`, from `v` to `u`; behind it nothing changes for a process, and the round ends at `t`, in phase 8 -/
def Rest (N : Nat → State → State → Prop) (j : Nat) (v u t : State) : Prop := (Obeys N 9 (PRC j) (TAB j) 0 v u) ∧ (Quiet u t) ∧ (phase t = 8)
/-- the last record 9 of a round: process `j` goes on, and `sys` asks to be called again -/
def Again (N : Nat → State → State → Prop) (d j : Nat) (s v u t : State) (l : List Files.Order) : Prop :=
  ∃ (o r : List UInt8), (m s.next = o ++ enc (9, UInt64.ofNat (PRC j), UInt64.ofNat (TAB j), 0) ++ r) ∧ (Log N d o s v l) ∧ (Rest N j v u t)
/-- **The statement.** A command runs with the rights `K` (`Runs`, Blind.lean), and its first process, 0, has left ring 3; it has started no other. Whatever this round does (`Log`), one of five holds:
- it had asked for a block or a flush, and goes on with the answer that `serve` gives;
- it goes on, and nothing has changed for it: an interrupt;
- it waits, nothing has changed for it: `sys` first looks for a key; the next round is one of these five again. In phase 12 it waits for an answer, in phase 11 it had asked for nothing;
- it does not go on: the command ends (a key, the time, a fault, or it asked for the end), and the disk is told to flush, nothing else;
- it had asked for something else. -/
def Answers : Prop := ∀ (N : Nat → State → State → Prop) (E : Mem → Prop) (L K : Sandbox.Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s t : State) (l : List Files.Order) (w : Sandbox.World),
  Runs E L K D d s → d < 4294967296 → n8 s.mem (CEL + 112) = 0 → (phase s = 8 ∨ phase s = 11 ∨ phase s = 12) → (∀ (b : Nat), (s.disk d b).length = 512) →
  (w.disk = s.disk d) → (w.procs[0]? = some (rightsOf s.mem 0)) → Log N d (m s.next) s t l →
  (∃ (q : Sandbox.Ask) (v u : State), (request s.mem 0 = some q) ∧ (phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (Again N d 0 s v u t l) ∧ (Answered d 0 w q s v l)) ∨
  (∃ (v u : State), ((phase s = 11 ∨ kept s.mem 0 18 ≠ 128)) ∧ (Again N d 0 s v u t []) ∧ (Quiet s v) ∧ (l = [])) ∨
  ((phase t = 11 ∨ phase t = 12) ∧ (phase t = 12 → kept s.mem 0 18 = 128) ∧ (phase t = 11 → kept s.mem 0 18 ≠ 128) ∧ (Quiet s t) ∧ (l = [])) ∨
  ((phase t = 19) ∧ (l = [.flush]) ∧ (t.disk = s.disk)) ∨
  ((phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none))
/-! ## The records, one by one -/
section
variable {N : Nat → State → State → Prop} {d : Nat} {s t : State} {x o : List UInt8} {l : List Files.Order}
theorem log_exec (h : Log N d o s t l) : Exec o s t := by
  induction h with
  | nil => exact .nil _
  | snoc _ e g ih => exact .snoc ih e g.1
theorem log_nil (h : Log N d [] s t l) : t = s ∧ l = [] := by
  generalize e : ([] : List UInt8) = w at h; cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ h2 _ => have := congrArg List.length e; rw [List.length_append, h2] at this; simp at this
theorem log_rcd {k a b c : UInt64} (h : Log N d (rcd x k a b c o) s t l) : ∃ v l', Log N d o s v l' ∧ Obeys N (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t ∧ l = l' ++ order d (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v := by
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
theorem obeys_full {k a b c : Nat} (h : Obeys N k a b c s t) (full : ∀ (b : Nat), (s.disk d b).length = 512) : ∀ (b : Nat), (t.disk d b).length = 512 := by
  by_cases hk : k = 6
  · intro e; by_cases q : d = a ∧ e = b + 4294967296 * c
    · obtain ⟨rfl, rfl⟩ := q; exact h.2.2.2 hk (full _)
    · have o := h.1; subst hk; simp [Obey] at o; rw [o.2.2 d e (by omega)]; exact full e
  · rw [obey_disk h.1 hk]; exact full
theorem log_full (h : Log N d o s t l) (full : ∀ (b : Nat), (s.disk d b).length = 512) : ∀ (b : Nat), (t.disk d b).length = 512 := by
  induction h with
  | nil => exact full
  | snoc _ _ g ih => exact obeys_full g (ih full)
/-- a record that is no order -/
theorem log_plain {k a b c : UInt64} (h : Log N d (rcd x k a b c o) s t l) (h6 : k.toNat % 4294967296 ≠ 6) (h14 : k.toNat % 4294967296 ≠ 14) : ∃ v, Log N d o s v l ∧ Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t ∧ t.disk = v.disk := by
  obtain ⟨v, l', h1, h2, h3⟩ := log_rcd h; refine ⟨v, ?_, h2.1, obey_disk h2.1 h6⟩
  rw [h3, order, if_neg (fun e => h6 e.1), if_neg (fun e => h14 e.1), List.append_nil]; exact h1
/-- nothing but the cells of `sys`, without 7, 8 and 14, and the first 2 MiB has changed -/
def Far (s t : State) : Prop := (∀ (i : Nat), 0x200000 ≤ i → ((i < CEL ∨ CEL + 512 ≤ i) ∨ (CEL + 56 ≤ i ∧ i < CEL + 72) ∨ (CEL + 112 ≤ i ∧ i < CEL + 120)) → t.mem i = s.mem i) ∧ t.disk = s.disk
theorem Far.quiet (h : Far s t) : Quiet s t := ⟨fun i h1 => h.1 i (by unfold Fixed CEL at h1; omega) (by unfold Fixed CEL at h1; unfold CEL; omega), h.2⟩
theorem Far.trans {u : State} (h : Far s t) (g : Far t u) : Far s u := ⟨fun i a b => (g.1 i a b).trans (h.1 i a b), g.2.trans h.2⟩
theorem cell_far {i v : UInt64} (hi : i.toNat < 64 ∧ i.toNat ≠ 7 ∧ i.toNat ≠ 8 ∧ i.toNat ≠ 14) (h : Log N d (ce x i v o) s t l) : ∃ u, Log N d o s u l ∧ Far u t := by
  unfold ce pk at h; obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j a b => ?_, h3⟩
  have e : (cEL x + 8 * i).toNat = CEL + 8 * i.toNat := by unfold cEL CEL; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [e] at h2; simp [Obey] at h2; exact h2.2.2.1 j (by unfold CEL at *; omega)
theorem key_far {a b c : UInt64} (h : Log N d (rcd x 12 a b c o) s t l) : ∃ u, Log N d o s u l ∧ Far u t := by
  obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j e f => ?_, h3⟩
  simp [Obey] at h2; exact h2.2.2 j (by unfold CEL at *; omega)
/-- a key that is kept changes nothing for a process -/
theorem take_far (h : Log N d (take x []) s t l) : Far s t ∧ l = [] := by
  have still : ∀ v l', Log N d [] s v l' → Far s v ∧ l' = [] := fun v l' h => by obtain ⟨rfl, rfl⟩ := log_nil h; exact ⟨⟨fun _ _ _ => rfl, rfl⟩, rfl⟩
  unfold take at h; dsimp only at h; split at h
  · exact still _ _ h
  · obtain ⟨u, h1, F1⟩ := cell_far (by have := slot (g x 29); omega) h; obtain ⟨u', h2, F2⟩ := cell_far (by decide) h1; obtain ⟨F, rfl⟩ := still _ _ h2; exact ⟨(F.trans F2).trans F1, rfl⟩
theorem inter_far {a b c : UInt64} (h : Log N d (rcd x 10 a b c o) s t l) : ∃ u, Log N d o s u l ∧ Far u t := by
  obtain ⟨u, h1, h2, h3⟩ := log_plain h (by decide) (by decide); refine ⟨u, h1, fun j e f => ?_, h3⟩
  simp [Obey] at h2; rw [h2]
/-- the end of a round: only the cells and the first 2 MiB -/
theorem nxt_far {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : Log N d (nxt x f a n o) s t l) : ∃ u, Log N d o s u l ∧ Far u t := by
  unfold nxt run cp at h
  obtain ⟨u1, h1, o1, d1⟩ := log_plain h (by decide) (by decide); obtain ⟨u2, h2, o2, d2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨u3, h3, o3, d3⟩ := log_plain h2 (by decide) (by decide)
  obtain ⟨u4, h4, F⟩ := cell_far (by decide) h3
  simp [Obey] at o1 o2 o3
  refine ⟨u4, h4, F.trans ⟨fun i a b => ?_, by rw [d1, d2, d3]⟩⟩
  rw [o1.2.1, o2.2.2.1 i (by omega), o3.2.2.1 i (by omega)]
/-- cells that stay while a process runs: 15, when the command began, 16, when `sys` last looked for a key; 6, the unit of time; and 28 to 40, those of `keys:` -/
def Mark (i : Nat) : Prop := (CEL + 120 ≤ i ∧ i < CEL + 136) ∨ (CEL + 48 ≤ i ∧ i < CEL + 56) ∨ (CEL + 224 ≤ i ∧ i < CEL + 328)
/-- what brings the next round leaves them alone -/
theorem nxt_marks {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : Log N d (nxt x f a n []) s t l) (i : Nat) (hi : Mark i) : t.mem i = s.mem i := by
  unfold Mark CEL at hi; unfold nxt run cp at h
  obtain ⟨u1, h1, o1, d1⟩ := log_plain h (by decide) (by decide); obtain ⟨u2, h2, o2, d2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨u3, h3, o3, d3⟩ := log_plain h2 (by decide) (by decide)
  unfold ce pk at h3; obtain ⟨u4, h4, o4, _⟩ := log_plain h3 (by decide) (by decide); obtain ⟨rfl, _⟩ := log_nil h4
  have e : (cEL x + 8 * 4).toNat = CEL + 32 := by simp only [cEL]; decide
  rw [e] at o4; simp [Obey] at o1 o2 o3 o4
  rw [o1.2.1, o2.2.2.1 i (by omega), o3.2.2.1 i (by omega)]; exact o4.2.2.1 i (by unfold CEL; omega)
/-- process 0 goes on -/
theorem go_log (h : Log N d (go x 0 o) s t l) : ∃ r v u, go x 0 o = o ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log N d o s v l ∧ Rest N 0 v u t := by
  have p8 : phase t = 8 := nxt_f (by decide) t (log_exec h)
  unfold go at h; obtain ⟨u, h1, F⟩ := nxt_far (by decide) h; obtain ⟨v, l', h2, h3, h4⟩ := log_rcd h1
  have el : l = l' := by rw [h4]; simp [order]
  subst el
  obtain ⟨r, e⟩ : ∃ r, nxt x 8 (pRC x 0 + 832) 472 (rcd x 9 (pRC x 0) (tAB x 0) 0 o) = rcd x 9 (pRC x 0) (tAB x 0) 0 o ++ r := by
    generalize rcd x 9 (pRC x 0) (tAB x 0) 0 o = w; unfold nxt run cp ce pk; simp only [rcd_eq, List.append_assoc]; exact ⟨_, rfl⟩
  exact ⟨r, v, u, by unfold go; rw [e, rcd_eq]; rfl, h2, h3, F.quiet, p8⟩
/-- the command ends -/
theorem leave_log (h9 : (g x 9).toNat % 4294967296 = d) (h : Log N d (leave x o) s t l) : phase t = 19 ∧ ∃ v l', Log N d o s v l' ∧ t.disk = v.disk ∧ l = l' ++ [.flush] := by
  refine ⟨nxt_f (by decide) t (log_exec h), ?_⟩
  unfold leave at h; obtain ⟨u, h1, F⟩ := nxt_far (by decide) h; obtain ⟨v, l', h2, h3, h4⟩ := log_rcd h1
  refine ⟨v, l', h2, F.2.trans (obey_disk h3.1 (by decide)), ?_⟩; rw [h4, h9]; simp [order]
/-- a text on the screen -/
theorem say_log {k a c : UInt64} (h : Log N d (say x k a c o) s t l) : ∃ v, Log N d o s v l ∧ t.disk = v.disk := by
  unfold say run pk at h
  obtain ⟨u1, h1, _, d1⟩ := log_plain h (by decide) (by decide); obtain ⟨u2, h2, _, d2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨u3, h3, _, d3⟩ := log_plain h2 (by decide) (by decide); obtain ⟨u4, h4, _, d4⟩ := log_plain h3 (by decide) (by decide)
  exact ⟨u4, h4, by rw [d1, d2, d3, d4]⟩
end
/-! ## What `sys` sees -/
section
variable {E : Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State}
theorem rg_kept (G : Good E False L D d s) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) (k : UInt64) (hk : k.toNat < 58) : (rg s.next k).toNat = kept s.mem 0 k.toNat := by
  have e : (512 + 8 * k).toNat = 512 + 8 * k.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC 0 + 832, 472) := by rw [h0]; unfold shows; exact if_pos f
  unfold rg kept; rw [l8_look _ _ (by omega), e]
  refine n8_congr fun i hi => ?_
  have := G.shown (8 * k.toNat + i) (by rw [sh]; show _ < 472; omega); rw [sh] at this
  rw [show 512 + 8 * k.toNat + i = 512 + (8 * k.toNat + i) by omega, this]; congr 1; show PRC 0 + 832 + (8 * k.toNat + i) = _; omega
theorem rights_row (R : Runs E L K D d s) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) : rights' s.next = rightsOf s.mem 0 ∧ (l8 s.next 704).toNat ≤ 8 ∧ (l8 s.next 712).toNat ≤ 8 := by
  have G := R.1
  have sh : shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC 0 + 832, 472) := by rw [h0]; unfold shows; exact if_pos f
  have h : ∀ j, j < 272 → look s.next (704 + j) = s.mem (ROW 0 + j) := fun j hj => by
    have := G.shown (192 + j) (by rw [sh]; show _ < 472; omega); rw [sh] at this
    rw [show 704 + j = 512 + (192 + j) by omega, this]; congr 1; show PRC 0 + 832 + (192 + j) = _; unfold ROW; omega
  obtain ⟨r1, _⟩ := G.inv.rows 0 (by decide)
  obtain ⟨e, f'⟩ := table_congr (fun i hi => (h i hi).symm) r1
  have n1 : (l8 s.next 704).toNat ≤ 8 := by rw [l8_look s.next 704 (by decide)]; exact f'.1
  have n2 : (l8 s.next 712).toNat ≤ 8 := by rw [l8_look s.next 712 (by decide)]; exact f'.2
  have t := (table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1.trans e.symm
  have w : (l8 s.next 976).toNat = n8 s.mem (WORD 0) := by
    rw [l8_look _ _ (by decide)]; refine n8_congr fun i hi => ?_
    have := G.shown (464 + i) (by rw [sh]; show _ < 472; omega); rw [sh] at this
    rw [show (976 : UInt64).toNat + i = 512 + (464 + i) by rw [show (976 : UInt64).toNat = 976 from rfl]; omega, this]; congr 1; show PRC 0 + 832 + (464 + i) = _; unfold WORD; omega
  exact ⟨by unfold rights' rightsOf rightsIn; rw [w, ← t], n1, n2⟩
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
variable {N : Nat → State → State → Prop} {t : State} {l : List Files.Order} {o : List UInt8} {w : Sandbox.World} {q : Sandbox.Ask}
theorem slice_ext {m m' : Mem} {a a' n : Nat} (h : ∀ i, i < n → m (a + i) = m' (a' + i)) : slice m a n = slice m' a' n := by
  unfold slice; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem two_words (a : UInt64) : a.toNat % 4294967296 + 4294967296 * ((a >>> 32).toNat % 4294967296) = a.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := a.toNat_lt; omega
theorem two_words' (a : UInt64) : a.toNat % 4294967296 + 4294967296 * (a.toNat >>> 32 % 4294967296) = a.toNat := by
  rw [Nat.shiftRight_eq_div_pow]; have := a.toNat_lt; omega
theorem no_0 {p e : UInt64} (h : 0 - e ≠ 0) : no p e ≠ 0 := by unfold no; split <;> first | exact h | decide
/-- refused: rax is the reason and nothing else has changed -/
theorem answer_log {x : List UInt8} {a : UInt64} (no0 : a ≠ 0) (h14 : g x 14 = 0) (pre : ∀ v l', Log N d o s v l' → Far s v ∧ l' = []) (h : Log N d (answer x a o) s t l) :
    ∃ r v u, answer x a o = go x 0 (reg x 0 0 a o) ∧ go x 0 (reg x 0 0 a o) = reg x 0 0 a o ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log N d (reg x 0 0 a o) s v l ∧ Rest N 0 v u t ∧ Answered d 0 w q s v l := by
  have e : answer x a o = go x 0 (reg x 0 0 a o) := by unfold answer; rw [h14]
  rw [e] at h; obtain ⟨r, v, u9, e1, h1, R9⟩ := go_log h
  refine ⟨r, v, u9, e, e1, h1, R9, ?_⟩
  unfold reg pk at h1; obtain ⟨u, h2, g1, g2⟩ := log_plain h1 (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h2
  have pl : (pRC x 0 + 832 + 8 * 0).toNat = PRC 0 + 832 := rfl
  rw [pl] at g1; simp [Obey] at g1; obtain ⟨_, _, g3, g4⟩ := g1
  have z : kept v.mem 0 0 = a.toNat := n8_poke (fun i hi => by have := g4 i hi; rw [show PRC 0 + 832 = (PRC 0 + 832) % 4294967296 by decide]; simp only [UInt64.reduceToNat, UInt64.toNat_shiftRight, two_words, two_words'] at this; simpa [two_words'] using this) a.toNat_lt
  have k : (PRC 0 + 832) % 4294967296 = PRC 0 + 832 := by decide
  refine ⟨fun i a c _ => ?_, fun y => ?_, fun _ => .inl rfl⟩
  · rw [g3 i (by unfold PRC at *; omega)]; exact F.quiet.mem i a
  · rw [z] at y; exact absurd (UInt64.toNat_inj.1 y) no0
/-- **a request of process 0**: what `asks` does with it -/
theorem asks_log (R : Runs E L K D d s) (hd : d < 4294967296) (f : phase s = 8 ∨ phase s = 12) (h0 : n8 s.mem (CEL + 112) = 0) (full : ∀ (b : Nat), (s.disk d b).length = 512) (wd : w.disk = s.disk d) (wp : w.procs[0]? = some (rightsOf s.mem 0))
    (pre : ∀ v l', Log N d o s v l' → Far s v ∧ l' = []) (h : Log N d (asks s.next o) s t l) :
    (∃ q, request s.mem 0 = some q ∧ ∃ (o' r : List UInt8) (v u : State), asks s.next o = o' ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log N d o' s v l ∧ Rest N 0 v u t ∧ Answered d 0 w q s v l) ∨ request s.mem 0 = none := by
  have G := R.1; obtain ⟨er, n1, n2⟩ := rights_row R f h0
  have h14 : g s.next 14 = 0 := UInt64.toNat_inj.1 ((cell G 14 (by decide)).trans h0)
  have h9 : (g s.next 9).toNat % 4294967296 = d := by rw [(cell G 9 (by decide)).trans G.inv.ours, Nat.mod_eq_of_lt hd]
  have k0 := rg_kept G f h0 0 (by decide); have k6 := rg_kept G f h0 6 (by decide); have k7 := rg_kept G f h0 7 (by decide)
  simp only [UInt64.reduceToNat] at k0 k6 k7
  rw [← er] at wp
  generalize hx : s.next = x at *
  have num : ∀ k : UInt64, rg x 0 = k ↔ kept s.mem 0 0 = k.toNat := fun k => by rw [← k0, UInt64.toNat_inj]
  -- the answer that the disk gives, in rax
  have tolds : ∀ {o1 : List UInt8}, Log N d (told x o1) s t l → ∃ r v u u9, told x o1 = cp x (cEL x + 24) (pRC x 0 + 832) 8 o1 ++ enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ r ∧ Log N d (cp x (cEL x + 24) (pRC x 0 + 832) 8 o1) s v l ∧ Rest N 0 v u9 t ∧ Log N d o1 s u l ∧
      (∀ i, (i < PRC 0 + 832 ∨ PRC 0 + 840 ≤ i) → v.mem i = u.mem i) ∧ kept v.mem 0 0 = said u ∧ v.disk = u.disk := by
    intro o1 h; unfold told at h ⊢; rw [h14] at h ⊢; obtain ⟨r, v, u9, e1, h1, R9⟩ := go_log h
    have h1' := h1; unfold cp at h1'; obtain ⟨u, h2, g1, g2⟩ := log_plain h1' (by decide) (by decide)
    have a1 : (cEL x + 24).toNat % 4294967296 = CEL + 24 := rfl
    have a2 : (pRC x 0 + 832).toNat % 4294967296 = PRC 0 + 832 := rfl
    rw [a1, a2] at g1; simp [Obey] at g1; obtain ⟨_, _, g3, g4⟩ := g1
    exact ⟨r, v, u, u9, e1, h1, R9, h2, fun i hi => g3 i (by omega), n8_congr fun i hi => by have := g4 i hi; simpa using this, g2⟩
  by_cases c1 : kept s.mem 0 0 = 1
  · -- a block to read
    left; refine ⟨.read (kept s.mem 0 7), by unfold request; rw [if_pos c1], ?_⟩
    have a1 := asks_1 x o ((num 1).2 c1); rw [h14] at a1; rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c; obtain ⟨p0, m0⟩ := c
      obtain ⟨p1, p2, p3⟩ := spot_lay p0; rw [k6] at p1 p2 p3
      have yes : Sandbox.may (rights' x).read (kept s.mem 0 7) := by rw [← k7]; exact (may_iff x 720 (l8 x 704) (rg x 7) (by omega)).1 m0
      obtain ⟨r, v, u, u9, e1, h1, R9, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, u9, e1, h1, R9, ?_⟩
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
      refine ⟨fun i a b c => ?_, fun e => ?_, fun _ => .inl rfl⟩
      · rw [same i (by unfold Fixed CEL BLK at *; omega) (by unfold Fixed CEL at *; omega) (c ⟨_, rfl⟩) b]; exact F.quiet.mem i a
      · rw [u2] at e
        have sy : n8 y.mem (CEL + 24) = 0 := by rw [← e]; unfold said; exact (n8_same fun i h1 h2 => g5 i (by unfold CEL MEM at *; omega)).symm
        rcases g8 with ⟨_, g8⟩ | ⟨g8, _⟩
        · rw [sr]; refine ⟨⟨?_, p2, p3⟩, by rw [u3, g2, g4, F.2, wd], rfl⟩
          rw [wd]
          refine List.ext_getElem (by rw [full]; simp [slice]) fun i a b => ?_
          rw [full] at b; simp only [slice, List.getElem_map, List.getElem_range]
          rw [bl i b, g8 i b, F.2, two_words', k7, List.getElem?_eq_getElem (by rw [full]; exact b)]; rfl
        · rw [sy] at g8; cases g8
    · rename_i c; rw [if_neg c]; obtain ⟨r, v, u9, e1, e2, h1, R9, A⟩ := answer_log (no_0 (by decide)) h14 pre h; exact ⟨_, r, v, u9, e1.trans e2, h1, R9, A⟩
  by_cases c2 : kept s.mem 0 0 = 2
  · -- a block to write
    left; refine ⟨.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512), by unfold request; rw [if_neg c1, if_pos c2], ?_⟩
    have a1 := asks_2 x o ((num 2).2 c2); rw [h14] at a1; rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c; obtain ⟨p0, m0⟩ := c
      obtain ⟨p1, p2, p3⟩ := spot_lay p0; rw [k6] at p1 p2 p3
      have yes : Sandbox.may (rights' x).write (kept s.mem 0 7) := by rw [← k7]; exact (may_iff x 848 (l8 x 712) (rg x 7) (by omega)).1 m0
      obtain ⟨r, v, u, u9, e1, h1, R9, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, u9, e1, h1, R9, ?_⟩
      unfold store at h2; obtain ⟨y, l1, h3, ⟨g1, g2⟩, g3⟩ := log_rcd h2
      unfold cp at h3; obtain ⟨z, h4, g4, g5⟩ := log_plain h3 (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h4
      have b1 : (bLK x).toNat % 4294967296 = BLK := rfl
      have b2 : (spot x 0 (rg x 6) 512 0).toNat % 4294967296 = lay 0 (kept s.mem 0 6) := by rw [p1]; unfold MEM at p3; omega
      rw [b1, b2] at g4; simp [Obey] at g4; obtain ⟨_, _, g6, g7⟩ := g4
      rw [h9, two_words, k7] at g2; rw [h9] at g1 g3
      have data : slice y.mem BLK 512 = slice s.mem (lay 0 (kept s.mem 0 6)) 512 := slice_ext fun i hi => by rw [g7 i hi]; exact F.quiet.mem _ (by unfold Fixed; unfold MEM at p2 p3; omega)
      have ol : l = [.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512)] := by rw [g3, order, if_pos ⟨by decide, rfl⟩, two_words, k7, data]; rfl
      simp [Obey] at g1; obtain ⟨g8, _, g9⟩ := g1
      have same : ∀ i, (i < BLK ∨ BLK + 512 ≤ i) → (i < CEL + 24 ∨ CEL + 32 ≤ i) → (i < PRC 0 + 832 ∨ PRC 0 + 840 ≤ i) → v.mem i = z.mem i := fun i a b e => by rw [u1 i e, g8 i (by omega), g6 i (by omega)]
      have sr : Sandbox.serve w 0 (.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512)) = ({ w with disk := fun c => if c = kept s.mem 0 7 then slice s.mem (lay 0 (kept s.mem 0 6)) 512 else w.disk c }, .ok) := by unfold Sandbox.serve; rw [wp]; exact if_pos yes
      refine ⟨fun i a b _ => ?_, fun e => ?_, fun _ => .inr ol⟩
      · rw [same i (by unfold Fixed CEL BLK at *; omega) (by unfold Fixed CEL at *; omega) b]; exact F.quiet.mem i a
      · rw [sr]; refine ⟨trivial, ?_, ol⟩
        rw [u2] at e; funext b; show v.disk d b = if b = _ then _ else _; rw [u3]
        by_cases eb : b = kept s.mem 0 7
        · rw [if_pos eb, eb, g2.1 (by decide) e, data]
        · rw [if_neg eb, g9 d b (.inr (by rw [two_words', k7]; exact eb)), g5, F.2, wd]
    · rename_i c; rw [if_neg c]; obtain ⟨r, v, u9, e1, e2, h1, R9, A⟩ := answer_log (no_0 (by decide)) h14 pre h; exact ⟨_, r, v, u9, e1.trans e2, h1, R9, A⟩
  by_cases c5 : kept s.mem 0 0 = 5
  · -- a flush
    left; refine ⟨.flush, by unfold request; rw [if_neg c1, if_neg c2, if_pos c5], ?_⟩
    have a1 : asks x o = if (l8 x 712 == 0) = true then answer x (0 - 13) o else told x (rcd x 14 (g x 9) 0 0 o) := by
      delta asks; extract_lets i k a b; have e : k = 5 := (num 5).2 c5
      rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_pos (by rw [e]; decide)]
    rw [a1] at h ⊢; split at h
    · rename_i c; rw [if_pos c]; obtain ⟨r, v, u9, e1, e2, h1, R9, A⟩ := answer_log (by decide) h14 pre h; exact ⟨_, r, v, u9, e1.trans e2, h1, R9, A⟩
    · rename_i c; rw [if_neg c]
      obtain ⟨r, v, u, u9, e1, h1, R9, h2, u1, u2, u3⟩ := tolds h
      refine ⟨_, r, v, u9, e1, h1, R9, ?_⟩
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
      refine ⟨fun i a b _ => ?_, fun e => ?_, fun _ => .inr ol⟩
      · rw [u1 i b, g4 i (by unfold Fixed CEL at *; omega)]; exact F.quiet.mem i a
      · rw [sr]; exact ⟨trivial, by rw [u3, dk, F.2, wd], ol⟩
  · right; unfold request; rw [if_neg c1, if_neg c2, if_neg c5]
/-- the command ends: the disk gets one flush -/
theorem quit_log {k : UInt64} (h9 : (g s.next 9).toNat % 4294967296 = d) (pre : ∀ v l', Log N d o s v l' → Far s v ∧ l' = []) (h : Log N d (quit s.next k o) s t l) : phase t = 19 ∧ l = [.flush] ∧ t.disk = s.disk := by
  unfold quit at h; obtain ⟨p, v, l1, h1, d1, rfl⟩ := leave_log h9 h; obtain ⟨u, h2, d2⟩ := say_log h1; obtain ⟨F, rfl⟩ := pre _ _ h2
  exact ⟨p, rfl, by rw [d1, d2, F.2]⟩
end
/-- **`sys` answers as `serve`**, whatever its records do as long as they keep to `Obeys` -/
theorem answers : Answers := by
  intro N E L K D d s t l w R hd h0 f full wd wp h
  have G := R.1
  have h14 : g s.next 14 = 0 := UInt64.toNat_inj.1 ((cell G 14 (by decide)).trans h0)
  have h9 : (g s.next 9).toNat % 4294967296 = d := by rw [(cell G 9 (by decide)).trans G.inv.ours, Nat.mod_eq_of_lt hd]
  have c4 : (g s.next 4).toNat = phase s := cell G 4 (by decide)
  have still : ∀ v l', Log N d [] s v l' → Far s v ∧ l' = [] := fun v l' h => by obtain ⟨rfl, rfl⟩ := log_nil h; exact ⟨⟨fun _ _ _ => rfl, rfl⟩, rfl⟩
  have goes : ∀ {o : List UInt8}, (∀ v l', Log N d o s v l' → Far s v ∧ l' = []) → Log N d (go s.next (g s.next 14) o) s t l → m s.next = go s.next (g s.next 14) o → ∃ v u, Again N d 0 s v u t [] ∧ Quiet s v ∧ l = [] := by
    intro o pre h e; rw [h14] at h e; obtain ⟨r, v, u, e1, h1, R9⟩ := go_log h; obtain ⟨F, rfl⟩ := pre _ _ h1
    exact ⟨v, u, ⟨o, r, e.trans e1, h1, R9⟩, F.quiet, rfl⟩
  have asks : ∀ {o : List UInt8}, (phase s = 8 ∨ phase s = 12) → (phase s = 12 ∨ kept s.mem 0 18 = 128) → (∀ v l', Log N d o s v l' → Far s v ∧ l' = []) → Log N d (asks s.next o) s t l → m s.next = asks s.next o → _ := fun f' k pre h e =>
    show (∃ (q : Sandbox.Ask) (v u : State), (request s.mem 0 = some q) ∧ (phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (Again N d 0 s v u t l) ∧ (Answered d 0 w q s v l)) ∨ ((phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none)) from
    (asks_log R hd f' h0 full wd wp pre h).imp (fun ⟨q, a, o', r, v, u, e', h1, R9, A⟩ => ⟨q, v, u, a, k, ⟨o', r, e.trans e', h1, R9⟩, A⟩) fun a => ⟨k, a⟩
  have quits : ∀ {k : UInt64} {o : List UInt8}, (∀ v l', Log N d o s v l' → Far s v ∧ l' = []) → Log N d (quit s.next k o) s t l → phase t = 19 ∧ l = [.flush] ∧ t.disk = s.disk := fun pre h => quit_log h9 pre h
  rcases f with f | f | f
  · -- it has just left ring 3
    have e := m_8 (c4.trans f); rw [e] at h
    have k18 := rg_kept G (.inl f) h0 18 (by decide); simp only [UInt64.reduceToNat] at k18
    have q : ∀ v l', Log N d (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else []) s v l' → Far s v ∧ l' = [] := by
      intro v l' h; split at h
      · obtain ⟨u, h1, F1⟩ := cell_far (by decide) h; obtain ⟨u', h2, F2⟩ := cell_far (by decide) h1; obtain ⟨F, rfl⟩ := still _ _ h2; exact ⟨(F.trans F2).trans F1, rfl⟩
      · exact still _ _ h
    have qi : ∀ v l', Log N d (rcd s.next 10 (rg s.next 18) 0 0 (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else [])) s v l' → Far s v ∧ l' = [] := by
      intro v l' h; obtain ⟨u, h1, F1⟩ := inter_far h; obtain ⟨F, rfl⟩ := q _ _ h1; exact ⟨F.trans F1, rfl⟩
    have e' := e; unfold left at h e'; dsimp only at h e'; split at h
    · obtain ⟨u, _, g, _⟩ := log_plain h (by decide) (by decide); simp [Obey] at g
    rename_i c1; rw [if_neg c1] at e'; split at h
    · rename_i c2; rw [if_pos c2] at e'; obtain ⟨v, u, a, b, c⟩ := goes still h e'
      exact .inr (.inl ⟨v, u, .inr (by rw [← k18, beq_iff_eq.1 c2]; decide), a, b, c⟩)
    rename_i c2; rw [if_neg c2] at e'; split at h
    · unfold over at h; dsimp only at h; rw [h14, if_pos (by decide)] at h; obtain ⟨p, v, l1, h1, d1, rfl⟩ := leave_log h9 h
      rw [if_pos (by decide)] at h1; obtain ⟨u, h2, d2⟩ := say_log h1; obtain ⟨F, rfl⟩ := still _ _ h2
      exact .inr (.inr (.inr (.inl ⟨p, rfl, by rw [d1, d2, F.2]⟩)))
    rename_i c3; rw [if_neg c3] at e'; split at h
    · refine .inr (.inr (.inr (.inl (quits ?_ h)))); split
      · exact q
      · exact qi
    rename_i c4; rw [if_neg c4] at e'; split at h
    · rename_i nv; have p := nxt_f (by decide) t (log_exec h); obtain ⟨u, h1, F1⟩ := nxt_far (by decide) h; obtain ⟨u', h2, F2⟩ := key_far h1; obtain ⟨F, rfl⟩ := qi _ _ h2
      exact .inr (.inr (.inl ⟨.inl p, (fun z => by rw [p] at z; cases z), (fun _ z => by
        rw [← k18] at z; have : rg s.next 18 = 128 := UInt64.toNat_inj.1 z
        exact absurd nv (by rw [this]; decide)), ((F.trans F2).trans F1).quiet, rfl⟩))
    rename_i c5; rw [if_neg c5] at e'
    have v128 : kept s.mem 0 18 = 128 := by rw [← k18]; have : rg s.next 18 = 128 := by simpa using c5
                                            rw [this]; rfl
    split at h
    · have p := nxt_f (by decide) t (log_exec h); obtain ⟨u, h1, F1⟩ := nxt_far (by decide) h; obtain ⟨u', h2, F2⟩ := key_far h1; obtain ⟨u2, h3, F3⟩ := cell_far (by decide) h2; obtain ⟨u3, h5, F5⟩ := cell_far (by decide) h3; obtain ⟨F, rfl⟩ := q _ _ h5
      exact .inr (.inr (.inl ⟨.inr p, fun _ => v128, (fun z => by rw [p] at z; cases z), ((((F.trans F5).trans F3).trans F2).trans F1).quiet, rfl⟩))
    · rename_i c6; rw [if_neg c6] at e'
      exact (asks (.inl f) (.inr v128) q h e').imp id fun a => .inr (.inr (.inr a))
  · -- it goes on after a look for a key
    have e := m_11 (c4.trans f); rw [e] at h; unfold resume at h e; split at h
    · exact .inr (.inr (.inr (.inl (quits still h))))
    · rename_i c; rw [if_neg c] at e; obtain ⟨v, u, a, b, c⟩ := goes (fun _ _ => take_far) h e; exact .inr (.inl ⟨v, u, .inl f, a, b, c⟩)
  · -- it waits for an answer
    have e := m_12 (c4.trans f); rw [e] at h; split at h
    · exact .inr (.inr (.inr (.inl (quits still h))))
    · rename_i c; rw [if_neg c] at e; split at h
      · rename_i c6; have k0 := rg_kept G (.inr f) h0 0 (by decide); rw [beq_iff_eq.1 c6] at k0; simp only [UInt64.reduceToNat] at k0
        exact .inr (.inr (.inr (.inr ⟨.inl f, by unfold request; rw [← k0]; rfl⟩)))
      · rename_i c6; rw [if_neg c6] at e; exact (asks (.inr f) (.inl f) (fun _ _ => take_far) h e).imp id fun a => .inr (.inr (.inr a))
/-! ## A round that is cut off -/
section
variable {N : Nat → State → State → Prop} {d : Nat} {s : State} {x o : List UInt8} {l : List Files.Order}
/-- **what the disk has been told until some moment of a round**: some of its records are done; the next one may be under way, and then its order counts, whatever comes of it -/
def Cut (N : Nat → State → State → Prop) (d : Nat) (o : List UInt8) (s : State) (l : List Files.Order) : Prop :=
  (∃ (p r : List UInt8) (t : State), (p ++ r = o) ∧ (Log N d p s t l)) ∨
  (∃ (p c r : List UInt8) (t : State) (l' : List Files.Order), (p ++ c ++ r = o) ∧ (c.length = 16) ∧ (Log N d p s t l') ∧ (l = l' ++ order d (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t))
theorem cut_nil (h : Cut N d [] s l) : l = [] := by
  rcases h with ⟨p, r, t, e, h⟩ | ⟨p, c, r, t, l', e, h, _⟩
  · rw [(List.append_eq_nil_iff.1 e).1] at h; exact (log_nil h).2
  · have := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 e).1).2; rw [this] at h; cases h
theorem log_whole {p : List UInt8} {t : State} (h : Log N d p s t l) : p.length % 16 = 0 := by
  induction h with
  | nil => rfl
  | snoc _ h _ ih => rw [List.length_append, h]; omega
theorem cut_rcd {k a b c : UInt64} (ho : o.length % 16 = 0) (h : Cut N d (rcd x k a b c o) s l) :
    Cut N d o s l ∨ ∃ t l', Log N d o s t l' ∧ l = l' ++ order d (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) t := by
  rcases h with ⟨p, r, t, e, h⟩ | ⟨p, c', r, t, l', e, hc, h, el⟩
  · by_cases hr : r = []
    · subst hr; rw [List.append_nil] at e; subst e; obtain ⟨v, l', h1, _, h3⟩ := log_rcd h; exact .inr ⟨v, l', h1, h3⟩
    · rw [rcd_eq] at e; have hp := log_whole h; have ln := congrArg List.length e; simp only [List.length_append, enc_length] at ln
      have := List.length_pos_iff.2 hr
      obtain ⟨r', e'⟩ : ∃ r', p ++ r' = o := by
        rcases List.append_eq_append_iff.1 e with ⟨z, h1⟩ | ⟨z, h1⟩
        · exact ⟨z, h1.1.symm⟩
        · refine ⟨[], ?_⟩; have : z.length = 0 := by have := congrArg List.length h1.1; rw [List.length_append] at this; omega
          rw [List.length_eq_zero_iff.1 this] at h1; rw [h1.1, List.append_nil, List.append_nil]
      exact .inl (.inl ⟨p, r', t, e', h⟩)
  · rw [rcd_eq] at e; have hp := log_whole h
    by_cases hr : r = []
    · subst hr; rw [List.append_nil] at e; obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [hc, enc_length]); subst e1; subst e2
      obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c; rw [f1, f2, f3, f4] at el; exact .inr ⟨t, l', h, el⟩
    · have ln := congrArg List.length e; simp only [List.length_append, enc_length] at ln; have := List.length_pos_iff.2 hr
      obtain ⟨r', e'⟩ : ∃ r', p ++ c' ++ r' = o := by
        rcases List.append_eq_append_iff.1 e with ⟨z, h1⟩ | ⟨z, h1⟩
        · exact ⟨z, h1.1.symm⟩
        · refine ⟨[], ?_⟩; have : z.length = 0 := by have := congrArg List.length h1.1; simp only [List.length_append] at this; omega
          rw [List.length_eq_zero_iff.1 this] at h1; rw [h1.1, List.append_nil, List.append_nil]
      exact .inl (.inr ⟨p, c', r', t, l', e', hc, h, el⟩)
theorem rcd_whole {k a b c : UInt64} (ho : o.length % 16 = 0) : (rcd x k a b c o).length % 16 = 0 := by rw [rcd_eq, List.length_append, enc_length]; omega
/-- `o` has whole records, no order to the disk, and changes nothing for a process -/
structure Dull (N : Nat → State → State → Prop) (d : Nat) (s : State) (o : List UInt8) : Prop where
  whole : o.length % 16 = 0
  log : ∀ (t : State) (l : List Files.Order), Log N d o s t l → l = []
  cut : ∀ (l : List Files.Order), Cut N d o s l → l = []
theorem Dull.nil : Dull N d s [] := ⟨rfl, fun _ _ h => (log_nil h).2, fun _ h => cut_nil h⟩
theorem Dull.rcd {k a b c : UInt64} (h : Dull N d s o) (h6 : k.toNat % 4294967296 ≠ 6) (h14 : k.toNat % 4294967296 ≠ 14) : Dull N d s (rcd x k a b c o) := by
  refine ⟨rcd_whole h.whole, fun t l g => ?_, fun l g => ?_⟩
  · obtain ⟨v, g, _⟩ := log_plain g h6 h14; exact h.log _ _ g
  · rcases cut_rcd h.whole g with g | ⟨t, l', g, e⟩
    · exact h.cut _ g
    · rw [e, order, if_neg (fun e => h6 e.1), if_neg (fun e => h14 e.1), List.append_nil]; exact h.log _ _ g
theorem Dull.cp {a b n : UInt64} (h : Dull N d s o) : Dull N d s (cp x a b n o) := h.rcd (by decide) (by decide)
theorem Dull.pk {a v : UInt64} (h : Dull N d s o) : Dull N d s (pk x a v o) := h.rcd (by decide) (by decide)
theorem Dull.ce {i v : UInt64} (h : Dull N d s o) : Dull N d s (ce x i v o) := h.rcd (by decide) (by decide)
theorem Dull.nxt {f a n : UInt64} (h : Dull N d s o) : Dull N d s (nxt x f a n o) := ((h.pk.cp).cp).rcd (by decide) (by decide)
theorem Dull.say {k a c : UInt64} (h : Dull N d s o) : Dull N d s (say x k a c o) := ((h.pk.pk).rcd (by decide) (by decide)).rcd (by decide) (by decide)
theorem Dull.go (h : Dull N d s o) {i : UInt64} : Dull N d s (go x i o) := (h.rcd (by decide) (by decide)).nxt
/-- `P` holds of the orders in it, whole or cut off -/
structure May (N : Nat → State → State → Prop) (d : Nat) (s : State) (o : List UInt8) (P : List Files.Order → Prop) : Prop where
  whole : o.length % 16 = 0
  log : ∀ (t : State) (l : List Files.Order), Log N d o s t l → P l
  cut : ∀ (l : List Files.Order), Cut N d o s l → P l
variable {P : List Files.Order → Prop}
theorem Dull.may (h : Dull N d s o) (p : P []) : May N d s o P := ⟨h.whole, fun _ _ g => by rw [h.log _ _ g]; exact p, fun _ g => by rw [h.cut _ g]; exact p⟩
theorem May.rcd {k a b c : UInt64} (h : May N d s o P) (h6 : k.toNat % 4294967296 ≠ 6) (h14 : k.toNat % 4294967296 ≠ 14) : May N d s (rcd x k a b c o) P := by
  refine ⟨rcd_whole h.whole, fun t l g => ?_, fun l g => ?_⟩
  · obtain ⟨v, g, _⟩ := log_plain g h6 h14; exact h.log _ _ g
  · rcases cut_rcd h.whole g with g | ⟨t, l', g, e⟩
    · exact h.cut _ g
    · rw [e, order, if_neg (fun e => h6 e.1), if_neg (fun e => h14 e.1), List.append_nil]; exact h.log _ _ g
theorem May.nxt {f a n : UInt64} (h : May N d s o P) : May N d s (nxt x f a n o) P := (((h.rcd (by decide) (by decide)).rcd (by decide) (by decide)).rcd (by decide) (by decide)).rcd (by decide) (by decide)
theorem May.told (h : May N d s o P) : May N d s (told x o) P := ((h.rcd (by decide) (by decide)).rcd (by decide) (by decide)).nxt
/-- one order after dull records -/
theorem May.one {k a b c : UInt64} (h : Dull N d s o) (p : P []) (q : ∀ t l, Log N d o s t l → P (order d (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) t)) : May N d s (Sys.rcd x k a b c o) P := by
  refine ⟨rcd_whole h.whole, fun t l g => ?_, fun l g => ?_⟩
  · obtain ⟨v, l', g, _, e⟩ := log_rcd g; rw [e, h.log _ _ g]; exact q _ _ g
  · rcases cut_rcd h.whole g with g | ⟨t, l', g, e⟩
    · rw [h.cut _ g]; exact p
    · rw [e, h.log _ _ g]; exact q _ _ g
end
/-- what a round can have told the disk -/
def Heard (s : State) (l : List Files.Order) : Prop := (l = []) ∨ (∃ (q : Sandbox.Ask), (request s.mem 0 = some q) ∧ (l = ordered q)) ∨ (l = [.flush])
/-- **At no moment of a round, whole or cut off, the disk has been told anything but the order that process 0 has asked for, or, at the end of the command, one flush.** The process that has asked for something else is left out, as in `Answers` -/
theorem begun {N : Nat → State → State → Prop} {E : Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {l : List Files.Order}
    (R : Runs E L K D d s) (hd : d < 4294967296) (h0 : n8 s.mem (CEL + 112) = 0) (f : phase s = 8 ∨ phase s = 11 ∨ phase s = 12) (h : Cut N d (m s.next) s l) : (Heard s l ∧ (l = [] ∨ l = [.flush] ∨ phase s = 12 ∨ kept s.mem 0 18 = 128)) ∨ ((phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none)) := by
  have G := R.1
  by_cases other : (phase s = 12 ∨ kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none)
  · exact .inr other
  left; generalize hP : (fun l => Heard s l ∧ (l = [] ∨ l = [.flush] ∨ phase s = 12 ∨ kept s.mem 0 18 = 128)) = P
  have p0 : P [] := by rw [← hP]; exact ⟨.inl rfl, .inl rfl⟩
  have pf : P [.flush] := by rw [← hP]; exact ⟨.inr (.inr rfl), .inr (.inl rfl)⟩
  suffices M : May N d s (m s.next) P by have := M.cut _ h; rwa [← hP] at this
  have h14 : g s.next 14 = 0 := UInt64.toNat_inj.1 ((cell G 14 (by decide)).trans h0)
  have h9 : (g s.next 9).toNat % 4294967296 = d := by rw [(cell G 9 (by decide)).trans G.inv.ours, Nat.mod_eq_of_lt hd]
  have c4 : (g s.next 4).toNat = phase s := cell G 4 (by decide)
  have still : ∀ v l', Log N d [] s v l' → Far s v ∧ l' = [] := fun v l' h => by obtain ⟨rfl, rfl⟩ := log_nil h; exact ⟨⟨fun _ _ _ => rfl, rfl⟩, rfl⟩
  have fl : ∀ {x o}, Dull N d s o → May N d s (rcd x 14 (g s.next 9) 0 0 o) P := fun D => .one D p0 fun t l _ => by rw [order, if_neg (fun e => by cases e.1), if_pos ⟨by decide, h9⟩]; exact pf
  have ends : ∀ {o}, Dull N d s o → May N d s (leave s.next o) P := fun D => (fl D).nxt
  have quits : ∀ {k o}, Dull N d s o → May N d s (quit s.next k o) P := fun D => ends D.say
  have asked : ∀ {o}, (phase s = 8 ∨ phase s = 12) → (phase s = 12 ∨ kept s.mem 0 18 = 128) → (∀ v l', Log N d o s v l' → Far s v ∧ l' = []) → Dull N d s o → May N d s (asks s.next o) P := by
    intro o f' hk pre D
    have k0 := rg_kept G f' h0 0 (by decide); have k6 := rg_kept G f' h0 6 (by decide); have k7 := rg_kept G f' h0 7 (by decide)
    simp only [UInt64.reduceToNat] at k0 k6 k7
    have num : ∀ k : UInt64, rg s.next 0 = k ↔ kept s.mem 0 0 = k.toNat := fun k => by rw [← k0, UInt64.toNat_inj]
    have no : ∀ {a : UInt64}, May N d s (answer s.next a o) P := (D.pk.go).may p0
    by_cases c1 : kept s.mem 0 0 = 1
    · rw [asks_1 _ o ((num 1).2 c1)]; split
      · exact (((D.rcd (by decide) (by decide)).cp).may p0).told
      · exact no
    by_cases c2 : kept s.mem 0 0 = 2
    · rw [asks_2 _ o ((num 2).2 c2), h14]; split
      · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c; obtain ⟨p1, p2, p3⟩ := spot_lay c.1; rw [k6] at p1 p2 p3
        refine (May.one D.cp p0 fun t l g => ?_).told
        unfold cp at g; obtain ⟨z, h4, g4, g5⟩ := log_plain g (by decide) (by decide); obtain ⟨F, rfl⟩ := pre _ _ h4
        have b1 : (bLK s.next).toNat % 4294967296 = BLK := rfl
        have b2 : (spot s.next 0 (rg s.next 6) 512 0).toNat % 4294967296 = lay 0 (kept s.mem 0 6) := by rw [p1]; unfold MEM at p3; omega
        rw [b1, b2] at g4; simp [Obey] at g4; obtain ⟨_, _, g6, g7⟩ := g4
        have data : slice t.mem BLK 512 = slice s.mem (lay 0 (kept s.mem 0 6)) 512 := slice_ext fun i hi => by rw [g7 i hi]; exact F.quiet.mem _ (by unfold Fixed; unfold MEM at p2 p3; omega)
        rw [order, if_pos ⟨by decide, h9⟩, two_words, k7, data, ← hP]
        exact ⟨.inr (.inl ⟨.write (kept s.mem 0 7) (slice s.mem (lay 0 (kept s.mem 0 6)) 512), by unfold request; rw [if_neg c1, if_pos c2], rfl⟩), .inr (.inr hk)⟩
      · exact no
    by_cases c5 : kept s.mem 0 0 = 5
    · have a1 : asks s.next o = if (l8 s.next 712 == 0) = true then answer s.next (0 - 13) o else told s.next (rcd s.next 14 (g s.next 9) 0 0 o) := by
        delta asks; extract_lets i k a b; have e : k = 5 := (num 5).2 c5
        rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_pos (by rw [e]; decide)]
      rw [a1]; split
      · exact no
      · exact (fl D).told
    · exact absurd ⟨hk, by unfold request; rw [if_neg c1, if_neg c2, if_neg c5]⟩ other
  have kept' : Dull N d s (take s.next []) := by
    unfold take; dsimp only; split
    · exact .nil
    · exact Dull.nil.ce.ce
  rcases f with f | f | f
  · rw [m_8 (c4.trans f)]
    have k18 := rg_kept G (.inl f) h0 18 (by decide); simp only [UInt64.reduceToNat] at k18
    have q : ∀ v l', Log N d (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else []) s v l' → Far s v ∧ l' = [] := by
      intro v l' h; split at h
      · obtain ⟨u, h1, F1⟩ := cell_far (by decide) h; obtain ⟨u', h2, F2⟩ := cell_far (by decide) h1; obtain ⟨F, rfl⟩ := still _ _ h2; exact ⟨(F.trans F2).trans F1, rfl⟩
      · exact still _ _ h
    have Q : Dull N d s (if g s.next 15 == 0 then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else []) := by
      split
      · exact Dull.nil.ce.ce
      · exact .nil
    unfold left; dsimp only; split
    · exact (Dull.nil.rcd (by decide) (by decide)).may p0
    split
    · exact Dull.nil.go.may p0
    split
    · unfold over; dsimp only; rw [h14, if_pos (by decide), if_pos (by decide)]; exact ends Dull.nil.say
    split
    · refine quits ?_; split
      · exact Q
      · exact Q.rcd (by decide) (by decide)
    split
    · exact (((Q.rcd (by decide) (by decide)).rcd (by decide) (by decide)).nxt).may p0
    rename_i c5
    have v128 : kept s.mem 0 18 = 128 := by rw [← k18]; have : rg s.next 18 = 128 := by simpa using c5
                                            rw [this]; rfl
    split
    · exact (((Q.ce.ce).rcd (by decide) (by decide)).nxt).may p0
    · exact asked (.inl f) (.inr v128) q Q
  · rw [m_11 (c4.trans f)]; unfold resume; split
    · exact quits .nil
    · exact kept'.go.may p0
  · rw [m_12 (c4.trans f)]; split
    · exact quits .nil
    split
    · rename_i c6; have k0 := rg_kept G (.inr f) h0 0 (by decide); rw [beq_iff_eq.1 c6] at k0; simp only [UInt64.reduceToNat] at k0
      exact absurd ⟨.inl f, by unfold request; rw [← k0]; rfl⟩ other
    · exact asked (.inr f) (.inl f) (fun _ _ => take_far) kept'
end Sys
