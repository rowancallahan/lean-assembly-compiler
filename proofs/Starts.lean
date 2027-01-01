-- SPDX-License-Identifier: GPL-2.0-only
import Image0
import Program
/-! # From Enter to the first step of the program
`found`: the rounds in which the file is looked for, any number of them. `typed_starts`: with the three rounds after Enter before them, and the round in which the program begins behind them. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
/-- `n` rounds from `s` to `t`; behind the first one `sys` was looking for the file all the time -/
inductive Seeks : Nat → State → State → Prop
  | first {s t : State} : Round s t → Seeks 1 s t
  | more {n : Nat} {s t u : State} : Seeks n s t → (phase t = 5 ∨ phase t = 7) → Round t u → Seeks (n + 1) s u
/-- where `sys` stands after `n` rounds; `read`: the sectors that were read, all of them within the FAT volume -/
inductive Sought (r : Mem) (D : Nat → List UInt8) (a : List UInt8) (n : Nat) (t : State) : Prop
  | rights : phase t = 3 → n = 1 → Sought r D a n t      -- the prompt: the rights are not within the limits
  | none (read : List Nat) : Way D a read → phase t = 3 → (1000000 < 12 + 516 * read.length → n = 2 * read.length + 2) → Why' (n8 r (CEL + 176)) D a read → Sought r D a n t      -- the prompt: no such file, or none that may be started (`Why'`), or too much was read; `n` says how much that was
  | asked (read : List Nat) : Way D a read → n = 2 * read.length + 1 → read.length ≤ 1938 → (∀ q ∈ read, q = 0 ∨ q < Fat.total D) → (read ≠ [] → Fat.total D ≤ n8 r (CEL + 176)) → Asked' r (Fat.ask D [a] read) t → Sought r D a n t
  | wanted (read : List Nat) (w : Nat) : Way D a (read ++ [w]) → n = 2 * read.length + 2 → 12 + 516 * read.length ≤ 1000000 → (∀ q ∈ w :: read, q = 0 ∨ q < Fat.total D) → (read = [] → w = 0) → (read ≠ [] → Fat.total D ≤ n8 r (CEL + 176)) → Wanted r D (Fat.ask D [a] read) w t → Sought r D a n t
  | known (read : List Nat) (f : List UInt8) : read.length ≤ 1938 → (∀ q ∈ read, q = 0 ∨ q < Fat.total D) → Fat.file D [a] = some f → f.length ≤ 1048576 → 0 < f.length → Fat.total D ≤ n8 r (CEL + 176) → Known r (Fat.ask D [a] read) t → Sought r D a n t
section
variable {E : Mem → Prop} {L : Rights} {D0 : Nat → Nat → List UInt8} {d : Nat} {s t : State} {a : List UInt8}
theorem quiet (G : Good E False L D0 d s) (f : phase s ≠ 8 ∧ phase s ≠ 12) (h : Round s t) (e q : Nat) : t.disk e q = s.disk e q := part_quiet G f (round_part h (m_length _)) e q
/-- **the file is looked for** from state 17 on -/
theorem found (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D0 d s) (f : phase s = 17) (ha : a.length = 11) (hq : ∀ (i : Nat), i < 12 → s.mem (ASK + i) = (1 :: a).getD i 0) (part : n8 s.mem (CEL + 136) < 4294967296) (full : ∀ (b : Nat), (s.disk (d % 4294967296) b).length = 512) {n : Nat} (h : Seeks n s t) :
    (Good E False L D0 d t) ∧ (∀ (e q : Nat), t.disk e q = s.disk e q) ∧ (Loads (typed s.next) t) ∧ (Sought (given s.mem) (fun q => s.disk (d % 4294967296) (n8 s.mem (CEL + 136) + q)) a n t) := by
  generalize hD' : (fun q => s.disk (d % 4294967296) (n8 s.mem (CEL + 136) + q)) = D
  have hD : ∀ (q : Nat), (D q).length = 512 := fun q => by rw [← hD']; exact full _
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  induction h with
  | first h =>
    refine ⟨run_stage hE G _ h, quiet G (by rw [f]; decide) h, typed_rights G f _ h, ?_⟩
    rcases grant_round (D := D) G f ha hq _ h with q | q
    · exact .rights q rfl
    · exact .asked [] .none rfl (by decide) (by simp) (fun h => absurd rfl h) q
  | @more n s t u h p h' ih =>
    obtain ⟨Gt, dt, T, S⟩ := ih G f hq part full hD'
    have e17 : n8 (given s.mem) (CEL + 136) = n8 s.mem (CEL + 136) := n8_congr fun j hj => given_off _ _ (by unfold CEL; omega)
    have p3 : phase t ≠ 3 := by omega
    have dk : ∀ (q : Nat), q < 4294967296 → t.disk (d % 4294967296) (n8 (given s.mem) (CEL + 136) + q) = D q := fun q _ => by rw [e17, dt, ← hD']
    refine ⟨run_stage hE Gt _ h', fun e q => (quiet Gt (by omega) h' e q).trans (dt e q), loading Gt p T _ h', ?_⟩
    have small : ∀ (read : List Nat), (∀ q ∈ read, q = 0 ∨ q < Fat.total D) → ∀ q ∈ read, q < 4294967296 := fun read h q m => by have := h q m; omega
    cases S with
    | rights p => exact absurd p p3
    | none _ _ p _ => exact absurd p p3
    | asked read y hn few hr tn H =>
      rcases fat_round Gt hD dk (by rw [e17]; exact part) ha (small _ hr) (by omega) H _ h' with ⟨q, w⟩ | ⟨w, y', w2, _, w0, w3, H'⟩ | ⟨⟨f, h1, h0, h2⟩, ne, H'⟩
      · exact .none read y q (fun _ => by omega) w
      · refine .wanted read w (y' y) (by omega) w3 (fun q m => ?_) w0 tn H'
        rcases List.mem_cons.1 m with rfl | m
        · exact w2
        · exact hr q m
      · exact .known read f few hr h1 h2 h0 (tn ne) H'
    | wanted read w y hn few hr w0 tn H =>
      rcases more_round Gt hD ha (small _ hr w (by simp)) few H _ h' with ⟨p, big⟩ | ⟨t0, H'⟩
      · exact .none [] .none p (fun h => absurd h (by decide)) (.inr (.inr (.inl big)))
      refine .asked (read ++ [w]) y (by simp; omega) (by simp; omega) (fun q m => ?_) (fun _ => ?_) H'
      rotate_left
      · by_cases e : read = []
        · exact t0 (w0 e)
        · exact tn e
      rcases List.mem_append.1 m with m | m
      · exact hr q (by simp [m])
      · exact hr q (by simp at m; simp [m])
    | known _ _ _ _ _ _ _ _ H => have := H.phase; omega
/-- it comes to an end: after 3877 rounds at the latest the file is there, or the prompt -/
theorem found_ends {r : Mem} {D : Nat → List UInt8} {n : Nat} (h : Sought r D a n t) (p : phase t = 5 ∨ phase t = 7) : n ≤ 3877 := by
  cases h with
  | rights q => omega
  | none _ _ q _ => omega
  | asked read _ hn few => omega
  | wanted read w _ hn few => omega
  | known _ _ _ _ _ _ _ _ H => have := H.phase; omega
end
theorem image_congr {f w : List UInt8} {e e' k k' : Nat → UInt8} (h : ∀ (i : Nat), i < 64 → e i = e' i) (g : ∀ (i : Nat), i < 272 → k i = k' i) (i : Nat) : image f w e k i = image f w e' k' i := by
  unfold image; by_cases c1 : i < f.length
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]; by_cases c2 : (0x1FF000 ≤ i) ∧ (i < 0x1FF040)
  · rw [if_pos c2, if_pos c2]; exact h _ (by omega)
  rw [if_neg c2, if_neg c2]; by_cases c3 : (0x1FF100 ≤ i) ∧ (i < 0x1FF210)
  · rw [if_pos c3, if_pos c3]; exact g _ (by omega)
  rw [if_neg c3, if_neg c3]
/-- sector `q` of partition 1 of our disk, in state `s` -/
def part1 (s : State) (q : Nat) : List UInt8 := s.disk (n8 s.mem (CEL + 72) % 4294967296) (begin1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0) + q)
/-- how many blocks partition 1 has -/
def blocks1 (s : State) : Nat := count1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)
/-- **From Enter to the first step of the program.** `s`: `sys` waits for a key, and it is Enter; the line means that the program `w` runs with the rights `k` and the words `ws`. Three rounds later (`v`) `sys` begins to look for the file, and does `n` more rounds, up to `t`. There is no other way than these: the prompt is back, and then the rights were not within the limits, or there is no such file, or it is empty or larger than 1 MiB, or the volume is larger than its partition, or its directory is too long; or `sys` is still looking, for 3877 rounds at the most; or the file is known, and it is what FAT says (`Fat.file`). Then in the next round, before the first step of the program (record 9), the memory of process 0 is `image`: the bytes of the file, the words, zeros; and its registers are `first` -/
theorem typed_starts {b s t u v w' : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (full : ∀ (e : Nat), (s.disk (n8 s.mem (CEL + 72) % 4294967296) e).length = 512)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) {k : Rights} {w : List UInt8} {ws : List (List UInt8)} (e : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws) {n : Nat} (h : Seeks n v w') :
    (∃ (L : Rights), Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) (n8 s.mem (CEL + 72))) False L b.disk (n8 s.mem (CEL + 72)) w') ∧ (typed v.next = flat k) ∧ (table v.mem NEW = flat k) ∧ (∀ y ∈ ws, 0 ∉ y) ∧ ((Sandbox.input ws).length ≤ 256) ∧ (∀ (e q : Nat), w'.disk e q = s.disk e q) ∧ (Loads k w') ∧ (Sought (given v.mem) (part1 s) (Sandbox.entry w) n w') ∧ (n8 (given v.mem) (CEL + 176) = blocks1 s) ∧
    (∀ (p : List UInt8), phase w' = 9 → Fat.file (part1 s) [Sandbox.entry w] = some p →
      (p.length ≤ 1048576) ∧ (∃ (o : List UInt8), (m w'.next = nxt w'.next 8 (pRC w'.next 0 + 832) 464 (rcd w'.next 9 (pRC w'.next 0) (tAB w'.next 0) 0 o)) ∧
        (After o w' (fun q => (Made' p (Sandbox.input ws) (fun i => v.mem (0x1370000 + i)) (fun i => v.mem (NEW + i)) (first (Sandbox.input ws).length) q.mem) ∧ (n8 q.mem 0x1200070 = 0) ∧ (q.disk = w'.disk) ∧ (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) (n8 s.mem (CEL + 72)) q.mem))) ∧ (After o w' (fun q => Clean v.mem q.mem)))) := by
  obtain ⟨p17, tk, tm, nm, ez, R⟩ := typed_named B r f key n0 n2 z big r1 r2 r3 e
  obtain ⟨d, L, _, G, Gu, f6, _, _, _, _, _, _, _, _, du⟩ := line_there B r f key n0 n2 z r1 r2
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  have p6 : phase u = 6 := (cell Gu 4 (by decide)).symm.trans f6
  have Gv := run_stage hE Gu v r3
  have dv : ∀ (e q : Nat), v.disk e q = s.disk e q := fun e q => (quiet Gu (by omega) r3 e q).trans (du e q)
  have en : n8 v.mem (CEL + 136) = _ := R.start
  have ed : d % 4294967296 = n8 s.mem (CEL + 72) % 4294967296 := by rw [G.inv.ours]
  have D1 : (fun q => v.disk (d % 4294967296) (n8 v.mem (CEL + 136) + q)) = part1 s := by funext q; unfold part1; rw [dv, en, ed]
  obtain ⟨Gt, dt, T, S⟩ := found hE Gv p17 (entry_len w) R.ask (by rw [en]; exact begin_lt _) (fun b => by rw [dv, ed]; exact full b) h
  rw [D1] at S; have dd : d = n8 s.mem (CEL + 72) := G.inv.ours.symm
  refine ⟨⟨L, dd ▸ Gt⟩, tk, tm, ez, by have := R.room; omega, fun e q => (dt e q).trans (dv e q), by show Loads (flat k) w'; rw [← tk]; exact T, S, (n8_congr fun j hj => given_off _ _ (by unfold CEL; omega)).trans R.count, fun p p9 hp => ?_⟩
  cases S with
  | rights q => omega
  | none _ _ q _ => omega
  | asked _ _ _ _ _ _ H => have := H.phase; omega
  | wanted _ _ _ _ _ _ _ _ H => have := H.phase; omega
  | known read f few hr h1 h2 _ _ H =>
    rw [h1] at hp; injection hp with hp; subst hp
    have tot : Fat.total (part1 s) < 2 ^ 32 := Fat.le_lt _ 4 _
    have off : ∀ (a : Nat), a + 8 ≤ 0x1330400 → n8 (given v.mem) a = n8 v.mem a := fun a ha => n8_congr fun j hj => given_off _ _ (by omega)
    have e17 := off (CEL + 136) (by unfold CEL; omega); have e18 := off (CEL + 144) (by unfold CEL; omega); have e19 := off (CEL + 152) (by unfold CEL; omega)
    have R' : Ready' (begin1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) (count1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) w ws (given v.mem) := ⟨e17.trans en, (off (CEL + 176) (by unfold CEL; omega)).trans R.count, fun i hi => (given_off _ _ (by unfold ASK; omega)).trans (R.ask i hi), e19.trans R.much, by rw [e18]; exact R.room, fun i hi => by
      have := R.room; rw [e18, given_off _ _ (by unfold WRD; omega)]; exact R.input i hi⟩
    obtain ⟨o, o1, o2, o3⟩ := program_round Gt (fun q => full _) (fun q _ => by rw [e17, dt]; exact congrFun D1 q) (by rw [e17, en]; exact begin_lt _) (entry_len w) (fun q m => by have := hr q m; omega) (by omega) R' H h1 h2 T
    have kk : ∀ (i : Nat), i < 272 → w'.mem (0x1330400 + i) = v.mem (NEW + i) := fun i hi => by
      have eN : NEW = 0x1338000 := rfl
      rw [H.rest _ (by unfold Stay; omega)]; unfold given; rw [if_pos (by omega), Nat.add_sub_cancel_left, eN]
    rw [dd] at o2; exact ⟨h2, o, o1, after_mono o2 fun q ⟨M, r⟩ => ⟨⟨fun i hi => (M.mem i hi).trans (image_congr (fun j hj => given_off _ _ (by omega)) kk i), M.regs, M.mx, M.low, fun i hi => (M.rights i hi).trans (kk i hi), fun i hi => (M.page i hi).trans (given_off _ _ (by omega))⟩, r⟩, after_mono o3 fun q c => ⟨c.1, fun i h1 h2 => (c.2 i h1 h2).trans (given_off _ _ (by omega))⟩⟩
/-- why no file is started, in the words of spec/Program.lean -/
theorem why_none {N : Nat} {D : Nat → List UInt8} {w : List UInt8} {read : List Nat} (h : Why' N D (Sandbox.entry w) read) : (Sandbox.program N D w = none) ∨ (1000000 < 12 + 516 * read.length) := by
  unfold Sandbox.program; rcases h with e | ⟨f, e, z | z⟩ | e | e
  · rw [e]; exact .inl rfl
  · rw [e]; exact .inl (if_neg (by omega))
  · rw [e]; exact .inl (if_neg (by unfold Sandbox.most; omega))
  · refine .inl ?_; cases Fat.file D [Sandbox.entry w] with
    | none => rfl
    | some f => exact if_neg (by omega)
  · exact .inr e
/-- **Which file is started when a line is typed**: as in `typed_starts`. If the prompt is back after `n` rounds, then it came back in the first one, where the rights are looked at; or `Sandbox.program` names no file; or all 3878 rounds were made. If the program begins next (state 9), `Sandbox.program` names a file, and by `typed_starts` this is the one in its memory -/
theorem typed_program {b s t u v w' : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (full : ∀ (e : Nat), (s.disk (n8 s.mem (CEL + 72) % 4294967296) e).length = 512)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) {k : Rights} {w : List UInt8} {ws : List (List UInt8)} (e : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws) {n : Nat} (h : Seeks n v w') :
    (phase w' = 3 → (n = 1) ∨ (Sandbox.program (blocks1 s) (part1 s) w = none) ∨ (3877 < n)) ∧ (phase w' = 9 → ∃ (p : List UInt8), Sandbox.program (blocks1 s) (part1 s) w = some p) := by
  obtain ⟨_, _, _, _, _, _, _, S, ec, _⟩ := typed_starts B r f key n0 n2 z big full r1 r2 r3 e h
  cases S with
  | rights p n1 => exact ⟨fun _ => .inl n1, fun h => by omega⟩
  | none read _ p hn y =>
    refine ⟨fun _ => .inr ?_, fun h => by omega⟩
    rw [ec] at y; rcases why_none y with q | q
    · exact .inl q
    · have := hn q; exact .inr (by omega)
  | asked _ _ _ _ _ _ H => have := H.phase; exact ⟨fun h => by omega, fun h => by omega⟩
  | wanted _ _ _ _ _ _ _ _ H => have := H.phase; exact ⟨fun h => by omega, fun h => by omega⟩
  | known read f few hr h1 h2 h0 tn H =>
    have := H.phase; refine ⟨fun h => by omega, fun _ => ⟨f, ?_⟩⟩
    unfold Sandbox.program; rw [h1]; exact if_pos ⟨h0, h2, by rw [← ec]; exact tn⟩
end Sys
