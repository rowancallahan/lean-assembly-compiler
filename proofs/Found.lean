-- SPDX-License-Identifier: GPL-2.0-only
import Enter
import FatLength
/-! # The program file is looked for
Between the rights that were typed (state 17) and the start of the program, `sys` asks nano's `fat` again and again (state 5) and reads the sector that it wants (state 7), until the file is known (state 9) or the prompt is back.
`D`: the sectors of partition 1; `a`: the name of the program, 11 letters; `read`: the sectors that were read. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
def ASK : Nat := 0x1400000
def WRD : Nat := 0x131FF00
/-- what stays while the file is looked for: the cells 17 to 19 and 22, the words of the line, the 64 bytes with which a program ends, and the rights of process 0 -/
def Stay (i : Nat) : Prop := (0x1200088 ≤ i ∧ i < 0x12000A0) ∨ (0x12000E0 ≤ i ∧ i < 0x1200140) ∨ (0x12000B0 ≤ i ∧ i < 0x12000B8) ∨ (0x131FF00 ≤ i ∧ i < 0x1320000) ∨ (0x1370000 ≤ i ∧ i < 0x1370040) ∨ (0x1330400 ≤ i ∧ i < 0x1330518)
/-- the memory `m`, but process 0 has got the rights that were typed: the table, and the word, which stood in cell 28 -/
def given (m : Mem) : Mem := fun i => if (0x1330400 ≤ i) ∧ (i < 0x1330510) then m (0x1338000 + (i - 0x1330400)) else if (0x1330510 ≤ i) ∧ (i < 0x1330518) then m (0x12000E0 + (i - 0x1330510)) else m i
theorem given_off (m : Mem) (i : Nat) (h : ¬ ((0x1330400 ≤ i) ∧ (i < 0x1330518))) : given m i = m i := by unfold given; rw [if_neg (by omega), if_neg (by omega)]
def Kept' (r m : Mem) : Prop := ∀ (i : Nat), Stay i → m i = r i
theorem Kept'.keep {r m m' : Mem} (h : Kept' r m) (e : ∀ (i : Nat), Stay i → m' i = m i) : Kept' r m' := fun i hi => (e i hi).trans (h i hi)
/-- the question lies at `aSK`, and cell 20 says how long it is -/
structure Ques (r : Mem) (q : List UInt8) (m : Mem) : Prop where
  rest : Kept' r m
  long : n8 m (CEL + 160) = q.length
  bytes : ∀ (i : Nat), i < q.length → m (ASK + i) = q.getD i 0
theorem Ques.keep {r m m' : Mem} {q : List UInt8} (h : Ques r q m) (small : q.length ≤ 1001000) (e : ∀ (i : Nat), (Stay i ∨ (0x12000A0 ≤ i ∧ i < 0x12000A8) ∨ (0x1400000 ≤ i ∧ i < 0x14F5000)) → m' i = m i) : Ques r q m' :=
  ⟨h.rest.keep fun i hi => e i (.inl hi), (n8_congr fun j hj => e _ (by unfold CEL; omega)).trans h.long, fun i hi => (e _ (by unfold ASK; omega)).trans (h.bytes i hi)⟩
/-- after `fat`: its answer lies in the output, and the next round sees 8 bytes of it -/
structure Asked' (r : Mem) (q : List UInt8) (t : State) : Prop where
  phase : phase t = 5
  ques : Ques r q t.mem
  much : n8 t.mem (CEL + 8) = (Fat.m q).length
  out : ∀ (i : Nat), i < (Fat.m q).length → t.mem (OUT + i) = (Fat.m q).getD i 0
  seen : ∀ (i : Nat), i < 8 → i < (Fat.m q).length → look t.next (512 + i) = (Fat.m q).getD i 0
/-- the program `fat` -/
theorem fat_st {x o : List UInt8} {s : State} {Q R : Mem → Prop} {n : UInt64} (h : After o s (fun t => Q t.mem)) (g : ∀ (m m' : Mem) (out : List UInt8), Q m → out = Fat.m (slice m 0 (n.toNat % 4294967296)) → (∀ (i : Nat), i < out.length → m' (0x200000 + i) = out.getD i 0) → n8 m' (CEL + 8) = out.length → (∀ (i : Nat), (i < 0x200000 ∨ 0x1200000 ≤ i) → (i < CEL + 8 ∨ CEL + 16 ≤ i) → m' i = m i) → R m') :
    After (run x 3 n o) s (fun t => R t.mem) := by
  unfold run; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, ⟨out, h1, _, _, _, h2, h3, h4, _⟩, h5⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  exact g _ _ out q (h2 rfl) h3 (n8_poke h4 (by omega)) h5
theorem slice_is {m : Mem} {a : Nat} {q : List UInt8} (h : ∀ (i : Nat), i < q.length → m (a + i) = q.getD i 0) : slice m a q.length = q := by
  refine List.ext_getElem (by simp [slice]) fun i h1 h2 => ?_
  simp only [slice, List.getElem_map, List.getElem_range]; rw [h i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
/-- **the question goes out**: `n` bytes that lie at `aSK` -/
theorem ask_st {x o : List UInt8} {s : State} {n : UInt64} {r : Mem} {q : List UInt8} (n1 : n.toNat = q.length) (small : q.length ≤ 1001000) (h : After o s (fun t => (Kept' r t.mem) ∧ (∀ (i : Nat), i < q.length → t.mem (ASK + i) = q.getD i 0))) :
    After (ask x n o) s (Asked' r q) := by
  have nm : n.toNat % 4294967296 = q.length := by omega
  have h1 := pk_st (x := x) (a := cEL x + 8 * 20) (v := n) (Q := fun m => (Kept' r m) ∧ (∀ (i : Nat), i < q.length → m (ASK + i) = q.getD i 0)) (R := Ques r q) h fun m m' ⟨k, b⟩ e v => by
    have ea : (cEL x + 8 * 20).toNat % 4294967296 = 18874528 := by simp only [cEL]; decide
    rw [ea] at e v; exact ⟨k.keep fun i hi => e i (by unfold Stay at hi; omega), v.trans n1, fun i hi => (e _ (by unfold ASK; omega)).trans (b i hi)⟩
  have h2 := cp_st (x := x) (a := aSK x) (b := 0) (n := n) (Q := Ques r q) (R := fun m => (Ques r q m) ∧ (slice m 0 q.length = q)) h1 fun m m' k e g => by
    rw [nm] at e g; simp only [aSK, UInt64.reduceToNat, Nat.reduceMod] at e g
    exact ⟨k.keep small fun i hi => e i (by unfold Stay at hi; omega), slice_is fun i hi => (g i hi).trans (k.bytes i hi)⟩
  have h3 := fat_st (x := x) (n := n) (Q := fun m => (Ques r q m) ∧ (slice m 0 q.length = q)) (R := fun m => (Ques r q m) ∧ (n8 m (CEL + 8) = (Fat.m q).length) ∧ (∀ (i : Nat), i < (Fat.m q).length → m (OUT + i) = (Fat.m q).getD i 0)) h2 fun m m' out ⟨k, z⟩ ho b l e => by
    rw [nm, z] at ho; subst ho; exact ⟨k.keep small fun i hi => e i (by unfold Stay at hi; omega) (by unfold Stay at hi; unfold CEL; omega), l, b⟩
  refine after_mono (nxt_st (f := 5) (a := oUT x) (n := 8) (Q := fun m => (Ques r q m) ∧ (n8 m (CEL + 8) = (Fat.m q).length) ∧ (∀ (i : Nat), i < (Fat.m q).length → m (OUT + i) = (Fat.m q).getD i 0)) (by decide) (.inr (by simp only [oUT]; decide)) h3) fun t h => ?_
  obtain ⟨m, ⟨k, l, b⟩, v, e, nx, g⟩ := h; simp only [oUT, UInt64.reduceToNat, Nat.reduceAdd] at v e nx g
  have small' := Fat.m_len q
  refine ⟨v, k.keep small fun i hi => e i (by unfold Stay at hi; omega) (by unfold Stay at hi; unfold CEL; omega), (n8_congr fun j hj => e _ (by unfold CEL; omega) (by omega)).trans l, fun i hi => (e _ (by unfold OUT; omega) (by unfold OUT CEL; omega)).trans (b i hi), fun i h8 hi => ?_⟩
  rw [nx, slice_look _ _ _ (by omega), g i h8]; exact b i hi
/-! ## The answer -/
theorem b4_be {x : List UInt8} {p : UInt64} {n s : Nat} {l : List UInt8} (hp : p.toNat = 512 + n) (hs : s < 4294967296) (small : n + 4 ≤ 1048576) (h : ∀ (i : Nat), i < 4 → look x (512 + n + i) = (Fat.be4 s ++ l).getD i 0) : (b4 x p).toNat = s := by
  have r : ∀ (k : UInt64), k.toNat < 4 → (rd x (p + k)).toNat = ((Fat.be4 s ++ l).getD k.toNat 0).toNat := fun k hk => by
    rw [← h _ hk]; unfold rd look; rw [UInt8.toNat_toUInt64, UInt64.toNat_add, hp]; congr 2; omega
  have r0 : (rd x p).toNat = ((Fat.be4 s ++ l).getD 0 0).toNat := by have := r 0 (by decide); rwa [UInt64.add_zero] at this
  have r1 := r 1 (by decide); have r2 := r 2 (by decide); have r3 := r 3 (by decide)
  simp only [Fat.be4, UInt64.reduceToNat, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, UInt8.toNat_ofNat'] at r0 r1 r2 r3
  unfold b4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, r0, r1, r2, r3]; omega
/-- `fat` wants sector `w`, and it was read: it lies in `bLK` -/
structure Wanted (r : Mem) (D : Nat → List UInt8) (q : List UInt8) (w : Nat) (t : State) : Prop where
  phase : phase t = 7
  ques : Ques r q t.mem
  num : n8 t.mem (CEL + 168) = w
  block : ∀ (i : Nat), i < 512 → t.mem (BLK + i) = (D w).getD i 0
  size : ∀ (i : Nat), i < 4 → look t.next (512 + i) = (D w).getD (32 + i) 0
/-- the file is known: what `fat` said is what the next round sees -/
structure Known (r : Mem) (q : List UInt8) (t : State) : Prop where
  phase : phase t = 9
  rest : Kept' r t.mem
  long : t.next.length = 512 + (Fat.m q).length
  two : (Fat.m q).getD 0 0 = 2
  seen : ∀ (i : Nat), i < (Fat.m q).length → look t.next (512 + i) = (Fat.m q).getD i 0
/-- why the prompt may come back: there is no such file, or the disk is damaged on the way to it; the file has no byte, or more than 1 MiB; the volume is larger than its partition, which has `N` blocks; or too many sectors were read -/
def Why' (N : Nat) (D : Nat → List UInt8) (a : List UInt8) (read : List Nat) : Prop := (Fat.file D [a] = none) ∨ (∃ (f : List UInt8), (Fat.file D [a] = some f) ∧ ((f.length = 0) ∨ (1048576 < f.length))) ∨ (N < Fat.total D) ∨ (1000000 < 12 + 516 * read.length)
theorem ask_len {D : Nat → List UInt8} (hD : ∀ (s : Nat), (D s).length = 512) {a : List UInt8} (ha : a.length = 11) (read : List Nat) : (Fat.ask D [a] read).length = 12 + 516 * read.length := by
  have f : ∀ (l : List Nat), (l.flatMap fun s => Fat.be4 s ++ D s).length = 516 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, hD]; simp [Fat.be4]; omega
  unfold Fat.ask; simp only [List.length_cons, List.length_append, f, List.flatten_cons, List.flatten_nil, List.append_nil, ha]; omega
theorem whole_len {D : Nat → List UInt8} (hD : ∀ (s : Nat), (D s).length = 512) (per : Nat) (l : List Nat) : (l.flatMap fun s => (List.range' s per).flatMap D).length = l.length * (per * 512) := by
  have one : ∀ (n s : Nat), ((List.range' s n).flatMap D).length = n * 512 := fun n => by
    induction n with
    | zero => intro s; simp
    | succ n ih => intro s; rw [List.range'_succ, List.flatMap_cons, List.length_append, hD, ih]; omega
  induction l with
  | nil => simp
  | cons b l ih => rw [List.flatMap_cons, List.length_append, one, ih, List.length_cons, Nat.succ_mul]; omega
/-- as many clusters as the size asks for hold the whole file -/
theorem much_holds {per : Nat} (h : 0 < per) (size : Nat) : size ≤ Fat.much per size * (per * 512) := by
  unfold Fat.much; have := Nat.div_add_mod (size + per * 512 - 1) (per * 512); have := Nat.mod_lt (size + per * 512 - 1) (show 0 < per * 512 by omega); rw [Nat.mul_comm]; omega
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D0 : Nat → Nat → List UInt8} {d : Nat} {s : State} {r : Mem} {D : Nat → List UInt8} {a : List UInt8} {read : List Nat}
/-- **the way to the file**: the sectors that `fat` asks for, one after the other, each from what stands in those before it. All of it is a matter of the disk `D` and the name `a` alone -/
inductive Way (D : Nat → List UInt8) (a : List UInt8) : List Nat → Prop
  | none : Way D a []
  | more {read : List Nat} {w : Nat} : Way D a read → Fat.m (Fat.ask D [a] read) = 1 :: Fat.be4 w → w ∉ read → Way D a (read ++ [w])
theorem Way.nodup {D : Nat → List UInt8} {a : List UInt8} {l : List Nat} (h : Way D a l) : l.Nodup := by
  induction h with
  | none => exact List.nodup_nil
  | more _ _ n ih => rw [List.nodup_append]; exact ⟨ih, by simp, fun x hx y hy => by rw [List.mem_singleton.1 hy]; rintro rfl; exact n hx⟩
/-- looks for a key change cell 2 only -/
def Looked (m m' : Mem) : Prop := ∀ (i : Nat), (i < 0x1200010 ∨ 0x1200018 ≤ i) → m' i = m i
theorem looked {x o : List UInt8} {s : State} {m : Mem} (h : After o s (fun t => Looked m t.mem)) : After (empty x o) s (fun t => Looked m t.mem) := empty_ind (P := fun o => After o s (fun t => Looked m t.mem)) (fun _ _ _ h => after_rcd h fun t u q g => by
  have C : CEL = 0x1200000 := rfl
  simp [Obey] at g; exact fun i hi => (g.2.2 i (by omega)).trans (q i hi)) h
/-- **state 5**: the next sector is read, or the file is known, or the prompt is back -/
theorem fat_round (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (disk : ∀ (q : Nat), q < 4294967296 → s.disk (d % 4294967296) (n8 r (CEL + 136) + q) = D q) (part : n8 r (CEL + 136) < 4294967296)
    (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939) (H : Asked' r (Fat.ask D [a] read) s) :
    After (m s.next) s (fun t => ((phase t = 3) ∧ (Why' (n8 r (CEL + 176)) D a read)) ∨ (∃ (w : Nat), (Way D a read → Way D a (read ++ [w])) ∧ (w = 0 ∨ w < Fat.total D) ∧ (w < n8 r (CEL + 176)) ∧ (read = [] → w = 0) ∧ (12 + 516 * read.length ≤ 1000000) ∧ (Wanted r D (Fat.ask D [a] read) w t)) ∨
      ((∃ (f : List UInt8), (Fat.file D [a] = some f) ∧ (0 < f.length) ∧ (f.length ≤ 1048576)) ∧ (read ≠ []) ∧ (Known r (Fat.ask D [a] read) t))) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have ql := ask_len hD ha read
  have c20 : (g s.next 20).toNat = 12 + 516 * read.length := (c 20 (by decide)).trans (H.ques.long.trans ql)
  have c17 : (g s.next 17).toNat = n8 r (CEL + 136) := (c 17 (by decide)).trans (show n8 s.mem (CEL + 136) = _ from n8_congr fun j hj => H.ques.rest _ (by unfold Stay CEL; omega))
  have c22 : (g s.next 22).toNat = n8 r (CEL + 176) := (c 22 (by decide)).trans (show n8 s.mem (CEL + 176) = _ from n8_congr fun j hj => H.ques.rest _ (by unfold Stay CEL; omega))
  have fst0 : read = [] → Fat.m (Fat.ask D [a] read) = 1 :: Fat.be4 0 := fun e => by rw [e]; exact Fat.m_first D ha
  have c1 : (g s.next 1).toNat = (Fat.m (Fat.ask D [a] read)).length := (c 1 (by decide)).trans H.much
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  rw [m_5 ((c 4 (by decide)).trans H.phase)]; unfold fat; dsimp only
  have k0 : ∀ (b : UInt8) (l : List UInt8), Fat.m (Fat.ask D [a] read) = b :: l → rd s.next 512 = b.toUInt64 := fun b l e => by
    have h := H.seen 0 (by decide) (by rw [e]; simp); rw [e] at h; unfold rd; unfold look at h; exact congrArg _ h
  have ans := Fat.answer D hD [a] (by simp) (by simpa using ha) (by simp) read hr (by rw [ql]; omega)
  have an := Fat.m_len (Fat.ask D [a] read)
  generalize hx : s.next = x at *; generalize hq : Fat.ask D [a] read = q at *
  rcases ans with ⟨w, e, w1, w2⟩ | ⟨e, none'⟩ | ⟨per, size, l, e, p0, p1, sz, cl, len, fl⟩
  · have asks := e
    have b : (b4 x 513).toNat = w := b4_be (n := 1) (l := []) rfl (by omega) (by omega) fun i hi => by
      have h := H.seen (1 + i) (by omega) (by rw [e]; simp [Fat.be4]; omega); rw [e, hx, ← Nat.add_assoc] at h; rw [h, Nat.add_comm 1 i, List.getD_cons_succ, List.append_nil]
    have b0 : read = [] → w = 0 := fun r0 => by
      have e2 := e.symm.trans (fst0 r0)
      have b2 : (b4 x 513).toNat = 0 := b4_be (n := 1) (l := []) rfl (by omega) (by omega) fun i hi => by
        have h := H.seen (1 + i) (by omega) (by rw [e]; simp [Fat.be4]; omega); rw [fst0 r0, hx, ← Nat.add_assoc] at h; rw [h, Nat.add_comm 1 i, List.getD_cons_succ, List.append_nil]
      omega
    rw [k0 _ _ e, if_neg (by decide), if_pos (by decide)]; split
    · rename_i big; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, c20, c22, b] at big; simp only [UInt64.reduceToNat] at big
      refine after_mono (bad_phase 4) fun t h => .inl ⟨h, ?_⟩
      rcases big with big | big
      · exact .inr (.inr (.inr big))
      · by_cases t0 : Fat.total D = 0
        · exact .inl (Fat.file_none t0)
        · exact .inr (.inr (.inl (by omega)))
    · rename_i big; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, c20, c22, b, not_or] at big; simp only [UInt64.reduceToNat] at big
      have small : q.length ≤ 1001000 := by omega
      have h0 : After [] s (fun t => Ques r q t.mem) := after_nil H.ques
      have h1 := pk_st (x := x) (a := cEL x + 8 * 21) (v := b4 x 513) (Q := Ques r q) (R := fun m => (Ques r q m) ∧ (n8 m (CEL + 168) = w)) h0 fun m m' k e v => by
        have ea : (cEL x + 8 * 21).toNat % 4294967296 = 18874536 := by simp only [cEL]; decide
        rw [ea] at e v; exact ⟨k.keep small fun i hi => e i (by unfold Stay at hi; omega), v.trans b⟩
      have hd : After (ce x 21 (b4 x 513) []) s (fun t => t.disk = s.disk) := disk_st (after_nil rfl) (by decide)
      have num : (g x 17 + b4 x 513).toNat = n8 r (CEL + 136) + w := by rw [UInt64.toNat_add, c17, b]; omega
      have c9 : (g x 9).toNat = d := (c 9 (by decide)).trans G.inv.ours
      have h2 := load_st (x := x) (b := g x 17 + b4 x 513) (Q := fun m => (Ques r q m) ∧ (n8 m (CEL + 168) = w)) (R := fun m => (Ques r q m) ∧ (n8 m (CEL + 168) = w) ∧ (∀ (i : Nat), i < 512 → m (BLK + i) = (D w).getD i 0)) (fun t ht => ⟨h1 t ht, hd t ht⟩) fun m m' ⟨k, n⟩ e g => by
        rw [c9, num, disk w (by omega)] at g; have eb : BLK = 20054016 := rfl
        exact ⟨k.keep small fun i hi => e i (by unfold Stay at hi; omega), (n8_congr fun j hj => e _ (by unfold CEL; omega)).trans n, g⟩
      refine after_mono (nxt_st (f := 7) (a := bLK x + 32) (n := 4) (Q := fun m => (Ques r q m) ∧ (n8 m (CEL + 168) = w) ∧ (∀ (i : Nat), i < 512 → m (BLK + i) = (D w).getD i 0)) (by decide) (.inr (by simp only [bLK]; decide)) h2) fun t h => ?_
      obtain ⟨m, ⟨k, n, bl⟩, v, e, nx, g⟩ := h
      have ea : (bLK x + 32).toNat = 20054048 := by simp only [bLK]; decide
      rw [ea] at g; simp only [UInt64.reduceToNat, Nat.reduceAdd] at v e nx g
      refine .inr (.inl ⟨w, fun y => .more y (by rw [hq]; exact asks) w1, w2, by omega, b0, by omega, v, k.keep small fun i hi => e i (by unfold Stay at hi; omega) (by unfold Stay at hi; unfold CEL; omega), (n8_congr fun j hj => e _ (by unfold CEL; omega) (by omega)).trans n, fun i hi => (e _ (by unfold BLK; omega) (by unfold BLK CEL; omega)).trans (bl i hi), fun i hi => ?_⟩)
      rw [nx, slice_look _ _ _ (by omega), g i hi, show 20054048 + i = BLK + (32 + i) by unfold BLK; omega]; exact bl (32 + i) (by omega)
  · rw [k0 _ _ e, if_pos (by decide)]; exact after_mono (bad_phase 4) fun t h => .inl ⟨h, .inl none'⟩
  · have e' := e
    have ol : (Fat.m q).length = 6 + 4 * l.length := by rw [e]; simp only [List.length_cons, List.length_append, Fat.flat_be4]; simp [Fat.be4]; omega
    have b : (b4 x 514).toNat = size := b4_be (n := 2) (l := l.flatMap Fat.be4) rfl sz (by omega) fun i hi => by
      have h := H.seen (2 + i) (by omega) (by omega); rw [e, hx, ← Nat.add_assoc] at h; rw [h, show 2 + i = i + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
    have fz : ((l.flatMap fun s => (List.range' s per).flatMap D).take size).length = size := by
      rw [List.length_take, whole_len hD, len]; exact Nat.min_eq_left (much_holds p0 size)
    have ne : read ≠ [] := fun r0 => by have := e.symm.trans (fst0 r0); injection this with h _; exact absurd h (by decide)
    rw [k0 _ _ e, if_neg (by decide), if_neg (by decide)]; split
    · rename_i z0; have z1 : size = 0 := b.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 z0))
      exact after_mono (bad_phase 23) fun t h => .inl ⟨h, .inr (.inl ⟨_, fl, .inl (by omega)⟩)⟩
    rename_i z0; have z1 : size ≠ 0 := fun z => z0 (beq_iff_eq.2 (UInt64.toNat_inj.1 (b.trans z)))
    split
    · rename_i big; rw [UInt64.lt_iff_toNat_lt, b] at big; simp only [UInt64.reduceToNat] at big
      exact after_mono (bad_phase 5) fun t h => .inl ⟨h, .inr (.inl ⟨_, fl, .inr (by omega)⟩)⟩
    · rename_i big; rw [UInt64.lt_iff_toNat_lt, b] at big; simp only [UInt64.reduceToNat] at big
      have h0 : After (empty x []) s (fun t => Looked s.mem t.mem) := looked (after_nil fun _ _ => rfl)
      refine after_mono (nxt_st (f := 9) (a := oUT x) (n := g x 1) (Q := Looked s.mem) (by omega) (.inr (by simp only [oUT, UInt64.reduceToNat]; unfold CEL; omega)) h0) fun t h => ?_
      obtain ⟨m9, k9, v, e, nx, g⟩ := h; simp only [oUT, UInt64.reduceToNat] at v e nx g; rw [c1] at e nx g
      refine .inr (.inr ⟨⟨_, fl, by omega, by omega⟩, ne, v, H.ques.rest.keep fun i hi => (e i (by unfold Stay at hi; omega) (by unfold Stay at hi; unfold CEL; omega)).trans (k9 i (by unfold Stay at hi; omega)), by rw [nx]; simp [slice], by rw [e']; rfl, fun i hi => ?_⟩)
      rw [nx, slice_look _ _ _ (by omega), g i hi, k9 _ (by have := H.much; omega)]; exact H.out i hi
theorem digits' {t u y z h A B C F : Nat} (h0 : t < 256) (h1 : u < 256) (h2 : y < 256) (h3 : z < 256) (a0 : A < 256) (a1 : B < 256) (a2 : C < 256) (a3 : F < 256) (e : t + 256 * u + 65536 * y + 16777216 * z + 4294967296 * h = A + B * 256 + C * 65536 + F * 16777216) : (t = A) ∧ (u = B) ∧ (y = C) ∧ (z = F) := by omega
theorem rd8 (l : List UInt8) (i : Nat) : Fat.le l i 4 = (l.getD i 0).toNat + 256 * (l.getD (i + 1) 0).toNat + 65536 * (l.getD (i + 2) 0).toNat + 16777216 * (l.getD (i + 3) 0).toNat := by
  simp only [Fat.le, Nat.add_assoc, Nat.reduceAdd]; omega
/-- **state 7**: the sector stands behind the question, and `fat` is asked again; or it was the first sector, and the volume is larger than its partition: then the prompt is back -/
theorem more_round (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (ha : a.length = 11) {w : Nat} (hw : w < 4294967296) (few : 12 + 516 * read.length ≤ 1000000) (H : Wanted r D (Fat.ask D [a] read) w s) :
    After (m s.next) s (fun t => ((phase t = 3) ∧ (n8 r (CEL + 176) < Fat.total D)) ∨ ((w = 0 → Fat.total D ≤ n8 r (CEL + 176)) ∧ (Asked' r (Fat.ask D [a] (read ++ [w])) t))) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have ql := ask_len hD ha read; have ql' := ask_len hD ha (read ++ [w])
  have c20 : (g s.next 20).toNat = (Fat.ask D [a] read).length := (c 20 (by decide)).trans H.ques.long
  have c21 : (g s.next 21).toNat = w := (c 21 (by decide)).trans H.num
  have eq : Fat.ask D [a] (read ++ [w]) = Fat.ask D [a] read ++ (Fat.be4 w ++ D w) := by unfold Fat.ask; simp
  have c22 : (g s.next 22).toNat = n8 r (CEL + 176) := (c 22 (by decide)).trans (show n8 s.mem (CEL + 176) = _ from n8_congr fun j hj => H.ques.rest _ (by unfold Stay CEL; omega))
  have ts : w = 0 → (l4 s.next 512).toNat = Fat.total D := fun w0 => by
    have r : ∀ (k : UInt64), k.toNat < 4 → (rd s.next (512 + k)).toNat = ((D 0).getD (32 + k.toNat) 0).toNat := fun k hk => by
      rw [← w0, ← H.size _ hk]; unfold rd look; rw [UInt8.toNat_toUInt64, UInt64.toNat_add]; congr 2; simp only [UInt64.reduceToNat]; omega
    have r0 : (rd s.next 512).toNat = _ := r 0 (by decide); have r1 : (rd s.next (512 + 1)).toNat = _ := r 1 (by decide); have r2 : (rd s.next (512 + 2)).toNat = _ := r 2 (by decide); have r3 : (rd s.next (512 + 3)).toNat = _ := r 3 (by decide)
    have q0 := (rd8 (D 0) 32); have t0 := ((D 0).getD 32 0).toNat_lt; have t1 := ((D 0).getD 33 0).toNat_lt; have t2 := ((D 0).getD 34 0).toNat_lt; have t3 := ((D 0).getD 35 0).toNat_lt
    simp only [UInt64.reduceToNat, Nat.reduceAdd] at r0 r1 r2 r3
    show _ = Fat.le (D 0) 32 4
    rw [q0]; simp only [Nat.reduceAdd]; unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, r0, r1, r2, r3]; omega
  rw [m_7 ((c 4 (by decide)).trans H.phase)]; unfold more; dsimp only; split
  · rename_i big; rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, c22] at big
    have w0 : w = 0 := c21.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 big.1))
    rw [ts w0] at big; exact after_mono (bad_phase 4) fun t h => .inl ⟨h, big.2⟩
  rename_i big; rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, c22] at big
  have fits : w = 0 → Fat.total D ≤ n8 r (CEL + 176) := fun w0 => by
    rw [ts w0] at big; exact Nat.le_of_not_lt fun h => big ⟨beq_iff_eq.2 (UInt64.toNat_inj.1 (c21.trans w0)), h⟩
  refine after_mono (Q := Asked' r (Fat.ask D [a] (read ++ [w]))) ?_ fun t h => .inr ⟨fits, h⟩
  clear big fits ts c22
  rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, c20]; simp only [UInt64.reduceToNat]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil] at ql'
  generalize Fat.ask D [a] (read ++ [w]) = q' at *; generalize Fat.ask D [a] read = q at *; subst eq
  generalize s.next = x at *; generalize g x 20 = n at *
  have a1 : (aSK x + n).toNat = 20971520 + q.length := by rw [UInt64.toNat_add, c20]; simp only [aSK, UInt64.reduceToNat]; omega
  have a2 : (aSK x + n + 4).toNat = 20971520 + q.length + 4 := by rw [UInt64.toNat_add, a1]; simp only [UInt64.reduceToNat]; omega
  have rv : (rev4 x (g x 21)).toNat = w / 16777216 % 256 + w / 65536 % 256 * 256 + w / 256 % 256 * 65536 + w % 256 * 16777216 := by
    unfold rev4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, c21]; omega
  let W : Mem → Prop := fun m => (Kept' r m) ∧ (∀ (i : Nat), i < q.length → m (ASK + i) = q.getD i 0) ∧ (∀ (i : Nat), i < 512 → m (BLK + i) = (D w).getD i 0)
  have h0 : After [] s (fun t => W t.mem) := after_nil ⟨H.ques.rest, H.ques.bytes, H.block⟩
  have h1 := pk_st (x := x) (a := aSK x + n) (v := rev4 x (g x 21)) (Q := W) (R := fun m => (W m) ∧ (∀ (i : Nat), i < 4 → m (ASK + q.length + i) = (Fat.be4 w).getD i 0)) h0 fun m m' ⟨k, b, c⟩ e v => by
    rw [a1, Nat.mod_eq_of_lt (by omega)] at e v; rw [rv] at v
    refine ⟨⟨k.keep fun i hi => e i (by unfold Stay at hi; omega), fun i hi => (e _ (by unfold ASK; omega)).trans (b i hi), fun i hi => (e _ (by unfold BLK; omega)).trans (c i hi)⟩, fun i hi => ?_⟩
    have ea : ASK + q.length = 20971520 + q.length := rfl
    rw [ea]; unfold n8 at v
    obtain ⟨b0, b1, b2, b3⟩ := digits' (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) v
    have j : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases j with rfl | rfl | rfl | rfl <;> simp only [Fat.be4, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] <;> apply UInt8.toNat_inj.1 <;> rw [UInt8.toNat_ofNat'] <;> assumption
  have h2 := cp_st (x := x) (a := bLK x) (b := aSK x + n + 4) (n := 512) (Q := fun m => (W m) ∧ (∀ (i : Nat), i < 4 → m (ASK + q.length + i) = (Fat.be4 w).getD i 0)) (R := fun m => (Kept' r m) ∧ (∀ (i : Nat), i < (q ++ (Fat.be4 w ++ D w)).length → m (ASK + i) = (q ++ (Fat.be4 w ++ D w)).getD i 0)) h1 fun m m' ⟨⟨k, b, c⟩, b4⟩ e g => by
    rw [a2, Nat.mod_eq_of_lt (show 20971520 + q.length + 4 < 4294967296 by omega)] at e g; simp only [bLK, UInt64.reduceToNat, Nat.reduceMod] at e g
    refine ⟨k.keep fun i hi => e i (by unfold Stay at hi; omega), fun i hi => ?_⟩
    have l4 : (Fat.be4 w).length = 4 := rfl
    rw [List.length_append, List.length_append, l4, hD] at hi
    have ea : ASK = 20971520 := rfl
    rcases Nat.lt_or_ge i q.length with h | h
    · rw [e _ (by omega), b i h]; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left h]
    · rcases Nat.lt_or_ge i (q.length + 4) with h' | h'
      · have := b4 (i - q.length) (by omega); rw [e _ (by omega), show ASK + i = ASK + q.length + (i - q.length) by omega, this]
        simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right h, List.getElem?_append_left (by omega)]
      · have := g (i - q.length - 4) (by omega); rw [show 20971520 + q.length + 4 + (i - q.length - 4) = ASK + i by omega] at this
        rw [this]; refine (c _ (by omega)).trans ?_; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right h, List.getElem?_append_right (by omega), l4]
  refine ask_st (n := n + 516) (by rw [UInt64.toNat_add, c20, List.length_append, List.length_append, hD]; simp only [UInt64.reduceToNat, Fat.be4, List.length_cons, List.length_nil]; omega) (by rw [List.length_append, List.length_append, hD]; simp only [Fat.be4, List.length_cons, List.length_nil]; omega) h2
/-- **state 17**: the rights are given, and the file is asked for; or the prompt is back -/
theorem grant_round (G : Good E Z L D0 d s) (f : phase s = 17) (ha : a.length = 11) (hq : ∀ (i : Nat), i < 12 → s.mem (ASK + i) = (1 :: a).getD i 0) :
    After (m s.next) s (fun t => (phase t = 3) ∨ (Asked' (given s.mem) (Fat.ask D [a] []) t)) := by
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have e : Fat.ask D [a] [] = 1 :: a := by simp [Fat.ask]
  rw [m_17 (c4.trans f)]; unfold grant; split; split
  · refine after_mono (ask_st (n := 12) (q := Fat.ask D [a] []) (r := given s.mem) (by rw [e]; simp [ha]) (by rw [e]; simp [ha]) ?_) fun t h => .inr h
    have h0 : After [] s (fun t => ((∀ (i : Nat), t.mem i = s.mem i)) ∧ (∀ (i : Nat), i < 12 → t.mem (ASK + i) = (1 :: a).getD i 0)) := after_nil ⟨fun _ => rfl, hq⟩
    rw [e, List.length_cons, ha]
    have h1 := cp_st (x := s.next) (a := nEW s.next) (b := pRC s.next 0 + 1024) (n := 272) (Q := fun m => (∀ (i : Nat), m i = s.mem i) ∧ (∀ (i : Nat), i < 12 → m (ASK + i) = (1 :: a).getD i 0)) (R := fun m => (∀ (i : Nat), (i < 0x1330510 ∨ 0x1330518 ≤ i) → m i = given s.mem i) ∧ (∀ (i : Nat), i < 12 → m (ASK + i) = (1 :: a).getD i 0)) h0 fun m m' ⟨k, b⟩ e g => by
      have eb : (pRC s.next 0 + 1024).toNat % 4294967296 = 20120576 := rfl
      have ea : (nEW s.next).toNat % 4294967296 = 0x1338000 := rfl
      rw [ea, eb] at g; rw [eb] at e; simp only [UInt64.reduceToNat, Nat.reduceMod] at e g
      refine ⟨fun i hi => ?_, fun i hi => (e _ (by unfold ASK; omega)).trans (b i hi)⟩
      by_cases c : (0x1330400 ≤ i) ∧ (i < 0x1330510)
      · have := g (i - 0x1330400) (by omega); rw [show 20120576 + (i - 0x1330400) = i by omega] at this
        rw [this]; unfold given; rw [if_pos c]; exact k _
      · rw [e i (by omega), given_off _ _ (by omega)]; exact k i
    have c28 : (g s.next 28).toNat = n8 s.mem (CEL + 224) := cell G 28 (by decide)
    exact pk_st (Q := fun m => (∀ (i : Nat), (i < 0x1330510 ∨ 0x1330518 ≤ i) → m i = given s.mem i) ∧ (∀ (i : Nat), i < 12 → m (ASK + i) = (1 :: a).getD i 0)) (R := fun m => (Kept' (given s.mem) m) ∧ (∀ (i : Nat), i < 12 → m (ASK + i) = (1 :: a).getD i 0)) h1 fun m m' ⟨k, b⟩ e g => by
      have eb : (pRC s.next 0 + 1296).toNat % 4294967296 = 0x1330510 := rfl
      rw [eb] at e g
      refine ⟨fun i _ => ?_, fun i hi => (e _ (by unfold ASK; omega)).trans (b i hi)⟩
      by_cases c : (0x1330510 ≤ i) ∧ (i < 0x1330518)
      · have := n8_eq (g.trans c28) (i - 0x1330510) (by omega); rw [show 0x1330510 + (i - 0x1330510) = i by omega] at this
        rw [this]; unfold given; rw [if_neg (by omega), if_pos c]; rfl
      · rw [e i (by omega)]; exact k i (by omega)
  · unfold prompt; exact after_mono (nxt_st (Q := fun _ => True) (by decide) (.inl rfl) (yes _ s)) fun t ⟨_, _, v, _⟩ => .inl v
  · exact after_mono (bad_phase 7) fun t h => .inl h
end
end Sys
