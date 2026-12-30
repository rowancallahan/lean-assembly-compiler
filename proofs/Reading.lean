-- SPDX-License-Identifier: GPL-2.0-only
import Paint
import Tree
/-! # `drive` reads the disk. What it does as a function: which sectors it reads and keeps, how much work that is, and where it gives up -/
namespace Base
open Volumes (Volume)
/-- what the start found: the volumes; of those with a number the device, and the first sector behind the tables -/
structure Machine where
  vols : List Volume
  dev : Nat → UInt64
  ends : Nat → UInt64
/-- the kept sectors of this command: 4096 places, in each the volume and the sector that lie there, or nothing of use -/
abbrev Cache := Nat → Option (UInt64 × UInt64)
def Cache.put (C : Cache) (i : Nat) (x : Option (UInt64 × UInt64)) : Cache := fun j => if j = i then x else C j
/-- the four bytes behind the first one, the high one first -/
def num (l : List UInt8) : UInt64 := (l.getD 1 0).toUInt64 * 16777216 + (l.getD 2 0).toUInt64 * 65536 + (l.getD 3 0).toUInt64 * 256 + (l.getD 4 0).toUInt64
/-- an answer of `fat` or `dir` that says something: 1 and a sector, or 2 and what was asked for -/
def proper (l : List UInt8) : Bool := l.length ≠ 0 ∧ (l.getD 0 0 = 2 ∨ l.getD 0 0 = 1 ∧ l.length = 5)
section
variable (O : Outside) (M : Machine) (lim : UInt64) (v : Nat)
/-- what program `p` answers: `fat` (8) or `dir` (10) -/
def says (p : UInt64) (q : List UInt8) : List UInt8 := if p = 8 then Fat.m q else Dir.m q
def sector (s : UInt64) : List UInt8 := (M.vols.getD v ⟨fun _ => [], false, 0, 0⟩).sector s.toNat
/-- Program `p` on the question `q`, again and again, each time with the sector that it wants. `k`: rounds so far, `t`: sectors of the table so far, `c`: the work so far. The answer, the work, the kept sectors. -/
def rounds (p : UInt64) : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Cache → Option (List UInt8) × UInt64 × Cache
  | 0, _, _, _, c, C => (none, c, C)
  | f + 1, q, k, t, c, C =>
    if lim < c ∨ 1048576 < q.length then (none, c, C) else
    let l := says p q
    if proper l = false then (none, c + k * k + 90 * t * k, C) else
      if l.getD 0 0 = 2 then (some l, c + k * k + 90 * t * k, C) else
      let s := num l
      let q' := q ++ Fat.be4 s.toNat ++ sector M v s
      let t' := if s < M.ends v then t + 1 else t
      if C (s.toNat % 4096) = some (UInt64.ofNat v, s) then rounds p f q' (k + 1) t' (c + k * k + 90 * t * k) C
      else if (O.fetch (low (M.dev v)) (low s) 512).isSome then rounds p f q' (k + 1) t' (c + k * k + 90 * t * k + 100000) (C.put (s.toNat % 4096) (some (UInt64.ofNat v, s)))
      else (none, c + k * k + 90 * t * k + 100000000, C.put (s.toNat % 4096) none)
end
/-! ## The memory for it -/
def HED : Nat := 0x1312000
def MAP : Nat := 0x1314000
def QUE : Nat := 0x1600000
def CACHE : Nat := 0x1C00000
/-- the heads of the volumes, as `path` gets them -/
def heads (vs : List Volume) : List UInt8 := vs.length.toUInt8 :: (vs.take 254).flatMap Path.info
/-- what the start left, and no command changes: the picture so far, the heads and the devices -/
structure Fixed (L : Look) (M : Machine) (d : List (Nat × Nat × List UInt8)) (w : Mem) (c : Cells) : Prop where
  pic : Kept' L d w c
  long : (c 31).toNat = 1 + 15 * min 254 M.vols.length
  head : slice w HED (heads M.vols).length = heads M.vols
  map : ∀ k < min 254 M.vols.length, slice w (MAP + 16 * k) 16 = word (M.dev k) ++ word (M.ends k)
/-- the places and cells that no command changes -/
def Quiet (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop := (∀ i, HED ≤ i ∧ i < SEC ∨ FONT ≤ i ∧ i < EV → w' i = w i) ∧ ∀ i ∈ [5, 6, 7, 9, 31, 33, 34, 36, 37], c' i = c i
theorem Quiet.trans {a b c d e f} (h : Quiet a b c d) (h' : Quiet c d e f) : Quiet a b e f := ⟨fun i hi => (h'.1 i hi).trans (h.1 i hi), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem heads_len (vs : List Volume) (h : ∀ D ∈ vs, Path.Sound D) : (heads vs).length = 1 + 15 * min 254 vs.length := by unfold heads; rw [List.length_cons, Path.sizes_len vs h]; omega
theorem Kept'.stay {L d w c w' c'} (K : L.Ok) (P : Kept' L d w c) (Q : Quiet w c w' c') : Kept' L d w' c' := by
  have g := K.grid
  have so : slice w' OLD (L.r.toNat * L.row) = slice w OLD (L.r.toNat * L.row) := slice_congr fun i i1 i2 => Q.1 i (.inr (by simp only [FONT, OLD, EV] at *; omega))
  refine ⟨P.looks.stay K.small (Q.2 5 (by decide)) (Q.2 6 (by decide)) (Q.2 33 (by decide)) (Q.2 34 (by decide)) (Q.2 36 (by decide)) fun i i1 i2 => Q.1 i (.inr (by simp only [FONT, OLD, EV] at *; omega)), ?_, P.around⟩
  rw [so, Q.2 37 (by decide)]; exact P.below
theorem Fixed.stay {L M d w c w' c'} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (F : Fixed L M d w c) (Q : Quiet w c w' c') : Fixed L M d w' c' := by
  refine ⟨F.pic.stay K Q, by rw [Q.2 31 (by decide)]; exact F.long, ?_, fun k hk => ?_⟩
  · rw [slice_congr (w := w) fun i i1 i2 => Q.1 i (.inl (by simp only [HED, SEC] at *; omega))]; exact F.head
  · rw [slice_congr (w := w) fun i i1 i2 => Q.1 i (.inl (by simp only [HED, MAP, SEC] at *; omega))]; exact F.map k hk
/-- place `j` of the kept sectors has the marks `a` and `b` -/
def Mark (w : Mem) (j : Nat) (a b : UInt64) : Prop := slice w (CACHE + 1024 * j) 8 = word a ∧ slice w (CACHE + 1024 * j + 8) 8 = word b
/-- the memory holds the kept sectors `C` of command `cmd`, and all other marks are older -/
def Rel (M : Machine) (cmd : UInt64) (C : Cache) (w : Mem) : Prop := ∀ j < 4096, ∃ a b, Mark w j a b ∧ a.toNat < cmd.toNat * 256 + 256 ∧
  match C j with
  | some (v, s) => v.toNat < 254 ∧ a.toNat = cmd.toNat * 256 + v.toNat ∧ b = s ∧ slice w (CACHE + 1024 * j + 16) 512 = sector M v.toNat s
  | none => a.toNat < cmd.toNat * 256
theorem word_inj {a b : UInt64} (h : word a = word b) : a = b := UInt64.toNat_inj.1 (by rw [← word_nat, h, word_nat])
/-- for the next command all of them are old -/
theorem Rel.old {M cmd C w} (h : Rel M cmd C w) (hc : cmd.toNat < 2 ^ 55) : Rel M (cmd + 1) (fun _ => none) w := fun j hj => by
  obtain ⟨a, b, m, h1, _⟩ := h j hj
  have : (cmd + 1).toNat = cmd.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨a, b, m, by omega, by dsimp only; omega⟩
theorem Rel.stay {M cmd C w w'} (h : Rel M cmd C w) (e : ∀ i, CACHE ≤ i → i < CACHE + 4194304 → w' i = w i) : Rel M cmd C w' := fun j hj => by
  have s : ∀ k n, k + n ≤ 1024 → slice w' (CACHE + 1024 * j + k) n = slice w (CACHE + 1024 * j + k) n := fun k n hk => slice_congr fun i i1 i2 => e i (by omega) (by omega)
  obtain ⟨a, b, ⟨m1, m2⟩, h1, h2⟩ := h j hj
  refine ⟨a, b, ⟨(s 0 8 (by decide)).trans m1, (s 8 8 (by decide)).trans m2⟩, h1, ?_⟩
  rw [s 16 512 (by decide)]; exact h2
/-- **the disks answer the same each time**, if they answer: `n` sectors of 512 bytes from `s` on, of a volume that is opened. An answer has as many bytes as were wanted -/
structure Steady (O : Outside) (M : Machine) : Prop where
  few : M.vols.length ≤ 255
  sound : ∀ D ∈ M.vols, Path.Sound D
  long : ∀ d s n l, O.fetch d s n = some l → l.length = n
  there : ∀ v < min 254 M.vols.length, ∀ D, M.vols[v]? = some D → Volumes.refused D = none → low (M.dev v) < O.devs
  same : ∀ v < min 254 M.vols.length, ∀ D, M.vols[v]? = some D → Volumes.refused D = none → ∀ s n l, O.fetch (low (M.dev v)) s (n * 512) = some l → l = (List.range' s n).flatMap D.sector
/-- while the disk is read for command `cmd`, on volume `v`; `st`: the state of `step`; `C`: the kept sectors -/
structure Reads (L : Look) (M : Machine) (d : List (Nat × Nat × List UInt8)) (st : List UInt8) (cmd lim : UInt64) (v : Nat) (C : Cache) (w : Mem) (c : Cells) : Prop where
  fixed : Fixed L M d w c
  long : (c 7).toNat = st.length
  room : st.length ≤ 1048576
  state : slice w ST st.length = st
  nine : c 9 = cmd
  most : c 11 = lim
  vol : c 16 = UInt64.ofNat v
  dev : c 25 = M.dev v
  ends : c 24 = M.ends v
  rel : Rel M cmd C w
/-- the cells that stay as they are while sectors are read; `drive` may look at them at any time -/
def calm : List Nat := [5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 41]
/-- what the rounds change: the input, the output, the question, a sector, the kept sectors, and cells that are neither in `calm` nor 18 -/
def Within (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop := (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → i < CACHE → w' i = w i) ∧ ∀ i ∈ 18 :: calm, c' i = c i
theorem Within.trans {a b c d e f} (h : Within a b c d) (h' : Within c d e f) : Within a b e f := ⟨fun i h1 h2 h3 h4 h5 => (h'.1 i h1 h2 h3 h4 h5).trans (h.1 i h1 h2 h3 h4 h5), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem Within.refl (w c) : Within w c w c := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Within.quiet {w c w' c'} (h : Within w c w' c') : Quiet w c w' c' :=
  ⟨fun i hi => h.1 i (by simp only [HED, FONT] at hi; omega) (by simp only [HED, FONT, CELLS] at *; omega) (by simp only [HED, FONT, SEC] at *; omega) (by simp only [SEC, EV, QUE] at *; omega) (by simp only [SEC, EV, CACHE] at *; omega), fun i hi => h.2 i (by revert i; decide)⟩
theorem Reads.stay {L M d st cmd lim v C C' w c w' c'} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (h : Reads L M d st cmd lim v C w c) (W : Within w c w' c') (r : Rel M cmd C' w') : Reads L M d st cmd lim v C' w' c' := by
  have q := W.quiet; have hr := h.room
  refine ⟨h.fixed.stay K hv q, by rw [W.2 7 (by decide)]; exact h.long, h.room, ?_, by rw [W.2 9 (by decide)]; exact h.nine, by rw [W.2 11 (by decide)]; exact h.most, by rw [W.2 16 (by decide)]; exact h.vol, by rw [W.2 25 (by decide)]; exact h.dev, by rw [W.2 24 (by decide)]; exact h.ends, r⟩
  rw [slice_congr (w := w) fun i i1 i2 => q.1 i (.inr (by simp only [ST, FONT, EV] at *; omega))]; exact h.state
/-- those of them that `drive` looks at when it is in the middle of a round -/
def eyes : List Nat := [5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 41]
theorem eyes_calm : ∀ i ∈ eyes, i ∈ calm := by decide
/-- `drive` was started with the cells `c`, or ones that are the same where it matters -/
def Sees (x : List UInt8) (c : Cells) : Prop := ∀ i : UInt64, i.toNat ∈ eyes → Drive.g x i = c i.toNat
theorem sees (c c' : Cells) (v : List UInt8) (h : ∀ i ∈ calm, c' i = c i) : Sees (seen c v) c' := fun i hi => by
  rw [g_seen _ _ _ (by have : ∀ j ∈ eyes, j < 48 := (by decide); exact this _ hi), h _ (eyes_calm _ hi)]
/-- the memory at one place, from what is known of pieces -/
theorem Kept.at {w w' : Mem} {e : Nat} (h : Kept e w w') (i : Nat) (h1 : e ≤ i) (h2 : i < CELLS ∨ CELLS + 384 ≤ i) : w' i = w i := by
  have := congrArg (fun l => l.getD 0 0) (h i 1 h1 (by omega)); simpa [slice] using this
/-! ## One question -/
theorem m_got (c : Cells) (v : List UInt8) (h : c 4 = 12) : Drive.m (seen c v) = Drive.got (seen c v) [] := by phase h
theorem m_sect (c : Cells) (v : List UInt8) (h : c 4 = 13) : Drive.m (seen c v) = Drive.sect (seen c v) [] := by phase h
theorem m_sent (c : Cells) (v : List UInt8) (h : c 4 = 21) : Drive.m (seen c v) = Drive.sent (seen c v) [] := by phase h
/-- the question has been asked, and answered with `r` -/
structure Asked (r : Option (List UInt8)) (q : List UInt8) (p k t c' : UInt64) (w : Mem) (c : Cells) : Prop where
  phase : c 4 = 12
  bad : r = none → c 0 = 1
  good : ∀ l, r = some l → c 0 = 0 ∧ (c 1).toNat = l.length ∧ slice w OUT l.length = l ∧ l.length ≤ 2097152
  work : c 10 = c'
  long : (c 20).toNat = q.length
  rounds : c 21 = k
  tables : c 22 = t
  prog : c 23 = p
  que : slice w QUE q.length = q
theorem ask_ok {O n s c x out q} (R : Ours O) (p k t ca : UInt64) (hp : low p ≠ 15) (hp' : low p < MANY) (H : Holds s.mem c) (S : Sees x c) (hq : slice s.mem QUE q.length = q) (hl : q.length < 2097152) (hr : Comes O n s (Drive.ask x p (UInt64.ofNat q.length) k t ca []) out) :
    if c 11 < ca ∨ 1048576 < q.length then Comes O n s (Drive.fail x ca []) out else
      ∃ m < n, ∃ s1 c1, Goes O m out s1 c1 (slice s1.mem OUT 8) ∧ s1.drawn = s.drawn ∧ Asked (O.program (low p) q) q p (k + 1) t (ca + k * k + 90 * t * k) s1.mem c1 ∧ (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i) ∧
        (∀ i, i ∉ [0, 1, 4, 10, 20, 21, 22, 23] → c1 i = c i) := by
  have nq : (UInt64.ofNat q.length).toNat = q.length := by simp; omega
  unfold Drive.ask at hr; rw [S 11 (by decide), show UInt64.toNat 11 = 11 from rfl] at hr
  by_cases h1 : c 11 < ca
  · rw [if_pos (.inl h1)]; rw [if_pos h1] at hr; exact hr
  rw [if_neg h1] at hr
  by_cases h2 : 1048576 < q.length
  · rw [if_pos (.inr h2)]; rw [if_pos (by rw [lt64, nq]; exact h2)] at hr; exact hr
  rw [if_neg (by rw [lt64, nq]; exact h2)] at hr; rw [if_neg (by rw [not_or]; exact ⟨h1, h2⟩)]
  generalize ca + k * k + 90 * t * k = cb at *
  rw [nxt_app, oUT_eq, qUE_eq, ce_0, ce_b, ce_b, ce_b, ce_b, cp_b, run_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have l0 : low 0 = 0 := rfl
  have lQ : low 0x1600000 = QUE := rfl
  have lq : low (UInt64.ofNat q.length) = q.length := by rw [low_of _ (by omega), nq]
  have fine : allFine O (s.mem, c) [.ce 10 cb, .ce 22 t, .ce 21 (k + 1), .ce 20 (UInt64.ofNat q.length), .ce 23 p, .cp 0x1600000 0 (UInt64.ofNat q.length), .prog p (UInt64.ofNat q.length)] :=
    ⟨⟨by show UInt64.toNat 10 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 22 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 21 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 20 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 23 < 48; decide, trivial⟩, ⟨.inr (by rw [l0, lq]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lQ, l0, lq]; simp only [QUE, size]; omega⟩, ⟨⟨hp, hp'⟩, by show low _ ≤ _; rw [lq]; omega⟩, trivial⟩
  obtain ⟨m, hm, s1, g1, g3, g4⟩ := run_part (d := s.drawn) R _ H fine x 12 0x200000 8 (by decide) (by decide) (.inr (by decide)) (.inr (.inl (by decide))) hr
  generalize hw5 : write (write (write (write (write s.mem (CELLS + 80) (word cb)) (CELLS + 176) (word t)) (CELLS + 168) (word (k + 1))) (CELLS + 160) (word (UInt64.ofNat q.length))) (CELLS + 184) (word p) = w5
  generalize hc5 : set (set (set (set (set c 10 cb) 22 t) 21 (k + 1)) 20 (UInt64.ofNat q.length)) 23 p = c5
  have k5 : ∀ i, i < CELLS ∨ CELLS + 384 ≤ i → w5 i = s.mem i := fun i hi => by
    rw [← hw5, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  have q5 : slice w5 QUE q.length = q := by rw [slice_congr (w := s.mem) fun i i1 _ => k5 i (.inr (by simp only [QUE, CELLS] at *; omega))]; exact hq
  have H5 : Holds w5 c5 := by rw [← hw5, ← hc5]; exact ((((H.set 10 cb).set 22 t).set 21 (k + 1)).set 20 _).set 23 p
  have ef : effect O (s.mem, c) [.ce 10 cb, .ce 22 t, .ce 21 (k + 1), .ce 20 (UInt64.ofNat q.length), .ce 23 p, .cp 0x1600000 0 (UInt64.ofNat q.length), .prog p (UInt64.ofNat q.length)] =
      (after (write w5 0 q) (O.program (low p) q), ran c5 (O.program (low p) q)) := by
    show effect O (write (write (write (write (write s.mem (CELLS + 80) (word cb)) (CELLS + 176) (word t)) (CELLS + 168) (word (k + 1))) (CELLS + 160) (word (UInt64.ofNat q.length))) (CELLS + 184) (word p),
      set (set (set (set (set c 10 cb) 22 t) 21 (k + 1)) 20 (UInt64.ofNat q.length)) 23 p) [.cp 0x1600000 0 (UInt64.ofNat q.length), .prog p (UInt64.ofNat q.length)] = _
    rw [hw5, hc5, act2, Act.on, Act.on, l0, lQ, lq, q5]; dsimp only; rw [show slice (write w5 0 q) 0 q.length = q from slice_write ..]
  rw [ef] at g1 g3; dsimp only at g1 g3
  have sh := R.short (low p) q
  obtain ⟨-, a2, a3⟩ := after_holds (H5.other 0 q (.inr (by simp only [CELLS]; omega))) (O.program (low p) q) sh
  have M : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by rw [g3.at i (by omega) i2, a2.at i i1 i2, write_off _ _ _ _ (by omega), k5 i i2]
  have co : UInt64.toNat 0x200000 = OUT := rfl
  have c8 : UInt64.toNat 8 = 8 := rfl
  rw [co, c8, ← g3 OUT 8 (by decide) (.inl (by decide))] at g1
  generalize O.program (low p) q = r at *
  have rc : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → set (ran c5 r) 4 12 j = c5 j := fun j j0 j1 j4 => by
    rw [set_other _ _ _ _ j4]; cases r <;> (rw [ran, set_other _ _ _ _ j1, set_other _ _ _ _ j0])
  refine ⟨m, hm, s1, _, g1, g4, ⟨set_same .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, M, ?_⟩
  · rintro rfl; rw [set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same]
  · rintro l rfl
    have hl2 := sh l rfl
    refine ⟨by rw [set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same], by rw [set_other _ _ _ _ (by decide), ran, set_same]; simp; omega, ?_⟩
    rw [g3 _ _ (by decide) (.inl (by simp only [OUT, CELLS]; omega))]; exact ⟨a3 l rfl, hl2⟩
  · rw [rc 10 (by decide) (by decide) (by decide), ← hc5]; simp [set]
  · rw [rc 20 (by decide) (by decide) (by decide), ← hc5, set_other _ _ _ _ (by decide), set_same, nq]
  · rw [rc 21 (by decide) (by decide) (by decide), ← hc5, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_same]
  · rw [rc 22 (by decide) (by decide) (by decide), ← hc5]; simp [set]
  · rw [rc 23 (by decide) (by decide) (by decide), ← hc5, set_same]
  · rw [slice_congr (w := s.mem) fun i i1 _ => M i (by simp only [QUE] at i1; omega) (.inr (by simp only [QUE, CELLS] at *; omega))]; exact hq
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rw [rc i hi.1 hi.2.1 hi.2.2.1, ← hc5, set_other _ _ _ _ hi.2.2.2.2.2.2.2, set_other _ _ _ _ hi.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.1]
theorem cac_nat (x : List UInt8) (s : UInt64) : (Drive.cAC x s).toNat = CACHE + 1024 * (s.toNat % 4096) := by
  unfold Drive.cAC; rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, show UInt64.toNat 4096 = 4096 from rfl, show UInt64.toNat 1024 = 1024 from rfl, show UInt64.toNat 0x1C00000 = 29360128 by decide]; simp only [CACHE]; omega
theorem que_app {w : Mem} {q a : List UInt8} {n m : Nat} (hn : n = q.length + m) (h : slice w QUE q.length = q) (h' : slice w (QUE + q.length) m = a) : slice w QUE n = q ++ a := by rw [hn, slice_append, h, h']
/-- the sector `s` goes behind the question -/
theorem more_ok {O n s c x out q} (R : Ours O) (sn ca : UInt64) (hs : sn.toNat < 4294967296) (H : Holds s.mem c) (S : Sees x c) (h24 : Drive.g x 24 = c 24) (h20 : Drive.g x 20 = UInt64.ofNat q.length) (hq : slice s.mem QUE q.length = q) (hl : q.length ≤ 1048576) (dt : List UInt8) (hd : dt.length = 512)
    (hc : slice s.mem (CACHE + 1024 * (sn.toNat % 4096) + 16) 512 = dt) (hr : Comes O n s (Drive.more x sn ca []) out) :
    ∃ m < n, ∃ w', Holds w' c ∧ slice w' QUE (q ++ Fat.be4 sn.toNat ++ dt).length = q ++ Fat.be4 sn.toNat ++ dt ∧ (∀ i, 4194304 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → w' i = s.mem i) ∧
      Comes O m ⟨w', s.drawn⟩ (Drive.ask x (Drive.g x 23) (UInt64.ofNat (q ++ Fat.be4 sn.toNat ++ dt).length) (Drive.g x 21) (if sn < c 24 then Drive.g x 22 + 1 else Drive.g x 22) ca []) out := by
  have nq : (UInt64.ofNat q.length).toNat = q.length := by simp; omega
  have be : ∀ a, (Fat.be4 a).length = 4 := fun _ => rfl
  have nl : (q ++ Fat.be4 sn.toNat ++ dt).length = q.length + 516 := by rw [List.length_append, List.length_append, be, hd]
  have nl' : UInt64.ofNat (q ++ Fat.be4 sn.toNat ++ dt).length = UInt64.ofNat q.length + 516 := UInt64.toNat_inj.1 (by rw [nl, UInt64.toNat_add, nq]; simp)
  unfold Drive.more at hr; dsimp only at hr
  rw [h20, h24, ask_app, qUE_eq, pk_0, cp_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have p1 : (0x1600000 + UInt64.ofNat q.length).toNat = QUE + q.length := by rw [UInt64.toNat_add, nq, show UInt64.toNat 0x1600000 = 23068672 by decide]; simp only [QUE]; omega
  have p2 : (0x1600000 + UInt64.ofNat q.length + 4).toNat = QUE + q.length + 4 := by rw [UInt64.toNat_add, p1, show UInt64.toNat 4 = 4 from rfl]; simp only [QUE]; omega
  have p3 : (Drive.cAC x sn + 16).toNat = CACHE + 1024 * (sn.toNat % 4096) + 16 := by rw [UInt64.toNat_add, cac_nat, show UInt64.toNat 16 = 16 from rfl]; simp only [CACHE]; omega
  have l1 : low (0x1600000 + UInt64.ofNat q.length) = QUE + q.length := by rw [low_of _ (by rw [p1]; simp only [QUE]; omega), p1]
  have l2 : low (0x1600000 + UInt64.ofNat q.length + 4) = QUE + q.length + 4 := by rw [low_of _ (by rw [p2]; simp only [QUE]; omega), p2]
  have l3 : low (Drive.cAC x sn + 16) = CACHE + 1024 * (sn.toNat % 4096) + 16 := by rw [low_of _ (by rw [p3]; simp only [CACHE]; omega), p3]
  have l4 : low 512 = 512 := rfl
  have fine : allFine O (s.mem, c) [.pk (0x1600000 + UInt64.ofNat q.length) (Drive.rev x sn), .cp (Drive.cAC x sn + 16) (0x1600000 + UInt64.ofNat q.length + 4) 512] :=
    ⟨⟨.inl (by rw [l1]; simp only [CELLS, QUE]; omega), by show low _ + 8 ≤ _; rw [l1]; simp only [QUE, size]; omega⟩, ⟨.inl (by rw [l2]; simp only [CELLS, QUE]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [l2, l3, l4]; simp only [QUE, CACHE, size]; omega⟩, trivial⟩
  obtain ⟨h1, m, hm, hr⟩ := run_more (d := s.drawn) R.short _ _ H fine hr
  obtain ⟨tl, t1, t2⟩ := rev_size x sn hs
  have wl : (word (Drive.rev x sn)).length = 8 := word_len _
  have sc : slice (write s.mem (QUE + q.length) (word (Drive.rev x sn))) (CACHE + 1024 * (sn.toNat % 4096) + 16) 512 = dt := by rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CACHE, QUE]; omega)), hc]
  have ef : effect O (s.mem, c) [.pk (0x1600000 + UInt64.ofNat q.length) (Drive.rev x sn), .cp (Drive.cAC x sn + 16) (0x1600000 + UInt64.ofNat q.length + 4) 512] = (write (write s.mem (QUE + q.length) (word (Drive.rev x sn))) (QUE + q.length + 4) dt, c) := by
    rw [act2, Act.on, Act.on, l1, l2, l3, l4]; dsimp only; rw [sc]
  rw [ef] at h1 hr; dsimp only at h1 hr
  refine ⟨m, hm, _, h1, ?_, fun i i1 i2 => by rw [write_off _ _ _ _ (by rw [hd]; omega), write_off _ _ _ _ (by rw [wl]; omega)], by rw [nl']; exact hr⟩
  rw [nl, List.append_assoc]; refine que_app rfl ?_ ?_
  · rw [slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega)), hq]
  · have e1 : slice (write (write s.mem (QUE + q.length) (word (Drive.rev x sn))) (QUE + q.length + 4) dt) (QUE + q.length) 4 = Fat.be4 sn.toNat := by
      rw [slice_other _ _ _ _ _ (.inl (by omega))]
      have := slice_part s.mem (QUE + q.length) 0 4 (word (Drive.rev x sn)) (by rw [wl]; decide)
      rw [Nat.add_zero, List.drop_zero, t1] at this; rw [t1, this]; rfl
    have e2 : slice (write (write s.mem (QUE + q.length) (word (Drive.rev x sn))) (QUE + q.length + 4) dt) (QUE + q.length + 4) 512 = dt := by have := slice_write (write s.mem (QUE + q.length) (word (Drive.rev x sn))) (QUE + q.length + 4) dt; rw [hd] at this; exact this
    rw [show 516 = 4 + 512 from rfl, slice_append, e1, e2]
/-- two numbers in the view -/
theorem g_view (c : Cells) (a b : UInt64) (u : List UInt8) : Drive.g (seen c (word a ++ word b ++ u)) 48 = a ∧ Drive.g (seen c (word a ++ word b ++ u)) 49 = b := by
  have key : ∀ (w : UInt64) (i : UInt64) (e : Nat), (8 * i).toNat = 384 + e → e ≤ 8 → (∀ j < 8, (word a ++ word b ++ u).getD (e + j) 0 = (word w).getD j 0) → Drive.g (seen c (word a ++ word b ++ u)) i = w := by
    intro w i e he hb hj
    have p : ∀ q : UInt64, ∀ j < 8, q.toNat = 384 + (e + j) → (rd (seen c (word a ++ word b ++ u)) q).toNat = ((word w).getD j 0).toNat := fun q j h1 h2 => by rw [rd_view c _ q (e + j) h2, hj j h1]; simp
    have a1 : ∀ k : UInt64, k.toNat < 8 → (8 * i + k).toNat = 384 + (e + k.toNat) := fun k hk => by rw [UInt64.toNat_add, he]; omega
    have a2 : ∀ m k : UInt64, m.toNat + k.toNat < 8 → (8 * i + m + k).toNat = 384 + (e + (m.toNat + k.toNat)) := fun m k hk => by rw [UInt64.toNat_add, a1 m (by omega)]; omega
    apply UInt64.toNat_inj.1
    unfold Drive.g Drive.l4
    simp only [UInt64.toNat_add, UInt64.toNat_mul]
    rw [p _ 0 (by decide) he, p _ 1 (by decide) (a1 1 (by decide)), p _ 2 (by decide) (a1 2 (by decide)), p _ 3 (by decide) (a1 3 (by decide)), p _ 4 (by decide) (a1 4 (by decide)), p _ 5 (by decide) (a2 4 1 (by decide)), p _ 6 (by decide) (a2 4 2 (by decide)), p _ 7 (by decide) (a2 4 3 (by decide))]
    have n := word_nat w; unfold nat8 nat4 at n; simp only [Nat.zero_add, Nat.reduceAdd] at n
    have b0 := ((word w).getD 0 0).toNat_lt; have b1 := ((word w).getD 1 0).toNat_lt; have b2 := ((word w).getD 2 0).toNat_lt; have b3 := ((word w).getD 3 0).toNat_lt
    have b4 := ((word w).getD 4 0).toNat_lt; have b5 := ((word w).getD 5 0).toNat_lt; have b6 := ((word w).getD 6 0).toNat_lt; have b7 := ((word w).getD 7 0).toNat_lt
    simp only [UInt64.reduceToNat]; omega
  refine ⟨key a 48 0 (by decide) (by decide) fun j hj => ?_, key b 49 8 (by decide) (by decide) fun j hj => ?_⟩
  · rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [word_len]; omega), ← List.getD_eq_getElem?_getD, Nat.zero_add]
  · rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [word_len]; omega), word_len, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [word_len]; omega), ← List.getD_eq_getElem?_getD]
/-- what the rounds end with: `none`: `drive` gives up, with the work so far; else the answer lies at the output, and `drive` looks at it -/
def Rounded (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (v : Nat) (n : Int) (out : Option (State × List UInt8)) (s : State) (c : Cells) (r : Option (List UInt8) × UInt64 × Cache) : Prop :=
  ∃ m ≤ n, ∃ s2 c2, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Reads L M s.drawn st cmd lim v r.2.2 s2.mem c2 ∧ Within s.mem c s2.mem c2 ∧ match r.1 with
    | none => ∃ x, Sees x c2 ∧ Comes O m s2 (Drive.fail x r.2.1 []) out
    | some l => Goes O m out s2 c2 (slice s2.mem OUT 8) ∧ c2 4 = 12 ∧ c2 10 = r.2.1 ∧ c2 0 = 0 ∧ c2 2 = 0 ∧ (c2 1).toNat = l.length ∧ l.length ≤ 2097152 ∧ slice s2.mem OUT l.length = l ∧ l.getD 0 0 = 2 ∧ l.length ≠ 0
theorem Rounded.via {O L M st cmd lim v n out s c r n' s' c'} (h : Rounded O L M st cmd lim v n' out s' c' r) (hn : n' ≤ n) (hd : s'.drawn = s.drawn) (W : Within s.mem c s'.mem c') : Rounded O L M st cmd lim v n out s c r := by
  obtain ⟨m, hm, s2, c2, h1, h2, h3, h4, h5⟩ := h; rw [hd] at h1 h3; exact ⟨m, by omega, s2, c2, h1, h2, h3, W.trans h4, h5⟩
theorem num_view (c : Cells) (v l : List UInt8) (h : ∀ i < 5, v.getD i 0 = l.getD i 0) : Drive.b4 (seen c v) 385 = num l := by
  unfold Drive.b4 num; rw [rd_view c v 385 1 (by decide), rd_view c v (385 + 1) 2 (by decide), rd_view c v (385 + 2) 3 (by decide), rd_view c v (385 + 3) 4 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
theorem num_lt (l : List UInt8) : (num l).toNat < 4294967296 := by
  have h1 := (l.getD 1 0).toNat_lt; have h2 := (l.getD 2 0).toNat_lt; have h3 := (l.getD 3 0).toNat_lt; have h4 := (l.getD 4 0).toNat_lt
  unfold num; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
/-- `drive` asks again, with a longer question -/
def Again (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (v : Nat) (n : Int) (out : Option (State × List UInt8)) (s : State) (c : Cells) (p k t ca : UInt64) (q : List UInt8) (C : Cache) : Prop :=
  ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Reads L M s.drawn st cmd lim v C s2.mem c2 ∧ Within s.mem c s2.mem c2 ∧ Sees x c2 ∧ c2 2 = 0 ∧ slice s2.mem QUE q.length = q ∧ Comes O m s2 (Drive.ask x p (UInt64.ofNat q.length) k t ca []) out
theorem again {O L M st cmd lim v n out s c p k t ca q C x} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (R : Ours O) (sn : UInt64) (hs : sn.toNat < 4294967296) (H : Holds s.mem c) (S : Sees x c) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (h2 : c 2 = 0)
    (h24 : Drive.g x 24 = c 24) (h20 : Drive.g x 20 = UInt64.ofNat q.length) (h23 : Drive.g x 23 = p) (h21 : Drive.g x 21 = k) (h22 : Drive.g x 22 = t) (hq : slice s.mem QUE q.length = q) (hl : q.length ≤ 1048576) (hd : (sector M v sn).length = 512)
    (hc : slice s.mem (CACHE + 1024 * (sn.toNat % 4096) + 16) 512 = sector M v sn) (hr : Comes O n s (Drive.more x sn ca []) out) :
    Again O L M st cmd lim v n out s c p k (if sn < M.ends v then t + 1 else t) ca (q ++ Fat.be4 sn.toNat ++ sector M v sn) C := by
  obtain ⟨m, hm, w', e1, e2, e3, e4⟩ := more_ok R sn ca hs H S h24 h20 hq hl _ hd hc hr
  have W : Within s.mem c w' c := ⟨fun i i1 _ _ i4 _ => e3 i i1 i4, fun _ _ => rfl⟩
  rw [h23, h21, h22, Rd.ends] at e4
  exact ⟨m, hm, ⟨w', s.drawn⟩, c, x, rfl, e1, Rd.stay K hv W (Rd.rel.stay fun i i1 _ => e3 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, QUE] at *; omega))), W, S, h2, e2, e4⟩
theorem Rel.put {M cmd C w w' j x} (h : Rel M cmd C w) (hj : j < 4096) (e : ∀ i, CACHE ≤ i → i < CACHE + 4194304 → i < CACHE + 1024 * j ∨ CACHE + 1024 * j + 1024 ≤ i → w' i = w i)
    (n : ∃ a b, Mark w' j a b ∧ a.toNat < cmd.toNat * 256 + 256 ∧ match x with
      | some (v, s) => v.toNat < 254 ∧ a.toNat = cmd.toNat * 256 + v.toNat ∧ b = s ∧ slice w' (CACHE + 1024 * j + 16) 512 = sector M v.toNat s
      | none => a.toNat < cmd.toNat * 256) : Rel M cmd (C.put j x) w' := fun k hk => by
  unfold Cache.put
  by_cases q : k = j
  · subst q; rw [if_pos rfl]; exact n
  · rw [if_neg q]
    have s : ∀ m n, m + n ≤ 1024 → slice w' (CACHE + 1024 * k + m) n = slice w (CACHE + 1024 * k + m) n := fun m n hk => slice_congr fun i i1 i2 => e i (by omega) (by omega) (by omega)
    obtain ⟨a, b, ⟨m1, m2⟩, h1, h2⟩ := h k hk
    refine ⟨a, b, ⟨(s 0 8 (by decide)).trans m1, (s 8 8 (by decide)).trans m2⟩, h1, ?_⟩
    rw [s 16 512 (by decide)]; exact h2
theorem low_sec : low 0x1320000 = SEC := rfl
theorem low_512 : low 512 = 512 := rfl
theorem sect_ok {O L M st cmd lim v n out s c p k t ca q C} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hvv : v < min 254 M.vols.length) (D : Volume) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none)
    (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (sn : UInt64) (hs : sn.toNat < 4294967296) (hr : Goes O n out s c (slice s.mem (CACHE + 1024 * (sn.toNat % 4096)) 16)) (h4 : c 4 = 13) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (h2 : c 2 = 0)
    (h47 : c 47 = sn) (h10 : c 10 = ca) (h20 : c 20 = UInt64.ofNat q.length) (h23 : c 23 = p) (h21 : c 21 = k) (h22 : c 22 = t) (hq : slice s.mem QUE q.length = q) (hl : q.length ≤ 1048576) :
    if C (sn.toNat % 4096) = some (UInt64.ofNat v, sn) then Again O L M st cmd lim v n out s c p k (if sn < M.ends v then t + 1 else t) ca (q ++ Fat.be4 sn.toNat ++ sector M v sn) C
    else if (O.fetch (low (M.dev v)) (low sn) 512).isSome then Again O L M st cmd lim v n out s c p k (if sn < M.ends v then t + 1 else t) (ca + 100000) (q ++ Fat.be4 sn.toNat ++ sector M v sn) (C.put (sn.toNat % 4096) (some (UInt64.ofNat v, sn)))
    else ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Reads L M s.drawn st cmd lim v (C.put (sn.toNat % 4096) none) s2.mem c2 ∧ Within s.mem c s2.mem c2 ∧ Sees x c2 ∧ Comes O m s2 (Drive.fail x (ca + 100000000) []) out := by
  obtain ⟨H, hr⟩ := hr
  have hj : sn.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hsec : sector M v sn = D.sector sn.toNat := by unfold sector; rw [List.getD_eq_getElem?_getD, hD]; rfl
  have hd : (sector M v sn).length = 512 := by rw [hsec]; exact (T.sound D (List.mem_of_getElem? hD)).1 _
  have nv : (UInt64.ofNat v).toNat = v := by simp; omega
  obtain ⟨a, b, ⟨m1, m2⟩, a1, a2⟩ := Rd.rel _ hj
  have view : slice s.mem (CACHE + 1024 * (sn.toNat % 4096)) 16 = word a ++ word b ++ [] := by rw [show 16 = 8 + 8 from rfl, slice_append, m1, m2, List.append_nil]
  rw [m_sect _ _ h4, view] at hr; unfold Drive.sect at hr; dsimp only at hr
  obtain ⟨g1, g2⟩ := g_view c a b []
  have sx := sees c c (word a ++ word b ++ []) (fun _ _ => rfl)
  rw [g1, g2, g_seen _ _ 47 (by decide), g_seen _ _ 9 (by decide), g_seen _ _ 16 (by decide), g_seen _ _ 10 (by decide), g_seen _ _ 25 (by decide)] at hr
  simp only [show UInt64.toNat 47 = 47 from rfl, show UInt64.toNat 9 = 9 from rfl, show UInt64.toNat 16 = 16 from rfl, show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 25 = 25 from rfl, h47, h10, Rd.nine, Rd.vol, Rd.dev] at hr
  have nm : (cmd * 256 + UInt64.ofNat v).toNat = cmd.toNat * 256 + v := by rw [UInt64.toNat_add, UInt64.toNat_mul, nv, show UInt64.toNat 256 = 256 from rfl]; omega
  have hit : ((a == cmd * 256 + UInt64.ofNat v && b == sn) = true) = (C (sn.toNat % 4096) = some (UInt64.ofNat v, sn)) := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, nm]
    cases hC : C (sn.toNat % 4096) with
    | none => rw [hC] at a2; dsimp only at a2; simp; omega
    | some y =>
      obtain ⟨v', s'⟩ := y; rw [hC] at a2; dsimp only at a2
      simp only [Option.some.injEq, Prod.mk.injEq, ← UInt64.toNat_inj (a := v'), nv, eq_iff_iff]
      constructor
      · intro q; exact ⟨by omega, by rw [← a2.2.2.1]; exact q.2⟩
      · intro q; exact ⟨by omega, by rw [a2.2.2.1]; exact q.2⟩
  simp only [hit] at hr
  by_cases c1 : C (sn.toNat % 4096) = some (UInt64.ofNat v, sn)
  · rw [if_pos c1] at hr ⊢
    rw [c1] at a2; dsimp only at a2
    exact again K hv R sn hs H sx Rd h2 (g_seen _ _ 24 (by decide)) ((g_seen _ _ 20 (by decide)).trans h20) ((g_seen _ _ 23 (by decide)).trans h23) ((g_seen _ _ 21 (by decide)).trans h21) ((g_seen _ _ 22 (by decide)).trans h22) hq hl hd (by rw [a2.2.2.2, nv]) hr
  rw [if_neg c1] at hr ⊢
  rw [nxt_app, sEC_eq, pk_0, pk_b, load_b, cp_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  generalize hmk : cmd * 256 + UInt64.ofNat v = mk at *
  have cb : ∀ e : UInt64, e.toNat ≤ 1024 → (Drive.cAC (seen c (word a ++ word b ++ [])) sn + e).toNat = CACHE + 1024 * (sn.toNat % 4096) + e.toNat := fun e he => by rw [UInt64.toNat_add, cac_nat]; simp only [CACHE]; omega
  have lb : low (Drive.cAC (seen c (word a ++ word b ++ [])) sn) = CACHE + 1024 * (sn.toNat % 4096) := by rw [low_of _ (by rw [cac_nat]; simp only [CACHE]; omega), cac_nat]
  have lb8 : low (Drive.cAC (seen c (word a ++ word b ++ [])) sn + 8) = CACHE + 1024 * (sn.toNat % 4096) + 8 := by rw [low_of _ (by rw [cb 8 (by decide)]; simp only [CACHE, UInt64.reduceToNat]; omega), cb 8 (by decide)]; rfl
  have lb16 : low (Drive.cAC (seen c (word a ++ word b ++ [])) sn + 16) = CACHE + 1024 * (sn.toNat % 4096) + 16 := by rw [low_of _ (by rw [cb 16 (by decide)]; simp only [CACHE, UInt64.reduceToNat]; omega), cb 16 (by decide)]; rfl
  generalize hB : CACHE + 1024 * (sn.toNat % 4096) = B at *
  have B1 : 29360128 ≤ B ∧ B + 1024 ≤ 33554432 := by rw [← hB]; simp only [CACHE]; omega
  generalize Drive.cAC (seen c (word a ++ word b ++ [])) sn = cs at *
  have b0 : CELLS + 384 ≤ B := by simp only [CELLS]; omega
  have b8 : CELLS + 384 ≤ B + 8 := by simp only [CELLS]; omega
  have b16 : CELLS + 384 ≤ B + 16 := by simp only [CELLS]; omega
  have fine : allFine O (s.mem, c) [.pk cs mk, .pk (cs + 8) sn, .load (M.dev v) sn 512, .cp 0x1320000 (cs + 16) 512] :=
    ⟨⟨.inl (lb ▸ b0), by show low _ + 8 ≤ _; rw [lb]; simp only [size]; omega⟩, ⟨.inl (lb8 ▸ b8), by show low _ + 8 ≤ _; rw [lb8]; simp only [size]; omega⟩, ⟨⟨fun l hl => T.long _ _ _ l hl, T.there v hvv D hD hrf⟩, by show low 512 ≤ _; decide⟩, ⟨.inl (lb16 ▸ b16), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lb16, low_512, low_sec]; simp only [SEC, size]; omega⟩, trivial⟩
  obtain ⟨m, hm, s1, r1, r3, r4⟩ := run_part (d := s.drawn) R _ H fine _ 21 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
  have ls : low sn = sn.toNat := low_of sn hs
  have r4 : s1.drawn = s.drawn := r4
  cases hf : O.fetch (low (M.dev v)) (low sn) 512 with
  | none =>
    rw [if_neg (by simp)]
    generalize hu : slice (write (write (write s.mem B (word mk)) (B + 8) (word sn)) (CELLS + 16) (word (c 2 + 1))) SEC 512 = u
    have ul : u.length = 512 := by rw [← hu, slice_len]
    have ef : effect O (s.mem, c) [.pk cs mk, .pk (cs + 8) sn, .load (M.dev v) sn 512, .cp 0x1320000 (cs + 16) 512] = (write (write (write (write s.mem B (word mk)) (B + 8) (word sn)) (CELLS + 16) (word (c 2 + 1))) (B + 16) u, set c 2 (c 2 + 1)) := by
      simp only [effect, Act.on, lb, lb8, lb16, low_sec, low_512, hf, hu]
    rw [ef, h2] at r1 r3; dsimp only at r1 r3
    have wl := word_len
    have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < B ∨ B + 1024 ≤ i → s1.mem i = s.mem i := fun i i1 i2 i4 => by
      rw [r3.at i (by omega) i2, write_off _ _ _ _ (by rw [ul]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
    obtain ⟨H1, r2⟩ := r1
    rw [m_sent _ _ (set_same ..), Drive.sent, g_seen _ _ 2 (by decide), g_seen _ _ 47 (by decide), g_seen _ _ 10 (by decide)] at r2
    simp only [show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 47 = 47 from rfl, show UInt64.toNat 10 = 10 from rfl, set_other _ 4 2 _ (by decide), set_other _ 4 47 _ (by decide), set_other _ 4 10 _ (by decide), set_same, set_other _ 2 47 _ (by decide), set_other _ 2 10 _ (by decide), h47, h10] at r2
    rw [if_pos (by decide), fail_app, pk_0] at r2
    have lb' : ∀ x, low (Drive.cAC x sn) = B := fun x => by rw [low_of _ (by rw [cac_nat, hB]; omega), cac_nat, hB]
    obtain ⟨h1, m2, hm2, r5⟩ := run_more (d := s1.drawn) R.short (.pk (Drive.cAC _ sn) 0) [] H1 ⟨⟨.inl (by rw [lb']; exact b0), by show low _ + 8 ≤ _; rw [lb']; simp only [size]; omega⟩, trivial⟩ r2
    have ef2 : ∀ x, effect O (s1.mem, set (set c 2 (0 + 1)) 4 21) [.pk (Drive.cAC x sn) 0] = (write s1.mem B (word 0), set (set c 2 (0 + 1)) 4 21) := fun x => by rw [effect, effect, Act.on, lb']
    rw [ef2] at h1 r5; dsimp only at h1 r5
    have X2 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < B ∨ B + 1024 ≤ i → write s1.mem B (word 0) i = s.mem i := fun i i1 i2 i4 => by rw [write_off _ _ _ _ (by rw [wl]; omega), X i i1 i2 i4]
    have W : Within s.mem c (write s1.mem B (word 0)) (set (set c 2 (0 + 1)) 4 21) := ⟨fun i i1 i2 i3 i4 i5 => X2 i i1 i2 (by simp only [CACHE] at i5; omega), fun i hi => by
      rw [set_other _ _ _ _ fun z => by subst z; exact absurd hi (by decide), set_other _ _ _ _ fun z => by subst z; exact absurd hi (by decide)]⟩
    have y1 : slice (write s1.mem B (word 0)) B 8 = word 0 := by have := slice_write s1.mem B (word 0); rw [wl] at this; exact this
    have y2 : slice (write s1.mem B (word 0)) (B + 8) 8 = word sn := by
      rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; omega)), slice_congr fun i i1 i2 => r3.at i (by omega) (.inr (by simp only [CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS]; omega))]
      have := slice_write (write s.mem B (word mk)) (B + 8) (word sn); rw [wl] at this; exact this
    have Rl : Rel M cmd (C.put (sn.toNat % 4096) none) (write s1.mem B (word 0)) := Rd.rel.put hj (fun i i1 i2 i3 => by rw [hB] at i3; exact X2 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) i3)
      ⟨0, sn, ⟨by rw [hB]; exact y1, by rw [hB]; exact y2⟩, by simp, by simp; omega⟩
    exact ⟨m2, by omega, ⟨write s1.mem B (word 0), s1.drawn⟩, _, _, r4, h1, Rd.stay K hv W Rl, W, sees _ _ _ fun _ _ => rfl, r5⟩
  | some dt =>
    rw [if_pos (by simp)]
    have ddt : dt = sector M v sn := by
      have := T.same v hvv D hD hrf (low sn) 1 dt hf
      rw [this, hsec, ls]; simp
    have ef : effect O (s.mem, c) [.pk cs mk, .pk (cs + 8) sn, .load (M.dev v) sn 512, .cp 0x1320000 (cs + 16) 512] = (write (write (write (write s.mem B (word mk)) (B + 8) (word sn)) SEC dt) (B + 16) dt, c) := by
      have dl : dt.length = 512 := T.long _ _ _ _ hf
      simp only [effect, Act.on, lb, lb8, lb16, low_sec, low_512, hf]
      have := slice_write (write (write s.mem B (word mk)) (B + 8) (word sn)) SEC dt; rw [dl] at this; rw [this]
    rw [ef] at r1 r3; dsimp only at r1 r3
    rw [ddt] at r1 r3
    have wl := word_len
    have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < B ∨ B + 1024 ≤ i → s1.mem i = s.mem i := fun i i1 i2 i3 i4 => by
      rw [r3.at i (by omega) i2, write_off _ _ _ _ (by rw [hd]; omega), write_off _ _ _ _ (by rw [hd]; simp only [SEC] at *; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
    have Y : ∀ e n, e + n ≤ 1024 → slice s1.mem (B + e) n = slice (write (write (write (write s.mem B (word mk)) (B + 8) (word sn)) SEC (sector M v sn)) (B + 16) (sector M v sn)) (B + e) n := fun e n he => slice_congr fun i i1 i2 => r3.at i (by omega) (.inr (by simp only [CELLS]; omega))
    have y3 : slice s1.mem (B + 16) 512 = sector M v sn := by rw [Y 16 512 (by decide)]; have := slice_write (write (write (write s.mem B (word mk)) (B + 8) (word sn)) SEC (sector M v sn)) (B + 16) (sector M v sn); rw [hd] at this; exact this
    have y1 : slice s1.mem B 8 = word mk := by
      have := Y 0 8 (by decide); rw [Nat.add_zero] at this
      rw [this, slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inr (by rw [hd]; simp only [SEC]; omega)), slice_other _ _ _ _ _ (.inl (by omega))]; have := slice_write s.mem B (word mk); rw [wl] at this; exact this
    have y2 : slice s1.mem (B + 8) 8 = word sn := by
      rw [Y 8 8 (by decide), slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inr (by rw [hd]; simp only [SEC]; omega))]; have := slice_write (write s.mem B (word mk)) (B + 8) (word sn); rw [wl] at this; exact this
    have W : Within s.mem c s1.mem (set c 4 21) := ⟨fun i i1 i2 i3 i4 i5 => X i i1 i2 i3 (by simp only [CACHE] at i5; omega), fun i hi => set_other _ _ _ _ fun z => by subst z; exact absurd hi (by decide)⟩
    have Rl : Rel M cmd (C.put (sn.toNat % 4096) (some (UInt64.ofNat v, sn))) s1.mem := Rd.rel.put hj (fun i i1 i2 i3 => by rw [hB] at i3; exact X i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, SEC] at *; omega)) i3)
      ⟨mk, sn, ⟨by rw [hB]; exact y1, by rw [hB]; exact y2⟩, by omega, by rw [nv]; omega, by rw [nv]; exact nm, rfl, by rw [hB, nv]; exact y3⟩
    have Rd1 := Rd.stay K hv W Rl
    obtain ⟨H1, r2⟩ := r1
    rw [m_sent _ _ (set_same ..), Drive.sent, g_seen _ _ 2 (by decide), g_seen _ _ 47 (by decide), g_seen _ _ 10 (by decide)] at r2
    simp only [show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 47 = 47 from rfl, show UInt64.toNat 10 = 10 from rfl, set_other _ 4 2 _ (by decide), set_other _ 4 47 _ (by decide), set_other _ 4 10 _ (by decide), h47, h10, h2] at r2
    rw [if_neg (by decide)] at r2
    rw [← r4] at Rd1
    obtain ⟨m2, hm2, s2, c2, x2, u1, u2, u3, u4, u5⟩ := again (n := m) (p := p) (k := k) (t := t) (q := q) K hv R sn hs H1 (sees _ _ _ fun _ _ => rfl) Rd1 (by rw [set_other _ _ _ _ (by decide)]; exact h2) (g_seen _ _ 24 (by decide)) (by rw [g_seen _ _ 20 (by decide)]; exact h20) (by rw [g_seen _ _ 23 (by decide)]; exact h23) (by rw [g_seen _ _ 21 (by decide)]; exact h21) (by rw [g_seen _ _ 22 (by decide)]; exact h22)
      (by rw [slice_congr (w := s.mem) fun i i1 i2 => X i (by simp only [QUE] at i1; omega) (.inr (by simp only [QUE, CELLS] at *; omega)) (.inr (by simp only [QUE, SEC] at *; omega)) (.inl (by simp only [QUE] at i2; omega))]; exact hq) hl hd (by rw [hB]; exact y3) r2
    rw [r4] at u1 u3
    exact ⟨m2, by omega, s2, c2, x2, u1, u2, u3, W.trans u4, u5⟩
theorem proper_iff (l : List UInt8) : proper l = true ↔ l.length ≠ 0 ∧ (l.getD 0 0 = 2 ∨ l.getD 0 0 = 1 ∧ l.length = 5) := by unfold proper; exact decide_eq_true_iff
theorem answers_ok {O p q} (R : Ours O) (hp : p = 8 ∨ p = 10) (hq : q.length ≤ 1048576) : O.program (low p) q = some (says p q) := by
  rcases hp with rfl | rfl
  · cases h : O.program (low 8) q with | none => exact absurd h (R.fat' q hq) | some l => rw [R.fat q l h]; rfl
  · cases h : O.program (low 10) q with | none => exact absurd h (R.dir' q hq) | some l => rw [R.dir q l h]; rfl
theorem rounds_ok {O L M st cmd lim v out p} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hvv : v < min 254 M.vols.length) (D : Volume) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none)
    (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (hp : p = 8 ∨ p = 10) (f : Nat) : ∀ {n s c x q k t ca C}, Holds s.mem c → Reads L M s.drawn st cmd lim v C s.mem c → Sees x c → c 2 = 0 → slice s.mem QUE q.length = q → q.length < 2097152 → 1048576 < q.length + 516 * f →
      Comes O n s (Drive.ask x p (UInt64.ofNat q.length) k t ca []) out → Rounded O L M st cmd lim v n out s c (rounds O M lim v p f q k t ca C) := by
  have hp15 : low p ≠ 15 := by rcases hp with rfl | rfl <;> decide
  have hp23 : low p < MANY := by rcases hp with rfl | rfl <;> decide
  induction f with
  | zero =>
    intro n s c x q k t ca C H Rd S h2 hq hl hf hr
    have := ask_ok R p k t ca hp15 hp23 H S hq hl hr
    rw [if_pos (.inr (by omega))] at this
    exact ⟨n, Int.le_refl _, s, c, rfl, H, Rd, Within.refl _ _, x, S, this⟩
  | succ f ih =>
    intro n s c x q k t ca C H Rd S h2 hq hl hf hr
    have := ask_ok R p k t ca hp15 hp23 H S hq hl hr
    rw [Rd.most] at this
    unfold rounds
    by_cases w : lim < ca ∨ 1048576 < q.length
    · rw [if_pos w] at this ⊢; exact ⟨n, Int.le_refl _, s, c, rfl, H, Rd, Within.refl _ _, x, S, this⟩
    rw [if_neg w] at this ⊢
    obtain ⟨m, hm, s1, c1, g1, d1, A, M1, C1⟩ := this
    have W1 : Within s.mem c s1.mem c1 := ⟨fun i i1 i2 _ _ _ => M1 i i1 i2, fun i hi => C1 i (by revert i; decide)⟩
    have Rd1 : Reads L M s.drawn st cmd lim v C s1.mem c1 := Rd.stay K hv W1 (Rd.rel.stay fun i i1 _ => M1 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)))
    have h21 : c1 2 = 0 := (C1 2 (by decide)).trans h2
    have sx := sees c1 c1 (slice s1.mem OUT 8) (fun _ _ => rfl)
    have an := answers_ok R hp (q := q) (by omega)
    rw [an] at A; clear an; dsimp only
    generalize says p q = l0 at *
    generalize hres : some l0 = res at A
    have byte : ∀ l, res = some l → ∀ i < 8, i < l.length → (slice s1.mem OUT 8).getD i 0 = l.getD i 0 := fun l hl i h1 h2 => by
      rw [slice_get _ _ _ _ h1, ← slice_get s1.mem OUT l.length i h2, (A.good l hl).2.2.1]
    obtain ⟨H1, g2⟩ := id g1
    rw [m_got _ _ A.phase] at g2; unfold Drive.got at g2; dsimp only at g2
    rw [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 10 (by decide), show UInt64.toNat 10 = 10 from rfl, A.work, rd_view c1 _ 384 0 rfl] at g2
    simp only [show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl] at g2
    have stop : ∀ {m'}, m' ≤ n → Comes O m' s1 (Drive.fail (seen c1 (slice s1.mem OUT 8)) (ca + k * k + 90 * t * k) []) out → Rounded O L M st cmd lim v n out s c (none, ca + k * k + 90 * t * k, C) := fun hm' h => ⟨_, hm', s1, c1, d1, H1, Rd1, W1, _, sx, h⟩
    cases res with
    | none => cases hres
    | some l =>
      have e := (Option.some.inj hres).symm; subst e; clear hres
      obtain ⟨A0, A1, A2, A3⟩ := A.good l rfl
      have b0 : 0 < l.length → (slice s1.mem OUT 8).getD 0 0 = l.getD 0 0 := fun h => byte l rfl 0 (by decide) h
      by_cases l0 : l.length = 0
      · rw [if_pos (by rw [show c1 1 = 0 from UInt64.toNat_inj.1 (by rw [A1, l0]; rfl)]; simp)] at g2
        rw [if_pos (Bool.eq_false_iff.2 fun z => ((proper_iff l).1 z).1 l0)]; exact stop (Int.le_of_lt hm) g2
      have l1 : c1 1 ≠ 0 := fun z => l0 (by rw [← A1, z]; rfl)
      rw [b0 (by omega), A0] at g2
      have two : ∀ w : UInt8, ((l.getD 0 0).toUInt64 == w.toUInt64) = decide (l.getD 0 0 = w) := fun w => by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact (u8c _ w).to_iff
      have w0 := two 0; have w1 := two 1; simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 1 = 1 from rfl] at w0 w1
      have w2 : (2 < (l.getD 0 0).toUInt64) = (2 < (l.getD 0 0).toNat) := by rw [lt64, UInt8.toNat_toUInt64]; rfl
      have five : (c1 1 == 5) = decide (l.length = 5) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← A1, ← UInt64.toNat_inj]; rfl
      rw [w0, w1, five] at g2; simp only [w2] at g2
      by_cases e0 : l.getD 0 0 = 0
      · rw [if_pos (by simp only [e0]; simp)] at g2
        rw [if_pos (Bool.eq_false_iff.2 fun z => by have := ((proper_iff l).1 z).2; rw [e0] at this; exact absurd this (by simp))]; exact stop (Int.le_of_lt hm) g2
      by_cases e2 : 2 < (l.getD 0 0).toNat
      · rw [if_pos (by simp only [e2]; simp)] at g2
        rw [if_pos (Bool.eq_false_iff.2 fun z => by
          rcases ((proper_iff l).1 z).2 with z | z
          · rw [z] at e2; exact absurd e2 (by decide)
          · rw [z.1] at e2; exact absurd e2 (by decide))]
        exact stop (Int.le_of_lt hm) g2
      rw [if_neg (by simp only [e0, e2]; simp [l1])] at g2
      by_cases e1 : l.getD 0 0 = 1
      rotate_left
      · -- an answer
        have e3 : l.getD 0 0 = 2 := UInt8.toNat_inj.1 (by
          have a : (l.getD 0 0).toNat ≠ 0 := fun z => e0 (UInt8.toNat_inj.1 z)
          have b : (l.getD 0 0).toNat ≠ 1 := fun z => e1 (UInt8.toNat_inj.1 z)
          show _ = 2; omega)
        rw [if_neg (by rw [(proper_iff l).2 ⟨l0, .inl e3⟩]; decide)]
        rw [if_pos e3]
        exact ⟨m, Int.le_of_lt hm, s1, c1, d1, H1, Rd1, W1, g1, A.phase, A.work, A0, h21, A1, A3, A2, e3, l0⟩
      rw [if_pos (by simpa using e1)] at g2
      by_cases l5 : l.length = 5
      rotate_left
      · rw [if_neg (by simpa using l5)] at g2
        rw [if_pos (Bool.eq_false_iff.2 fun z => by
          rcases ((proper_iff l).1 z).2 with z | z
          · rw [e1] at z; exact absurd z (by decide)
          · exact l5 z.2)]; exact stop (Int.le_of_lt hm) g2
      rw [if_pos (by simpa using l5)] at g2
      rw [if_neg (by rw [(proper_iff l).2 ⟨l0, .inr ⟨e1, l5⟩⟩]; decide)]
      rw [if_neg (by rw [e1]; decide)]
      rw [num_view c1 (slice s1.mem OUT 8) l (fun i hi => byte l rfl i (by omega) (by omega)), nxt_app, ce_0] at g2
      have ln := num_lt l
      generalize num l = sn at *
      have cn := cac_nat (seen c1 (slice s1.mem OUT 8)) sn
      have cb : CACHE + 1024 * (sn.toNat % 4096) < 33554432 := by simp only [CACHE]; omega
      have cb2 : 29360128 ≤ CACHE + 1024 * (sn.toNat % 4096) := by simp only [CACHE]; omega
      obtain ⟨m2, hm2, s2, r1, r3, r4⟩ := run_part (d := s1.drawn) R [.ce 47 sn] H1 ⟨⟨by show UInt64.toNat 47 < 48; decide, trivial⟩, trivial⟩ (seen c1 (slice s1.mem OUT 8)) 13 (Drive.cAC (seen c1 (slice s1.mem OUT 8)) sn) 16 (by rw [cn]; simp only [CACHE, size, UInt64.reduceToNat]; omega) (by decide) (.inr (by omega)) (.inr (.inr (by rw [cn]; simp only [CELLS]; omega))) g2
      have r4 : s2.drawn = s1.drawn := r4
      have ef : effect O (s1.mem, c1) [.ce 47 sn] = (write s1.mem (CELLS + 376) (word sn), set c1 47 sn) := rfl
      rw [ef] at r1 r3; dsimp only at r1 r3
      have M2 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s2.mem i = s.mem i := fun i i1 i2 => by rw [r3.at i (by omega) i2, write_off _ _ _ _ (by rw [word_len]; omega), M1 i i1 i2]
      have cc : ∀ i, i ∉ [0, 1, 4, 10, 20, 21, 22, 23, 47] → set (set c1 47 sn) 4 13 i = c i := fun i hi => by
        have h1 : i ∉ [0, 1, 4, 10, 20, 21, 22, 23] := fun z => hi (by simp only [List.mem_cons, List.not_mem_nil, or_false] at z ⊢; omega)
        rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]; exact C1 i h1
      have W2 : Within s.mem c s2.mem (set (set c1 47 sn) 4 13) := ⟨fun i i1 i2 _ _ _ => M2 i i1 i2, fun i hi => cc i (by revert i; decide)⟩
      have Rd2 : Reads L M s.drawn st cmd lim v C s2.mem (set (set c1 47 sn) 4 13) := Rd.stay K hv W2 (Rd.rel.stay fun i i1 _ => M2 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)))
      rw [← d1, ← r4] at Rd2
      rw [cn, show UInt64.toNat 16 = 16 from rfl, ← r3 _ 16 (by omega) (.inr (by simp only [CELLS]; omega))] at r1
      have ql : q.length ≤ 1048576 := Nat.le_of_not_lt fun z => w (.inr z)
      have c47 : ∀ j, j ≠ 4 → j ≠ 47 → set (set c1 47 sn) 4 13 j = c1 j := fun j j1 j2 => by rw [set_other _ _ _ _ j1, set_other _ _ _ _ j2]
      have q2 : slice s2.mem QUE q.length = q := by rw [slice_congr (w := s.mem) fun i i1 _ => M2 i (by simp only [QUE] at i1; omega) (.inr (by simp only [QUE, CELLS] at *; omega))]; exact hq
      have SO := sect_ok (p := p) (k := k + 1) (t := t) (q := q) (ca := ca + k * k + 90 * t * k) K R T hv hvv D hD hrf hcmd sn ln r1 (set_same ..) Rd2 ((cc 2 (by decide)).trans h2) (by rw [set_other _ _ _ _ (by decide), set_same]) ((c47 10 (by decide) (by decide)).trans A.work)
        (UInt64.toNat_inj.1 (by rw [c47 20 (by decide) (by decide), A.long]; simp; omega)) ((c47 23 (by decide) (by decide)).trans A.prog) ((c47 21 (by decide) (by decide)).trans A.rounds) ((c47 22 (by decide) (by decide)).trans A.tables) q2 ql
      have ds : s2.drawn = s.drawn := r4.trans d1
      have next : ∀ {C' ca'}, Again O L M st cmd lim v m2 out s2 (set (set c1 47 sn) 4 13) p (k + 1) (if sn < M.ends v then t + 1 else t) ca' (q ++ Fat.be4 sn.toNat ++ sector M v sn) C' →
          Rounded O L M st cmd lim v n out s c (rounds O M lim v p f (q ++ Fat.be4 sn.toNat ++ sector M v sn) (k + 1) (if sn < M.ends v then t + 1 else t) ca' C') := by
        rintro C' ca' ⟨m3, hm3, s3, c3, x3, e1, e2, e3, e4, e5, e6, e7, e8⟩
        have hsl : (sector M v sn).length = 512 := by unfold sector; rw [List.getD_eq_getElem?_getD, hD]; exact (T.sound D (List.mem_of_getElem? hD)).1 _
        have nl : (q ++ Fat.be4 sn.toNat ++ sector M v sn).length = q.length + 516 := by rw [List.length_append, List.length_append, hsl]; rfl
        rw [← e1] at e3
        exact (ih e2 e3 e5 e6 e7 (by omega) (by omega) e8).via (by omega) (e1.trans ds) (W2.trans e4)
      split at SO
      · rename_i h; rw [if_pos h]; exact next SO
      rename_i h; rw [if_neg h]
      split at SO
      · rename_i h; rw [if_pos h]; exact next SO
      · rename_i h; rw [if_neg h]
        obtain ⟨m3, hm3, s3, c3, x3, e1, e2, e3, e4, e5, e6⟩ := SO
        rw [ds] at e1 e3
        exact ⟨m3, by omega, s3, c3, e1, e2, e3, W2.trans e4, x3, e5, e6⟩
end Base
