-- SPDX-License-Identifier: GPL-2.0-only
import CallSave
import CallLines
import Moves
import Prompt
/-! # What nano/next/call.lean asks for, and what it hears
All that is large, files and outputs, stays in the memory of the base, `Base.Mem`; `call` gets a few numbers, and gives records that say what is copied from where to where. So here is what its answer does to that memory, what it can ask for, and what may come. -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB)
open Brain (answer tell who exec want cp bODY rAW iNP cOL rES mSG rOW sCA pTH)
/-! ## Its records -/
/-- from, to, how many -/
abbrev Copy := UInt64 × UInt64 × UInt64
def recs (l : List Copy) : Text := l.foldl (fun o c => cp c.1 c.2.1 c.2.2 o) []
def move (M : Mem) (c : Copy) : Mem := write M c.2.1.toNat (slice M c.1.toNat c.2.2.toNat)
def moves (M : Mem) (l : List Copy) : Mem := l.foldl move M
/-- **where `call` may write**: the first 1 MiB, which is what the next program gets; its own places from `iNP` to `rOW`; and 254 bytes for a path. Nothing is copied over itself -/
def Allowed (c : Copy) : Prop :=
  c.1.toNat + c.2.2.toNat ≤ 0x5000000 ∧ (c.1.toNat + c.2.2.toNat ≤ c.2.1.toNat ∨ c.2.1.toNat + c.2.2.toNat ≤ c.1.toNat) ∧
  (c.2.1.toNat + c.2.2.toNat ≤ 0x100000 ∨ (0x300000 ≤ c.2.1.toNat ∧ c.2.1.toNat + c.2.2.toNat ≤ 0xA00000) ∨ (0x1310000 ≤ c.2.1.toNat ∧ c.2.1.toNat + c.2.2.toNat ≤ 0x13100FE))
/-- where its answer lies: 1024 bytes of records, then the bytes that they copy from -/
def BODY : Nat := 0x2000400
/-- **the records so far, and what they do**: `M`: the memory before, `N`: after. Whatever else the answer has behind the bytes `s.b` -/
structure Made (k : Nat) (M : Mem) (s : C) (N : Mem) : Prop where
  size : s.b.length ≤ 0x100000
  does : ∃ l : List Copy, s.o = recs l ∧ l.length ≤ k ∧ (∀ c ∈ l, Allowed c) ∧ ∀ r : Text, (s.b ++ r).length ≤ 0x200000 → ∀ i < 0x2000000, moves (write M BODY (s.b ++ r)) l i = N i
theorem recs_snoc (l : List Copy) (c : Copy) : recs (l ++ [c]) = cp c.1 c.2.1 c.2.2 (recs l) := by simp [recs]
theorem moves_snoc (M : Mem) (l : List Copy) (c : Copy) : moves M (l ++ [c]) = move (moves M l) c := by simp [moves]
/-- the answer itself is not changed by its records -/
theorem moves_high {l : List Copy} (h : ∀ c ∈ l, Allowed c) : ∀ (M : Mem) (i : Nat), 0x2000000 ≤ i → moves M l i = M i := by
  induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro M i hi
    show moves (move M c) l i = _
    rw [ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) _ _ hi, move, Base.write_off]
    have := (h c (by simp)).2.2; rw [Base.slice_len]; omega
theorem Made.none (M : Mem) (s : C) (ho : s.o = []) (hb : s.b = []) : Made 0 M s M :=
  ⟨by rw [hb]; decide, [], ho, Nat.le_refl _, by simp, fun r _ i hi => by rw [hb]; exact Base.write_off _ _ _ _ (by unfold BODY; omega)⟩
theorem Made.more {k k' M s N} (h : Made k M s N) (hk : k ≤ k') : Made k' M s N := ⟨h.1, by obtain ⟨l, a, b, c⟩ := h.2; exact ⟨l, a, by omega, c⟩⟩
theorem slice_ext {w w' : Mem} {a n a' : Nat} (h : ∀ i < n, w (a + i) = w' (a' + i)) : slice w a n = slice w' a' n := by
  unfold slice; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem write_same {w w' : Mem} {a : Nat} {l : Text} {i : Nat} (h : w i = w' i) : write w a l i = write w' a l i := by unfold write; split; rfl; exact h
/-- one more copy, of `n` bytes that are in the answer, `x` begins with them -/
theorem Made.put {k M s N} (h : Made k M s N) (t n : UInt64) (x : Text) {s' : C} (hs : (s.b ++ x).length ≤ 0x100000) (hn : n.toNat ≤ x.length) (ho : s'.o = cp (bODY + len s.b) t n s.o) (hb : s'.b = s.b ++ x)
    (ht : t.toNat + n.toNat ≤ 0x100000 ∨ (0x300000 ≤ t.toNat ∧ t.toNat + n.toNat ≤ 0xA00000) ∨ (0x1310000 ≤ t.toNat ∧ t.toNat + n.toNat ≤ 0x13100FE)) : Made (k + 1) M s' (write N t.toNat (x.take n.toNat)) := by
  obtain ⟨h1, l, a, b, c, d⟩ := h; simp only [List.length_append] at hs
  have e : (bODY + len s.b).toNat = BODY + s.b.length := by rw [UInt64.toNat_add, Parse.len_eq (by omega)]; show (0x2000400 + _) % _ = _; unfold BODY; omega
  refine ⟨by rw [hb]; simp; omega, l ++ [(_, t, n)], by rw [recs_snoc, ho, a], by simp; omega, fun q hq => ?_, fun r hr i hi => ?_⟩
  · rcases List.mem_append.1 hq with q | q
    · exact c _ q
    · rw [List.mem_singleton.1 q]; unfold Allowed; dsimp only; rw [e]; exact ⟨by unfold BODY; omega, by unfold BODY; omega, ht⟩
  · rw [moves_snoc, move, hb]
    have : slice (moves (write M BODY (s.b ++ x ++ r)) l) (bODY + len s.b).toNat n.toNat = x.take n.toNat := by
      rw [e, slice_ext (a' := BODY + s.b.length) (w' := write M BODY (s.b ++ (x ++ r))) (fun i _ => by rw [moves_high c _ _ (by unfold BODY; omega), List.append_assoc]), Base.slice_part _ _ _ _ _ (by simp; omega)]
      rw [List.drop_left, List.take_append_of_le_length hn]
    rw [this]; exact write_same (by rw [List.append_assoc]; exact d _ (by rw [← List.append_assoc, ← hb]; exact hr) i hi)
theorem Made.put' {k M s N} (h : Made k M s N) (t : UInt64) (x : Text) {s' : C} (hs : (s.b ++ x).length ≤ 0x100000) (ho : s'.o = cp (bODY + len s.b) t (len s'.b - len s.b) s.o) (hb : s'.b = s.b ++ x)
    (ht : t.toNat + x.length ≤ 0x100000 ∨ (0x300000 ≤ t.toNat ∧ t.toNat + x.length ≤ 0xA00000) ∨ (0x1310000 ≤ t.toNat ∧ t.toNat + x.length ≤ 0x13100FE)) : Made (k + 1) M s' (write N t.toNat x) := by
  have l1 : s.b.length + x.length ≤ 0x100000 := by simpa using hs
  have e : (len s'.b - len s.b).toNat = x.length := by
    have a := Parse.len_eq (x := s'.b) (by rw [hb]; simp; omega); have b := Parse.len_eq (x := s.b) (by omega); rw [hb] at a
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hb, a, b]; simp)), hb, a, b]; simp
  have := h.put t _ x hs (by rw [e]; exact Nat.le_refl _) ho hb (by rw [e]; exact ht); rwa [e, List.take_length] at this
/-- one more copy, of bytes that lie below -/
theorem Made.copy {k M s N} (h : Made k M s N) (a t n : UInt64) {s' : C} (ho : s'.o = cp a t n s.o) (hb : s'.b = s.b) (ha : a.toNat + n.toNat ≤ 0x2000000) (hd : a.toNat + n.toNat ≤ t.toNat ∨ t.toNat + n.toNat ≤ a.toNat)
    (ht : t.toNat + n.toNat ≤ 0x100000 ∨ (0x300000 ≤ t.toNat ∧ t.toNat + n.toNat ≤ 0xA00000) ∨ (0x1310000 ≤ t.toNat ∧ t.toNat + n.toNat ≤ 0x13100FE)) : Made (k + 1) M s' (write N t.toNat (slice N a.toNat n.toNat)) := by
  obtain ⟨h1, l, a1, b, c, d⟩ := h
  refine ⟨by rw [hb]; exact h1, l ++ [(a, t, n)], by rw [recs_snoc, ho, a1], by simp; omega, fun q hq => ?_, fun r hr i hi => ?_⟩
  · rcases List.mem_append.1 hq with q | q
    · exact c _ q
    · rw [List.mem_singleton.1 q]; unfold Allowed; dsimp only; exact ⟨by omega, hd, ht⟩
  · rw [hb] at hr; rw [moves_snoc, move, hb, show slice (moves (write M BODY (s.b ++ r)) l) a.toNat n.toNat = slice N a.toNat n.toNat from slice_ext fun i hi => d r hr _ (by omega)]; exact write_same (d r hr i hi)
/-- only the numbers are others -/
theorem Made.same {k M s N} (h : Made k M s N) {s' : C} (ho : s'.o = s.o) (hb : s'.b = s.b) : Made k M s' N := ⟨by rw [hb]; exact h.1, by rw [ho, hb]; exact h.2⟩
/-! ## What it can ask for -/
inductive What where
  | next                       -- that it is started again
  | much                       -- `shell` hears: it is too much work
  | file (n t : UInt64)        -- what is at the path of `n` bytes at `pTH`, to go to `t`
  | run (p n : UInt64)         -- program `p` on the first `n` bytes
/-- `l`, `b`: its records, and the bytes they copy from; `st`: its state -/
structure Ask where
  l : List Copy
  b : Text
  st : Text
  w : What
def What.more (w : What) (o : Text) : Text := match w with
  | .much => tell 53 0 0 0 rAW 0 o | .next => tell 54 4 0 0 rAW 0 o | .file n t => want n t o | .run p n => exec p n o
def Ask.bytes (a : Ask) : Text := answer (a.w.more (who 54 (len a.st) rAW 64 (cp (bODY + len a.b) sCA (len a.st) (recs a.l)))) (a.b ++ a.st)
/-- the memory when its records are done -/
def Ask.mem (a : Ask) (M : Mem) : Mem := moves (write M BODY (a.b ++ a.st)) a.l
/-- **all its records stay inside**, there are not too many, and its state is not too long -/
structure Ask.Good (a : Ask) : Prop where
  few : a.l.length ≤ 16
  allowed : ∀ c ∈ a.l, Allowed c
  state : a.st.length ≤ 0xF0000
  body : a.b.length ≤ 0x100000
  run : ∀ p n, a.w = .run p n → n.toNat ≤ 0x100000 ∧ p.toNat < 2 ^ 32
/-- the places of `call` are as they were, but not the `n` bytes from `t` on -/
def Kept (t n : Nat) (M M' : Mem) : Prop := ∀ i, 0x300000 ≤ i → i < 0xA00000 → i < t ∨ t + n ≤ i → M' i = M i
def lastOf (t : Text) : UInt8 := t.getLast?.getD 0
/-- **what may come**, with the event and the memory then. `D`: the disk, `P`: the programs; `gone`: the disk of this file was taken out -/
inductive Hears (D : Disk) (P : Nat → Text → Option Text) : What → Mem → Text → Text → Mem → Bool → Prop
  | next {M M'} (b n) : Kept 0 0 M M' → n < 2 ^ 32 → Hears D P .next M (eventB 4 b n) [] M' false
  | file {M M' n t f} : D (slice M pTH.toNat n.toNat) = some f → n.toNat ≤ 254 → f.length ≤ 900000 → Kept t.toNat f.length M M' → slice M' t.toNat f.length = f → Hears D P (.file n t) M (eventB 1 (lastOf f) f.length) (f.take 64) M' false
  | nofile {M M' n t} (b k) : n.toNat ≤ 254 → D (slice M pTH.toNat n.toNat) = none → Kept t.toNat 900000 M M' → k < 2 ^ 32 → Hears D P (.file n t) M (eventB 2 b k) [] M' false
  | longname {M M' n t} (b k) : 254 < n.toNat → Kept t.toNat 900000 M M' → k < 2 ^ 32 → Hears D P (.file n t) M (eventB 2 b k) [] M' false
  | bigfile {M M' n t f} (b k) : D (slice M pTH.toNat n.toNat) = some f → n.toNat ≤ 254 → 900000 < f.length → Kept t.toNat 900000 M M' → k < 2 ^ 32 → Hears D P (.file n t) M (eventB 3 b k) [] M' false
  | gone {M M' n t} (b k) : n.toNat ≤ 254 → Kept t.toNat 900000 M M' → k < 2 ^ 32 → Hears D P (.file n t) M (eventB 6 b k) [] M' true
  | ran {M M' p n o} : P p.toNat (slice M 0 n.toNat) = some o → o.length ≤ 900001 → Kept 0 0 M M' → slice M' rAW.toNat o.length = o → Hears D P (.run p n) M (eventB 1 (lastOf o) o.length) (o.take 64) M' false
  | failed {M M' p n} (b k) : (∀ o, P p.toNat (slice M 0 n.toNat) = some o → 900001 < o.length) → Kept 0 0 M M' → k < 2 ^ 32 → Hears D P (.run p n) M (eventB 0 b k) [] M' false
/-- something may always come -/
theorem hears_some (D : Disk) (P : Nat → Text → Option Text) (w : What) (M : Mem) (hw : w ≠ .much) (ht : ∀ n t, w = .file n t → t.toNat < 2 ^ 32) : ∃ ev see M' g, Hears D P w M ev see M' g := by
  have k0 : ∀ t n, Kept t n M M := fun t n i _ _ _ => rfl
  cases w with
  | next => exact ⟨_, _, _, _, .next 0 0 (k0 _ _) (by decide)⟩
  | much => exact absurd rfl hw
  | file n t => by_cases h : n.toNat ≤ 254
                · exact ⟨_, _, _, _, .gone 0 0 h (k0 _ _) (by decide)⟩
                · exact ⟨_, _, _, _, .longname 0 0 (by omega) (k0 _ _) (by decide)⟩
  | run p n =>
    by_cases h : ∃ o, P p.toNat (slice M 0 n.toNat) = some o ∧ o.length ≤ 900001
    · obtain ⟨o, h1, h2⟩ := h
      exact ⟨_, _, _, _, .ran (M' := write M rAW.toNat o) h1 h2 (fun i h _ _ => Base.write_off _ _ _ _ (by show ¬(0x200000 ≤ i ∧ i < 0x200000 + _); omega)) (Base.slice_write _ _ _)⟩
    · exact ⟨_, _, _, _, .failed 0 0 (fun o q => Nat.lt_of_not_le fun z => h ⟨o, q, z⟩) (k0 _ _) (by decide)⟩
/-- **the end**: `shell` hears that it was too much, or gets the status and the work that is left; and what `step` shows: the output, at `rES`, the words, and the messages -/
inductive End where | much | done (status : UInt8) (left : Nat) (out said : Text)
/-- the last answer: event 8 for `step`; at `rOW` it finds the words `T` of the pipeline and the messages -/
def endBytes (T : Text) (st lf : UInt64) (out said : Nat) : Text :=
  let b := le4 out ++ (le4 T.length ++ T)
  answer (tell 0 8 st lf rOW (len b + UInt64.ofNat said) (cp mSG (rOW + len b) (UInt64.ofNat said) (cp bODY rOW (len b) []))) b
/-- **program `p` is named in the words `T`**: `T` has a 21, which begins a tool, and then the name of this program. The words come from `shell`, which has them from what was typed -/
def Own (T : Text) (p : Nat) : Prop := ∃ a n r, T = a ++ 21 :: (n ++ 15 :: r) ∧ n ∈ Prompt.toolNames [] ∧ p = progOf n
/-- **`call` is started with `x`, on the memory `M`; whatever comes, it comes to an end `E` with `R g E`.** `T`: the words of the pipeline. `g`: was a disk taken out? And it runs only programs that `T` names, whatever the files and the tools give -/
inductive Goes (D : Disk) (P : Nat → Text → Option Text) (T : Text) (R : Bool → End → Prop) : Bool → Text → Mem → Prop
  | much {g x M} (a : Ask) : m x = a.bytes → a.w = .much → a.Good → R g .much → Goes D P T R g x M
  | over {g x M} (st : UInt8) (lf : UInt64) (out said : Text) : m x = endBytes T st.toUInt64 lf out.length said.length → lf.toNat < 2 ^ 32 → out.length ≤ 900000 → said.length ≤ 900000 → slice M rES.toNat out.length = out → slice M mSG.toNat said.length = said → R g (.done st lf.toNat out said) → Goes D P T R g x M
  | step {g x M} (a : Ask) : m x = a.bytes → a.w ≠ .much → a.Good → (∀ p n, a.w = .run p n → Own T p.toNat) → (∃ ev see M' g', Hears D P a.w (a.mem M) ev see M' g') → (∀ ev see M' g', Hears D P a.w (a.mem M) ev see M' g' → Goes D P T R (g || g') (ev ++ (a.st ++ see)) M') → Goes D P T R g x M
end Call
