-- SPDX-License-Identifier: GPL-2.0-only
import Way
/-! # One thin slice of the whole: down with `iretq`, up with a trap, on our own bytes
`save_flat` and `load_flat`: what the code of way.S does on Kraken's flat memory. `up_way`: a trap out of ring 3 (Level.lean), then our bytes in ring 0 (Flat.lean): the program lies on the stack, all of its registers. `down_way`: from there our bytes and `iretq`: the program runs in ring 3 with these registers. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch)
open Proven.Top X86K JT
/-! ## Many steps -/
theorem flats_front {W : Nat → Bool} {fetch : Fetch} : ∀ (n : Nat) (c : Nat → Choice × Bool) (k : (MachineData × Int64) × DataMem), flats W fetch c (n + 1) k = (flat W fetch (c 0) k).bind (flats W fetch (fun i => c (i + 1)) n) := by
  intro n; induction n with
  | zero => intro c k; show (some k).bind _ = _; rw [Option.bind_some]; cases flat W fetch (c 0) k <;> rfl
  | succ n ih => intro c k; show (flats W fetch c (n + 1) k).bind _ = _; rw [ih]; cases flat W fetch (c 0) k <;> rfl
/-- from there our code comes, whatever it gets from outside, to a state with `Q`; and at each moment on the way, the first and the last too, `J` holds -/
def GoesJ (W : Nat → Bool) (C : Code) (J : MachineData → Nat → Mem → Prop) (d : MachineData) (o : Nat) (m : Mem) (Q : MachineData → Nat → Mem → Prop) : Prop :=
  ∀ (c : Nat → Choice), ∃ (n : Nat) (d' : MachineData) (o' : Nat) (m' : Mem), (flats W C.fetch (fun i => (c i, false)) n (At W C d o m) = some (At W C d' o' m')) ∧ (Q d' o' m') ∧
    (∀ (j : Nat), j ≤ n → ∃ (e : MachineData) (x : Nat) (y : Mem), (flats W C.fetch (fun i => (c i, false)) j (At W C d o m) = some (At W C e x y)) ∧ (J e x y))
/-- the same without a word about the way -/
def Goes (W : Nat → Bool) (C : Code) (d : MachineData) (o : Nat) (m : Mem) (Q : MachineData → Nat → Mem → Prop) : Prop := GoesJ W C (fun _ _ _ => True) d o m Q
section
variable {W : Nat → Bool} {C : Code} {d : MachineData} {o : Nat} {m : Mem} {Q : MachineData → Nat → Mem → Prop}
variable {J : MachineData → Nat → Mem → Prop}
theorem GoesJ.here (j : J d o m) (h : Q d o m) : GoesJ W C J d o m Q := fun _ => ⟨0, d, o, m, rfl, h, fun i hi => by cases Nat.le_zero.1 hi; exact ⟨d, o, m, rfl, j⟩⟩
theorem GoesJ.step {P : MachineData → Nat → Mem → Prop} (j : J d o m) (h : ∀ (c : Choice), ∃ (d' : MachineData) (o' : Nat) (m' : Mem), (flat W C.fetch (c, false) (At W C d o m) = some (At W C d' o' m')) ∧ (P d' o' m')) (k : ∀ (d' : MachineData) (o' : Nat) (m' : Mem), P d' o' m' → GoesJ W C J d' o' m' Q) : GoesJ W C J d o m Q := fun c => by
  obtain ⟨d', o', m', h1, h2⟩ := h (c 0); obtain ⟨n, e, x, y, h3, h4, h5⟩ := k d' o' m' h2 fun i => c (i + 1)
  refine ⟨n + 1, e, x, y, by rw [flats_front, h1]; exact h3, h4, fun i hi => ?_⟩
  cases i with
  | zero => exact ⟨d, o, m, rfl, j⟩
  | succ i => obtain ⟨a, b, z, g1, g2⟩ := h5 i (by omega); exact ⟨a, b, z, by rw [flats_front, h1]; exact g1, g2⟩
/-- after an instruction that `Gives` registers `f` and memory `m'` -/
theorem GoesJ.gives {f : Nat → UInt64} {o' : Nat} {m' : Mem} (j : J d o m) (h : ∀ (c : Choice), Gives W C c d o m f o' m') (k : ∀ (d' : MachineData), (∀ (k : Nat), k < 16 → rg d' k = f k) → d'.zmms = d.zmms → GoesJ W C J d' o' m' Q) : GoesJ W C J d o m Q :=
  .step (P := fun d' a b => (a = o') ∧ (b = m') ∧ (∀ (k : Nat), k < 16 → rg d' k = f k) ∧ (d'.zmms = d.zmms)) j (fun c => by obtain ⟨d', h1, h2, h3⟩ := h c; exact ⟨d', _, _, h1, rfl, rfl, h2, h3⟩) fun d' _ _ ⟨a, b, h1, h2⟩ => by subst a b; exact k d' h1 h2
theorem GoesJ.after {R : MachineData → Nat → Mem → Prop} (h : GoesJ W C J d o m R) (k : ∀ (d' : MachineData) (o' : Nat) (m' : Mem), R d' o' m' → GoesJ W C J d' o' m' Q) : GoesJ W C J d o m Q := fun c => by
  obtain ⟨n, d', o', m', h1, h2, h6⟩ := h c; obtain ⟨n2, e, x, y, h3, h4, h5⟩ := k _ _ _ h2 fun i => c (n + i)
  have more : ∀ (n2 : Nat) (c : Nat → Choice × Bool) (k : (MachineData × Int64) × DataMem), flats W C.fetch c (n + n2) k = (flats W C.fetch c n k).bind (flats W C.fetch (fun i => c (n + i)) n2) := by
    intro n2; induction n2 with
    | zero => intro c k; show flats W C.fetch c n k = _; cases flats W C.fetch c n k <;> rfl
    | succ n2 ih => intro c k; show (flats W C.fetch c (n + n2) k).bind _ = _; rw [ih]; cases flats W C.fetch c n k <;> rfl
  refine ⟨n + n2, e, x, y, by rw [more, h1]; exact h3, h4, fun i hi => ?_⟩
  by_cases z : i ≤ n
  · exact h6 i z
  · obtain ⟨a, b, w, g1, g2⟩ := h5 (i - n) (by omega); exact ⟨a, b, w, by rw [show i = n + (i - n) by omega, more, h1]; exact g1, g2⟩
theorem Goes.here (h : Q d o m) : Goes W C d o m Q := GoesJ.here trivial h
theorem Goes.step {P : MachineData → Nat → Mem → Prop} (h : ∀ (c : Choice), ∃ (d' : MachineData) (o' : Nat) (m' : Mem), (flat W C.fetch (c, false) (At W C d o m) = some (At W C d' o' m')) ∧ (P d' o' m')) (k : ∀ (d' : MachineData) (o' : Nat) (m' : Mem), P d' o' m' → Goes W C d' o' m' Q) : Goes W C d o m Q := GoesJ.step trivial h k
theorem Goes.gives {f : Nat → UInt64} {o' : Nat} {m' : Mem} (h : ∀ (c : Choice), Gives W C c d o m f o' m') (k : ∀ (d' : MachineData), (∀ (k : Nat), k < 16 → rg d' k = f k) → d'.zmms = d.zmms → Goes W C d' o' m' Q) : Goes W C d o m Q := GoesJ.gives trivial h k
theorem Goes.after {R : MachineData → Nat → Mem → Prop} (h : Goes W C d o m R) (k : ∀ (d' : MachineData) (o' : Nat) (m' : Mem), R d' o' m' → Goes W C d' o' m' Q) : Goes W C d o m Q := GoesJ.after h k
end
/-! ## Our code in memory -/
/-- all bytes of `way` at `base`, inside of the window -/
structure Lies (W : Nat → Bool) (base : Nat) (m : Mem) : Prop where
  room : base + 0x2000 < 2 ^ 63
  there : ∀ (o : Nat) (l : List UInt8), wayLines o = some l → ∀ (i : Nat) (h : i < l.length), (W (base + o + i) = true) ∧ (m (base + o + i) = l[i])
theorem inRow_in {o : Nat} {L : List (List UInt8)} {x : Nat} {l : List UInt8} (h : inRow o L x = some l) : l ∈ L := by
  induction L generalizing o with
  | nil => cases h
  | cons a L ih => unfold inRow at h; split at h; cases h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih h)
theorem inRow_end {o : Nat} {L : List (List UInt8)} {x : Nat} {l : List UInt8} (h : inRow o L x = some l) : x + l.length ≤ o + (L.map List.length).sum := by
  induction L generalizing o with
  | nil => cases h
  | cons a L ih =>
    unfold inRow at h; rw [List.map_cons, List.sum_cons]; split at h
    · rename_i e; cases h; omega
    · have := ih h; omega
/-- every instruction ends before 0x1200 -/
theorem way_end {o : Nat} {l : List UInt8} (h : wayLines o = some l) : o + l.length ≤ 0x1200 := by
  unfold wayLines at h; split at h
  · rename_i q; have : l.length ≤ 5 := by
      unfold piece at h; repeat' split at h
      all_goals first | (cases h; exact Nat.le_refl 5) | (cases h; decide) | cases h
    omega
  · split at h
    · have := inRow_end h; rw [show 0x1000 + (save.map List.length).sum = 0x1017 by decide] at this; omega
    · split at h
      · have := inRow_end h; rw [show 0x1040 + (load.map List.length).sum = 0x107A by decide] at this; omega
      · split at h
        · have := inRow_end h; simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at this; omega
        · split at h
          · have := inRow_end h; rw [show 0x1090 + (marksCode.map List.length).sum = 0x1123 by decide] at this; omega
          · have := inRow_end h; rw [show 0x1123 + (onceCode.map List.length).sum = 0x11C4 by decide] at this; omega
section
variable {W : Nat → Bool} {base : Nat} {m : Mem}
def ours' (base : Nat) : Code := ⟨base, wayLines⟩
theorem Lies.next (L : Lies W base m) {o : Nat} {l : List UInt8} (h : wayLines o = some l) : Next W (ours' base) m o l :=
  ⟨h, by have := way_end h; have := L.room; show base + o + _ < _; omega, L.there o l h⟩
theorem Lies.keep (L : Lies W base m) {m' : Mem} (h : ∀ (q : Nat), base ≤ q → q < base + 0x1200 → m' q = m q) : Lies W base m' :=
  ⟨L.room, fun o l e i hi => by have := way_end e; rw [h _ (by omega) (by omega)]; exact L.there o l e i hi⟩
/-! ## Many `push`, many `pop` -/
theorem read_congr {m m' : Mem} {a : Nat} (h : ∀ (j : Nat), j < 8 → m' (a + j) = m (a + j)) : read8 m' a = read8 m a := congrArg UInt64.ofNat (word_congr h)
attribute [local irreducible] rg read8
/-- from the distance `o` on: one instruction for each register of `L` -/
def Rows (f : Nat → List UInt8) : Nat → List Nat → Prop
  | _, [] => True
  | o, r :: L => (wayLines o = some (f r)) ∧ Rows f (o + (f r).length) L
def size (f : Nat → List UInt8) (L : List Nat) : Nat := (L.map fun r => (f r).length).sum
theorem dec_push {r : Nat} (h : r < 16) (pc : Int64) : decode pc (pushes r) = some (dW (.push (.reg (x86R64 r))) (pushes r).length) := by cases16 h <;> rfl
theorem dec_pop {r : Nat} (h : r < 16) (pc : Int64) : decode pc (pops r) = some (dW (.pop (.reg (x86R64 r))) (pops r).length) := by cases16 h <;> rfl
/-- the bytes from `a` to `b` lie in the window, and not in our code -/
def Room (W : Nat → Bool) (base a b : Nat) : Prop := (b ≤ 2 ^ 64) ∧ (∀ (q : Nat), a ≤ q → q < b → (W q = true) ∧ (q < base ∨ base + 0x1200 ≤ q))
theorem Room.has {a b x : Nat} (R : Room W base a b) (h1 : a ≤ x) (h2 : x + 8 ≤ b) : Has W x := ⟨by have := R.1; omega, fun j hj => (R.2 _ (by omega) (by omega)).1⟩
theorem sub8 {x : UInt64} {S : Nat} (h : x.toNat = S) (l : 8 ≤ S) : (x - 8).toNat = S - 8 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h]; exact l)), h]; rfl
/-- at each moment: rsp lies between `a` and `b`, a multiple of 8 below `b`; and only there memory differs from `m0` -/
def Calm (a b : Nat) (m0 : Mem) (d : MachineData) (_ : Nat) (m : Mem) : Prop := (a ≤ (rg d 4).toNat) ∧ ((rg d 4).toNat ≤ b) ∧ ((b - (rg d 4).toNat) % 8 = 0) ∧ (∀ (q : Nat), (q < a ∨ b ≤ q) → m q = m0 q)
theorem Calm.wide {a b a' b' o : Nat} {m0 m0' : Mem} {d : MachineData} {m : Mem} (h : Calm a b m0 d o m) (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : (b' - b) % 8 = 0) (h4 : ∀ (q : Nat), (q < a' ∨ b' ≤ q) → m0 q = m0' q) : Calm a' b' m0' d o m := by
  obtain ⟨g1, g2, g3, g4⟩ := h; exact ⟨by omega, by omega, by omega, fun q hq => (g4 q (by omega)).trans (h4 q hq)⟩
/-- rsp is `x` now, and memory is as it was -/
theorem Calm.now {a b x o : Nat} {d : MachineData} {m : Mem} (h : (rg d 4).toNat = x) (h1 : a ≤ x) (h2 : x ≤ b) (h3 : (b - x) % 8 = 0) : Calm a b m d o m := ⟨by omega, by omega, by rw [h]; exact h3, fun _ _ => rfl⟩
theorem GoesJ.wide {W : Nat → Bool} {C : Code} {J J' : MachineData → Nat → Mem → Prop} {d : MachineData} {o : Nat} {m : Mem} {Q : MachineData → Nat → Mem → Prop} (h : GoesJ W C J d o m Q) (w : ∀ (d : MachineData) (o : Nat) (m : Mem), J d o m → J' d o m) : GoesJ W C J' d o m Q := fun c => by
  obtain ⟨n, d', o', m', h1, h2, h3⟩ := h c; exact ⟨n, d', o', m', h1, h2, fun j hj => by obtain ⟨e, x, y, g1, g2⟩ := h3 j hj; exact ⟨e, x, y, g1, w _ _ _ g2⟩⟩
theorem push_row : ∀ (L : List Nat) {d : MachineData} {o : Nat} {m : Mem} {S : Nat}, (∀ (r : Nat), r ∈ L → (r < 16) ∧ (r ≠ 4)) → Rows pushes o L → Lies W base m → (rg d 4).toNat = S → 8 * L.length ≤ S → Room W base (S - 8 * L.length) S →
    GoesJ W (ours' base) (Calm (S - 8 * L.length) S m) d o m fun d' o' m' => (o' = o + size pushes L) ∧ ((rg d' 4).toNat = S - 8 * L.length) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → rg d' k = rg d k) ∧ (d'.zmms = d.zmms) ∧
      (∀ (i : Nat) (h : i < L.length), read8 m' (S - 8 * (i + 1)) = rg d L[i]) ∧ (∀ (q : Nat), (q < S - 8 * L.length ∨ S ≤ q) → m' q = m q) := by
  intro L; induction L with
  | nil => intro d o m S _ _ A hS _ _; exact .here (.now hS (Nat.sub_le _ _) (Nat.le_refl _) (by simp)) ⟨rfl, hS, fun _ _ _ => rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | cons r L ih =>
    intro d o m S hr rows A hS big R; obtain ⟨r1, r2⟩ := hr r List.mem_cons_self; obtain ⟨w, rows⟩ := rows; simp only [List.length_cons] at big R ⊢
    have s8 := sub8 hS (by omega)
    refine .gives (.now hS (by omega) (Nat.le_refl _) (by rw [Nat.sub_self])) (fun c => f_push (A.next w) (dec_push r1 _) (by rw [s8]; exact R.has (by omega) (by omega))) fun d1 g1 z1 => ?_
    rw [s8]
    have A1 : Lies W base (put8 m (S - 8) (rg d r)) := A.keep fun q h1 h2 => by unfold put8; rw [if_neg]; intro z; have := (R.2 q (by omega) (by omega)).2; omega
    have S1 : (rg d1 4).toNat = S - 8 := by rw [g1 4 (by decide)]; unfold set; rw [if_pos rfl]; exact s8
    refine ((ih (fun q h => hr q (List.mem_cons_of_mem _ h)) rows A1 S1 (by omega) ⟨by have := R.1; omega, fun q h1 h2 => R.2 q (by omega) (by omega)⟩).wide fun _ _ _ h => h.wide (by omega) (by omega) (by omega) fun q hq => by unfold put8; rw [if_neg (by omega)]).after fun d2 o2 m2 ⟨q1, q2, q3, q4, q5, q6⟩ => .here ⟨by omega, by omega, by omega, fun q hq => (q6 q (by omega)).trans (by unfold put8; rw [if_neg (by omega)])⟩ ?_
    have same : ∀ (k : Nat), k < 16 → k ≠ 4 → rg d1 k = rg d k := fun k h1 h2 => by rw [g1 k h1]; unfold set; rw [if_neg h2]
    refine ⟨by rw [q1]; simp [size, Nat.add_assoc], by rw [q2]; omega, fun k h1 h2 => (q3 k h1 h2).trans (same k h1 h2), q4.trans z1, fun i hi => ?_, fun q h => ?_⟩
    · cases i with
      | zero =>
        have h := read_put m (S - 8) (rg d r); rw [List.getElem_cons_zero, show S - 8 * (0 + 1) = S - 8 by omega]
        exact (read_congr fun j hj => q6 _ (.inr (by omega))).trans h
      | succ i =>
        have h := q5 i (by omega); rw [List.getElem_cons_succ]
        obtain ⟨u1, u2⟩ := hr L[i] (List.mem_cons_of_mem _ (List.getElem_mem _)); exact (congrArg (read8 m2) (by omega)).trans (h.trans (same _ u1 u2))
    · rw [q6 q (by omega)]; unfold put8; rw [if_neg (by omega)]
theorem add8 {x : UInt64} {S : Nat} (h : x.toNat = S) (l : S + 8 < 2 ^ 64) : (x + 8).toNat = S + 8 := by rw [UInt64.toNat_add, h]; exact Nat.mod_eq_of_lt l
theorem pop_row : ∀ (L : List Nat) {d : MachineData} {o : Nat} {m : Mem} {S : Nat}, (∀ (r : Nat), r ∈ L → (r < 16) ∧ (r ≠ 4)) → L.Nodup → Rows pops o L → Lies W base m → (rg d 4).toNat = S → S + 8 * L.length < 2 ^ 64 → (∀ (q : Nat), S ≤ q → q < S + 8 * L.length → W q = true) →
    GoesJ W (ours' base) (Calm S (S + 8 * L.length) m) d o m fun d' o' m' => (o' = o + size pops L) ∧ ((rg d' 4).toNat = S + 8 * L.length) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → k ∉ L → rg d' k = rg d k) ∧ (d'.zmms = d.zmms) ∧
      (∀ (i : Nat) (h : i < L.length), rg d' L[i] = read8 m (S + 8 * i)) ∧ (m' = m) := by
  intro L; induction L with
  | nil => intro d o m S _ _ _ A hS _ _; exact .here (.now hS (Nat.le_refl _) (Nat.le_add_right _ _) (by simp)) ⟨rfl, hS, fun _ _ _ _ => rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _), rfl⟩
  | cons r L ih =>
    intro d o m S hr nd rows A hS big R; obtain ⟨r1, r2⟩ := hr r List.mem_cons_self; obtain ⟨w, rows⟩ := rows; simp only [List.length_cons] at big R ⊢; obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    refine .gives (.now hS (Nat.le_refl _) (by omega) (by omega)) (fun c => f_pop (A.next w) (dec_pop r1 _) r1 (by rw [hS]; exact ⟨by omega, fun j hj => R _ (by omega) (by omega)⟩)) fun d1 g1 z1 => ?_
    rw [hS] at g1
    have S1 : (rg d1 4).toNat = S + 8 := by rw [g1 4 (by decide)]; unfold set; rw [if_neg (fun e => r2 e.symm), if_pos rfl]; exact add8 hS (by omega)
    refine ((ih (fun q h => hr q (List.mem_cons_of_mem _ h)) n2 rows A S1 (by omega) fun q h1 h2 => R q (by omega) (by omega)).wide fun _ _ _ h => h.wide (by omega) (by omega) (by omega) fun _ _ => rfl).after fun d2 o2 m2 ⟨q1, q2, q3, q4, q5, q6⟩ => .here ⟨by omega, by omega, by omega, fun q _ => by rw [q6]⟩ ?_
    refine ⟨by rw [q1]; simp [size, Nat.add_assoc], by rw [q2]; omega, fun k h1 h2 h3 => ?_, q4.trans z1, fun i hi => ?_, q6⟩
    · rw [q3 k h1 h2 fun h => h3 (List.mem_cons_of_mem _ h), g1 k h1]; unfold set; rw [if_neg (fun e => h3 (by rw [e]; exact List.mem_cons_self)), if_neg h2]
    · cases i with
      | zero => rw [List.getElem_cons_zero, q3 r r1 r2 n1, g1 r r1]; unfold set; rw [if_pos rfl]; rfl
      | succ i => rw [List.getElem_cons_succ, q5 i (by omega)]; congr 1; omega
/-! ## `save` and `load` on the flat memory -/
theorem num_small : ∀ (n : Nat), n < 4097 → x86Imm32 (.ofNat n) (.ofNat (n / 256)) (.ofNat (n / 65536)) (.ofNat (n / 16777216)) = Int64.ofNat n := by decide +kernel
theorem dec_pushi {n : Nat} (h : n < 4097) (pc : Int64) : decode pc (0x68 :: le4 n) = some (dW (.push (.imm (.int64 (Int64.ofNat n)))) 5) := by rw [← num_small n h]; rfl
theorem dec_jmp {n : Nat} (h : n < 4097) (pc : Int64) : decode pc (0xE9 :: le4 n) = some (dW (.jmp (.rel (.int64 (Int64.ofNat n)))) 5) := by rw [← num_small n h]; rfl
/-- **a stopped program**: what lies below `S`, the end of the stack for the way up. `f`: the frame that it goes on with; `regs`: its registers by Intel's numbers; `n`, `code`: the trap -/
structure Stopped (S : Nat) (m : Mem) (f : Frame) (regs : Nat → UInt64) (n : Nat) (code : Option Nat) : Prop where
  ss : word m (S - 8) = f.ss
  rsp : word m (S - 16) = f.rsp
  flags : word m (S - 24) = f.flags
  cs : word m (S - 32) = f.cs
  rip : word m (S - 40) = f.rip
  code : word m (S - 48) = code.getD 0
  number : word m (S - 56) = n
  regs : ∀ (i : Nat) (h : i < 15), read8 m (S - 56 - 8 * (i + 1)) = regs (order[i]'h)
/-- from piece `n` to the end of `save` -/
theorem save_flat {d : MachineData} {n S : Nat} (hn : n < 256) (ns : stops n = false) (A : Lies W base m) (big : 176 ≤ S) (R : Room W base (S - 176) S) (hS : (rg d 4).toNat = if coded n then S - 48 else S - 40) :
    GoesJ W (ours' base) (Calm (S - 176) (S - 40) m) d (16 * n) m fun d' o' m' => (o' = 0x1017) ∧ ((rg d' 4).toNat = S - 176) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → rg d' k = rg d k) ∧ (d'.zmms = d.zmms) ∧
      (word m' (S - 48) = if coded n then word m (S - 48) else 0) ∧ (word m' (S - 56) = n) ∧ (∀ (i : Nat) (h : i < 15), read8 m' (S - 56 - 8 * (i + 1)) = rg d (order[i]'h)) ∧ (∀ (q : Nat), (q < S - 176 ∨ S - 40 ≤ q) → m' q = m q) := by
  -- from `push n` on: at the distance `x` in the piece, with rsp at S - 48
  have rest : ∀ (x : Nat) (d : MachineData) (m : Mem), wayLines (16 * n + x) = some (0x68 :: le4 n) → wayLines (16 * n + x + 5) = some (0xE9 :: le4 (4096 - (16 * n + x + 10))) → x ≤ 5 → Lies W base m → (rg d 4).toNat = S - 48 →
      GoesJ W (ours' base) (Calm (S - 176) (S - 40) m) d (16 * n + x) m fun d' o' m' => (o' = 0x1017) ∧ ((rg d' 4).toNat = S - 176) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → rg d' k = rg d k) ∧ (d'.zmms = d.zmms) ∧ (word m' (S - 56) = n) ∧ (∀ (i : Nat) (h : i < 15), read8 m' (S - 56 - 8 * (i + 1)) = rg d (order[i]'h)) ∧ (∀ (q : Nat), (q < S - 176 ∨ S - 48 ≤ q) → m' q = m q) := by
    intro x d m w1 w2 hx A hS
    have s8 : (rg d 4 - 8).toNat = S - 56 := by rw [sub8 hS (by omega)]; omega
    have w8 : ∀ (q : Nat), (q < S - 176 ∨ S - 40 ≤ q) → put8 m (S - 56) (Int64.ofNat n).toUInt64 q = m q := fun q hq => by unfold put8; rw [if_neg (by omega)]
    refine .gives (.now hS (by omega) (by omega) (by omega)) (fun c => f_pushi (A.next w1) (dec_pushi (by omega) _) (by rw [s8]; exact R.has (by omega) (by omega))) fun d1 g1 z1 => ?_
    rw [s8]
    have A1 : Lies W base (put8 m (S - 56) (Int64.ofNat n).toUInt64) := A.keep fun q h1 h2 => by unfold put8; rw [if_neg]; intro z; have := (R.2 q (by omega) (by omega)).2; omega
    have S1 : (rg d1 4).toNat = S - 56 := by rw [g1 4 (by decide)]; unfold set; rw [if_pos rfl]; exact s8
    refine .gives (o' := 0x1000) ⟨by omega, by omega, by omega, w8⟩ (fun c => f_jmp (A1.next w2) (dec_jmp (by omega) _) ?_) fun d2 g2 z2 => ?_
    · rw [← Int64.ofNat_add]; congr 1; show base + (16 * n + x + 5 + 5) + _ = _; have : (ours' base).base = base := rfl; omega
    have same : ∀ (k : Nat), k < 16 → k ≠ 4 → rg d2 k = rg d k := fun k h1 h2 => by rw [g2 k h1, g1 k h1]; unfold set; rw [if_neg h2]
    have S2 : (rg d2 4).toNat = S - 56 := by rw [g2 4 (by decide), g1 4 (by decide)]; unfold set; rw [if_pos rfl]; exact s8
    have len : 8 * order.length = 120 := by decide
    refine ((push_row order (by decide) (show Rows pushes 0x1000 order by unfold order; simp only [Rows]; decide +kernel) A1 S2 (by omega) ⟨by have := R.1; omega, fun q h1 h2 => R.2 q (by omega) (by omega)⟩).wide fun _ _ _ h => h.wide (by omega) (by omega) (by omega) w8).after fun d3 o3 m3 ⟨q1, q2, q3, q4, q5, q6⟩ => .here ⟨by omega, by omega, by omega, fun q hq => (q6 q (by omega)).trans (w8 q hq)⟩ ?_
    refine ⟨by rw [q1]; decide, by rw [q2]; omega, fun k h1 h2 => (q3 k h1 h2).trans (same k h1 h2), q4.trans (z2.trans z1), ?_, fun i hi => ?_, fun q h => ?_⟩
    · have h := congrArg UInt64.toNat (read_put m (S - 56) (Int64.ofNat n).toUInt64); rw [read8_nat] at h
      refine (word_congr fun j hj => q6 _ (.inr (by omega))).trans (h.trans ?_)
      show (Int64.ofNat n).toBitVec.toNat = n; rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    · have hi' : i < order.length := hi; have u := (by decide : ∀ (r : Nat), r ∈ order → (r < 16) ∧ (r ≠ 4)) _ (List.getElem_mem hi'); exact (q5 i hi').trans (same _ u.1 u.2)
    · rw [q6 q (by omega)]; unfold put8; rw [if_neg (by omega)]
  have at0 : ∀ (x : Nat), x < 16 → wayLines (16 * n + x) = piece n x := fun x h => by unfold wayLines; rw [if_pos (by omega), show (16 * n + x) / 16 = n by omega, show (16 * n + x) % 16 = x by omega]
  have pc : ∀ (x : Nat), piece n x = if coded n then (if x = 0 then some (0x68 :: le4 n) else if x = 5 then some (0xE9 :: le4 (4096 - (16 * n + 10))) else none) else if x = 0 then some (0x68 :: le4 0) else if x = 5 then some (0x68 :: le4 n) else if x = 10 then some (0xE9 :: le4 (4096 - (16 * n + 15))) else none := fun x => by unfold piece; rw [if_neg (by rw [ns]; decide)]
  by_cases c : coded n = true
  · rw [if_pos c] at hS
    refine (rest 0 d m (by rw [at0 0 (by decide)]; rw [pc, if_pos c, if_pos rfl]) (by rw [Nat.add_assoc, at0 (0 + 5) (by decide)]; rw [pc, if_pos c, if_neg (by decide), if_pos rfl]) (by decide) A hS).after fun d1 o1 m1 ⟨q1, q2, q3, q4, q5, q6, q7⟩ => .here ⟨by omega, by omega, by omega, fun q hq => q7 q (by omega)⟩ ?_
    exact ⟨q1, q2, q3, q4, by rw [if_pos c]; exact word_congr fun j hj => q7 _ (.inr (by omega)), q5, q6, fun q h => q7 q (by omega)⟩
  · rw [if_neg c] at hS
    have s8 : (rg d 4 - 8).toNat = S - 48 := by rw [sub8 hS (by omega)]; omega
    have w8 : ∀ (q : Nat), (q < S - 176 ∨ S - 40 ≤ q) → put8 m (S - 48) (Int64.ofNat 0).toUInt64 q = m q := fun q hq => by unfold put8; rw [if_neg (by omega)]
    refine .gives (.now hS (by omega) (by omega) (by simp)) (fun c' => f_pushi (A.next (show wayLines (16 * n) = some (0x68 :: le4 0) by rw [show 16 * n = 16 * n + 0 from rfl, at0 0 (by decide)]; rw [pc, if_neg c, if_pos rfl])) (dec_pushi (by decide) _) (by rw [s8]; exact R.has (by omega) (by omega))) fun d1 g1 z1 => ?_
    rw [s8]
    have A1 : Lies W base (put8 m (S - 48) (Int64.ofNat 0).toUInt64) := A.keep fun q h1 h2 => by unfold put8; rw [if_neg]; intro z; have := (R.2 q (by omega) (by omega)).2; omega
    refine ((rest 5 d1 _ (by rw [at0 5 (by decide)]; rw [pc, if_neg c, if_neg (by decide), if_pos rfl]) (by rw [Nat.add_assoc, at0 (5 + 5) (by decide)]; rw [pc, if_neg c, if_neg (by decide), if_neg (by decide), if_pos rfl]) (by decide) A1 (by rw [g1 4 (by decide)]; unfold set; rw [if_pos rfl]; exact s8)).wide fun _ _ _ h => h.wide (by omega) (by omega) (by simp) w8).after fun d2 o2 m2 ⟨q1, q2, q3, q4, q5, q6, q7⟩ => .here ⟨by omega, by omega, by omega, fun q hq => (q7 q (by omega)).trans (w8 q hq)⟩ ?_
    have same : ∀ (k : Nat), k < 16 → k ≠ 4 → rg d1 k = rg d k := fun k h1 h2 => by rw [g1 k h1]; unfold set; rw [if_neg h2]
    refine ⟨q1, q2, fun k h1 h2 => (q3 k h1 h2).trans (same k h1 h2), q4.trans z1, ?_, q5, fun i hi => ?_, fun q h => ?_⟩
    · rw [if_neg c]; have h := congrArg UInt64.toNat (read_put m (S - 48) (Int64.ofNat 0).toUInt64); rw [read8_nat] at h
      exact (word_congr fun j hj => q7 _ (.inr (by omega))).trans h
    · have hi' : i < order.length := hi; have u := (by decide : ∀ (r : Nat), r ∈ order → (r < 16) ∧ (r ≠ 4)) _ (List.getElem_mem hi'); exact (q6 i hi).trans (same _ u.1 u.2)
    · rw [q7 q (by omega)]; unfold put8; rw [if_neg (by omega)]
/-- `load` begins with the number that ds, es, fs, gs get -/
theorem load_first {d : MachineData} {J : MachineData → Nat → Mem → Prop} (A : Lies W base m) (j : J d 0x1040 m) (k : ∀ (d' : MachineData), (∀ (k : Nat), k < 16 → rg d' k = set (rg d) 0 0x1B k) → d'.zmms = d.zmms → J d' 0x104A m) :
    GoesJ W (ours' base) J d 0x1040 m fun d' o' m' => (o' = 0x104A) ∧ (∀ (k : Nat), k < 16 → rg d' k = set (rg d) 0 0x1B k) ∧ (d'.zmms = d.zmms) ∧ (m' = m) :=
  .gives j (fun c => f_num (a := 0) (x := 0x1B) (A.next (show wayLines 0x1040 = some ([0x48, 0xB8] ++ le8 0x1B) by decide +kernel)) rfl (by decide)) fun d1 g1 z1 => .here (k d1 g1 z1) ⟨rfl, g1, z1, rfl⟩
/-- from there, after ds, es, fs, gs, to its `iretq` -/
theorem load_flat {d : MachineData} {S : Nat} (A : Lies W base m) (big : 176 ≤ S) (R : Room W base (S - 176) S) (top : S < 2 ^ 64) (now : Calm (S - 176) (S - 40) m d 0x1052 m) (hS : (rg d 7).toNat = S - 176) :
    GoesJ W (ours' base) (Calm (S - 176) (S - 40) m) d 0x1052 m fun d' o' m' => (o' = 0x1078) ∧ ((rg d' 4).toNat = S - 40) ∧ (∀ (i : Nat) (h : i < 15), rg d' (order[i]'h) = read8 m (S - 56 - 8 * (i + 1))) ∧ (d'.zmms = d.zmms) ∧ (m' = m) := by
  refine .gives now (fun c => f_lea (a := 4) (b := 7) (x := 0) (A.next (show wayLines 0x1052 = some ([0x48, 0x8D, 0xA7] ++ le4 0) by decide +kernel)) rfl (by decide)) fun d1 g1 z1 => ?_
  have S1 : (rg d1 4).toNat = S - 176 := by rw [g1 4 (by decide)]; unfold set; rw [if_pos rfl, show rg d 7 + (0 : Int64).toUInt64 = rg d 7 from UInt64.add_zero _]; exact hS
  have len : 8 * order.reverse.length = 120 := by decide
  refine ((pop_row order.reverse (by decide) (by decide) (show Rows pops 0x1059 order.reverse by rw [show order.reverse = [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1, 0] by decide]; simp only [Rows]; decide +kernel) A S1 (by omega) fun q h1 h2 => (R.2 q (by omega) (by omega)).1).wide fun _ _ _ h => h.wide (by omega) (by omega) (by omega) fun _ _ => rfl).after fun d2 o2 m2 ⟨q1, q2, q3, q4, q5, q6⟩ => ?_
  subst q6; rw [show o2 = 0x1070 by rw [q1]; decide]
  refine .gives (.now q2 (by omega) (by omega) (by omega)) (fun c => f_lea (a := 4) (b := 4) (x := 16) (A.next (show wayLines 0x1070 = some ([0x48, 0x8D, 0xA4, 0x24] ++ le4 16) by decide +kernel)) rfl (by decide)) fun d3 g3 z3 => ?_
  have S3 : (rg d3 4).toNat = S - 40 := by rw [g3 4 (by decide)]; unfold set; rw [if_pos rfl, UInt64.toNat_add, q2, show (16 : Int64).toUInt64.toNat = 16 by decide]; omega
  refine .here (.now S3 (by omega) (by omega) (by omega)) ⟨rfl, S3, fun i hi => ?_, z3.trans (q4.trans z1), rfl⟩
  · have hi' : i < order.length := hi; have u := (by decide : ∀ (r : Nat), r ∈ order → (r < 16) ∧ (r ≠ 4)) _ (List.getElem_mem hi')
    have l15 : order.length = 15 := by decide
    refine (g3 _ u.1).trans ?_; unfold set; refine (if_neg u.2).trans ?_
    have h := q5 (14 - i) (by rw [List.length_reverse]; omega); rw [List.getElem_reverse] at h
    have e : order[order.length - 1 - (14 - i)]'(by omega) = order[i]'hi' := by congr 1; omega
    rw [e] at h; exact h.trans (congrArg (read8 m2) (by omega))
end
end Level
