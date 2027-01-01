-- SPDX-License-Identifier: GPL-2.0-only
import There
/-! # A processor for the example
It knows one instruction in ring 3: `mov r32, imm32` (bytes B8 to BF, but for BC, which is esp; Intel SDM 2B, MOV: the upper half of the register becomes 0). It reads the bytes of the program through the page tables, from a page that ring 3 may run; anything else it leaves, and stands still there. -/
set_option autoImplicit false
namespace Level
open Proven.Top X86K JT
/-- byte `k` of the instruction, if ring 3 may run it -/
def codeAt (s : State MachineData) (k : Nat) : UInt8 := match translate s.mem s.rights.cr3 (s.at'.rip + k) with
  | some p => if p.user && p.exec then s.mem p.place else 0
  | none => 0
/-- the number in it: 4 bytes, the low one first -/
def immAt (s : State MachineData) : Nat := (codeAt s 1).toNat + 256 * (codeAt s 2).toNat + 65536 * (codeAt s 3).toNat + 16777216 * (codeAt s 4).toNat
def mover (_ : Unit) (s : State MachineData) : State MachineData :=
  let b := (codeAt s 0).toNat
  if (0xB8 ≤ b) ∧ (b < 0xC0) ∧ (b ≠ 0xBC) then
    { s with at' := { s.at' with rip := (s.at'.rip + 5) % 2 ^ 64 }, others := { s.others with regs := s.others.regs.set (x86R64 (b - 0xB8)) (UInt64.ofNat (immAt s)).toBitVec } }
  else s
theorem codeAt_same {s t : State MachineData} (h : Alike s t) (k : Nat) : codeAt t k = codeAt s k := by
  obtain ⟨e1, _, e3, e4, e5, _⟩ := h
  unfold codeAt; rw [e4, e1]
  split
  · rename_i p e; split
    · rename_i u; simp only [Bool.and_eq_true] at u; exact e5 _ p e u.1
    · rfl
  · rfl
theorem mover_own : Own mover where
  ring := fun _ _ h => by unfold mover; dsimp only; split <;> exact h
  segments := fun _ _ _ _ => by unfold mover; dsimp only; split <;> exact ⟨rfl, rfl⟩
  flags := fun _ _ _ => by unfold mover; dsimp only; split <;> rfl
  rights := fun _ _ _ => by unfold mover; dsimp only; split <;> rfl
  writes := fun _ _ _ _ _ => by unfold mover; dsimp only; split <;> rfl
  reads := fun _ s t _ h => by
    have c := codeAt_same h; have i : immAt t = immAt s := by unfold immAt; rw [c, c, c, c]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
    unfold mover; dsimp only; rw [c, i]; split
    · exact ⟨by rw [e1], by rw [e2], e5, e6⟩
    · exact ⟨e1, e2, e5, e6⟩
theorem mover_wide (x : Unit) (s : State MachineData) (_ : s.ring = 3) (h : Wide s.at') : Wide (mover x s).at' := by
  unfold mover; dsimp only; split
  · exact ⟨Nat.mod_lt _ (by decide), h.2⟩
  · exact h
/-! ## Where the program's bytes lie -/
theorem code_step {m : Mem} {t E A a : Nat} {q : Page} (h : word m t = E) (e : E = A + 229) (al : A % 2097152 = 0) (l : A < 2 ^ 52) (h1 : 0x80000000 ≤ a) (h2 : a < 0x80200000) : walk m 2 t a q = some ⟨A + (a - 0x80000000), q.user, false, q.exec⟩ := by
  have b0 : bit 0 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b1 : bit 1 E = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
  have b2 : bit 2 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b7 : bit 7 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b63 : bit 63 E = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
  have pl : bits 0 52 E / 2097152 * 2097152 + (a - 0x80000000) = A + (a - 0x80000000) := by unfold bits; omega
  have z : bits (12 + 9 * 1) 9 a * 8 = 0 := by unfold bits; omega
  have r : a % 2 ^ (12 + 9 * 1) = a - 0x80000000 := by omega
  clear e al l
  rw [walk]; dsimp only; rw [z, Nat.add_zero, h, b0, b1, b2, b7, b63, r, show 2 ^ (12 + 9 * 1) = 2097152 by decide, pl]; simp
/-- the 2 MiB from 0x80000000 on: ring 3 may read and run them, not write -/
theorem code_page {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) {m : Mem} (T : Tables p m) {a : Nat} (h1 : 0x80000000 ≤ a) (h2 : a < 0x80200000) : translate m p.tables a = some ⟨p.code + (a - 0x80000000), true, false, true⟩ := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := F.places.aligned; obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := F.places.low; simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  have W := fun i hi => word_marks F T (i := i) hi
  have w4 := W 0 (by decide); have w3 := W 514 (by decide); have w2 := W 1024 (by decide)
  unfold Box.ent at w4 w3 w2
  rw [if_pos (by decide), if_pos rfl, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w4
  rw [if_neg (by decide), if_pos (by decide), if_pos (by decide), marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w3
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide), marks_add (by omega) (by decide) (by decide), show 133 ||| 0x60 = 229 by decide] at w2
  unfold translate; rw [ite_eq_left (by unfold canonical; rw [decide_eq_true_eq]; omega), show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega]
  rw [step_table (l := 3) (t := p.tables) (A := p.tables + 4096) (by rw [show bits (12 + 9 * 3) 9 a = 0 by unfold bits; omega]; exact w4) (.inl rfl) (by omega) (by omega) (by decide)]
  rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 8192) (by rw [show bits (12 + 9 * 2) 9 a = 2 by unfold bits; omega, show p.tables + 4096 + 2 * 8 = p.tables + 514 * 8 by omega]; exact w3) (.inl rfl) (by omega) (by omega) (by decide)]
  have u2 : ∀ {A : Nat}, A % 4096 = 0 → A < 2 ^ 52 → (bit 2 (A + 103) = true) ∧ (bit 63 (A + 103) = false) := fun h l => by unfold bit; rw [decide_eq_true_eq, decide_eq_false_iff_not]; omega
  have g1 := u2 (show (p.tables + 4096) % 4096 = 0 by omega) (by omega); have g2 := u2 (show (p.tables + 8192) % 4096 = 0 by omega) (by omega)
  refine (code_step (A := p.code) ((congrArg (word m) (show p.tables + 8192 = p.tables + 1024 * 8 by omega)).trans w2) rfl a2 (by omega) h1 h2).trans ?_
  dsimp only; rw [g1.1, g1.2, g2.1, g2.2]; rfl
/-! ## What a row of such instructions does -/
/-- `mov` number `x` to register `d` -/
def movBytes (l : List (Nat × Nat)) : List UInt8 := l.flatMap fun (d, x) => [UInt8.ofNat (0xB8 + d), UInt8.ofNat x, UInt8.ofNat (x / 256), UInt8.ofNat (x / 65536), UInt8.ofNat (x / 16777216)]
theorem movBytes_len (l : List (Nat × Nat)) : (movBytes l).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => unfold movBytes at ih ⊢; rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil]; omega
theorem getD_left (a b : List UInt8) (i : Nat) (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right (a b : List UInt8) (i : Nat) (h : a.length ≤ i) : (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]
def moved (l : List (Nat × Nat)) (g : Nat → UInt64) : Nat → UInt64 := l.foldl (fun g (d, x) => set g d (UInt64.ofNat x)) g
/-- each register for itself -/
theorem moved_congr (k : Nat) : ∀ (l : List (Nat × Nat)) {g g' : Nat → UInt64}, (g k = g' k) → (moved l g k = moved l g' k) := by
  intro l; induction l with
  | nil => exact fun e => e
  | cons y l ih =>
    intro g g' e; refine ih (g := set g y.1 (UInt64.ofNat y.2)) (g' := set g' y.1 (UInt64.ofNat y.2)) ?_
    unfold set; split
    · rfl
    · exact e
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways}
theorem moves_run (F : Fits phys p w) : ∀ (l : List (Nat × Nat)) (z : State MachineData) (o : Nat), (∀ y ∈ l, (y.1 < 8) ∧ (y.1 ≠ 4) ∧ (y.2 < 2 ^ 32)) → (Tables p z.mem) → (z.rights.cr3 = p.tables) → (z.at'.rip = 0x80000000 + o) → (o + 5 * l.length ≤ 0x200000) →
    (∀ (i : Nat), i < 5 * l.length → z.mem (p.code + o + i) = (movBytes l).getD i 0) →
    let z' := runs_on mover (List.replicate l.length ()) z
    (z'.mem = z.mem) ∧ (z'.at'.rip = 0x80000000 + o + 5 * l.length) ∧ (∀ (k : Nat), k < 16 → rg z'.others k = moved l (rg z.others) k) := by
  intro l; induction l with
  | nil => intro z o _ _ _ r _ _; exact ⟨rfl, r, fun _ _ => rfl⟩
  | cons y l ih =>
    obtain ⟨d, x⟩ := y; intro z o ok T c3 r room bs
    obtain ⟨d8, d4, x32⟩ := ok (d, x) (by simp); dsimp only at d8 d4 x32
    rw [List.length_cons] at room bs
    have b : ∀ (k : Nat), k < 5 → codeAt z k = [UInt8.ofNat (0xB8 + d), UInt8.ofNat x, UInt8.ofNat (x / 256), UInt8.ofNat (x / 65536), UInt8.ofNat (x / 16777216)].getD k 0 := fun k hk => by
      unfold codeAt; rw [c3, r, code_page F T (by omega) (by omega)]; dsimp only
      rw [show p.code + (0x80000000 + o + k - 0x80000000) = p.code + o + k by omega]; refine (bs k (by omega)).trans ?_
      unfold movBytes; rw [List.flatMap_cons, getD_left _ _ _ (by show k < 5; exact hk)]
    have b0 : (codeAt z 0).toNat = 0xB8 + d := by rw [b 0 (by decide)]; show (UInt8.ofNat _).toNat = _; rw [UInt8.toNat_ofNat']; omega
    have im : immAt z = x := by
      unfold immAt; rw [b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide)]
      show (UInt8.ofNat _).toNat + 256 * (UInt8.ofNat _).toNat + 65536 * (UInt8.ofNat _).toNat + 16777216 * (UInt8.ofNat _).toNat = _
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat']; omega
    have one : mover () z = { z with at' := { z.at' with rip := (z.at'.rip + 5) % 2 ^ 64 }, others := { z.others with regs := z.others.regs.set (x86R64 d) (UInt64.ofNat x).toBitVec } } := by
      unfold mover; dsimp only; rw [b0, im, if_pos (by omega), Nat.add_sub_cancel_left]
    have h := ih (mover () z) (o + 5) (fun y hy => ok y (List.mem_cons_of_mem _ hy)) (by rw [one]; exact T) (by rw [one]; exact c3) (by rw [one]; show (z.at'.rip + 5) % 2 ^ 64 = _; rw [r]; omega) (by omega) (fun i hi => by
      rw [one]; show z.mem _ = _; rw [show p.code + (o + 5) + i = p.code + o + (5 + i) by omega, bs _ (by omega)]
      unfold movBytes; rw [List.flatMap_cons, getD_right _ _ _ (by show 5 ≤ 5 + i; omega)]; exact congrArg (fun n => List.getD _ n 0) (by show 5 + i - 5 = i; omega))
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1.trans (by rw [one]), h2.trans (by rw [List.length_cons]; omega), fun k hk => (h3 k hk).trans ?_⟩
    rw [one]; show moved l (rg { z.others with regs := _ }) k = moved l (set (rg z.others) d (UInt64.ofNat x)) k
    have e : ∀ (k : Nat), k < 16 → rg { z.others with regs := z.others.regs.set (x86R64 d) (UInt64.ofNat x).toBitVec } k = set (rg z.others) d (UInt64.ofNat x) k := fun k hk => rg_set _ d k (by omega) hk _
    exact moved_congr k l (e k hk)
/-! ## The way through ring 3 that the program takes -/
open Sys (kept MEM PRC TAB CEL)
/-- at the place where process `j` stands lie these moves, and then `int 0x80` (CD 80) -/
def Moving (m : Sys.Mem) (j : Nat) (l : List (Nat × Nat)) : Prop := (∀ y ∈ l, (y.1 < 8) ∧ (y.1 ≠ 4) ∧ (y.2 < 2 ^ 32)) ∧
  (∃ (o : Nat), (kept m j 16 = 0x80000000 + o) ∧ (o + 5 * l.length + 2 ≤ 0x200000) ∧ (∀ (i : Nat), i < 5 * l.length + 2 → m (MEM j + o + i) = (movBytes l ++ [0xCD, 0x80]).getD i 0))
/-- **what comes of them**: it asks; the numbers are in their registers; it stands behind its `int 0x80`; its memory is as it was; and the clock shows 1, always: no time goes by in the example -/
def Ran (m m9 : Sys.Mem) (j : Nat) (l : List (Nat × Nat)) : Prop := (kept m9 j 18 = 128) ∧ (kept m9 j 16 = kept m j 16 + 5 * l.length + 2) ∧
  (∀ (i : Nat), i < 16 → i ≠ 4 → kept m9 j i = (moved l (fun i => UInt64.ofNat (kept m j i)) i).toNat) ∧ (∀ (i : Nat), i < 0x4000000 → m9 (MEM j + i) = m (MEM j + i)) ∧ (kept m9 j 22 = 1)
/-- where the memory of `sys` and BOSS are in the example -/
def Put (m : Sys.Mem) : Prop := (Sys.real m = 0x100000000) ∧ (Sys.n8 m (CEL + 56) = 0x10000000)
/-- **the relation `ring` of the example**: a way through ring 3 as `Rides` says, and where moves and an `int 0x80` lie, the processor does these; and only from a memory that is as `sys` leaves it -/
def Goes3 (a b : Nat) (m m9 : Sys.Mem) : Prop := (Rides mover 36 a b m m9) ∧ (∀ (j : Nat) (l : List (Nat × Nat)), j < 4 → a = PRC j → Moving m j l → Ran m m9 j l) ∧ (∀ (j : Nat), j < 4 → a = PRC j → Sys.Right m j)
/-- where no more moves may follow, the list is the only one -/
theorem lies_one {m : Sys.Mem} {j : Nat} : ∀ {l l' : List (Nat × Nat)}, Moving m j l → Moving m j l' → l = l' := by
  have get : ∀ {l : List (Nat × Nat)} {d x : Nat} {t : List UInt8}, ∀ (k : Nat), k < 5 → (movBytes ((d, x) :: l) ++ t).getD k 0 = [UInt8.ofNat (0xB8 + d), UInt8.ofNat x, UInt8.ofNat (x / 256), UInt8.ofNat (x / 65536), UInt8.ofNat (x / 16777216)].getD k 0 := fun {l d x t} k hk => by
    unfold movBytes; rw [List.flatMap_cons, List.append_assoc, getD_left _ _ _ (by show k < 5; exact hk)]
  have tail : ∀ {l : List (Nat × Nat)} {y : Nat × Nat} {t : List UInt8} (k : Nat), (movBytes (y :: l) ++ t).getD (5 + k) 0 = (movBytes l ++ t).getD k 0 := fun {l y t} k => by
    unfold movBytes; rw [List.flatMap_cons, List.append_assoc, getD_right _ _ _ (by show 5 ≤ 5 + k; omega)]; exact congrArg (fun n => List.getD _ n 0) (by show 5 + k - 5 = k; omega)
  have main : ∀ (l l' : List (Nat × Nat)), (∀ y ∈ l, (y.1 < 8) ∧ (y.1 ≠ 4) ∧ (y.2 < 2 ^ 32)) → (∀ y ∈ l', (y.1 < 8) ∧ (y.1 ≠ 4) ∧ (y.2 < 2 ^ 32)) →
      (∀ (i : Nat), i < 5 * l.length + 2 → i < 5 * l'.length + 2 → (movBytes l ++ [0xCD, 0x80]).getD i 0 = (movBytes l' ++ [0xCD, 0x80]).getD i 0) → l = l' := by
    have b8 : ∀ (d : Nat), d < 8 → UInt8.ofNat (0xB8 + d) ≠ 0xCD := by decide
    intro l; induction l with
    | nil =>
      intro l' _ ok' h; cases l' with
      | nil => rfl
      | cons y l' => obtain ⟨d, x⟩ := y; have e := h 0 (by omega) (by omega); rw [get 0 (by decide)] at e; exact absurd e.symm (b8 d (ok' (d, x) (by simp)).1)
    | cons y l ih =>
      intro l' ok ok' h; obtain ⟨d, x⟩ := y; cases l' with
      | nil => have e := h 0 (by omega) (by omega); rw [get 0 (by decide)] at e; exact absurd e (b8 d (ok (d, x) (by simp)).1)
      | cons y' l' =>
        obtain ⟨d', x'⟩ := y'; rw [List.length_cons, List.length_cons] at h
        obtain ⟨o1, _, o3⟩ := ok (d, x) (by simp); obtain ⟨p1, _, p3⟩ := ok' (d', x') (by simp); dsimp only at o1 o3 p1 p3
        have n : ∀ {a b : Nat}, UInt8.ofNat a = UInt8.ofNat b → a % 256 = b % 256 := fun {a b} e => by have := congrArg UInt8.toNat e; rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at this; exact this
        have e := fun k (hk : k < 5) => (get (t := [0xCD, 0x80]) k hk).symm.trans ((h k (by omega) (by omega)).trans (get k hk))
        have e0 := n (e 0 (by decide)); have e1 := n (e 1 (by decide)); have e2 := n (e 2 (by decide)); have e3 := n (e 3 (by decide)); have e4 := n (e 4 (by decide))
        obtain rfl : d = d' := by omega
        obtain rfl : x = x' := by omega
        rw [ih l' (fun y hy => ok y (List.mem_cons_of_mem _ hy)) (fun y hy => ok' y (List.mem_cons_of_mem _ hy)) fun i h1 h2 => by exact (tail (y := (d, x)) i).symm.trans ((h (5 + i) (by omega) (by omega)).trans (tail i))]
  intro l l' ⟨ok, o, e, _, h⟩ ⟨ok', o', e', _, h'⟩
  obtain rfl : o = o' := by omega
  exact main l l' ok ok' fun i h1 h2 => (h i h1).symm.trans (h' i h2)
/-- what `m9` is, with another number for the clock -/
def clocked (j : Nat) (m9 : Sys.Mem) : Sys.Mem := fun i => if PRC j + 1008 ≤ i ∧ i < PRC j + 1016 then (if i = PRC j + 1008 then 1 else 0) else m9 i
theorem clocked_off {j : Nat} {m9 : Sys.Mem} {i : Nat} (h : i < PRC j + 1008 ∨ PRC j + 1016 ≤ i) : clocked j m9 i = m9 i := by unfold clocked; rw [if_neg (by omega)]
theorem clocked_kept {j : Nat} {m9 : Sys.Mem} {k : Nat} (h : k < 22) : kept (clocked j m9) j k = kept m9 j k := by
  unfold kept; exact Sys.n8_same fun i h1 h2 => clocked_off (by omega)
theorem clocked_one {j : Nat} {m9 : Sys.Mem} : kept (clocked j m9) j 22 = 1 := by
  have b : ∀ (k : Nat), k < 8 → clocked j m9 (PRC j + 832 + 8 * 22 + k) = if k = 0 then 1 else 0 := fun k hk => by
    unfold clocked; rw [if_pos (by omega)]; by_cases z : k = 0
    · rw [if_pos (by omega), if_pos z]
    · rw [if_neg (by omega), if_neg z]
  have b0 := b 0 (by decide); rw [Nat.add_zero] at b0
  unfold kept Sys.n8; rw [b0, b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)]; rfl
/-- nothing is said about the clock: any time may have gone by -/
theorem rides_clock {j : Nat} {m m9 : Sys.Mem} (hj : j < 4) (h : Rides mover 36 (PRC j) (TAB j) m m9) : Rides mover 36 (PRC j) (TAB j) m (clocked j m9) := by
  obtain ⟨i, x, s, e, f, regs, hi, ea, eb, H, St, r0, rp, ⟨t1, t2, t3, t4⟩⟩ := h
  obtain rfl : j = i := by unfold PRC at ea; omega
  have pt : PRC j + 1024 ≤ TAB j := by unfold PRC TAB; omega
  have pu : PRC j + 1024 ≤ 0x12000000 := by unfold PRC; omega
  refine ⟨j, x, s, e, f, regs, hi, rfl, rfl, H, St, r0, rp, ⟨fun i h1 h2 h3 => (clocked_off (by omega)).trans (t1 i h1 h2 h3), fun i h1 h2 => (clocked_off (by omega)).trans (t2 i h1 h2), fun i h1 => (clocked_off (by omega)).trans (t3 i h1), fun f regs n code S => ?_⟩⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := t4 f regs n code S
  exact ⟨fun i hi ne => (clocked_kept (by omega)).trans (c1 i hi ne), (clocked_kept (by decide)).trans c2, (clocked_kept (by decide)).trans c3, (clocked_kept (by decide)).trans c4, (clocked_kept (by decide)).trans c5, (clocked_kept (by decide)).trans c6, (clocked_kept (by decide)).trans c7⟩
/-- **there is such a way whenever `sys` lets process `j` go on** -/
theorem goes3_there {m : Sys.Mem} {j : Nat} (hj : j < 4) (Rt : Sys.Right m j) (pu : Put m) : ∃ (m9 : Sys.Mem), Goes3 (PRC j) (TAB j) m m9 := by
  have Rt0 := Rt
  obtain ⟨e1, e2⟩ := pu
  have one : ∀ {i : Nat}, i < 4 → PRC j = PRC i → i = j := fun hi h => by unfold PRC at h; omega
  by_cases have' : ∃ (l : List (Nat × Nat)), Moving m j l
  · obtain ⟨l, L⟩ := have'; obtain ⟨ok, o, eo, room, bs⟩ := id L
    obtain ⟨v, v1, _, v3, v4, v5, v6, v7⟩ := rides_all mover_own mover_wide hj Rt (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (List.replicate l.length ()) .asked 128 (fun z => z.at'.rip + 2) (by decide) (by decide) (by decide) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun h => by cases h)
    obtain ⟨r1, r2, _, _, _⟩ := Rt; obtain ⟨sm, g⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
    have H := handed_there (m := m) (R := Sys.real m) (B := Sys.n8 m (CEL + 56)) hj (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (by rw [e1, e2]; decide)
    have rp : v.at'.rip = 0x80000000 + o := by rw [v1]; unfold frameOf; dsimp only; rw [eo, if_pos (by unfold canonical; rw [decide_eq_true_eq]; omega)]
    obtain ⟨w1, w2, w3⟩ := moves_run (H.fits hj sm g) l v o ok v4 v5 rp (by omega) fun i hi => by
      show v.mem (Sys.real m + MEM j + o + i) = _
      rw [show Sys.real m + MEM j + o + i = Sys.real m + MEM j + (o + i) by omega, v6 _ (by omega), ← Nat.add_assoc, bs _ (by omega), getD_left _ _ _ (by rw [movBytes_len]; exact hi)]
    obtain ⟨m9, k1, k2, k3, k4, k5⟩ := v7 (by rw [w2]; omega)
    have pm : PRC j + 1024 ≤ MEM j := by unfold PRC MEM; omega
    refine ⟨clocked j m9, rides_clock hj k1, fun i l' hi ei L' => ?_, fun i hi ei => one hi ei ▸ Rt0⟩
    obtain rfl := one hi ei; obtain rfl := lies_one L L'
    refine ⟨(clocked_kept (by decide)).trans k2, ((clocked_kept (by decide)).trans k3).trans (by rw [w2, eo]), fun i hi ne => ((clocked_kept (by omega)).trans (k4 i hi ne)).trans (congrArg _ ((w3 i hi).trans ?_)), fun i hi => ((clocked_off (by omega)).trans (k5 i hi)).trans (by rw [w1]; exact v6 i hi), clocked_one⟩
    exact moved_congr i l (v3 i hi ne)
  · obtain ⟨v, v1, _, _, _, _, v7⟩ := rides_there mover_own mover_wide hj Rt (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) (by rw [e1, e2]; decide) [] .other 32 (fun z => z.at'.rip) (by decide) (by decide) (by decide) (fun h => by cases h) (fun _ _ => rfl)
    obtain ⟨m9, k1, _⟩ := v7 (by
      show v.at'.rip < _; rw [v1]; unfold frameOf; dsimp only; split
      · exact Sys.n8_lt _ _
      · decide)
    exact ⟨m9, k1, fun i l hi ei L => absurd ⟨l, by rw [← one hi ei]; exact L⟩ have', fun i hi ei => one hi ei ▸ Rt0⟩
end Level
