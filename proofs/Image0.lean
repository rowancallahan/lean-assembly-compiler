-- SPDX-License-Identifier: GPL-2.0-only
import Named
/-! # The memory of a program that begins
In state 9 `sys` makes the 64 MiB of process 0 zero, copies the file into them, block by block, then the words of the line, and at the end the program begins (record 9). Here stands what lies in its memory then: the bytes of the file, the words, the 64 bytes with which a program ends, its rights; and zeros. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
theorem mem0 (x : List UInt8) : mEM x 0 = 0x2000000 := by simp only [mEM]; decide
/-- the first `n` bytes of the file `f` lie at the beginning of the memory of process 0; the rest of it is 0 -/
def Filled (f : List UInt8) (n : Nat) (m : Mem) : Prop := ∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = if i < n then f.getD i 0 else 0
/-- and the rights of process 0, `y`, stay -/
def Fills (r : Mem) (y : Nat → UInt8) (f : List UInt8) (n : Nat) (m : Mem) : Prop := (Kept' r m) ∧ (Filled f n m) ∧ (∀ (i : Nat), i < 272 → m (0x1330400 + i) = y i)
section
variable {s : State} {r : Mem} {D : Nat → List UInt8} {x : List UInt8} {f : List UInt8} {d : Nat} {y0 : Nat → UInt8}
theorem getD_drop' (l : List UInt8) (n i : Nat) : (l.drop n).getD i 0 = l.getD (n + i) 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_app (l k : List UInt8) (i : Nat) (h : i < l.length) : (l ++ k).getD i 0 = l.getD i 0 := by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left h]
/-- **the file is copied**: `n`: how many steps are left; `j`: sectors left in this cluster, from sector `q` on; `l`: the clusters behind it; `a`: the place of the next byte -/
theorem file_st (hD : ∀ (q : Nat), (D q).length = 512) (c9 : (g x 9).toNat = d) (c17 : (g x 17).toNat = n8 r (CEL + 136)) (part : n8 r (CEL + 136) < 4294967296)
    (disk : ∀ (q : Nat), q < 4294967296 → s.disk (d % 4294967296) (n8 r (CEL + 136) + q) = D q) {per tot : Nat} (p0 : 0 < per) (p1 : (rd x 513).toNat = per) (ht : tot ≤ 4294967296) (hf : f.length ≤ 1048576) (n : Nat) :
    ∀ (p q j : UInt64) (k : Nat) (l : List Nat) (o : List UInt8), k ≤ f.length →
      (∀ (i : Nat) (h : i < l.length), (b4 x (p + 4 * UInt64.ofNat i)).toNat = l[i]) → (∀ c ∈ l, c + per ≤ tot) → (j.toNat = 0 ∨ q.toNat + j.toNat ≤ tot) → 
      (∃ (y : List UInt8), (List.range' q.toNat j.toNat).flatMap D ++ (l.flatMap fun c => (List.range' c per).flatMap D) = f.drop k ++ y) → 2 * ((f.length - k + 511) / 512) ≤ n + (if j.toNat = 0 then 0 else 1) →
      After o s (fun t => (Fills r y0 f k t.mem) ∧ (t.disk = s.disk)) →
      After (file n x p q j (0x2000000 + UInt64.ofNat k) (0x2000000 + UInt64.ofNat f.length) o) s (fun t => (Fills r y0 f f.length t.mem) ∧ (t.disk = s.disk)) := by
  have num : ∀ (i : Nat), i ≤ 1048576 → (0x2000000 + UInt64.ofNat i).toNat = 33554432 + i := fun i hi => by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  induction n with
  | zero =>
    intro p q j k l o hk _ _ _ _ hn h
    have e : k = f.length := by split at hn <;> omega
    unfold file; subst e; exact h
  | succ n ih =>
    intro p q j k l o hk hl hc hj ⟨y, hy⟩ hn h
    unfold file; by_cases c : k < f.length
    case neg => have e : k = f.length := by omega
                subst e; rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega)]; exact h
    rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, num _ (by omega), num _ hf]; omega)]
    by_cases j0 : j.toNat = 0
    · rw [if_pos (beq_iff_eq.2 (UInt64.toNat_inj.1 j0))]
      rw [j0] at hy hn; rw [if_pos rfl] at hn
      cases l with
      | nil => have := congrArg List.length hy; simp at this; omega
      | cons c0 l =>
        have e0 : (b4 x p).toNat = c0 := by have := hl 0 (by simp); rwa [show p + 4 * UInt64.ofNat 0 = p by apply UInt64.toNat_inj.1; simp] at this
        refine ih (p + 4) (b4 x p) (rd x 513) k l o hk (fun i hi => ?_) (fun c hc' => hc c (by simp [hc'])) (.inr (by rw [e0, p1]; exact hc c0 (by simp))) ⟨y, ?_⟩ ?_ h
        · have := hl (i + 1) (by simpa using hi); rw [List.getElem_cons_succ] at this; rw [← this]; congr 2
          apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
        · rw [e0, p1]; simpa using hy
        · rw [p1, if_neg (by omega)]; omega
    · rw [if_neg (by rw [beq_iff_eq]; intro e; exact j0 (congrArg _ e))]
      rw [if_neg j0] at hn
      have jt : q.toNat + j.toNat ≤ tot := hj.resolve_left j0
      have q1 : (q + 1).toNat = q.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have j1 : (j - 1).toNat = j.toNat - 1 := by have := j.toNat_lt; rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
      have sn : (g x 17 + q).toNat = n8 r (CEL + 136) + q.toNat := by rw [UInt64.toNat_add, c17]; omega
      obtain ⟨z, ez, zl⟩ : ∃ (z : Nat), (z = min 512 (f.length - k)) ∧ (z ≤ 512) := ⟨_, rfl, by omega⟩
      have ln : (if 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) < 512 then 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) else (512 : UInt64)).toNat = z := by
        have e : (0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k)).toNat = f.length - k := by rw [UInt64.toNat_sub, num _ hf, num _ (by omega)]; omega
        split
        · rename_i u; rw [UInt64.lt_iff_toNat_lt, e] at u; simp only [UInt64.reduceToNat] at u; omega
        · rename_i u; rw [UInt64.lt_iff_toNat_lt, e] at u; simp only [UInt64.reduceToNat] at u ⊢; omega
      -- what is left of the file begins with this sector
      have hy' : D q.toNat ++ ((List.range' (q.toNat + 1) (j.toNat - 1)).flatMap D ++ (l.flatMap fun c => (List.range' c per).flatMap D)) = f.drop k ++ y := by
        rw [← hy, show j.toNat = (j.toNat - 1) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]; simp
      have sect : ∀ (i : Nat), i < z → (D q.toNat).getD i 0 = f.getD (k + i) 0 := fun i hi => by
        rw [← getD_app _ _ i (by rw [hD]; omega), hy', getD_app _ _ i (by rw [List.length_drop]; omega), getD_drop']
      have h2 := load_st (x := x) (b := g x 17 + q) (Q := Fills r y0 f k) (R := fun m => (Fills r y0 f k m) ∧ (∀ (i : Nat), i < 512 → m (BLK + i) = (D q.toNat).getD i 0)) h fun m m' ⟨u, w, v⟩ e g' => by
        rw [c9, sn, disk _ (by omega)] at g'; have eb : BLK = 20054016 := rfl
        exact ⟨⟨u.keep fun i hi => e i (by unfold Stay at hi; omega), fun i hi => (e _ (by omega)).trans (w i hi), fun i hi => (e _ (by omega)).trans (v i hi)⟩, g'⟩
      have h3 := cp_st (x := x) (a := bLK x) (b := 0x2000000 + UInt64.ofNat k) (n := if 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) < 512 then 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) else 512) (Q := fun m => (Fills r y0 f k m) ∧ (∀ (i : Nat), i < 512 → m (BLK + i) = (D q.toNat).getD i 0)) (R := Fills r y0 f (k + z)) h2 fun m m' ⟨⟨u, w, v⟩, b⟩ e g' => by
        rw [ln, num _ (by omega), Nat.mod_eq_of_lt (show 33554432 + k < 4294967296 by omega), Nat.mod_eq_of_lt (show z < 4294967296 by omega)] at e g'
        have eb : BLK = 20054016 := rfl
        have ea : (bLK x).toNat % 4294967296 = 20054016 := by simp only [bLK]; decide
        rw [ea] at g'
        refine ⟨u.keep fun i hi => e i (by unfold Stay at hi; omega), fun i hi => ?_, fun i hi => (e _ (by omega)).trans (v i hi)⟩
        by_cases c1 : i < k
        · rw [e _ (by omega), w i hi, if_pos c1, if_pos (by omega)]
        · by_cases c2 : i < k + z
          · have := g' (i - k) (by omega); rw [show 33554432 + k + (i - k) = 0x2000000 + i by omega] at this
            rw [this, if_pos c2, ← eb, b _ (by omega), sect _ (by omega)]; congr 1; omega
          · rw [e _ (by omega), w i hi, if_neg c1, if_neg c2]
      have h4 := disk_st (x := x) (k := 1) (a := bLK x) (b := 0x2000000 + UInt64.ofNat k) (c := if 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) < 512 then 0x2000000 + UInt64.ofNat f.length - (0x2000000 + UInt64.ofNat k) else 512) (disk_st (x := x) (k := 4) (a := g x 9) (b := g x 17 + q) (c := (g x 17 + q) >>> 32) (after_mono h fun t q => q.2) (by decide)) (by decide)
      have hz : After _ s (fun t => (Fills r y0 f (k + z) t.mem) ∧ (t.disk = s.disk)) := fun t ht => ⟨h3 t ht, h4 t ht⟩
      rcases Nat.lt_or_ge (k + 512) f.length with b | b
      · have z5 : z = 512 := by omega
        subst z5; rw [show 0x2000000 + UInt64.ofNat k + 512 = 0x2000000 + UInt64.ofNat (k + 512) by apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega]
        refine ih p (q + 1) (j - 1) (k + 512) l _ (by omega) hl hc (.inr (by rw [q1, j1]; omega)) ⟨y, ?_⟩ ?_ hz
        · rw [q1, j1]; have t := congrArg (List.drop 512) hy'
          rw [List.drop_append_of_le_length (by rw [hD]; omega), List.drop_eq_nil_of_le (by rw [hD]; omega), List.nil_append, List.drop_append_of_le_length (by rw [List.length_drop]; omega), List.drop_drop] at t; exact t
        · split <;> omega
      · have ez' : k + z = f.length := by omega
        rw [ez'] at hz
        have stop : ∀ (n : Nat) (p q j : UInt64) (o : List UInt8), file n x p q j (0x2000000 + UInt64.ofNat k + 512) (0x2000000 + UInt64.ofNat f.length) o = o := fun n p q j o => by
          cases n with
          | zero => rfl
          | succ n => unfold file; rw [if_neg]; rw [UInt64.lt_iff_toNat_lt, num _ hf, UInt64.toNat_add, num _ (by omega)]; simp only [UInt64.reduceToNat]; omega
        rw [stop]; exact hz
/-- the registers with which a program begins; `n`: how long its input is. 16 is rip; all others are 0 -/
def first (n k : Nat) : Nat := if k = 16 then 0x80000000 else if k = 15 then 0x801FF000 else if k = 8 then 0x82000000 else if k = 7 then 0x81000000 else if k = 6 then n else if k = 4 then 0x8AC00000 else if k = 2 then 0x88000000 else if k = 0 then 0x8AC00000 else 0
/-- **the memory of a program that begins**: `f` the bytes of its file, `w` its input; from 0x1FF000 on the 64 bytes with which it ends, `e`; from 0x1FF100 on its rights, `k`; zeros elsewhere -/
def image (f w : List UInt8) (e k : Nat → UInt8) (i : Nat) : UInt8 :=
  if i < f.length then f.getD i 0 else if (0x1FF000 ≤ i) ∧ (i < 0x1FF040) then e (i - 0x1FF000) else if (0x1FF100 ≤ i) ∧ (i < 0x1FF210) then k (i - 0x1FF100) else
  if (0x200000 ≤ i) ∧ (i < 0x200000 + w.length) then w.getD (i - 0x200000) 0 else 0
structure Made' (f w : List UInt8) (e k : Nat → UInt8) (h : Nat → Nat) (m : Mem) : Prop where
  mem : ∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = image f w e k i
  regs : ∀ (j : Nat), j < 24 → n8 m (0x1330340 + 8 * j) = h j
  mx : n8 m 0x1330018 = 0x1F80
  low : ∀ (i : Nat), i < 832 → ¬ ((24 ≤ i) ∧ (i < 32)) → m (0x1330000 + i) = 0
  rights : ∀ (i : Nat), i < 272 → m (0x1330400 + i) = k i
  page : ∀ (i : Nat), i < 64 → m (0x1370000 + i) = e i
theorem reg_st {f w : List UInt8} {e k : Nat → UInt8} {h : Nat → Nat} {o : List UInt8} (j v : UInt64) (hj : j.toNat < 24) (q : After o s (fun t => Made' f w e k h t.mem)) : After (reg x 0 j v o) s (fun t => Made' f w e k (fun i => if i = j.toNat then v.toNat else h i) t.mem) := by
  have ea : (pRC x 0 + 832 + 8 * j).toNat % 4294967296 = 0x1330340 + 8 * j.toNat := by
    have : (pRC x 0 + 832).toNat = 0x1330340 := by simp only [pRC]; decide
    rw [UInt64.toNat_add, this, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  refine pk_st (Q := Made' f w e k h) (R := Made' f w e k (fun i => if i = j.toNat then v.toNat else h i)) q fun m m' H g hv => ?_
  rw [ea] at g hv
  refine ⟨fun i hi => (g _ (by omega)).trans (H.mem i hi), fun i hi => ?_, (n8_congr fun a ha => g _ (by omega)).trans H.mx, fun i hi n => (g _ (by omega)).trans (H.low i hi n), fun i hi => (g _ (by omega)).trans (H.rights i hi), fun i hi => (g _ (by omega)).trans (H.page i hi)⟩
  split
  · rename_i c; rw [c]; exact hv
  · exact (n8_congr fun a ha => g _ (by omega)).trans (H.regs i hi)
/-- cell 15, where the time of the command begins, is 0: not noted yet -/
def Unmarked (m : Mem) : Prop := n8 m 0x1200078 = 0
/-- the cells of `keys:` (28 to 39), and the word of the rights of process 0 -/
def Held (i : Nat) : Prop := ((0x12000E0 ≤ i) ∧ (i < 0x1200140)) ∨ ((0x1330510 ≤ i) ∧ (i < 0x1330518))
/-- .. and these are as they were in `r` -/
def Clean (r m : Mem) : Prop := (Unmarked m) ∧ (∀ (i : Nat), Held i → m i = r i)
/-- the cells and the context, before the registers are set -/
theorem begin_st {f w : List UInt8} {o : List UInt8} {e k : Nat → UInt8} {n : UInt64} (hf : f.length ≤ 0x100000) (hw : w.length ≤ 256) (hn : n.toNat = w.length)
    (h : After o s (fun t => (∀ (i : Nat), i < 0x4000000 → t.mem (0x2000000 + i) = if i < f.length then f.getD i 0 else if (0x200000 ≤ i) ∧ (i < 0x200000 + w.length) then w.getD (i - 0x200000) 0 else 0) ∧ (∀ (i : Nat), i < 64 → t.mem (0x1370000 + i) = e i) ∧ (∀ (i : Nat), i < 272 → t.mem (0x1330400 + i) = k i))) :
    ∃ (o' : List UInt8), (begin' x 0 n o = nxt x 8 (pRC x 0 + 832) 472 (rcd x 9 (pRC x 0) (tAB x 0) 0 o')) ∧ (After o' s (fun t => Made' f w e k (first w.length) t.mem ∧ (n8 t.mem 0x1200070 = 0))) ∧ (After o s (fun t => t.disk = s.disk) → After o' s (fun t => t.disk = s.disk)) ∧
      (∀ {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat}, After o s (I E L D d (under K 0)) → After o' s (I E L D d (under K 0))) ∧ (∀ (r : Mem), After o s (fun t => Clean r t.mem) → After o' s (fun t => Clean r t.mem)) := by
  refine ⟨_, rfl, ?_, fun h => ?_, fun {E L K D d} h => ?_, fun r h => ?_⟩
  case refine_4 =>
    have keep : ∀ {m m' : Mem} {a b : Nat}, Clean r m → (∀ (i : Nat), (i < a ∨ a + b ≤ i) → m' i = m i) → ((0x1200140 ≤ a ∧ a + b ≤ 0x1330510) ∨ (0x1330518 ≤ a) ∨ (0x1200070 ≤ a ∧ a + b ≤ 0x1200078)) → Clean r m' := fun {m m' a b} q g w => ⟨(n8_congr fun i hi => g _ (by omega)).trans q.1, fun i h => (g _ (by unfold Held at h; omega)).trans (q.2 i h)⟩
    have rg : ∀ {q v : UInt64} {o}, q.toNat < 24 → After o s (fun t => Clean r t.mem) → After (reg x 0 q v o) s (fun t => Clean r t.mem) := fun {q v o} hr h => pk_st h fun m m' q g _ => keep q g (.inl (by
      have : (pRC x 0 + 832).toNat = 0x1330340 := by simp only [pRC]; decide
      rw [UInt64.toNat_add, this, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega))
    refine pk_st (a := cEL x + 8 * 14) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) ?_)))))))) fun m m' q g _ => keep q g (.inr (.inr (by simp only [cEL]; decide)))
    refine pk_st (Q := Clean r) (a := pRC x 0 + 24) (zer_st (Q := Clean r) (R := Clean r) (a := pRC x 0) (n := 1024) (cp_st (Q := Clean r) (R := Clean r) (a := pRC x 0 + 1024) (b := mEM x 0 + 0x1FF100) (n := 272) (cp_st (Q := Clean r) (R := Clean r) (a := eND x) (b := mEM x 0 + 0x1FF000) (n := 64) h ?_) ?_) (by decide) ?_) ?_
    · exact fun m m' q g _ => keep q g (.inr (.inl (by rw [mem0]; decide)))
    · exact fun m m' q g _ => keep q g (.inr (.inl (by rw [mem0]; decide)))
    · exact fun m m' q g _ => keep q g (.inl (by simp only [pRC]; decide))
    · exact fun m m' q g _ => keep q g (.inl (by simp only [pRC]; decide))
  case refine_2 => unfold reg ce pk cp zer; iterate 13 refine disk_st ?_ (by decide)
                   exact h
  case refine_3 =>
    have rg : ∀ {r v : UInt64} {o}, r.toNat ≤ 23 → After o s (I E L D d (under K 0)) → After (reg x 0 r v o) s (I E L D d (under K 0)) := fun hr h => po_ h
    refine weak (who_o (K := K) (i := 0) (by decide) ?_) fun m p => p.2
    refine rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) ?_)))))))
    have h1 : After (cp x (pRC x 0 + 1024) (mEM x 0 + 0x1FF100) 272 (cp x (eND x) (mEM x 0 + 0x1FF000) 64 o)) s (I E L D d (under K 0)) := yo_ (yo_ h)
    have h2 : After (zer x (pRC x 0) 1024 (cp x (pRC x 0 + 1024) (mEM x 0 + 0x1FF100) 272 (cp x (eND x) (mEM x 0 + 0x1FF000) 64 o))) s (I E L D d (under K 0)) := zo_ h1
    exact po_ h2
  let P : Mem → Prop := fun m => (∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = if i < f.length then f.getD i 0 else if (0x200000 ≤ i) ∧ (i < 0x200000 + w.length) then w.getD (i - 0x200000) 0 else 0) ∧ (∀ (i : Nat), i < 64 → m (0x1370000 + i) = e i) ∧ (∀ (i : Nat), i < 272 → m (0x1330400 + i) = k i)
  let P1 : Mem → Prop := fun m => (∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = if i < f.length then f.getD i 0 else if (0x1FF000 ≤ i) ∧ (i < 0x1FF040) then e (i - 0x1FF000) else if (0x200000 ≤ i) ∧ (i < 0x200000 + w.length) then w.getD (i - 0x200000) 0 else 0) ∧ (∀ (i : Nat), i < 272 → m (0x1330400 + i) = k i) ∧ (∀ (i : Nat), i < 64 → m (0x1370000 + i) = e i)
  let P2 : Mem → Prop := fun m => (∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = image f w e k i) ∧ (∀ (i : Nat), i < 272 → m (0x1330400 + i) = k i) ∧ (∀ (i : Nat), i < 64 → m (0x1370000 + i) = e i)
  have h1 := cp_st (x := x) (a := eND x) (b := mEM x 0 + 0x1FF000) (n := 64) (Q := P) (R := P1) h fun m m' ⟨a, b, c⟩ g g' => by
    have ea : (eND x).toNat % 4294967296 = 0x1370000 := by simp only [eND]; decide
    have eb : (mEM x 0 + 0x1FF000).toNat % 4294967296 = 0x21FF000 := by rw [mem0]; decide
    rw [ea, eb] at g'; rw [eb] at g; simp only [UInt64.reduceToNat, Nat.reduceMod] at g g'
    refine ⟨fun i hi => ?_, fun i hi => (g _ (by omega)).trans (c i hi), fun i hi => (g _ (by omega)).trans (b i hi)⟩
    by_cases q : (0x1FF000 ≤ i) ∧ (i < 0x1FF040)
    · have := g' (i - 0x1FF000) (by omega); rw [show 0x21FF000 + (i - 0x1FF000) = 0x2000000 + i by omega] at this
      rw [this, b _ (by omega), if_neg (by omega), if_pos q]
    · rw [g _ (by omega), a i hi, if_neg q]
  have h2 := cp_st (x := x) (a := pRC x 0 + 1024) (b := mEM x 0 + 0x1FF100) (n := 272) (Q := P1) (R := P2) h1 fun m m' ⟨a, c, b⟩ g g' => by
    have ea : (pRC x 0 + 1024).toNat % 4294967296 = 0x1330400 := by simp only [pRC]; decide
    have eb : (mEM x 0 + 0x1FF100).toNat % 4294967296 = 0x21FF100 := by rw [mem0]; decide
    rw [ea, eb] at g'; rw [eb] at g; simp only [UInt64.reduceToNat, Nat.reduceMod] at g g'
    refine ⟨fun i hi => ?_, fun i hi => (g _ (by omega)).trans (c i hi), fun i hi => (g _ (by omega)).trans (b i hi)⟩; unfold image
    by_cases q : (0x1FF100 ≤ i) ∧ (i < 0x1FF210)
    · have := g' (i - 0x1FF100) (by omega); rw [show 0x21FF100 + (i - 0x1FF100) = 0x2000000 + i by omega] at this
      rw [this, c _ (by omega), if_neg (by omega), if_neg (by omega), if_pos q]
    · rw [g _ (by omega), a i hi, if_neg q]
  have h3 := zer_st (x := x) (a := pRC x 0) (n := 1024) (Q := P2) (R := fun m => (P2 m) ∧ (∀ (i : Nat), i < 1024 → m (0x1330000 + i) = 0)) h2 (by decide) fun m m' ⟨a, c, b⟩ g g' => by
    have ea : (pRC x 0).toNat % 4294967296 = 0x1330000 := by simp only [pRC]; decide
    rw [ea] at g g'; simp only [UInt64.reduceToNat, Nat.reduceMod] at g g'
    exact ⟨⟨fun i hi => (g _ (by omega)).trans (a i hi), fun i hi => (g _ (by omega)).trans (c i hi), fun i hi => (g _ (by omega)).trans (b i hi)⟩, g'⟩
  have h4 := pk_st (x := x) (a := pRC x 0 + 24) (v := 0x1F80) (Q := fun m => (P2 m) ∧ (∀ (i : Nat), i < 1024 → m (0x1330000 + i) = 0)) (R := Made' f w e k (fun _ => 0)) h3 fun m m' ⟨⟨a, c, b⟩, z⟩ g hv => by
    have ea : (pRC x 0 + 24).toNat % 4294967296 = 0x1330018 := by simp only [pRC]; decide
    rw [ea] at g hv
    refine ⟨fun i hi => (g _ (by omega)).trans (a i hi), fun j hj => ?_, hv, fun i hi n => (g _ (by omega)).trans (z i (by omega)), fun i hi => (g _ (by omega)).trans (c i hi), fun i hi => (g _ (by omega)).trans (b i hi)⟩
    have zz : ∀ (i : Nat), i < 8 → m' (0x1330340 + 8 * j + i) = 0 := fun i hi => by rw [g _ (by omega), show 0x1330340 + 8 * j + i = 0x1330000 + (832 + 8 * j + i) by omega]; exact z _ (by omega)
    unfold n8; have z0 := zz 0 (by decide); rw [Nat.add_zero] at z0; rw [z0, zz 1 (by decide), zz 2 (by decide), zz 3 (by decide), zz 4 (by decide), zz 5 (by decide), zz 6 (by decide), zz 7 (by decide)]; rfl
  have h5 := reg_st (x := x) 16 0x80000000 (by decide) (reg_st (x := x) 15 0x801FF000 (by decide) (reg_st (x := x) 8 0x82000000 (by decide) (reg_st (x := x) 7 0x81000000 (by decide) (reg_st (x := x) 6 n (by decide) (reg_st (x := x) 4 0x8AC00000 (by decide) (reg_st (x := x) 2 0x88000000 (by decide) (reg_st (x := x) 0 0x8AC00000 (by decide) h4)))))))
  refine pk_st (x := x) (a := cEL x + 8 * 14) (v := 0) (Q := Made' f w e k (first w.length)) (R := fun m => (Made' f w e k (first w.length) m) ∧ (n8 m 0x1200070 = 0)) (after_mono h5 fun t H => ⟨H.mem, fun j hj => (H.regs j hj).trans (by unfold first; simp only [UInt64.reduceToNat, hn]), H.mx, H.low, H.rights, H.page⟩) fun m m' H g v => ?_
  have ea : (cEL x + 8 * 14).toNat % 4294967296 = 0x1200070 := by simp only [cEL]; decide
  rw [ea] at g v; exact ⟨⟨fun i hi => (g _ (by omega)).trans (H.mem i hi), fun i hi => (n8_congr fun a ha => g _ (by omega)).trans (H.regs i hi), (n8_congr fun a ha => g _ (by omega)).trans H.mx, fun i hi n => (g _ (by omega)).trans (H.low i hi n), fun i hi => (g _ (by omega)).trans (H.rights i hi), fun i hi => (g _ (by omega)).trans (H.page i hi)⟩, v⟩
/-- number `i` of the list of clusters, as `sys` reads it -/
theorem list_at {q : List UInt8} {per size : Nat} {l : List Nat} (e : Fat.m q = 2 :: UInt8.ofNat per :: (Fat.be4 size ++ l.flatMap Fat.be4)) (lt : ∀ c ∈ l, c < 4294967296) (small : l.length ≤ 65536) (seen : ∀ (i : Nat), i < (Fat.m q).length → look x (512 + i) = (Fat.m q).getD i 0) (i : Nat) (h : i < l.length) :
    (b4 x (518 + 4 * UInt64.ofNat i)).toNat = l[i] := by
  have ol : (Fat.m q).length = 6 + 4 * l.length := by rw [e]; simp only [List.length_cons, List.length_append, Fat.flat_be4]; simp [Fat.be4]; omega
  have cut : l.flatMap Fat.be4 = (l.take i).flatMap Fat.be4 ++ (Fat.be4 l[i] ++ (l.drop (i + 1)).flatMap Fat.be4) := by
    conv => lhs; rw [← List.take_append_drop i l, List.drop_eq_getElem_cons h]
    rw [List.flatMap_append, List.flatMap_cons]
  refine b4_be (n := 6 + 4 * i) (l := (l.drop (i + 1)).flatMap Fat.be4) ?_ (lt _ (List.getElem_mem h)) (by omega) fun j hj => ?_
  · rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  · have s := seen (6 + 4 * i + j) (by omega); rw [← Nat.add_assoc] at s; rw [s, e, cut]
    have tl : ((l.take i).flatMap Fat.be4).length = 4 * i := by rw [Fat.flat_be4, List.length_take]; omega
    rw [show 6 + 4 * i + j = (4 + (4 * i + j)) + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by simp [Fat.be4]), show 4 + (4 * i + j) - (Fat.be4 size).length = 4 * i + j by simp [Fat.be4], List.getElem?_append_right (by omega), tl, Nat.add_sub_cancel_left]
/-- what `fat` has said, as `sys` reads it: sectors per cluster, the size, and the list of the clusters, long enough for it; `f` is the file -/
theorem known_list {a : List UInt8} {read : List Nat} (hD : ∀ (q : Nat), (D q).length = 512) (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939) (H : Known r (Fat.ask D [a] read) s) (hf : Fat.file D [a] = some f) :
    ∃ (per : Nat) (l : List Nat), (0 < per) ∧ ((rd s.next 513).toNat = per) ∧ ((b4 s.next 514).toNat = f.length) ∧ (∀ c ∈ l, c + per ≤ Fat.total D) ∧ (f.length ≤ l.length * (per * 512)) ∧ (∀ (i : Nat) (h : i < l.length), (b4 s.next (518 + 4 * UInt64.ofNat i)).toNat = l[i]) ∧
      (∃ (y : List UInt8), (l.flatMap fun c => (List.range' c per).flatMap D) = f ++ y) := by
  have ql := ask_len hD ha read
  rcases Fat.answer D hD [a] (by simp) (by simpa using ha) (by simp) read hr (by rw [ql]; omega) with ⟨w, e, _⟩ | ⟨e, _⟩ | ⟨per, size, l, e, p0, p1, sz, cl, len, fl⟩
  · have := H.two; rw [e] at this; exact absurd this (by simp)
  · have := H.two; rw [e] at this; exact absurd this (by decide)
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  have hf' := hf; rw [fl] at hf'; injection hf' with ef
  have fz : f.length = size := by rw [← ef, List.length_take, whole_len hD, len]; exact Nat.min_eq_left (much_holds p0 size)
  have ol : (Fat.m (Fat.ask D [a] read)).length = 6 + 4 * l.length := by rw [e]; simp only [List.length_cons, List.length_append, Fat.flat_be4]; simp [Fat.be4]; omega
  have mx := Fat.m_len (Fat.ask D [a] read)
  have b : (b4 s.next 514).toNat = size := b4_be (n := 2) (l := l.flatMap Fat.be4) rfl sz (by omega) fun i hi => by
    have h := H.seen (2 + i) (by omega); rw [e, ← Nat.add_assoc] at h; rw [h, show 2 + i = i + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
  have pe : (rd s.next 513).toNat = per := by
    have h := H.seen 1 (by omega); rw [e] at h; unfold look at h
    have : rd s.next 513 = (UInt8.ofNat per).toUInt64 := congrArg UInt8.toUInt64 h
    rw [this, UInt8.toNat_toUInt64, UInt8.toNat_ofNat']; omega
  have la := list_at (x := s.next) e (fun c hc => by have := cl c hc; omega) (by omega) H.seen
  exact ⟨per, l, p0, pe, b.trans fz.symm, cl, by rw [fz, len]; exact much_holds p0 size, la, _, by rw [← ef]; exact (List.take_append_drop size _).symm⟩
/-- what `early` may change lies below cell 5: nothing of the question, the rights or the words -/
def Aside (s t : State) : Prop := ∀ (i : Nat), (0x1200028 ≤ i) → t.mem i = s.mem i
theorem early_st {x : List UInt8} : After (early x []) s (fun t => (Aside s t) ∧ (t.disk = s.disk)) := by
  have C : CEL = 0x1200000 := rfl
  have nil : After [] s (fun t => (Aside s t) ∧ (t.disk = s.disk)) := after_nil ⟨fun _ _ => rfl, rfl⟩
  have looks : ∀ {o : List UInt8}, After o s (fun t => (Aside s t) ∧ (t.disk = s.disk)) → After (empty x o) s (fun t => (Aside s t) ∧ (t.disk = s.disk)) := fun h => empty_ind (P := fun o => After o s (fun t => (Aside s t) ∧ (t.disk = s.disk)))
    (fun _ _ _ h => after_rcd h fun t u q g => by simp [Obey] at g; exact ⟨fun i hi => (g.2.2 i (by omega)).trans (q.1 i hi), g.1.trans q.2⟩) h
  have put : ∀ {o : List UInt8} {a v : UInt64}, a.toNat % 4294967296 + 8 ≤ 0x1200028 → After o s (fun t => (Aside s t) ∧ (t.disk = s.disk)) → After (pk x a v o) s (fun t => (Aside s t) ∧ (t.disk = s.disk)) := fun l h => by
    refine after_rcd h fun t u q g => ?_; simp [Obey] at g; obtain ⟨g1, _, g3, _⟩ := g
    exact ⟨fun i hi => (g3 i (by omega)).trans (q.1 i hi), g1.trans q.2⟩
  unfold early; split
  · exact looks nil
  · refine looks ?_; unfold say
    refine r8_a (after_rcd (put (by decide) (put (by decide) nil)) fun t u q g => ?_)
    simp [Obey] at g; obtain ⟨g1, _, _, g4⟩ := g
    exact ⟨fun i hi => (g4 i (by omega) (by omega)).trans (q.1 i hi), g1.trans q.2⟩
/-- **state 9: the program begins.** `f` is the file with the name `a` on partition 1. The records of this round are: `o`, then record 9 for process 0, then what brings the next round; after `o` the memory of process 0 is `image`, and its registers are `first` -/
theorem program_round {N : Nat} {E : Mem → Prop} {Z : Prop} {L : Rights} {D0 : Nat → Nat → List UInt8} {a : List UInt8} {read : List Nat} {ws : List (List UInt8)} {A : Nat} {name' : List UInt8} (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512)
    (disk : ∀ (q : Nat), q < 4294967296 → s.disk (d % 4294967296) (n8 r (CEL + 136) + q) = D q) (part : n8 r (CEL + 136) < 4294967296) (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939)
    (R : Ready' A N name' ws r) (H : Known r (Fat.ask D [a] read) s) (hf : Fat.file D [a] = some f) (small : f.length ≤ 1048576) {K : Rights} (Ld : Loads K s) :
    ∃ (o : List UInt8), (m s.next = nxt s.next 8 (pRC s.next 0 + 832) 472 (rcd s.next 9 (pRC s.next 0) (tAB s.next 0) 0 o)) ∧
      (After o s (fun t => (Made' f (Sandbox.input ws) (fun i => r (0x1370000 + i)) (fun i => s.mem (0x1330400 + i)) (first (Sandbox.input ws).length) t.mem) ∧ (n8 t.mem 0x1200070 = 0) ∧ (t.disk = s.disk) ∧ (E t.mem))) ∧ (After o s (fun t => Clean r t.mem)) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have cut : ∀ (j : UInt64) (k : Nat), j.toNat < 64 → CEL + 8 * j.toNat = CEL + k → 136 ≤ k → k + 8 ≤ 160 → (g s.next j).toNat = n8 r (CEL + k) := fun j k hj e h1 h2 => by
    rw [c j hj, e]; exact n8_congr fun i hi => H.rest _ (by unfold Stay CEL; omega)
  have c17 := cut 17 136 (by decide) rfl (by decide) (by decide); have c18 := cut 18 144 (by decide) rfl (by decide) (by decide); have c19 := (cut 19 152 (by decide) rfl (by decide) (by decide)).trans R.much
  have room := R.room
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  obtain ⟨per, l, p0, pe, b, cl, _, la, y, hy⟩ := known_list hD ha hr few H hf
  rw [m_9 ((c 4 (by decide)).trans H.phase)]; unfold program
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, b, c19, UInt64.reduceToNat]; omega)]
  have m2 : mEM s.next 0 + b4 s.next 514 = 0x2000000 + UInt64.ofNat f.length := by rw [mem0]; congr 1; apply UInt64.toNat_inj.1; rw [b, UInt64.toNat_ofNat']; omega
  rw [m2, show mEM s.next 0 = 0x2000000 + UInt64.ofNat 0 by rw [mem0]; rfl]
  have h0 : After (early s.next []) s (fun t => (Aside s t) ∧ (t.disk = s.disk)) := early_st
  have h1 : After (zer s.next (0x2000000 + UInt64.ofNat 0) 0x4000000 (early s.next [])) s (fun t => (Fills r (fun i => s.mem (0x1330400 + i)) f 0 t.mem) ∧ (t.disk = s.disk)) := fun t ht => by
    refine ⟨zer_st (x := s.next) (a := 0x2000000 + UInt64.ofNat 0) (n := 0x4000000) (Q := fun m => ∀ (i : Nat), (0x1200028 ≤ i) → m i = s.mem i) (R := Fills r (fun i => s.mem (0x1330400 + i)) f 0) (fun t ht => (h0 t ht).1) (by decide) (fun m m' q g g' => ?_) t ht, disk_st (fun t ht => (h0 t ht).2) (by decide) t ht⟩
    have ea : (0x2000000 + UInt64.ofNat 0).toNat % 4294967296 = 0x2000000 := by decide
    rw [ea] at g g'; simp only [UInt64.reduceToNat, Nat.reduceMod] at g g'
    exact ⟨H.rest.keep fun i hi => (g i (by unfold Stay at hi; omega)).trans (q i (by unfold Stay at hi; omega)), fun i hi => (g' i hi).trans (if_neg (by omega)).symm, fun i hi => (g _ (by omega)).trans (q _ (by omega))⟩
  have h2 := file_st hD ((c 9 (by decide)).trans G.inv.ours) c17 part disk p0 pe (Nat.le_of_lt tot) small 8192 518 0 0 0 l _ (Nat.zero_le _) la cl (.inl rfl) ⟨y, by rw [List.drop_zero, ← hy]; rfl⟩ (by rw [if_pos (show (0 : UInt64).toNat = 0 from rfl)]; omega) h1
  let T : Mem → Prop := fun m => (∀ (i : Nat), i < 0x4000000 → m (0x2000000 + i) = if i < f.length then f.getD i 0 else if (0x200000 ≤ i) ∧ (i < 0x200000 + (Sandbox.input ws).length) then (Sandbox.input ws).getD (i - 0x200000) 0 else 0) ∧ (∀ (i : Nat), i < 64 → m (0x1370000 + i) = r (0x1370000 + i)) ∧ (∀ (i : Nat), i < 272 → m (0x1330400 + i) = s.mem (0x1330400 + i))
  have h3 := cp_st (x := s.next) (a := wRD s.next + g s.next 18) (b := 0x2000000 + UInt64.ofNat 0 + 0x200000) (n := g s.next 19) (Q := Fills r (fun i => s.mem (0x1330400 + i)) f f.length) (R := T) (after_mono h2 fun t q => q.1) fun m m' ⟨u, w, v⟩ g' g'' => by
    have ea : (wRD s.next + g s.next 18).toNat % 4294967296 = 0x131FF00 + n8 r (CEL + 144) := by rw [UInt64.toNat_add, c18]; simp only [wRD, UInt64.reduceToNat]; omega
    have eb : (0x2000000 + UInt64.ofNat 0 + 0x200000).toNat % 4294967296 = 0x2200000 := by decide
    rw [ea, eb, c19, Nat.mod_eq_of_lt (by omega)] at g''; rw [eb, c19, Nat.mod_eq_of_lt (by omega)] at g'
    refine ⟨fun i hi => ?_, fun i hi => (g' _ (by omega)).trans (u _ (by unfold Stay; omega)), fun i hi => (g' _ (by omega)).trans (v i hi)⟩
    by_cases q : (0x200000 ≤ i) ∧ (i < 0x200000 + (Sandbox.input ws).length)
    · have := g'' (i - 0x200000) (by omega); rw [show 0x2200000 + (i - 0x200000) = 0x2000000 + i by omega] at this
      rw [this, if_neg (by omega), if_pos q, u _ (by unfold Stay; omega)]; exact R.input _ (by omega)
    · rw [g' _ (by omega), w i hi, if_neg q]
  have h3' := cp_st (x := s.next) (a := wRD s.next + g s.next 18) (b := 0x2000000 + UInt64.ofNat 0 + 0x200000) (n := g s.next 19) (Q := Fills r (fun i => s.mem (0x1330400 + i)) f f.length) (R := fun m => ∀ (i : Nat), Held i → m i = r i) (after_mono h2 fun t q => q.1) fun m m' ⟨u, _, _⟩ g' _ => by
    have eb : (0x2000000 + UInt64.ofNat 0 + 0x200000).toNat % 4294967296 = 0x2200000 := by decide
    rw [eb] at g'; exact fun i h => by unfold Held at h; exact (g' i (by omega)).trans (u i (by unfold Stay; omega))
  have h4 := pk_st (x := s.next) (a := cEL s.next + 8 * 15) (v := 0) (Q := T) (R := T) h3 fun m m' ⟨u, w, v⟩ g' _ => by
    have ea : (cEL s.next + 8 * 15).toNat % 4294967296 = 0x1200078 := by simp only [cEL]; decide
    rw [ea] at g'; exact ⟨fun i hi => (g' _ (by omega)).trans (u i hi), fun i hi => (g' _ (by omega)).trans (w i hi), fun i hi => (g' _ (by omega)).trans (v i hi)⟩
  have h5 := pk_st (x := s.next) (a := cEL s.next + 8 * 16) (v := 0) (Q := T) (R := T) h4 fun m m' ⟨u, w, v⟩ g' _ => by
    have ea : (cEL s.next + 8 * 16).toNat % 4294967296 = 0x1200080 := by simp only [cEL]; decide
    rw [ea] at g'; exact ⟨fun i hi => (g' _ (by omega)).trans (u i hi), fun i hi => (g' _ (by omega)).trans (w i hi), fun i hi => (g' _ (by omega)).trans (v i hi)⟩
  obtain ⟨o, e1, e2, e3, e4, e5⟩ := begin_st (n := g s.next 19) small (by omega) c19 h5
  have h6 := pk_st (x := s.next) (a := cEL s.next + 8 * 16) (v := 0) (Q := Clean r) (R := Clean r) (pk_st (x := s.next) (a := cEL s.next + 8 * 15) (v := 0) (Q := fun m => ∀ (i : Nat), Held i → m i = r i) (R := Clean r) h3' fun m m' u g q => by
    have ea : (cEL s.next + 8 * 15).toNat % 4294967296 = 0x1200078 := by simp only [cEL]; decide
    rw [ea] at g q; exact ⟨q, fun i h => (g i (by unfold Held at h; omega)).trans (u i h)⟩) fun m m' q g _ => by
    have ea : (cEL s.next + 8 * 16).toNat % 4294967296 = 0x1200080 := by simp only [cEL]; decide
    rw [ea] at g; exact ⟨(n8_congr fun i hi => g _ (by omega)).trans q.1, fun i h => (g i (by unfold Held at h; omega)).trans (q.2 i h)⟩
  refine ⟨o, e1, fun t ht => ⟨(e2 t ht).1, (e2 t ht).2, e3 ?_ t ht, (e4 (E := E) (L := L) (K := K) (D := D0) (d := d) ?_ t ht).1.more⟩, e5 r h6⟩
  case refine_2 =>
    have p9 := H.phase; have h0 : After [] s (I E L D0 d (under K 0)) := after_nil ⟨G.inv, (Ld.resolve_left (by unfold phase at p9; omega)).2⟩
    rw [show UInt64.ofNat 0 = 0 from rfl]; exact co_ (co_ (yo_ (file_l _ _ _ _ _ _ _ (by decide) (by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega) (zo_ (early_u h0)))))
  exact disk_st (disk_st (disk_st (after_mono h2 fun t q => q.2) (by decide)) (by decide)) (by decide)
end
end Sys
