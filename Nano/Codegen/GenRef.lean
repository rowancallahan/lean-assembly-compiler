/- Nano/Codegen/GenRef: the g39 work-item invariant (Gen soundness on success): the state, the step, `Reach`, the item
stack and the fixup list as abstract lists.  Gen's main loop `g39` runs `g37` (one work item) while the stop flags are
clear and items are pending; `Reach s P` = after finitely many items, with every intermediate state live, P holds or
the error flag is set (then g39 returns at once and g42 outputs []).  Items are triples (tag, a, b) stored at
k[3j..3j+2]; stale words above the count are ignored (`Stk`).  Fixups likewise (`Fx`, count = r[8]). -/
import Nano.Run.ExprExact
import Nano.Codegen.Fixup
import Nano.Run.CallExact
import Nano.Base.CmpTab
import Nano.Base.PushW
namespace GenRef
open C CallProbe

structure GS where
  x : Buf
  r : Buf
  o : Buf
  k : Buf
  t : Buf
  f : Buf

/-- one work item (g39's `bget r 6 ≠ 0` branch) -/
def st (s : GS) : GS :=
  match g37 s.x s.r s.o s.k s.t s.f with
  | (r1, (o1, (k1, f1))) => ⟨s.x, r1, o1, k1, s.t, f1⟩

def live (s : GS) : Prop := bget s.r 5 ≠ 1 ∧ bget s.r 4 ≠ 1 ∧ ¬ 16777215 < bsize s.o ∧ bget s.r 6 ≠ 0 ∧ 5 ≤ s.r.length
def err (s : GS) : Prop := bget s.r 4 = 1
/-- the code is too big: g39 errs at its next iteration (bsize o is exact below 2^62) -/
def big (s : GS) : Prop := 2 ^ 24 ≤ s.o.length ∧ s.o.length < 2 ^ 62

/-- `it m s` = m work items from s -/
def it : Nat → GS → GS
  | 0, s => s
  | n + 1, s => it n (st s)

theorem it_add : ∀ (n m : Nat) (s : GS), it (n + m) s = it n (it m s)
  | n, 0, s => rfl
  | n, m + 1, s => by rw [show n + (m + 1) = (n + m) + 1 by omega]; simp only [it]; exact it_add n m (st s)

def Reach (s : GS) (P : GS → Prop) : Prop :=
  ∃ m, (∀ j < m, live (it j s)) ∧ (P (it m s) ∨ err (it m s) ∨ big (it m s))

theorem Reach.done {s : GS} {P : GS → Prop} (h : P s) : Reach s P := ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), .inl h⟩

theorem Reach.error {s : GS} {P : GS → Prop} (h : err s) : Reach s P := ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), .inr (.inl h)⟩

theorem Reach.toobig {s : GS} {P : GS → Prop} (h : big s) : Reach s P := ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), .inr (.inr h)⟩

theorem Reach.step {s : GS} {P : GS → Prop} (hl : live s) (h : Reach (st s) P) : Reach s P := by
  obtain ⟨m, hm, hp⟩ := h
  refine ⟨m + 1, fun j hj => ?_, hp⟩
  rcases j with _ | j
  · exact hl
  · exact hm j (by omega)

theorem Reach.bind {s : GS} {P Q : GS → Prop} (h : Reach s P) (hq : ∀ s', P s' → Reach s' Q) : Reach s Q := by
  obtain ⟨m, hm, hp⟩ := h
  rcases hp with hp | he
  · obtain ⟨n, hn, hq⟩ := hq _ hp
    refine ⟨n + m, fun j hj => ?_, by rw [it_add]; exact hq⟩
    by_cases hjm : j < m
    · exact hm j hjm
    · have := hn (j - m) (by omega)
      rw [← it_add] at this
      rwa [show j - m + m = j by omega] at this
  · exact ⟨m, hm, .inr he⟩

/-! ## the item stack and the fixup list -/

abbrev Item := UInt64 × UInt64 × UInt64

def Stk (k : Buf) (L : List Item) : Prop :=
  3 * L.length ≤ k.length ∧ ∀ j (e : Item), L[j]? = some e →
    k.getD (3 * j) 0 = e.1 ∧ k.getD (3 * j + 1) 0 = e.2.1 ∧ k.getD (3 * j + 2) 0 = e.2.2

def Fx (f : Buf) (F : List UInt64) : Prop := F.length ≤ f.length ∧ ∀ j < F.length, f.getD j 0 = F.getD j 0

theorem g17_get (k : Buf) (j : UInt64) (v : UInt64) (hj : j.toNat ≤ k.length) (hk : k.length < 2 ^ 64) (i : Nat) :
    (g17 k j v).getD i 0 = if i = j.toNat then v else k.getD i 0 := by
  unfold g17
  by_cases h : j < bsize k
  · have h' : j.toNat < k.length := by
      have := UInt64.lt_iff_toNat_lt.mp h; simp [bsize] at this; omega
    simp only [h, ite_true, bset, BufL.getD_set]
    by_cases hi : i = j.toNat
    · simp [hi, h']
    · simp [hi, Ne.symm hi]
  · have h' : j.toNat = k.length := by
      have : ¬ j.toNat < (bsize k).toNat := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
      have hb : (bsize k).toNat = k.length := by simp [bsize]; omega
      omega
    simp only [h, ite_false, g83, bpush, List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases hi : i = j.toNat
    · subst hi; simp [h']
    · by_cases hl : i < k.length
      · simp [hl, hi]
      · have : k.length < i := by omega
        simp [hl, hi, List.getElem?_eq_none (by simp; omega : [v].length ≤ i - k.length)]

theorem g17_len (k : Buf) (j v : UInt64) (hj : j.toNat ≤ k.length) (hk : k.length < 2 ^ 64) : (g17 k j v).length = max k.length (j.toNat + 1) := by
  unfold g17
  by_cases h : j < bsize k
  · have h' : j.toNat < k.length := by
      have := UInt64.lt_iff_toNat_lt.mp h; simp [bsize] at this; omega
    simp [h, bset]; omega
  · have h' : j.toNat = k.length := by
      have : ¬ j.toNat < (bsize k).toNat := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
      have hb : (bsize k).toNat = k.length := by simp [bsize]; omega
      omega
    simp [h, g83, bpush]; omega

/-- the words an append-only emitter adds at code position h -/
def em (F : Buf → Buf) (h : Nat) : List UInt64 := (F (List.replicate h 0)).drop h
def PI (F : Buf → Buf) : Prop := ∀ o : Buf, F o = o ++ em F o.length

theorem pi_bpush (v : UInt64) : PI (fun o => g83 o v) := by intro o; simp [em, g83, bpush]
theorem pi_g21 : PI g21 := by intro o; simp [em, g21, g83, bpush, bsize]
theorem pi_g22 (d) : PI (fun o => g22 o d) := by intro o; simp [em, g22, g83, bpush, bsize]
theorem pi_g31 (p) : PI (fun o => g31 o p) := by
  intro o; unfold g31; by_cases h9 : p = 9 <;> simp [h9, em, g83, bpush]
theorem g31_len (o : Buf) (p : UInt64) : (g31 o p).length ≤ o.length + 8 := by
  unfold g31; by_cases h9 : p = 9 <;> simp [h9, g83, bpush]
theorem pi_comp {F G : Buf → Buf} (hF : PI F) (hG : PI G) : PI (fun o => G (F o)) := by
  intro o
  have e1 := hF o; have e2 := hG (F o)
  have e3 := hF (List.replicate o.length 0); have e4 := hG (F (List.replicate o.length 0))
  simp only [em] at *
  rw [e2, e1, e4, e3]; simp [List.append_assoc]
theorem pi_id : PI (fun o => o) := by intro o; simp [em]
theorem pi_g73 (d v : UInt64) : ∀ (n : Nat) (b : UInt64), PI (fun o => g73 n o d v b)
  | 0, b => pi_id
  | n + 1, b => by
    simp only [g73]; split
    · exact pi_id
    · exact pi_comp (pi_comp (pi_bpush _) (pi_bpush _)) (pi_g73 d v n _)
theorem pi_g23 (d v) : PI (fun o => g23 o d v) := pi_comp (pi_bpush _) (pi_g73 d v 5 _)
theorem pi_g32 (p u : UInt64) : PI (fun o => g32 o p u) := by
  intro o
  by_cases h1 : p = 1; · subst h1; simp [em, g32, g21, g83, bpush, bsize]
  by_cases h3 : p = 3; · subst h3; simp [em, g32, g21, g83, bpush, bsize]
  by_cases h2 : p = 2; · subst h2; simp [em, g32, g83, bpush]
  by_cases h5 : p = 5; · subst h5; simp [em, g32, g83, bpush, bsize]
  by_cases h6 : p = 6; · subst h6; simp [em, g32, g83, bpush]
  by_cases h7 : p = 7; · subst h7; simp [em, g32, g30, g83, bpush]
  by_cases h8 : p = 8; · subst h8; simp [em, g32, g83, bpush]
  by_cases h11 : p = 11; · subst h11; simp [em, g32, g85, g30, g83, bpush, bsize]
  by_cases h12 : p = 12; · subst h12; simp [em, g32, g85, g30, g83, bpush]
  by_cases h10 : 10 < p; · simp [em, g32, g85, g30, g83, bpush, bsize, h1, h2, h3, h11, h12, h10]
  simp [em, g32, g30, g83, bpush, bsize, h1, h2, h3, h5, h6, h7, h8, h10]

theorem u3 (n j : Nat) (h : 3 * n + j < 2 ^ 64) : (n.toUInt64 * 3 + j.toUInt64).toNat = 3 * n + j := by
  simp [Nat.toUInt64, UInt64.toNat_add, UInt64.toNat_mul]; omega

/-- push an item -/
theorem stk_push (k : Buf) (L : List Item) (c a b : UInt64) (hs : Stk k L) (hk : k.length < 2 ^ 62) (hL : L.length < 2 ^ 60) :
    Stk (g18 k L.length.toUInt64 c a b) (L ++ [(c, a, b)]) ∧
    (g18 k L.length.toUInt64 c a b).length = max k.length (3 * L.length + 3) := by
  obtain ⟨h3, hL'⟩ := hs
  have e0 : (L.length.toUInt64 * 3).toNat = 3 * L.length := by
    have := u3 L.length 0 (by omega); simpa using this
  have e1 : (L.length.toUInt64 * 3 + 1).toNat = 3 * L.length + 1 := u3 L.length 1 (by omega)
  have e2 : (L.length.toUInt64 * 3 + 2).toNat = 3 * L.length + 2 := u3 L.length 2 (by omega)
  have l1 := g17_len k (L.length.toUInt64 * 3) c (by omega) (by omega)
  have l2 := g17_len (g17 k (L.length.toUInt64 * 3) c) (L.length.toUInt64 * 3 + 1) a (by omega) (by omega)
  have l3 := g17_len (g17 (g17 k (L.length.toUInt64 * 3) c) (L.length.toUInt64 * 3 + 1) a) (L.length.toUInt64 * 3 + 2) b
    (by omega) (by omega)
  rw [e0] at l1; rw [e1, l1] at l2; rw [e2, l2] at l3
  have hlen : (g18 k L.length.toUInt64 c a b).length = max k.length (3 * L.length + 3) := by
    unfold g18; rw [l3]; omega
  refine ⟨⟨by rw [hlen]; simp; omega, fun j e hj => ?_⟩, hlen⟩
  unfold g18
  rw [g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega),
    g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega),
    g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega), g17_get _ _ _ (by omega) (by omega)]
  rw [e0, e1, e2]
  rw [List.getElem?_append] at hj
  by_cases hjl : j < L.length
  · simp only [hjl, ite_true] at hj
    obtain ⟨q1, q2, q3⟩ := hL' j e hj
    refine ⟨?_, ?_, ?_⟩ <;> simp only [show ¬ 3 * j = 3 * L.length + 2 by omega, show ¬ 3 * j = 3 * L.length + 1 by omega,
      show ¬ 3 * j = 3 * L.length by omega, show ¬ 3 * j + 1 = 3 * L.length + 2 by omega, show ¬ 3 * j + 1 = 3 * L.length + 1 by omega,
      show ¬ 3 * j + 1 = 3 * L.length by omega, show ¬ 3 * j + 2 = 3 * L.length + 2 by omega, show ¬ 3 * j + 2 = 3 * L.length + 1 by omega,
      show ¬ 3 * j + 2 = 3 * L.length by omega, ite_false] <;> assumption
  · simp only [hjl, ite_false] at hj
    have hjj : j = L.length := by
      rcases Nat.lt_or_ge j (L.length + 1) with h | h
      · omega
      · simp [List.getElem?_eq_none (by simp; omega : [(c, a, b)].length ≤ j - L.length)] at hj
    subst hjj
    simp at hj; subst hj
    simp

/-- drop the top item -/
theorem stk_pop {k : Buf} {L : List Item} {e : Item} (hs : Stk k (L ++ [e])) : Stk k L :=
  ⟨by have := hs.1; simp at this; omega, fun j e' hj => hs.2 j e' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)⟩

/-- the top item's fields -/
theorem stk_top {k : Buf} {L : List Item} {e : Item} (hs : Stk k (L ++ [e])) :
    k.getD (3 * L.length) 0 = e.1 ∧ k.getD (3 * L.length + 1) 0 = e.2.1 ∧ k.getD (3 * L.length + 2) 0 = e.2.2 :=
  hs.2 L.length e (by simp)

/-- patch field a of item j -/
theorem stk_set {k : Buf} {L : List Item} (hs : Stk k L) (j : Nat) (e : Item) (hj : L[j]? = some e) (v : UInt64) :
    Stk (k.set (3 * j + 1) v) (L.set j (e.1, v, e.2.2)) := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨by simp; exact hs.1, fun i e' hi => ?_⟩
  simp only [BufL.getD_set]
  rw [List.getElem?_set] at hi
  by_cases hij : j = i
  · subst hij
    simp [hjl] at hi; subst hi
    obtain ⟨q1, q2, q3⟩ := hs.2 j e hj
    have : 3 * j + 1 < k.length := by have := hs.1; omega
    simp only [List.getD_eq_getElem?_getD] at q1 q3
    simp [this, q1, q3]
  · simp only [hij, ite_false] at hi
    obtain ⟨q1, q2, q3⟩ := hs.2 i e' hi
    refine ⟨?_, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]; exact q1
    · rw [ite_eq_right (by omega)]; exact q2
    · rw [ite_eq_right (by omega)]; exact q3


/-! ## the reference: what Gen emits for a node, as a big-step relation over code words

`CG K d i h c i' E`: the node at AST word i, visited in value mode with d items below its visit item, emits the words c
starting at code word h, ends at AST word i', and records the exit placeholders E (absolute word indices, in f order).
`CT K hd …`: the same in tail mode (a loop arm; hd = the loop head).  `CGs K d i h n …`: n consecutive value nodes,
the first visited at depth d + n − 1; `CGo K d i h n …`: the n operands of a PAIR / CALL / PRIM.  Jumps are final (patched) words; exit
placeholders stay 0 until ENDDEF. -/

/-- Gen's per-def constants: the AST, npw, nslots, κ, the def-start table -/
structure Cx where
  X : Buf
  p : UInt64
  ns : UInt64
  u : UInt64
  T : Buf
  q : UInt64

def tg (X : Buf) (i : Nat) : UInt64 := X.getD i 0
/-- `jal rd` from word a to word b -/
def jw (rd : UInt64) (a b : Nat) : UInt64 := g13 rd a.toUInt64 b.toUInt64
/-- a slot range is inside the frame (g43 = 0) -/
def SlotOk (K : Cx) (s w : UInt64) : Prop := w ≠ 0 ∧ s < 251 ∧ w < 251 ∧ ¬ K.ns < s + w
/-- the IF head of comparison code `c` (`CmpTab`): the row's branch over the jump to ELSE (the operands are in t0, t1: item 13) -/
def ifHdM (c : Nat) : List UInt64 :=
  [g4 (CmpTab.row c).br.f3 (if (CmpTab.row c).swap then 6 else 5) (if (CmpTab.row c).swap then 5 else 6) 8]
@[simp] theorem ifHdM_length (c : Nat) : (ifHdM c).length = 1 := rfl
/-- IF's compare + branch (AST word `cmp`) -/
def ifHd (cmp : UInt64) : List UInt64 := ifHdM cmp.toNat
/-- A2': the signed IF's compare + branch (`blt t0, t1, +8`): code 3 -/
def ifHdS : List UInt64 := ifHdM 3
theorem ifHdS_C : ifHdS = [g4 4 5 6 8] := rfl
/-- **C's compare word is the table's**: Gen (`g37`, item 3) emits `beq` for code 1, `blt` for code 3, `bltu` with the operands exchanged for code 4, else `bltu` -/
theorem ifHdM_C (z : UInt64) : ifHdM z.toNat = [if z == 1 then g4 0 5 6 8 else if z == 3 then g4 4 5 6 8 else if z == 4 then g4 6 6 5 8 else g4 6 5 6 8] := by
  have e1 : z.toNat = 1 → z = 1 := fun h => UInt64.toNat_inj.mp h
  have e3 : z.toNat = 3 → z = 3 := fun h => UInt64.toNat_inj.mp h
  by_cases h1 : z = 1
  · subst h1; rfl
  by_cases h3 : z = 3
  · subst h3; rfl
  have e4 : z.toNat = 4 → z = 4 := fun h => UInt64.toNat_inj.mp h
  by_cases h4 : z = 4
  · subst h4; rfl
  rcases CmpTab.row_cases z.toNat with h | h | h | h | h
  · exact absurd (e1 h) h1
  · rw [h]; simp [ifHdM, CmpTab.Br.f3, h1, h3, h4]
  · exact absurd (e3 h) h3
  · exact absurd (e4 h) h4
  · simp [ifHdM, h, CmpTab.bad, CmpTab.Br.f3, h1, h3, h4]
-- opaque to unification: the Gen relation's inversions compare IF heads by code, never by unfolding the table
attribute [irreducible] ifHdM
/-- A2': the AST words of the signed IF head (Gen.g57): `IF 4 2 (BIN 3 1 (LOCAL 2 s 1) (CONST 1 2^63))
(BIN 3 1 (LOCAL 2 s' 1) (CONST 1 2^63))`; s at i + 5, s' at i + 12, the then arm at i + 16 -/
def SPat (X : Buf) (i : Nat) : Prop :=
  tg X (i + 1) = 2 ∧ tg X (i + 2) = 3 ∧ tg X (i + 3) = 1 ∧ tg X (i + 4) = 2 ∧ tg X (i + 6) = 1 ∧ tg X (i + 7) = 1 ∧
  tg X (i + 8) = g_997 ∧ tg X (i + 9) = 3 ∧ tg X (i + 10) = 1 ∧ tg X (i + 11) = 2 ∧ tg X (i + 13) = 1 ∧ tg X (i + 14) = 1 ∧
  tg X (i + 15) = g_997
/-- the AST words of `let s := free j` (Gen.g59): `LET 5 s 1 (PRIM 9 10 (LOCAL 2 j 1))`; s at i + 1, j at i + 6, the body at i + 8 -/
def FPat (X : Buf) (i : Nat) : Prop := tg X (i + 2) = 1 ∧ tg X (i + 3) = 9 ∧ tg X (i + 4) = 10 ∧ tg X (i + 5) = 2 ∧ tg X (i + 7) = 1
/-- its code at word h: t0 := slot j; call the routine at word 11; slot s := 0 -/
def frC (p j s : UInt64) (h : Nat) : List UInt64 := [g11 5 8 (g24 p j), g13 1 (h.toUInt64 + 1) 11, g12 0 8 (g24 p s)]
/-- LOOP's head: t0 := fuel; beq t0, x0, +8; (placeholder → the step arm) -/
def lpHd (p : UInt64) : List UInt64 := [g11 5 8 (g24 p 0), g4 0 5 0 8]
/-- LOOP's decrement (item 11) -/
def lpDec (p : UInt64) : List UInt64 := [g10 5 5 g_901, g12 5 8 (g24 p 0)]

/-- Gen's range check on a jump from word a to word b passed -/
def JOk (a b : Nat) : Prop := g14 a.toUInt64 b.toUInt64 = 1

/-- **a right operand that needs no push** (Gen's g71): a constant or a one-word local inside the frame -/
def LeafR (K : Cx) (i : Nat) : Prop := tg K.X i = 1 ∨ (tg K.X i = 2 ∧ tg K.X (i + 2) = 1 ∧ SlotOk K (tg K.X (i + 1)) 1)
/-- its AST length -/
def leafLen (K : Cx) (i : Nat) : Nat := if tg K.X i = 1 then 2 else 3
/-- its code (Gen's g72): the operand to t1; the left operand is in t0 and is popped when z = 16 (IF) -/
def leafC (K : Cx) (i : Nat) (z : UInt64) (o : Buf) : Buf :=
  let o1 := (if tg K.X i == 1 then g23 o 6 (tg K.X (i + 1)) else g83 o (g11 6 8 (g24 K.p (tg K.X (i + 1)))));
  if z == 16 then g83 o1 (g10 31 31 8) else o1
/-! ### a group: the leaves at the front of an operand list, pushed with one room check (Gen's g78) -/
open PushW

instance (K : Cx) (s w : UInt64) : Decidable (SlotOk K s w) := by unfold SlotOk; infer_instance
/-- the words that the operand at word i pushes if it is a leaf (Gen's g74 is this list's length), else [] -/
def leafW (K : Cx) (i : Nat) : List PW :=
  if tg K.X i = 1 then [.c (tg K.X (i + 1))]
  else if tg K.X i = 2 ∧ SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) then slotsW (tg K.X (i + 1)).toNat (tg K.X (i + 2)).toNat else []
/-- Gen's g75: the group's words, the cursor behind it, the operands left; n operands from word i on, room for b words -/
def lead (K : Cx) : Nat → Nat → Nat → List PW × (Nat × Nat)
  | 0, _, i => ([], (i, 0))
  | n + 1, b, i =>
    if leafW K i ≠ [] ∧ (leafW K i).length ≤ b then
      let r := lead K n (b - (leafW K i).length) (i + 1 + (tg K.X i).toNat); (leafW K i ++ r.1, r.2)
    else ([], (i, n + 1))
/-- one word to t0 -/
def pwB (p : UInt64) : PW → Buf → Buf
  | .c v, o => g23 o 5 v
  | .s k, o => g83 o (g11 5 8 (g24 p k.toUInt64))
/-- the words ws stored downwards, the last one at offset 8 t -/
def grpB (p : UInt64) (t : Nat) : List PW → Buf → Buf
  | [], o => o
  | w :: ws, o => grpB p t ws (g83 (pwB p w o) (g12 5 31 (8 * (ws.length + t)).toUInt64))
/-- a group's code: the room check, then the stores -/
def grpE (p : UInt64) (ws : List PW) (o : Buf) : Buf :=
  if ws = [] then o else
  grpB p 0 ws (g83 (g83 (g83 o (g10 31 31 (g_0 - (8 * ws.length).toUInt64))) (g4 7 31 30 8)) (g13 0 (bsize o + 2) 1))
/-- the group code of the n operands at word i, at code word h -/
def ldC (K : Cx) (i n h : Nat) : List UInt64 := em (grpE K.p (lead K n cap i).1) h

/-- A2': the second operand of the signed IF, as `leafC` of a one-word local with z = 16 -/
def sB (p s : UInt64) (o : Buf) : Buf := g83 (g83 o (g11 6 8 (g24 p s))) (g10 31 31 8)

mutual
inductive CG (K : Cx) : Nat → Nat → Nat → List UInt64 → Nat → List Nat → Prop
  | const {d i h} : tg K.X i = 1 → CG K d i h (em (fun o => g21 (g23 o 5 (tg K.X (i + 1)))) h) (i + 2) []
  | local {d i h} : tg K.X i = 2 → SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) →
      CG K d i h (em (g25 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2))) h) (i + 3) []
  | bin {d i h ca cb i1 i2 Ea Eb} : tg K.X i = 3 → tg K.X (i + 1) - 1 < 10 →
      CG K (d + 2) (i + 2) h ca i1 Ea → CR K (d + 1) i1 (h + ca.length) 8 cb i2 Eb →
      CG K d i h (ca ++ cb ++ em (fun o => g31 o (tg K.X (i + 1))) (h + ca.length + cb.length)) i2 (Ea ++ Eb)
  | ite {d i h ca cb ct ce i1 i2 i3 i4 Ea Eb Et Ee} : tg K.X i = 4 → tg K.X (i + 1) - 1 < 4 → ¬ SPat K.X i →
      CG K (d + 6) (i + 2) h ca i1 Ea → CR K (d + 5) i1 (h + ca.length) 16 cb i2 Eb →
      CG K (d + 3) i2 (h + ca.length + cb.length + 2) ct i3 Et →
      CG K (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee →
      JOk (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1) →
      JOk (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length) →
      CG K d i h (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)
        i4 (Ea ++ Eb ++ Et ++ Ee)
  /-- A2': the signed IF; its operands are two one-word LOCAL loads, emitted by the IF's own visit (g58) -/
  | sIte {d i h ca cb ct ce i3 i4 Et Ee} : tg K.X i = 4 → SPat K.X i →
      SlotOk K (tg K.X (i + 5)) 1 → SlotOk K (tg K.X (i + 12)) 1 →
      ca = em (g25 256 K.p (tg K.X (i + 5)) 1) h → cb = em (sB K.p (tg K.X (i + 12))) (h + ca.length) →
      CG K (d + 3) (i + 16) (h + ca.length + cb.length + 2) ct i3 Et →
      CG K (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee →
      JOk (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1) →
      JOk (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length) →
      CG K d i h (ca ++ cb ++ ifHdS ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)
        i4 (Et ++ Ee)
  | free {d i h cb i2 Eb} : tg K.X i = 5 → FPat K.X i → SlotOk K (tg K.X (i + 1)) 1 → SlotOk K (tg K.X (i + 6)) 1 →
      CG K d (i + 8) (h + 3) cb i2 Eb → CG K d i h (frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) h ++ cb) i2 Eb
  | lett {d i h cv cb i1 i2 Ev Eb} : tg K.X i = 5 → ¬ FPat K.X i → SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) →
      CG K (d + 2) (i + 3) h cv i1 Ev →
      CG K d i1 (h + cv.length + (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length)).length) cb i2 Eb →
      CG K d i h (cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length) ++ cb) i2 (Ev ++ Eb)
  | pair {d i h c i' E} : tg K.X i = 6 → tg K.X (i + 1) < 251 →
      CGo K d (i + 2) h (tg K.X (i + 1)).toNat c i' E → CG K d i h c i' E
  | call {d i h c i' E} : tg K.X i = 8 → tg K.X (i + 2) < 251 → tg K.X (i + 1) < bsize K.T →
      CGo K (d + 1) (i + 3) h (tg K.X (i + 2)).toNat c i' E →
      g14 (h + c.length).toUInt64 (bget K.T (tg K.X (i + 1))) = 1 →
      CG K d i h (c ++ [g13 1 (h + c.length).toUInt64 (bget K.T (tg K.X (i + 1)))]) i' E
  | prim {d i h c i' E} : tg K.X i = 9 → g86 (tg K.X (i + 1)) = 1 →
      CGo K (d + 1) (i + 2) h (g33 (tg K.X (i + 1))).toNat c i' E →
      CG K d i h (c ++
        em (fun o => g32 o (tg K.X (i + 1)) K.u) (h + c.length)) i' E
  | loop {i h cz cs i1 i2 Ez Es} : tg K.X i = 10 →
      CT K h 3 (i + 1) (h + 3) cz i1 Ez →
      CT K h 1 i1 (h + 3 + cz.length + 2) cs i2 Es →
      JOk (h + 2) (h + 3 + cz.length) →
      CG K 1 i h (lpHd K.p ++ [jw 0 (h + 2) (h + 3 + cz.length)] ++ cz ++ lpDec K.p ++ cs) i2 (Ez ++ Es)
/-- the right operand of a BIN (z = 8) or a compare (z = 16) and the code that brings both operands to t0, t1 -/
inductive CR (K : Cx) : Nat → Nat → Nat → UInt64 → List UInt64 → Nat → List Nat → Prop
  | leaf {d i h z} : LeafR K i → CR K d i h z (em (leafC K i z) h) (i + leafLen K i) []
  | push {d i h z c i' E} : ¬ LeafR K i → CG K (d + 1) i h c i' E →
      CR K d i h z (c ++ em (fun o => g30 o z) (h + c.length)) i' E
inductive CT (K : Cx) : Nat → Nat → Nat → Nat → List UInt64 → Nat → List Nat → Prop
  /-- a value node in tail position: value, then an exit placeholder -/
  | val {hd d i h c i' E} : tg K.X i ≠ 4 → tg K.X i ≠ 5 → tg K.X i ≠ 11 →
      CG K (d + 1) i h c i' E → CT K hd d i h (c ++ [0]) i' (E ++ [h + c.length])
  | cont {hd d i h c i'} : tg K.X i = 11 →
      CG K (d + 1) (i + 1) h c i' [] →
      JOk (h + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (h + c.length)).length) hd →
      CT K hd d i h (c ++ em (g26 256 K.p 1 (K.p - 1) 8) (h + c.length) ++
        [jw 0 (h + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (h + c.length)).length) hd]) i' []
  | ite {hd d i h ca cb ct ce i1 i2 i3 i4 Ea Eb Et Ee} : tg K.X i = 4 → tg K.X (i + 1) - 1 < 4 → ¬ SPat K.X i →
      CG K (d + 6) (i + 2) h ca i1 Ea → CR K (d + 5) i1 (h + ca.length) 16 cb i2 Eb →
      CT K hd (d + 3) i2 (h + ca.length + cb.length + 2) ct i3 Et →
      CT K hd (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee →
      JOk (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1) →
      JOk (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length) →
      CT K hd d i h (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)
        i4 (Ea ++ Eb ++ Et ++ Ee)
  /-- A2': the signed IF in tail position -/
  | sIte {hd d i h ca cb ct ce i3 i4 Et Ee} : tg K.X i = 4 → SPat K.X i →
      SlotOk K (tg K.X (i + 5)) 1 → SlotOk K (tg K.X (i + 12)) 1 →
      ca = em (g25 256 K.p (tg K.X (i + 5)) 1) h → cb = em (sB K.p (tg K.X (i + 12))) (h + ca.length) →
      CT K hd (d + 3) (i + 16) (h + ca.length + cb.length + 2) ct i3 Et →
      CT K hd (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee →
      JOk (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1) →
      JOk (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length) →
      CT K hd d i h (ca ++ cb ++ ifHdS ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)
        i4 (Et ++ Ee)
  | free {hd d i h cb i2 Eb} : tg K.X i = 5 → FPat K.X i → SlotOk K (tg K.X (i + 1)) 1 → SlotOk K (tg K.X (i + 6)) 1 →
      CT K hd d (i + 8) (h + 3) cb i2 Eb → CT K hd d i h (frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) h ++ cb) i2 Eb
  | lett {hd d i h cv cb i1 i2 Ev Eb} : tg K.X i = 5 → ¬ FPat K.X i → SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) →
      CG K (d + 2) (i + 3) h cv i1 Ev →
      CT K hd d i1 (h + cv.length + (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length)).length) cb i2 Eb →
      CT K hd d i h (cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length) ++ cb) i2 (Ev ++ Eb)
inductive CGs (K : Cx) : Nat → Nat → Nat → Nat → List UInt64 → Nat → List Nat → Prop
  | nil {d i h} : CGs K d i h 0 [] i []
  | cons {d i h n c cs i1 i2 E Es} : CG K (d + n) i h c i1 E → CGs K d i1 (h + c.length) n cs i2 Es →
      CGs K d i h (n + 1) (c ++ cs) i2 (E ++ Es)
/-- the n operands of a PAIR / CALL / PRIM: the leaves at the front as one group, then a visit of each other one -/
inductive CGo (K : Cx) : Nat → Nat → Nat → Nat → List UInt64 → Nat → List Nat → Prop
  | mk {d i h n c i' E} : CGs K d (lead K n cap i).2.1 (h + (ldC K i n h).length) (lead K n cap i).2.2 c i' E →
      CGo K d i h n (ldC K i n h ++ c) i' E
end


/-! ## the invariant between items -/

/-- Gen's state is in def context K with pending items L and recorded exits F -/
structure Inv (K : Cx) (s : GS) (L : List Item) (F : List UInt64) : Prop where
  x : s.x = K.X
  t : s.t = K.T
  rl : s.r.length = 10
  r1 : bget s.r 1 = K.p
  r2 : bget s.r 2 = K.q
  r7 : bget s.r 7 = K.ns
  r9 : bget s.r 9 = K.u
  r4 : bget s.r 4 ≠ 1
  r5 : bget s.r 5 ≠ 1
  r6 : bget s.r 6 = L.length.toUInt64
  stk : Stk s.k L
  kl : s.k.length < 2 ^ 62
  Ll : L.length < 2 ^ 60
  fx : Fx s.f F
  r8 : bget s.r 8 = F.length.toUInt64
  fl : s.f.length ≤ 65536
  ol : s.o.length < 2 ^ 24

theorem bget_set (r : Buf) (j : UInt64) (v : UInt64) (i : UInt64) (hj : j.toNat < r.length) :
    bget (bset r j v) i = if j = i then v else bget r i := by
  rw [BufL.bget_bset]
  by_cases h : j = i
  · subst h; simp [hj]
  · have : j.toNat ≠ i.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

/-- g37 on a visit item (unfolding with `extract_lets`: zeta-reducing Gen's lets blows up the term) -/
theorem g37_visit (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 1) :
    g37 x r o k t f = (match g36 x (g15 r 6 (bget r 6 - 1)) o k (bget k ((bget r 6 - 1) * 3 + 1)) with
      | (r2, (o2, k2)) => (r2, (o2, (k2, f)))) := by
  unfold g37
  extract_lets n c z y r1
  have hc' : (c == 1) = true := by simp [c, n, hc]
  rw [ite_eq_left hc']

/-- popping a visit item: `st` is g36 on the popped register file -/
theorem st_visit {K s L F} {m : UInt64} (hI : Inv K s (L ++ [(1, m, 0)]) F) :
    st s = (match g36 s.x (bset s.r 6 L.length.toUInt64) s.o s.k m with
      | (r2, (o2, k2)) => ⟨s.x, r2, o2, k2, s.t, s.f⟩) := by
  have hL := hI.Ll; simp at hL
  obtain ⟨t0, t1, t2⟩ := stk_top hI.stk
  have hn : bget s.r 6 - 1 = L.length.toUInt64 := by
    apply UInt64.toNat.inj; rw [hI.r6]; simp [Nat.toUInt64]
  have e0 : bget s.k (L.length.toUInt64 * 3) = 1 := by
    simp only [bget]; rw [show (L.length.toUInt64 * 3).toNat = 3 * L.length by simp [Nat.toUInt64]; omega, t0]
  have e1 : bget s.k (L.length.toUInt64 * 3 + 1) = m := by
    simp only [bget]; rw [show (L.length.toUInt64 * 3 + 1).toNat = 3 * L.length + 1 by simp [Nat.toUInt64]; omega, t1]
  unfold st
  rw [g37_visit _ _ _ _ _ _ (by rw [hn, e0]), hn, e1]
  rfl


/-- the value-visit postcondition: the node at i emitted c (CG), the item is gone, cursor at i' -/
def VPost (K : Cx) (s0 : GS) (L : List Item) (F : List UInt64) (d i : Nat) (s' : GS) : Prop :=
  ∃ c i' E, CG K d i s0.o.length c i' E ∧ Inv K s' L (F ++ E.map Nat.toUInt64) ∧ s'.o = s0.o ++ c ∧
    bget s'.r 0 = i'.toUInt64 ∧ (i < i' ∧ i' ≤ K.X.length + 3) ∧ (2 ≤ d → E = [] ∧ bget s'.r 3 = bget s0.r 3)

theorem g36_const (x r o k : Buf) (hc : bget x (bget r 0) = 1) :
    g36 x r o k 0 = (g15 r 0 (bget r 0 + 2), (g21 (g23 o 5 (bget x (bget r 0 + 1))), k)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 1 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_left (by simp [hc])]

theorem live_of {K s L F} (hI : Inv K s L F) (hL : L ≠ []) : live s := by
  refine ⟨hI.r5, hI.r4, ?_, ?_, by rw [hI.rl]; omega⟩
  · have := hI.ol
    intro h
    have h2 := UInt64.lt_iff_toNat_lt.mp h
    simp only [bsize] at h2
    rw [U64.toU_toNat _ (by omega)] at h2; simp at h2; omega
  rw [hI.r6]; intro h
  have h1 := congrArg UInt64.toNat h
  rw [U64.toU_toNat L.length (by have := hI.Ll; omega)] at h1
  exact hL (List.length_eq_zero_iff.mp h1)

theorem rget (r : Buf) (hr : r.length = 10) (j i : UInt64) (v : UInt64) (hj : j.toNat < 10) :
    bget (bset r j v) i = if j = i then v else bget r i := bget_set r j v i (by omega)

/-- the register file after an item sets r[6] (the visit's first write): length, r[0] (the cursor), r[6] -/
theorem r6_get {K s L F} (hI : Inv K s L F) {i : Nat} (hr0 : bget s.r 0 = i.toUInt64) (n : UInt64) :
    (bset s.r 6 n).length = 10 ∧ bget (bset s.r 6 n) 0 = i.toUInt64 ∧ bget (bset s.r 6 n) 6 = n :=
  ⟨by rw [BufL.length_bset]; exact hI.rl, by rw [rget _ hI.rl 6 0 _ (by decide), ite_eq_right (by decide), hr0],
    by rw [rget _ hI.rl 6 6 _ (by decide), ite_eq_left rfl]⟩


/-- rebuild Inv after an item that writes only r[0], r[6], k and o -/
theorem inv_mk {K s L0 F} (hI : Inv K s L0 F) (r' k' o' : Buf) (L' : List Item)
    (hr : ∀ j : UInt64, j ≠ 0 → j ≠ 6 → bget r' j = bget s.r j) (hrl : r'.length = 10)
    (h6 : bget r' 6 = L'.length.toUInt64) (hk : Stk k' L') (hkl : k'.length < 2 ^ 62) (hLl : L'.length < 2 ^ 60)
    (ho : o'.length < 2 ^ 24) : Inv K ⟨s.x, r', o', k', s.t, s.f⟩ L' F where
  x := hI.x
  t := hI.t
  rl := hrl
  r1 := by rw [hr 1 (by decide) (by decide)]; exact hI.r1
  r2 := by rw [hr 2 (by decide) (by decide)]; exact hI.r2
  r7 := by rw [hr 7 (by decide) (by decide)]; exact hI.r7
  r9 := by rw [hr 9 (by decide) (by decide)]; exact hI.r9
  r4 := by rw [hr 4 (by decide) (by decide)]; exact hI.r4
  r5 := by rw [hr 5 (by decide) (by decide)]; exact hI.r5
  r6 := h6
  stk := hk
  kl := hkl
  Ll := hLl
  fx := hI.fx
  r8 := by rw [hr 8 (by decide) (by decide)]; exact hI.r8
  fl := hI.fl
  ol := ho

theorem r06 (r : Buf) (hr : r.length = 10) (a b : UInt64) :
    (bset (bset r 6 a) 0 b).length = 10 ∧ bget (bset (bset r 6 a) 0 b) 6 = a ∧ bget (bset (bset r 6 a) 0 b) 0 = b ∧
    ∀ j : UInt64, j ≠ 0 → j ≠ 6 → bget (bset (bset r 6 a) 0 b) j = bget r j := by
  have l1 : (bset r 6 a).length = 10 := by rw [BufL.length_bset]; exact hr
  refine ⟨by rw [BufL.length_bset]; exact l1, ?_, ?_, fun j h0 h6 => ?_⟩
  · rw [rget _ l1 0 6 b (by decide), ite_eq_right (by decide), rget _ hr 6 6 a (by decide), ite_eq_left rfl]
  · rw [rget _ l1 0 0 b (by decide), ite_eq_left rfl]
  · rw [rget _ l1 0 j b (by decide), ite_eq_right (Ne.symm h0), rget _ hr 6 j a (by decide), ite_eq_right (Ne.symm h6)]

theorem tg_u (X : Buf) (i : Nat) (hi : i < 2 ^ 64) : bget X i.toUInt64 = tg X i := by
  simp [bget, tg, U64.toU_toNat i hi]

theorem tg_u1 (X : Buf) (i j : Nat) (hi : i + j < 2 ^ 64) : bget X (i.toUInt64 + j.toUInt64) = tg X (i + j) := by
  rw [← tg_u X (i + j) hi]; congr 1; simp [Nat.toUInt64, UInt64.ofNat_add]

theorem u_add (i j : Nat) : i.toUInt64 + j.toUInt64 = (i + j).toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]

theorem pi_const (v : UInt64) : PI (fun o => g21 (g23 o 5 v)) := pi_comp (pi_g23 5 v) pi_g21

/-! emitter length bounds (for the `big` outcome: code stays below 2^62 words) -/
theorem em_le (F : Buf → Buf) (h c : Nat) (hF : ∀ o : Buf, (F o).length ≤ o.length + c) : (em F h).length ≤ c := by
  have := hF (List.replicate h 0); simp [em] at *; omega

theorem g73_len (d v : UInt64) : ∀ (n : Nat) (b : UInt64) (o : Buf), (g73 n o d v b).length ≤ o.length + 2 * n
  | 0, b, o => by simp [g73]
  | n + 1, b, o => by
    simp only [g73]; split
    · omega
    · have := g73_len d v n (b - 11) (g83 (g83 o (g2 g_19 1 d d 11)) (g10 d d ((v >>> (b - 11)) &&& 2047)))
      simp only [g83, bpush, List.length_append, List.length_singleton] at this ⊢; omega
theorem g23_len (o : Buf) (d v : UInt64) : (g23 o d v).length ≤ o.length + 17 := by
  have := g73_len d v 5 (g79 v) (g83 o (g10 d 0 (v >>> g79 v)))
  simp only [g83, bpush, List.length_append, List.length_singleton] at this
  unfold g23; simp only [g83, bpush]; omega

theorem g21_len (o : Buf) : (g21 o).length = o.length + 4 := by simp [g21, g83, bpush]

theorem g25_len : ∀ (n : Nat) (p s w : UInt64) (o : Buf), (g25 n p s w o).length ≤ o.length + 5 * n
  | 0, p, s, w, o => by simp [g25]
  | n + 1, p, s, w, o => by
    unfold g25; split
    · omega
    · show (g25 n p (s + 1) (w - 1) (g21 (g83 o (g11 5 8 (g24 p s))))).length ≤ _
      have := g25_len n p (s + 1) (w - 1) (g21 (g83 o (g11 5 8 (g24 p s)))); rw [g21_len] at this; simp only [g83, bpush] at this ⊢; simp at this; omega

theorem g26_len : ∀ (n : Nat) (p s w d : UInt64) (o : Buf), (g26 n p s w d o).length ≤ o.length + 3 * n
  | 0, p, s, w, d, o => by simp [g26]
  | n + 1, p, s, w, d, o => by
    unfold g26; split
    · omega
    dsimp only; split
    · simp [g83, bpush]; omega
    · have := g26_len n p s (w - 1) (d + 8) (g83 (g83 o (g12 5 8 (g24 p (s + w - 1)))) (g11 5 31 d))
      simp only [g83, bpush, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega

theorem g32_len (o : Buf) (p u : UInt64) : (g32 o p u).length ≤ o.length + 64 := by
  have e := pi_g32 p u o
  simp only at e
  have : (em (fun o => g32 o p u) o.length).length ≤ 64 := by
    unfold em
    by_cases h1 : p = 1; · subst h1; simp [g32, g21, g83, bpush]
    by_cases h3 : p = 3; · subst h3; simp [g32, g21, g83, bpush]
    by_cases h2 : p = 2; · subst h2; simp [g32, g83, bpush]
    by_cases h5 : p = 5; · subst h5; simp [g32, g83, bpush]
    by_cases h6 : p = 6; · subst h6; simp [g32, g83, bpush]
    by_cases h7 : p = 7; · subst h7; simp [g32, g83, bpush]
    by_cases h8 : p = 8; · subst h8; simp [g32, g83, bpush]
    by_cases h11 : p = 11; · subst h11; simp [g32, g85, g30, g83, bpush, bsize]
    by_cases h12 : p = 12; · subst h12; simp [g32, g85, g30, g83, bpush]
    by_cases h10 : 10 < p; · simp [g32, g85, g30, g83, bpush, bsize, h1, h2, h3, h11, h12, h10]
    simp [g32, g30, g83, bpush, bsize, h1, h2, h3, h5, h6, h7, h8, h10]
  rw [e]; simp; omega

/-- CONST -/
theorem v_const {K s L F d i} (hI : Inv K s (L ++ [(1, 0, 0)]) F) (hr0 : bget s.r 0 = i.toUInt64) (hi : i < 2 ^ 31) (hiX : i < K.X.length)
    (ht : tg K.X i = 1) : Reach s (VPost K s L F d i) := by
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, -⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 1 := by rw [hI.x, tg_u _ _ (by omega), ht]
  rw [g36_const _ _ _ _ (by rw [h0]; exact hx), h0]
  dsimp only
  have hv : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have e : g21 (g23 s.o 5 (tg K.X (i + 1))) = s.o ++ em (fun o => g21 (g23 o 5 (tg K.X (i + 1)))) s.o.length :=
    pi_const _ s.o
  rw [hv, e]
  by_cases hb : 2 ^ 24 ≤ (s.o ++ em (fun o => g21 (g23 o 5 (tg K.X (i + 1)))) s.o.length).length
  · exact Reach.toobig ⟨hb, by have := hI.ol; have := em_le (fun o => g21 (g23 o 5 (tg K.X (i + 1)))) s.o.length 21 (fun o => by have := g23_len o 5 (tg K.X (i + 1)); rw [g21_len]; omega); simp; omega⟩
  obtain ⟨q1, q2, q3, q4⟩ := r06 s.r hI.rl L.length.toUInt64 (i.toUInt64 + 2)
  refine Reach.done ⟨_, i + 2, [], .const ht, ?_, rfl, ?_, by omega, fun _ => ⟨rfl, ?_⟩⟩
  · simp only [List.map_nil, List.append_nil]
    exact inv_mk hI _ _ _ L q4 q1 q2 (stk_pop hI.stk) hI.kl (by have := hI.Ll; simp at this; omega) (by omega)
  · simp only [g15]; rw [q3]; simp [Nat.toUInt64, UInt64.ofNat_add]
  · simp only [g15]; rw [q4 3 (by decide) (by decide)]


theorem pi_g25 : ∀ (n : Nat) (p s w : UInt64), PI (g25 n p s w)
  | 0, p, s, w => fun o => by simp [g25, em]
  | n + 1, p, s, w => by
    by_cases hw : (w == 0) = true
    · intro o; simp [g25, hw, em]
    · have := pi_comp (pi_comp (pi_bpush (g11 5 8 (g24 p s))) pi_g21) (pi_g25 n p (s + 1) (w - 1))
      intro o; have e := this o; simp only [g25, hw, ite_false, Bool.false_eq_true] at e ⊢; exact e

theorem pi_g26 : ∀ (n : Nat) (p s w d : UInt64), PI (g26 n p s w d)
  | 0, p, s, w, d => fun o => by simp [g26, em]
  | n + 1, p, s, w, d => by
    by_cases hw : (w == 0) = true
    · intro o; simp [g26, hw, em]
    · have h1 := pi_bpush (g12 5 8 (g24 p (s + w - 1)))
      by_cases h : (w == 1) = true
      · intro o; have e := pi_comp h1 (pi_bpush (g10 31 31 d)) o; simp only [g26, hw, h, ite_true, ite_false, Bool.false_eq_true] at e ⊢; exact e
      · have := pi_comp (pi_comp h1 (pi_bpush (g11 5 31 d))) (pi_g26 n p s (w - 1) (d + 8))
        intro o; have e := this o; simp only [g26, hw, h, ite_false, Bool.false_eq_true] at e ⊢; exact e

theorem g36_local (x r o k : Buf) (hc : bget x (bget r 0) = 2) :
    g36 x r o k 0 = (if g43 r (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2)) == 1 then (g16 r, (o, k)) else
      (g15 r 0 (bget r 0 + 3), (g25 256 (bget r 1) (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2)) o, k))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 2 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

theorem g43_ok (r : Buf) (s w ns : UInt64) (h7 : bget r 7 = ns) :
    g43 r s w = (if w ≠ 0 ∧ s < 251 ∧ w < 251 ∧ ¬ ns < s + w then 0 else 1) := by
  unfold g43; rw [h7]
  by_cases h1 : w = 0
  · simp [h1, g_1]
  · by_cases h2 : s < 251
    · by_cases h3 : w < 251
      · by_cases h4 : ns < s + w <;> simp [h1, h2, h3, h4, g_1, g_0]
      · simp [h1, h2, h3, g_1]
    · simp [h1, h2, g_1]

theorem g16_err (r : Buf) (hr : r.length = 10) : bget (g16 r) 4 = 1 := by
  unfold g16; rw [rget _ hr 4 4 _ (by decide), ite_eq_left rfl]; rfl

/-- LOCAL -/
theorem v_local {K s L F d i} (hI : Inv K s (L ++ [(1, 0, 0)]) F) (hr0 : bget s.r 0 = i.toUInt64) (hi : i < 2 ^ 31) (hiX : i < K.X.length)
    (ht : tg K.X i = 2) : Reach s (VPost K s L F d i) := by
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, -⟩ := r6_get hI hr0 L.length.toUInt64
  have h1 : bget (bset s.r 6 L.length.toUInt64) 1 = K.p := by
    rw [rget _ hI.rl 6 1 _ (by decide), ite_eq_right (by decide), hI.r1]
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  have hx : bget s.x i.toUInt64 = 2 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv2 : bget s.x (i.toUInt64 + 2) = tg K.X (i + 2) := by rw [hI.x]; exact tg_u1 _ i 2 (by omega)
  rw [g36_local _ _ _ _ (by rw [h0]; exact hx), h0, hv1, hv2, h1, g43_ok _ _ _ _ h7]
  by_cases hs : SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
  · have hs' : tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2) := hs
    rw [ite_eq_left hs']
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have e := pi_g25 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) s.o
    rw [e]
    by_cases hb : 2 ^ 24 ≤ (s.o ++ em (g25 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2))) s.o.length).length
    · exact Reach.toobig ⟨hb, by have := hI.ol; have := em_le (g25 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2))) s.o.length 1280 (fun o => by have := g25_len 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) o; omega); simp; omega⟩
    obtain ⟨q1, q2, q3, q4⟩ := r06 s.r hI.rl L.length.toUInt64 (i.toUInt64 + 3)
    refine Reach.done ⟨_, i + 3, [], .local ht hs, ?_, rfl, ?_, by omega, fun _ => ⟨rfl, ?_⟩⟩
    · simp only [List.map_nil, List.append_nil]
      exact inv_mk hI _ _ _ L q4 q1 q2 (stk_pop hI.stk) hI.kl (by have := hI.Ll; simp at this; omega) (by omega)
    · simp only [g15]; rw [q3]; simp [Nat.toUInt64, UInt64.ofNat_add]
    · simp only [g15]; rw [q4 3 (by decide) (by decide)]
  · have hs' : ¬ (tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2)) := hs
    rw [ite_eq_right hs']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)


theorem g36_bin (x r o k : Buf) (hc : bget x (bget r 0) = 3) (hb : bget x (bget r 0 + 1) - 1 < 10) :
    g36 x r o k 0 = (g15 (g15 r 0 (bget r 0 + 2)) 6 (bget r 6 + 3), (o, g18 (g18 (g18 k (bget r 6) 2 (bget x (bget r 0 + 1)) 0)
      (bget r 6 + 1) 13 8 0) (bget r 6 + 2) 1 0 0)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 3 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

theorem g36_bin_bad (x r o k : Buf) (hc : bget x (bget r 0) = 3) (hb : ¬ bget x (bget r 0 + 1) - 1 < 10) :
    g36 x r o k 0 = (g16 r, (o, k)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 3 := by simp [c, c0, i, hc]
  have ha : (a == 0) = true := by simp [a, hc, b, i, hb, g_0]
  rw [ite_eq_left ha]

/-- g37 on a BIN-op item (tag 2) -/
theorem g37_t2 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 2) :
    g37 x r o k t f = (g15 r 6 (bget r 6 - 1), (g31 o (bget k ((bget r 6 - 1) * 3 + 1)), (k, f))) := by
  unfold g37
  extract_lets n c z y r1
  have hc' : c = 2 := by simp [c, n, hc]
  rw [ite_eq_right (by simp [hc']), ite_eq_left (by simp [hc'])]

/-- the top item of an Inv state, as g37 reads it -/
theorem top_item {K s L F} {e : Item} (hI : Inv K s (L ++ [e]) F) :
    bget s.r 6 - 1 = L.length.toUInt64 ∧ bget s.k ((bget s.r 6 - 1) * 3) = e.1 ∧
    bget s.k ((bget s.r 6 - 1) * 3 + 1) = e.2.1 ∧ bget s.k ((bget s.r 6 - 1) * 3 + 2) = e.2.2 := by
  have hL := hI.Ll; simp at hL
  obtain ⟨t0, t1, t2⟩ := stk_top hI.stk
  have hn : bget s.r 6 - 1 = L.length.toUInt64 := by
    apply UInt64.toNat.inj; rw [hI.r6]; simp [Nat.toUInt64]
  refine ⟨hn, ?_, ?_, ?_⟩ <;> rw [hn] <;> simp only [bget]
  · rw [show (L.length.toUInt64 * 3).toNat = 3 * L.length by simp [Nat.toUInt64]; omega, t0]
  · rw [show (L.length.toUInt64 * 3 + 1).toNat = 3 * L.length + 1 by simp [Nat.toUInt64]; omega, t1]
  · rw [show (L.length.toUInt64 * 3 + 2).toNat = 3 * L.length + 2 by simp [Nat.toUInt64]; omega, t2]

theorem stk_push3 (k : Buf) (L : List Item) (a b c : Item) (hs : Stk k L) (hk : k.length < 2 ^ 62) (hL : L.length + 3 < 2 ^ 60) :
    Stk (g18 (g18 (g18 k L.length.toUInt64 a.1 a.2.1 a.2.2) (L.length.toUInt64 + 1) b.1 b.2.1 b.2.2)
      (L.length.toUInt64 + 2) c.1 c.2.1 c.2.2) (L ++ [a, b, c]) ∧
    (g18 (g18 (g18 k L.length.toUInt64 a.1 a.2.1 a.2.2) (L.length.toUInt64 + 1) b.1 b.2.1 b.2.2)
      (L.length.toUInt64 + 2) c.1 c.2.1 c.2.2).length < 2 ^ 62 := by
  obtain ⟨s1, l1⟩ := stk_push k L a.1 a.2.1 a.2.2 hs hk (by omega)
  have e1 : L.length.toUInt64 + 1 = (L ++ [(a.1, a.2.1, a.2.2)]).length.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
  obtain ⟨s2, l2⟩ := stk_push _ _ b.1 b.2.1 b.2.2 s1 (by rw [l1]; omega) (by simp; omega)
  have e2 : L.length.toUInt64 + 2 = (L ++ [(a.1, a.2.1, a.2.2)] ++ [(b.1, b.2.1, b.2.2)]).length.toUInt64 := by
    simp [Nat.toUInt64, UInt64.ofNat_add]
  rw [← e1] at s2 l2
  obtain ⟨s3, l3⟩ := stk_push _ _ c.1 c.2.1 c.2.2 s2 (by rw [l2, l1]; simp; omega) (by simp; omega)
  rw [← e2] at s3 l3
  refine ⟨by simpa using s3, by rw [l3, l2, l1]; simp; omega⟩


theorem rset2 (r : Buf) (hr : r.length = 10) (j1 j2 v1 v2 : UInt64) (h1 : j1.toNat < 10) (h2 : j2.toNat < 10) (j : UInt64) :
    bget (bset (bset r j1 v1) j2 v2) j = if j2 = j then v2 else if j1 = j then v1 else bget r j := by
  have l1 : (bset r j1 v1).length = 10 := by rw [BufL.length_bset]; exact hr
  rw [rget _ l1 j2 j v2 h2, rget _ hr j1 j v1 h1]

theorem len2 (r : Buf) (hr : r.length = 10) (j1 j2 v1 v2 : UInt64) : (bset (bset r j1 v1) j2 v2).length = 10 := by
  rw [BufL.length_bset, BufL.length_bset]; exact hr

/-- value visit at AST word i (the induction statement) -/
def VS (K : Cx) (i : Nat) : Prop := i ≤ K.X.length + 3 → ∀ s L F, Inv K s (L ++ [(1, 0, 0)]) F → bget s.r 0 = i.toUInt64 →
  L.length + 300 * (K.X.length - i) + 300 < 2 ^ 60 → Reach s (VPost K s L F L.length i)

theorem tg_lt (X : Buf) (i : Nat) (h : tg X i ≠ 0) : i < X.length := by
  rcases Nat.lt_or_ge i X.length with h1 | h1
  · exact h1
  · exact absurd (by simp [tg, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]) h

theorem r6set (r : Buf) (hr : r.length = 10) (v : UInt64) :
    (bset r 6 v).length = 10 ∧ bget (bset r 6 v) 6 = v ∧ ∀ j : UInt64, j ≠ 6 → bget (bset r 6 v) j = bget r j := by
  refine ⟨by rw [BufL.length_bset]; exact hr, by rw [rget _ hr 6 6 _ (by decide), ite_eq_left rfl], fun j hj => ?_⟩
  rw [rget _ hr 6 j _ (by decide), ite_eq_right (Ne.symm hj)]

/-- push an item at an index given as a UInt64 equal to the stack length -/
theorem stk_push_at (k : Buf) (L : List Item) (n c a b : UInt64) (hn : n = L.length.toUInt64) (hs : Stk k L)
    (hk : k.length < 2 ^ 62) (hL : L.length + 1 < 2 ^ 60) :
    Stk (g18 k n c a b) (L ++ [(c, a, b)]) ∧ (g18 k n c a b).length < 2 ^ 62 := by
  subst hn
  obtain ⟨h1, h2⟩ := stk_push k L c a b hs hk (by omega)
  exact ⟨h1, by rw [h2]; omega⟩

/-! ## the right operand (item 13): once for BIN, IF and IF in tail position -/

theorem pi_g30 (z : UInt64) : PI (fun o => g30 o z) := by intro o; simp [em, g30, g83, bpush]
theorem g30_len (o : Buf) (z : UInt64) : (g30 o z).length = o.length + 3 := by simp [g30, g83, bpush]
theorem sB_eq (p s : UInt64) (o : Buf) : sB p s o = o ++ em (sB p s) o.length := by simp [em, sB, g83, bpush]
theorem pi_leafC (K : Cx) (i : Nat) (z : UInt64) : PI (leafC K i z) := by
  have a : PI (fun o => if tg K.X i == 1 then g23 o 6 (tg K.X (i + 1)) else g83 o (g11 6 8 (g24 K.p (tg K.X (i + 1))))) := by
    split
    · exact pi_g23 _ _
    · exact pi_bpush _
  unfold leafC; dsimp only; split
  · exact pi_comp a (pi_bpush _)
  · exact a
theorem leafC_len (K : Cx) (i : Nat) (z : UInt64) (o : Buf) : (leafC K i z o).length ≤ o.length + 19 := by
  have := g23_len o 6 (tg K.X (i + 1))
  unfold leafC
  by_cases h1 : (tg K.X i == 1) = true <;> by_cases h2 : (z == 16) = true <;>
    simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] <;> simp [g83, bpush] <;> omega

/-- the right operand's code is out, its item is gone, the cursor is behind it -/
def RPost (K : Cx) (z : UInt64) (s0 : GS) (L : List Item) (F : List UInt64) (d i : Nat) (s' : GS) : Prop :=
  ∃ c i' E, CR K d i s0.o.length z c i' E ∧ Inv K s' L (F ++ E.map Nat.toUInt64) ∧ s'.o = s0.o ++ c ∧
    bget s'.r 0 = i'.toUInt64 ∧ (i < i' ∧ i' ≤ K.X.length + 3) ∧ (1 ≤ d → E = [] ∧ bget s'.r 3 = bget s0.r 3)

theorem g37_t13 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 13) :
    g37 x r o k t f =
      (if bget k ((bget r 6 - 1) * 3 + 2) == 1 then
        (g15 r 6 (bget r 6 - 1), (g30 o (bget k ((bget r 6 - 1) * 3 + 1)), (k, f)))
      else if g71 x (g15 r 6 (bget r 6 - 1)) == 0 then
        (g15 (g15 r 6 (bget r 6 - 1)) 6 (bget r 6 - 1 + 2),
          (o, (g18 (g18 k (bget r 6 - 1) 13 (bget k ((bget r 6 - 1) * 3 + 1)) 1) (bget r 6 - 1 + 1) 1 0 0, f)))
      else
        (g15 (g15 r 6 (bget r 6 - 1)) 0 (bget (g15 r 6 (bget r 6 - 1)) 0 + g71 x (g15 r 6 (bget r 6 - 1))),
          (g72 x (g15 r 6 (bget r 6 - 1)) o (bget k ((bget r 6 - 1) * 3 + 1)), (k, f)))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hy : y = bget k (n * 3 + 2) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hy hr1
  rw [hc] at hc1
  subst hc1
  iterate 11 rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]

/-- g71 decides `LeafR` -/
theorem g71_ok {K : Cx} (r : Buf) (i : Nat) (hi : i + 2 < 2 ^ 64) (h0 : bget r 0 = i.toUInt64) (h7 : bget r 7 = K.ns) :
    (LeafR K i → g71 K.X r = (leafLen K i).toUInt64) ∧ (¬ LeafR K i → g71 K.X r = 0) := by
  have e0 := tg_u K.X i (by omega)
  have e1 : bget K.X (i.toUInt64 + 1) = tg K.X (i + 1) := tg_u1 _ i 1 (by omega)
  have e2 : bget K.X (i.toUInt64 + 2) = tg K.X (i + 2) := tg_u1 _ i 2 (by omega)
  have e : g71 K.X r = (if tg K.X i == 1 then 2 else if tg K.X i == 2 then (if tg K.X (i + 2) == 1 then
      (if g43 r (tg K.X (i + 1)) 1 == 1 then 0 else 3) else 0) else 0) := by
    unfold g71; simp only [h0, e0, e1, e2]
  have g := g43_ok r (tg K.X (i + 1)) 1 _ h7
  rw [e]
  by_cases h1 : tg K.X i = 1
  · refine ⟨fun _ => by simp [h1, leafLen], fun h => absurd (.inl h1) h⟩
  by_cases h2 : tg K.X i = 2
  · by_cases h3 : tg K.X (i + 2) = 1
    · by_cases h4 : SlotOk K (tg K.X (i + 1)) 1
      · rw [show g43 r (tg K.X (i + 1)) 1 = 0 by rw [g]; exact ite_eq_left h4]
        refine ⟨fun _ => by simp [h2, h3, leafLen], fun h => absurd (.inr ⟨h2, h3, h4⟩) h⟩
      · rw [show g43 r (tg K.X (i + 1)) 1 = 1 by rw [g]; exact ite_eq_right h4]
        exact ⟨fun h => by exact h.elim (fun h => absurd h h1) (fun h => absurd h.2.2 h4), fun _ => by simp [h2, h3]⟩
    · exact ⟨fun h => by exact h.elim (fun h => absurd h h1) (fun h => absurd h.2.1 h3), fun _ => by simp [h2, h3]⟩
  · exact ⟨fun h => by exact h.elim (fun h => absurd h h1) (fun h => absurd h.1 h2), fun _ => by simp [h1, h2]⟩

theorem g72_eq {K : Cx} (r o : Buf) (i : Nat) (z : UInt64) (hi : i + 2 < 2 ^ 64) (h0 : bget r 0 = i.toUInt64)
    (h1 : bget r 1 = K.p) : g72 K.X r o z = leafC K i z o := by
  have e0 := tg_u K.X i (by omega)
  have e1 : bget K.X (i.toUInt64 + 1) = tg K.X (i + 1) := tg_u1 _ i 1 (by omega)
  unfold g72 leafC; simp only [h0, h1, e0, e1]

theorem v_right {K i} (hX : K.X.length < 2 ^ 31) (z : UInt64) (hV : VS K i) :
    i ≤ K.X.length + 3 → ∀ s L F, Inv K s (L ++ [(13, z, 0)]) F → bget s.r 0 = i.toUInt64 →
      L.length + 1 + 300 * (K.X.length - i) + 300 < 2 ^ 60 → Reach s (RPost K z s L F L.length i) := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  obtain ⟨n1, c1, a1, b1⟩ := top_item hI
  obtain ⟨q1, q2, q3⟩ := r6set s.r hI.rl L.length.toUInt64
  have h0 : bget (g15 s.r 6 L.length.toUInt64) 0 = i.toUInt64 := by simp only [g15]; rw [q3 0 (by decide), hr0]
  have h1 : bget (g15 s.r 6 L.length.toUInt64) 1 = K.p := by simp only [g15]; rw [q3 1 (by decide), hI.r1]
  have h7 : bget (g15 s.r 6 L.length.toUInt64) 7 = K.ns := by simp only [g15]; rw [q3 7 (by decide), hI.r7]
  have hLl := hI.Ll; simp at hLl
  obtain ⟨gl, gn⟩ := g71_ok (K := K) (g15 s.r 6 L.length.toUInt64) i (by omega) h0 h7
  by_cases hl : LeafR K i
  · -- no push
    have hle : leafLen K i = 2 ∨ leafLen K i = 3 := by unfold leafLen; split <;> simp
    have hlx : i < K.X.length := tg_lt _ _ (hl.elim (fun h => by rw [h]; decide) (fun h => by rw [h.1]; decide))
    have hst : st s = ⟨s.x, g15 (g15 s.r 6 L.length.toUInt64) 0 (i + leafLen K i).toUInt64, leafC K i z s.o, s.k, s.t, s.f⟩ := by
      unfold st
      rw [g37_t13 _ _ _ _ _ _ c1, a1, b1, n1, hI.x, gl hl, g72_eq _ _ i z (by omega) h0 h1, h0, u_add,
        ite_eq_right (by simp), ite_eq_right (by rcases hle with e | e <;> rw [e] <;> decide)]
    rw [hst, pi_leafC K i z s.o]
    have hcl := em_le (leafC K i z) s.o.length 19 (leafC_len K i z)
    by_cases hbig : 2 ^ 24 ≤ (s.o ++ em (leafC K i z) s.o.length).length
    · exact Reach.toobig ⟨hbig, by have := hI.ol; simp; omega⟩
    have hr := rset2 s.r hI.rl 6 0 L.length.toUInt64 (i + leafLen K i).toUInt64 (by decide) (by decide)
    refine Reach.done ⟨_, _, [], .leaf hl, ?_, rfl, ?_, by omega, fun _ => ⟨rfl, ?_⟩⟩
    · have := inv_mk hI (g15 (g15 s.r 6 L.length.toUInt64) 0 (i + leafLen K i).toUInt64) s.k
        (s.o ++ em (leafC K i z) s.o.length) L
        (fun j a b => by simp only [g15]; rw [hr, ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm b)])
        (len2 _ hI.rl _ _ _ _) (by simp only [g15]; rw [hr, ite_eq_right (by decide), ite_eq_left rfl]) (stk_pop hI.stk) hI.kl
        (by omega) (by omega)
      simpa using this
    · simp only [g15]; rw [hr, ite_eq_left rfl]
    · simp only [g15]; rw [hr, ite_eq_right (by decide), ite_eq_right (by decide)]
  · -- visit it, then pop both
    have hst : st s = ⟨s.x, g15 (g15 s.r 6 L.length.toUInt64) 6 (L.length.toUInt64 + 2), s.o,
        g18 (g18 s.k L.length.toUInt64 13 z 1) (L.length.toUInt64 + 1) 1 0 0, s.t, s.f⟩ := by
      unfold st
      rw [g37_t13 _ _ _ _ _ _ c1, a1, b1, n1, hI.x, gn hl, ite_eq_right (by simp), ite_eq_left (by decide)]
    rw [hst]
    obtain ⟨s1, l1⟩ := stk_push_at s.k L _ 13 z 1 rfl (stk_pop hI.stk) hI.kl (by omega)
    obtain ⟨s2, l2⟩ := stk_push_at _ _ (L.length.toUInt64 + 1) 1 0 0 (by simp [Nat.toUInt64, UInt64.ofNat_add]) s1 l1 (by simp; omega)
    have hr := rset2 s.r hI.rl 6 6 L.length.toUInt64 (L.length.toUInt64 + 2) (by decide) (by decide)
    have hI1 := inv_mk hI (g15 (g15 s.r 6 L.length.toUInt64) 6 (L.length.toUInt64 + 2)) _ s.o ((L ++ [(13, z, 1)]) ++ [(1, 0, 0)])
      (fun j a b => by simp only [g15]; rw [hr, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm b)])
      (len2 _ hI.rl _ _ _ _) (by simp only [g15]; rw [hr, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) s2 l2
      (by simp; omega) hI.ol
    refine Reach.bind (hV hiX _ (L ++ [(13, z, 1)]) F hI1
      (by simp only [g15]; rw [hr, ite_eq_right (by decide), ite_eq_right (by decide), hr0]) (by simp; omega)) ?_
    rintro s3 ⟨c, i', E, hc, hI3, ho3, hr3, hi3, hd3⟩
    refine Reach.step (live_of hI3 (by simp)) ?_
    obtain ⟨n3, c3, a3, b3⟩ := top_item hI3
    have hst3 : st s3 = ⟨s3.x, g15 s3.r 6 L.length.toUInt64, g30 s3.o z, s3.k, s3.t, s3.f⟩ := by
      unfold st; rw [g37_t13 _ _ _ _ _ _ c3, a3, b3, n3, ite_eq_left (by simp)]
    rw [hst3]
    have e := pi_g30 z s3.o
    simp only at e
    have hgl := g30_len s3.o z
    by_cases hbig : 2 ^ 24 ≤ (g30 s3.o z).length
    · exact Reach.toobig ⟨hbig, by have := hI3.ol; simp only; omega⟩
    obtain ⟨w1, w2, w3⟩ := r6set s3.r hI3.rl L.length.toUInt64
    have hI4 := inv_mk hI3 (g15 s3.r 6 L.length.toUInt64) s3.k (g30 s3.o z) L (fun j a b => w3 j b) w1 w2 (stk_pop hI3.stk)
      hI3.kl (by omega) (by omega)
    refine Reach.done ⟨_, i', E, .push hl (by simpa using hc), hI4, ?_, ?_, hi3, fun hd => ?_⟩
    · simp only; rw [e, ho3]; simp [List.append_assoc]
    · simp only [g15]; rw [w3 0 (by decide), hr3]
    · obtain ⟨ee, r3e⟩ := hd3 (by simp; omega)
      refine ⟨ee, ?_⟩
      simp only [g15] at r3e ⊢
      rw [w3 3 (by decide), r3e, hr, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- BIN -/
theorem v_bin {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 3) :
    VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 3 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  by_cases hb' : ¬ tg K.X (i + 1) - 1 < 10
  · rw [g36_bin_bad _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb')]
    exact Reach.error (g16_err _ hl6)
  have hb : tg K.X (i + 1) - 1 < 10 := Classical.not_not.mp hb'
  rw [g36_bin _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb), h0, h6, hv1]
  dsimp only
  have hLl := hI.Ll; simp at hLl
  have hsk := stk_pop hI.stk
  obtain ⟨sk1, kl1⟩ := stk_push3 s.k L (2, tg K.X (i + 1), 0) (13, 8, 0) (1, 0, 0) hsk hI.kl (by omega)
  simp only at sk1 kl1
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 2) (L.length.toUInt64 + 3) (by decide) (by decide)
  have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 3)) _ s.o
    (L ++ [(2, tg K.X (i + 1), 0), (13, 8, 0), (1, 0, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) hI.ol
  -- child a at i + 2
  have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 3)) 0 = (i + 2).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  refine Reach.bind (IH (i + 2) (by omega) (by omega) _ (L ++ [(2, tg K.X (i + 1), 0), (13, 8, 0)]) F (by simpa using hI1) hra
    (by simp; omega)) ?_
  rintro s2 ⟨ca, i1, Ea, hca, hI2, ho2, hr2, hi1, hd2⟩
  refine Reach.bind (v_right hX 8 (IH i1 (by omega)) (by omega) s2 (L ++ [(2, tg K.X (i + 1), 0)]) (F ++ Ea.map Nat.toUInt64)
    (by simpa using hI2) hr2 (by simp; omega)) ?_
  rintro s3 ⟨cb, i2, Eb, hcb, hI3, ho3, hr3, hi2, hd3⟩
  refine Reach.step (live_of hI3 (by simp)) ?_
  obtain ⟨n3, c3, a3, -⟩ := top_item hI3
  have hst : st s3 = ⟨s3.x, g15 s3.r 6 L.length.toUInt64, g31 s3.o (tg K.X (i + 1)), s3.k, s3.t, s3.f⟩ := by
    unfold st; rw [g37_t2 _ _ _ _ _ _ c3, a3, n3]
  rw [hst]
  have e := pi_g31 (tg K.X (i + 1)) s3.o
  simp only at e
  rw [e]
  by_cases hbig : 2 ^ 24 ≤ (s3.o ++ em (fun o => g31 o (tg K.X (i + 1))) s3.o.length).length
  · exact Reach.toobig ⟨hbig, by have := hI3.ol; have := em_le (fun o => g31 o (tg K.X (i + 1))) s3.o.length 8 (fun o => g31_len o _); simp; omega⟩
  have ho : s3.o = s.o ++ ca ++ cb := by rw [ho3, ho2]
  have hI4 := inv_mk hI3 (g15 s3.r 6 L.length.toUInt64) s3.k (s3.o ++ em (fun o => g31 o (tg K.X (i + 1))) s3.o.length) L
    (fun j a b => by simp only [g15]; rw [rget _ hI3.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (by simp only [g15]; rw [BufL.length_bset]; exact hI3.rl)
    (by simp only [g15]; rw [rget _ hI3.rl 6 6 _ (by decide), ite_eq_left rfl]) (stk_pop hI3.stk) hI3.kl (by omega) (by omega)
  refine Reach.done ⟨ca ++ cb ++ em (fun o => g31 o (tg K.X (i + 1))) (s.o.length + ca.length + cb.length), i2, Ea ++ Eb,
    ?_, ?_, ?_, ?_, by omega, fun hd => ?_⟩
  · have hca' : CG K (L.length + 2) (i + 2) s.o.length ca i1 Ea := by simpa using hca
    have hcb' : CR K (L.length + 1) i1 (s.o.length + ca.length) 8 cb i2 Eb := by
      have : s2.o.length = s.o.length + ca.length := by rw [ho2]; simp
      simpa [this] using hcb
    exact .bin ht hb hca' hcb'
  · rw [List.map_append, ← List.append_assoc]; exact hI4
  · simp only; rw [ho]; simp [List.append_assoc, Nat.add_assoc]
  · simp only [g15]; rw [rget _ hI3.rl 6 0 _ (by decide), ite_eq_right (by decide), hr3]
  · obtain ⟨ea, r3a⟩ := hd2 (by simp)
    obtain ⟨eb, r3b⟩ := hd3 (by simp)
    refine ⟨by rw [ea, eb]; rfl, ?_⟩
    simp only [g15]; rw [rget _ hI3.rl 6 3 _ (by decide), ite_eq_right (by decide), r3b, r3a]
    simp only [g15]
    rw [rset2 _ hl6 0 6 _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]


theorem g36_let (x r o k : Buf) (hc : bget x (bget r 0) = 5) (hg : g59 x (bget r 0) ≠ 1) :
    g36 x r o k 0 = (if g43 r (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2)) == 1 then (g16 r, (o, k)) else
      (g15 (g15 r 0 (bget r 0 + 3)) 6 (bget r 6 + 3), (o, g18 (g18 (g18 k (bget r 6) 1 0 0) (bget r 6 + 1) 6
        (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2))) (bget r 6 + 2) 1 0 0))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 5 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, i, hg]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

/-- g37 on a slot-pop item (tag 6) -/
theorem g37_t6 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 6) :
    g37 x r o k t f = (g15 r 6 (bget r 6 - 1), (g26 256 (bget (g15 r 6 (bget r 6 - 1)) 1) (bget k ((bget r 6 - 1) * 3 + 1))
      (bget k ((bget r 6 - 1) * 3 + 2)) 8 o, (k, f))) := by
  unfold g37
  extract_lets n c z y r1
  have hc' : c = 6 := by simp [c, n, hc]
  rw [ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']),
    ite_eq_left (by simp [hc'])]

/-- Gen's test g59 is the word pattern FPat -/
theorem g59_iff (X : Buf) (i : Nat) (hi : i + 16 < 2 ^ 64) : g59 X i.toUInt64 = 1 ↔ FPat X i := by
  unfold g59 FPat
  rw [show bget X (i.toUInt64 + 2) = tg X (i + 2) from tg_u1 X i 2 (by omega), show bget X (i.toUInt64 + 3) = tg X (i + 3) from tg_u1 X i 3 (by omega),
    show bget X (i.toUInt64 + 4) = tg X (i + 4) from tg_u1 X i 4 (by omega), show bget X (i.toUInt64 + 5) = tg X (i + 5) from tg_u1 X i 5 (by omega),
    show bget X (i.toUInt64 + 7) = tg X (i + 7) from tg_u1 X i 7 (by omega)]
  by_cases a : tg X (i + 2) = 1 <;> by_cases b : tg X (i + 3) = 9 <;> by_cases c : tg X (i + 4) = 10 <;> by_cases d : tg X (i + 5) = 2 <;>
    by_cases e : tg X (i + 7) = 1 <;> simp [a, b, c, d, e, g_0, g_1]
theorem g59_of (X : Buf) (i : Nat) (hi : i + 16 < 2 ^ 64) (h : FPat X i) : g59 X i.toUInt64 = 1 := (g59_iff X i hi).2 h

theorem g36_free (x r o k : Buf) (y : UInt64) (hc : bget x (bget r 0) = 5) (hg : g59 x (bget r 0) = 1) : g36 x r o k y = g60 x r o k y := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 5 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_left (by simp [hc, i, hg])]

/-- the visit of `let s := free j`, in either mode: an error, too much code, or the three words and then the body -/
theorem free_go {K i y s L F} {P : GS → Prop} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (ht : tg K.X i = 5) (hg : g59 K.X i.toUInt64 = 1)
    (hI : Inv K s (L ++ [(1, y, 0)]) F) (hr0 : bget s.r 0 = i.toUInt64)
    (hk : SlotOk K (tg K.X (i + 1)) 1 → SlotOk K (tg K.X (i + 6)) 1 → ∀ s1, Inv K s1 (L ++ [(1, y, 0)]) F →
      s1.o = s.o ++ frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) s.o.length → bget s1.r 0 = (i + 8).toUInt64 → bget s1.r 3 = bget s.r 3 → Reach s1 P) : Reach s P := by
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 5 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv6 : bget s.x (i.toUInt64 + 6) = tg K.X (i + 6) := by rw [hI.x]; exact tg_u1 _ i 6 (by omega)
  have h1 : bget (bset s.r 6 L.length.toUInt64) 1 = K.p := by
    rw [rget _ hI.rl 6 1 _ (by decide), ite_eq_right (by decide), hI.r1]
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  rw [g36_free _ _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hI.x]; exact hg)]
  unfold g60
  dsimp only
  rw [h0, h6, hv1, hv6, h1, g43_ok _ _ _ _ h7, g43_ok _ _ _ _ h7]
  by_cases ha : SlotOk K (tg K.X (i + 1)) 1
  · have ha' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 1) + 1 := ha
    rw [ite_eq_left ha']
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    by_cases hb : SlotOk K (tg K.X (i + 6)) 1
    · have hb' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 6) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 6) + 1 := hb
      rw [ite_eq_left hb']
      simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
      have eo : g83 (g83 (g83 s.o (g11 5 8 (g24 K.p (tg K.X (i + 6))))) (g13 1 (bsize s.o + 1) 11)) (g12 0 8 (g24 K.p (tg K.X (i + 1)))) =
          s.o ++ frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) s.o.length := by simp [g83, bpush, frC, bsize]
      rw [eo]
      by_cases hbig : 2 ^ 24 ≤ (s.o ++ frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) s.o.length).length
      · exact Reach.toobig ⟨hbig, by have := hI.ol; simp [frC]; omega⟩
      have hLl := hI.Ll; simp at hLl
      obtain ⟨sk1, kl1⟩ := stk_push_at s.k L L.length.toUInt64 1 y 0 rfl (stk_pop hI.stk) hI.kl (by omega)
      have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 8) (L.length.toUInt64 + 1) (by decide) (by decide)
      refine hk ha hb _ (inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 8)) 6 (L.length.toUInt64 + 1)) _ _ (L ++ [(1, y, 0)])
        (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
        (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1 (by simp; omega) (by omega)) rfl ?_ ?_
      · simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
      · simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
    · have hb' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 6) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 6) + 1) := hb
      rw [ite_eq_right hb']
      simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
      exact Reach.error (g16_err _ hl6)
  · have ha' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 1) + 1) := ha
    rw [ite_eq_right ha']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)

theorem v_free {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 5)
    (hg : g59 K.X i.toUInt64 = 1) : VS K i := by
  intro hiX s L F hI hr0 hB
  have hp := (g59_iff K.X i (by omega)).1 hg
  have hi7 : i + 7 < K.X.length := tg_lt _ _ (by rw [hp.2.2.2.2]; decide)
  refine free_go hX hi ht hg hI hr0 fun ha hb s1 hI1 ho1 hr1 h31 => ?_
  refine Reach.bind (IH (i + 8) (by omega) (by omega) s1 L F hI1 hr1 (by omega)) ?_
  rintro s4 ⟨cb, i2, Eb, hcb, hI4, ho4, hr4, hi2, hd4⟩
  refine Reach.done ⟨_, i2, Eb, .free ht hp ha hb (by simpa [ho1, frC] using hcb), hI4, by rw [ho4, ho1]; simp [List.append_assoc], hr4, by omega, fun hd => ?_⟩
  obtain ⟨eb, r3⟩ := hd4 hd
  exact ⟨eb, r3.trans h31⟩

/-- LET (value mode) -/
theorem v_let {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 5)
    (hg : g59 K.X i.toUInt64 ≠ 1) : VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  have hx : bget s.x i.toUInt64 = 5 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv2 : bget s.x (i.toUInt64 + 2) = tg K.X (i + 2) := by rw [hI.x]; exact tg_u1 _ i 2 (by omega)
  rw [g36_let _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hI.x]; exact hg), h0, h6, hv1, hv2, g43_ok _ _ _ _ h7]
  by_cases hs : SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
  · have hs' : tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2) := hs
    rw [ite_eq_left hs']
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hLl := hI.Ll; simp at hLl
    have hsk := stk_pop hI.stk
    obtain ⟨sk1, kl1⟩ := stk_push3 s.k L (1, 0, 0) (6, tg K.X (i + 1), tg K.X (i + 2)) (1, 0, 0) hsk hI.kl (by omega)
    simp only at sk1 kl1
    have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 3) (L.length.toUInt64 + 3) (by decide) (by decide)
    have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 3)) 6 (L.length.toUInt64 + 3)) _ s.o
      (L ++ [(1, 0, 0), (6, tg K.X (i + 1), tg K.X (i + 2)), (1, 0, 0)])
      (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
      (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
      (by simp; omega) hI.ol
    have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 3)) 6 (L.length.toUInt64 + 3)) 0 = (i + 3).toUInt64 := by
      simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
    refine Reach.bind (IH (i + 3) (by omega) (by omega) _ (L ++ [(1, 0, 0), (6, tg K.X (i + 1), tg K.X (i + 2))]) F (by simpa using hI1) hra
      (by simp; omega)) ?_
    rintro s2 ⟨cv, i1, Ev, hcv, hI2, ho2, hr2, hi1, hd2⟩
    -- the slot-pop item
    have hI2' : Inv K s2 ((L ++ [(1, 0, 0)]) ++ [(6, tg K.X (i + 1), tg K.X (i + 2))]) (F ++ Ev.map Nat.toUInt64) := by simpa using hI2
    refine Reach.step (live_of hI2' (by simp)) ?_
    obtain ⟨n2, c2, a2, b2⟩ := top_item hI2'
    have hp2 : bget (g15 s2.r 6 (L ++ [(1, 0, 0)]).length.toUInt64) 1 = K.p := by
      simp only [g15]; rw [rget _ hI2.rl 6 1 _ (by decide), ite_eq_right (by decide), hI2.r1]
    have hst : st s2 = ⟨s2.x, g15 s2.r 6 (L ++ [(1, 0, 0)]).length.toUInt64,
        g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 s2.o, s2.k, s2.t, s2.f⟩ := by
      unfold st; rw [g37_t6 _ _ _ _ _ _ c2, a2, b2, n2, hp2]
    rw [hst]
    have e := pi_g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 s2.o
    rw [e]
    by_cases hbig : 2 ^ 24 ≤ (s2.o ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length).length
    · exact Reach.toobig ⟨hbig, by have := hI2.ol; have := em_le (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length 768 (fun o => by have := g26_len 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 o; omega); simp; omega⟩
    have hI3 := inv_mk hI2' (g15 s2.r 6 (L ++ [(1, 0, 0)]).length.toUInt64) s2.k
      (s2.o ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length) (L ++ [(1, 0, 0)])
      (fun j a b => by simp only [g15]; rw [rget _ hI2.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
      (by simp only [g15]; rw [BufL.length_bset]; exact hI2.rl)
      (by simp only [g15]; rw [rget _ hI2.rl 6 6 _ (by decide), ite_eq_left rfl]) (stk_pop hI2'.stk) hI2.kl (by simp; omega) (by omega)
    have hr3 : bget (g15 s2.r 6 (L ++ [(1, 0, 0)]).length.toUInt64) 0 = i1.toUInt64 := by
      simp only [g15]; rw [rget _ hI2.rl 6 0 _ (by decide), ite_eq_right (by decide), hr2]
    refine Reach.bind (IH i1 (by omega) (by omega) _ L (F ++ Ev.map Nat.toUInt64) hI3 hr3 (by omega)) ?_
    rintro s4 ⟨cb, i2, Eb, hcb, hI4, ho4, hr4, hi2, hd4⟩
    have hem : s2.o.length = s.o.length + cv.length := by rw [ho2]; simp
    refine Reach.done ⟨cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (s.o.length + cv.length) ++ cb, i2, Ev ++ Eb,
      ?_, ?_, ?_, hr4, by omega, fun hd => ?_⟩
    · have hcv' : CG K (L.length + 2) (i + 3) s.o.length cv i1 Ev := by simpa using hcv
      have hcb' : CG K L.length i1 (s.o.length + cv.length +
          (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (s.o.length + cv.length)).length) cb i2 Eb := by
        simpa [hem, Nat.add_assoc] using hcb
      exact .lett ht (fun h => hg (g59_of K.X i (by omega) h)) hs hcv' hcb'
    · rw [List.map_append, ← List.append_assoc]; exact hI4
    · rw [ho4, ho2]; simp [List.append_assoc]
    · obtain ⟨ev, r3a⟩ := hd2 (by simp)
      obtain ⟨eb, r3b⟩ := hd4 hd
      refine ⟨by rw [ev, eb]; rfl, ?_⟩
      rw [r3b]; simp only [g15]; rw [rget _ hI2.rl 6 3 _ (by decide), ite_eq_right (by decide), r3a]
      simp only [g15]
      rw [rset2 _ hl6 0 6 _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  · have hs' : ¬ (tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2)) := hs
    rw [ite_eq_right hs']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)


theorem g20_eq (r o : Buf) (p : UInt64) :
    g20 r o p = (if g14 p (bsize o) == 1 then r else g16 r, bset o p (g13 0 p (bsize o))) := by
  unfold g20
  extract_lets h
  by_cases hc : (g14 p h == 1) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem g36_if (x r o k : Buf) (hc : bget x (bget r 0) = 4) (hb : bget x (bget r 0 + 1) - 1 < 4)
    (hg : g57 x (bget r 0) ≠ 1) :
    g36 x r o k 0 = (g15 (g15 r 0 (bget r 0 + 2)) 6 (bget r 6 + 7),
      (o, g18 (g18 (g18 (g18 (g18 (g18 (g18 k (bget r 6) 5 0 0) (bget r 6 + 1) 1 0 0) (bget r 6 + 2) 4 0 0) (bget r 6 + 3) 1 0 0)
        (bget r 6 + 4) 3 (bget x (bget r 0 + 1)) 0) (bget r 6 + 5) 13 16 0) (bget r 6 + 6) 1 0 0)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 4 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_left (by simp [hc]), ite_eq_right (by simp [i, hg])]

/-- A2': Gen's pattern test g57 is the word pattern SPat -/
theorem spat_of (X : Buf) (i : Nat) (hi : i + 16 < 2 ^ 64) (h : g57 X i.toUInt64 = 1) : SPat X i := by
  unfold g57 at h
  have e1 : bget X (i.toUInt64 + 1) = tg X (i + 1) := tg_u1 X i 1 (by omega)
  have e2 : bget X (i.toUInt64 + 2) = tg X (i + 2) := tg_u1 X i 2 (by omega)
  have e3 : bget X (i.toUInt64 + 3) = tg X (i + 3) := tg_u1 X i 3 (by omega)
  have e4 : bget X (i.toUInt64 + 4) = tg X (i + 4) := tg_u1 X i 4 (by omega)
  have e6 : bget X (i.toUInt64 + 6) = tg X (i + 6) := tg_u1 X i 6 (by omega)
  have e7 : bget X (i.toUInt64 + 7) = tg X (i + 7) := tg_u1 X i 7 (by omega)
  have e8 : bget X (i.toUInt64 + 8) = tg X (i + 8) := tg_u1 X i 8 (by omega)
  have e9 : bget X (i.toUInt64 + 9) = tg X (i + 9) := tg_u1 X i 9 (by omega)
  have e10 : bget X (i.toUInt64 + 10) = tg X (i + 10) := tg_u1 X i 10 (by omega)
  have e11 : bget X (i.toUInt64 + 11) = tg X (i + 11) := tg_u1 X i 11 (by omega)
  have e13 : bget X (i.toUInt64 + 13) = tg X (i + 13) := tg_u1 X i 13 (by omega)
  have e14 : bget X (i.toUInt64 + 14) = tg X (i + 14) := tg_u1 X i 14 (by omega)
  have e15 : bget X (i.toUInt64 + 15) = tg X (i + 15) := tg_u1 X i 15 (by omega)
  rw [e1, e2, e3, e4, e6, e7, e8, e9, e10, e11, e13, e14, e15] at h
  have c1 : tg X (i + 1) = 2 := Classical.byContradiction fun hc => by simp [hc, g_0] at h
  have c2 : tg X (i + 2) = 3 := Classical.byContradiction fun hc => by simp [c1, hc, g_0] at h
  have c3 : tg X (i + 3) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, hc, g_0] at h
  have c4 : tg X (i + 4) = 2 := Classical.byContradiction fun hc => by simp [c1, c2, c3, hc, g_0] at h
  have c6 : tg X (i + 6) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, hc, g_0] at h
  have c7 : tg X (i + 7) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, hc, g_0] at h
  have c8 : tg X (i + 8) = g_997 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, hc, g_0] at h
  have c9 : tg X (i + 9) = 3 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, hc, g_0] at h
  have c10 : tg X (i + 10) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, c9, hc, g_0] at h
  have c11 : tg X (i + 11) = 2 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, c9, c10, hc, g_0] at h
  have c13 : tg X (i + 13) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, hc, g_0] at h
  have c14 : tg X (i + 14) = 1 := Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, c13, hc, g_0] at h
  have c15 : tg X (i + 15) = g_997 :=
    Classical.byContradiction fun hc => by simp [c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, c13, c14, hc, g_0] at h
  exact ⟨c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, c13, c14, c15⟩

/-- A2': the converse of spat_of -/
theorem g57_of_spat (X : Buf) (i : Nat) (hi : i + 16 < 2 ^ 64) (h : SPat X i) : g57 X i.toUInt64 = 1 := by
  obtain ⟨c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, c13, c14, c15⟩ := h
  have e1 : bget X (i.toUInt64 + 1) = tg X (i + 1) := tg_u1 X i 1 (by omega)
  have e2 : bget X (i.toUInt64 + 2) = tg X (i + 2) := tg_u1 X i 2 (by omega)
  have e3 : bget X (i.toUInt64 + 3) = tg X (i + 3) := tg_u1 X i 3 (by omega)
  have e4 : bget X (i.toUInt64 + 4) = tg X (i + 4) := tg_u1 X i 4 (by omega)
  have e6 : bget X (i.toUInt64 + 6) = tg X (i + 6) := tg_u1 X i 6 (by omega)
  have e7 : bget X (i.toUInt64 + 7) = tg X (i + 7) := tg_u1 X i 7 (by omega)
  have e8 : bget X (i.toUInt64 + 8) = tg X (i + 8) := tg_u1 X i 8 (by omega)
  have e9 : bget X (i.toUInt64 + 9) = tg X (i + 9) := tg_u1 X i 9 (by omega)
  have e10 : bget X (i.toUInt64 + 10) = tg X (i + 10) := tg_u1 X i 10 (by omega)
  have e11 : bget X (i.toUInt64 + 11) = tg X (i + 11) := tg_u1 X i 11 (by omega)
  have e13 : bget X (i.toUInt64 + 13) = tg X (i + 13) := tg_u1 X i 13 (by omega)
  have e14 : bget X (i.toUInt64 + 14) = tg X (i + 14) := tg_u1 X i 14 (by omega)
  have e15 : bget X (i.toUInt64 + 15) = tg X (i + 15) := tg_u1 X i 15 (by omega)
  unfold g57
  rw [e1, e2, e3, e4, e6, e7, e8, e9, e10, e11, e13, e14, e15]
  simp [c1, c2, c3, c4, c6, c7, c8, c9, c10, c11, c13, c14, c15, g_1]

/-- A2': g58 unfolded -/
theorem g58_eq (x r o k : Buf) (y : UInt64) : g58 x r o k y =
    (if g43 r (bget x (bget r 0 + 5)) 1 == 1 then (g16 r, (o, k)) else
     if g43 r (bget x (bget r 0 + 12)) 1 == 1 then (g16 r, (o, k)) else
     (g15 (g15 r 0 (bget r 0 + 16)) 6 (bget r 6 + 5),
      (sB (bget r 1) (bget x (bget r 0 + 12)) (g25 256 (bget r 1) (bget x (bget r 0 + 5)) 1 o),
       g18 (g18 (g18 (g18 (g18 k (bget r 6) 5 0 0) (bget r 6 + 1) 1 y 0) (bget r 6 + 2) 4 0 0) (bget r 6 + 3) 1 y 0)
        (bget r 6 + 4) 3 3 0))) := by
  unfold g58; rfl

/-- A2': the signed IF (g57 = 1) in value mode is g58 -/
theorem g36_sif (x r o k : Buf) (hc : bget x (bget r 0) = 4) (hb : bget x (bget r 0 + 1) - 1 < 4)
    (hg : g57 x (bget r 0) = 1) : g36 x r o k 0 = g58 x r o k 0 := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 4 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_left (by simp [hc]), ite_eq_left (by simp [i, hg])]

theorem g36_if_bad (x r o k : Buf) (y : UInt64) (hc : bget x (bget r 0) = 4) (hb : ¬ bget x (bget r 0 + 1) - 1 < 4) :
    g36 x r o k y = (g16 r, (o, k)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 4 := by simp [c, c0, i, hc]
  have ha : (a == 0) = true := by simp [a, hc, b, i, hb, g_0]
  rw [ite_eq_left ha]

theorem g37_t3 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 3) :
    g37 x r o k t f = (g15 r 6 (bget r 6 - 1), (g83 (g83 o
      (if bget k ((bget r 6 - 1) * 3 + 1) == 1 then g4 0 5 6 8 else if bget k ((bget r 6 - 1) * 3 + 1) == 3 then g4 4 5 6 8
        else if bget k ((bget r 6 - 1) * 3 + 1) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0,
      (bset k ((bget r 6 - 1 - 2) * 3 + 1) (bsize o + 1), f))) := by
  unfold g37
  extract_lets n c z y r1
  have hc' : c = 3 := by simp [c, n, hc]
  rw [ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']), ite_eq_left (by simp [hc'])]

theorem g37_t4 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 4) :
    g37 x r o k t f = (match g20 (g15 r 6 (bget r 6 - 1)) (g83 o 0) (bget k ((bget r 6 - 1) * 3 + 1)) with
      | (r2, o2) => (r2, (o2, (bset k ((bget r 6 - 1 - 2) * 3 + 1) (bsize o), f)))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

theorem g37_t5 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 5) :
    g37 x r o k t f = (match g20 (g15 r 6 (bget r 6 - 1)) o (bget k ((bget r 6 - 1) * 3 + 1)) with
      | (r2, o2) => (r2, (o2, (k, f)))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

theorem set_mid (A B : Buf) (x v : UInt64) : (A ++ x :: B).set A.length v = A ++ v :: B := by
  simp [List.set_append_right]


/-- seven pushes (IF) -/
theorem stk_push7 (k : Buf) (L : List Item) (e0 e1 e2 e3 e4 e5 e6 : Item) (hs : Stk k L) (hk : k.length < 2 ^ 62)
    (hL : L.length + 7 < 2 ^ 60) :
    Stk (g18 (g18 (g18 (g18 (g18 (g18 (g18 k L.length.toUInt64 e0.1 e0.2.1 e0.2.2) (L.length.toUInt64 + 1) e1.1 e1.2.1 e1.2.2)
      (L.length.toUInt64 + 2) e2.1 e2.2.1 e2.2.2) (L.length.toUInt64 + 3) e3.1 e3.2.1 e3.2.2) (L.length.toUInt64 + 4) e4.1 e4.2.1 e4.2.2)
      (L.length.toUInt64 + 5) e5.1 e5.2.1 e5.2.2) (L.length.toUInt64 + 6) e6.1 e6.2.1 e6.2.2) (L ++ [e0, e1, e2, e3, e4, e5, e6]) ∧
    (g18 (g18 (g18 (g18 (g18 (g18 (g18 k L.length.toUInt64 e0.1 e0.2.1 e0.2.2) (L.length.toUInt64 + 1) e1.1 e1.2.1 e1.2.2)
      (L.length.toUInt64 + 2) e2.1 e2.2.1 e2.2.2) (L.length.toUInt64 + 3) e3.1 e3.2.1 e3.2.2) (L.length.toUInt64 + 4) e4.1 e4.2.1 e4.2.2)
      (L.length.toUInt64 + 5) e5.1 e5.2.1 e5.2.2) (L.length.toUInt64 + 6) e6.1 e6.2.1 e6.2.2).length < 2 ^ 62 := by
  have q (j : Nat) (M : List Item) (hM : M.length = L.length + j) : L.length.toUInt64 + j.toUInt64 = M.length.toUInt64 := by
    rw [hM]; simp [Nat.toUInt64, UInt64.ofNat_add]
  obtain ⟨s0, l0⟩ := stk_push_at k L _ e0.1 e0.2.1 e0.2.2 rfl hs hk (by omega)
  obtain ⟨s1, l1⟩ := stk_push_at _ _ _ e1.1 e1.2.1 e1.2.2 (q 1 _ (by simp)) s0 l0 (by simp; omega)
  obtain ⟨s2, l2⟩ := stk_push_at _ _ _ e2.1 e2.2.1 e2.2.2 (q 2 _ (by simp)) s1 l1 (by simp; omega)
  obtain ⟨s3, l3⟩ := stk_push_at _ _ _ e3.1 e3.2.1 e3.2.2 (q 3 _ (by simp)) s2 l2 (by simp; omega)
  obtain ⟨s4, l4⟩ := stk_push_at _ _ _ e4.1 e4.2.1 e4.2.2 (q 4 _ (by simp)) s3 l3 (by simp; omega)
  obtain ⟨s5, l5⟩ := stk_push_at _ _ _ e5.1 e5.2.1 e5.2.2 (q 5 _ (by simp)) s4 l4 (by simp; omega)
  obtain ⟨s6, l6⟩ := stk_push_at _ _ _ e6.1 e6.2.1 e6.2.2 (q 6 _ (by simp)) s5 l5 (by simp; omega)
  exact ⟨by simpa using s6, l6⟩


theorem stk_push5 (k : Buf) (L : List Item) (e0 e1 e2 e3 e4 : Item) (hs : Stk k L) (hk : k.length < 2 ^ 62)
    (hL : L.length + 5 < 2 ^ 60) :
    Stk (g18 (g18 (g18 (g18 (g18 k L.length.toUInt64 e0.1 e0.2.1 e0.2.2) (L.length.toUInt64 + 1) e1.1 e1.2.1 e1.2.2)
      (L.length.toUInt64 + 2) e2.1 e2.2.1 e2.2.2) (L.length.toUInt64 + 3) e3.1 e3.2.1 e3.2.2) (L.length.toUInt64 + 4) e4.1 e4.2.1 e4.2.2)
      (L ++ [e0, e1, e2, e3, e4]) ∧
    (g18 (g18 (g18 (g18 (g18 k L.length.toUInt64 e0.1 e0.2.1 e0.2.2) (L.length.toUInt64 + 1) e1.1 e1.2.1 e1.2.2)
      (L.length.toUInt64 + 2) e2.1 e2.2.1 e2.2.2) (L.length.toUInt64 + 3) e3.1 e3.2.1 e3.2.2) (L.length.toUInt64 + 4) e4.1 e4.2.1 e4.2.2).length
      < 2 ^ 62 := by
  have q (j : Nat) (M : List Item) (hM : M.length = L.length + j) : L.length.toUInt64 + j.toUInt64 = M.length.toUInt64 := by
    rw [hM]; simp [Nat.toUInt64, UInt64.ofNat_add]
  obtain ⟨s0, l0⟩ := stk_push_at k L _ e0.1 e0.2.1 e0.2.2 rfl hs hk (by omega)
  obtain ⟨s1, l1⟩ := stk_push_at _ _ _ e1.1 e1.2.1 e1.2.2 (q 1 _ (by simp)) s0 l0 (by simp; omega)
  obtain ⟨s2, l2⟩ := stk_push_at _ _ _ e2.1 e2.2.1 e2.2.2 (q 2 _ (by simp)) s1 l1 (by simp; omega)
  obtain ⟨s3, l3⟩ := stk_push_at _ _ _ e3.1 e3.2.1 e3.2.2 (q 3 _ (by simp)) s2 l2 (by simp; omega)
  obtain ⟨s4, l4⟩ := stk_push_at _ _ _ e4.1 e4.2.1 e4.2.2 (q 4 _ (by simp)) s3 l3 (by simp; omega)
  exact ⟨by simpa using s4, l4⟩

theorem bset_mid (A B : Buf) (x v : UInt64) (p : UInt64) (hp : p.toNat = A.length) :
    bset (A ++ x :: B) p v = A ++ v :: B := by simp only [bset, hp]; exact set_mid A B x v

theorem bsize_u (o : Buf) : bsize o = o.length.toUInt64 := rfl

theorem ulen (l : Buf) (n : Nat) (h : l.length = n) : bsize l = n.toUInt64 := by rw [bsize_u, h]

theorem st_t4 (s : GS) (n P : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 4)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = P) :
    st s = ⟨s.x, if g14 P (bsize (g83 s.o 0)) == 1 then g15 s.r 6 n else g16 (g15 s.r 6 n),
      bset (g83 s.o 0) P (g13 0 P (bsize (g83 s.o 0))), bset s.k ((n - 2) * 3 + 1) (bsize s.o), s.t, s.f⟩ := by
  unfold st; rw [g37_t4 _ _ _ _ _ _ hc, ha, hn, g20_eq]

theorem st_t5 (s : GS) (n P : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 5)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = P) :
    st s = ⟨s.x, if g14 P (bsize s.o) == 1 then g15 s.r 6 n else g16 (g15 s.r 6 n),
      bset s.o P (g13 0 P (bsize s.o)), s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t5 _ _ _ _ _ _ hc, ha, hn, g20_eq]

/-- IF (value mode) -/
theorem v_if {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 4)
    (hg : g57 K.X i.toUInt64 ≠ 1) : VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 4 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  by_cases hb' : ¬ tg K.X (i + 1) - 1 < 4
  · rw [g36_if_bad _ _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb')]
    exact Reach.error (g16_err _ hl6)
  have hb : tg K.X (i + 1) - 1 < 4 := Classical.not_not.mp hb'
  rw [g36_if _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb) (by rw [h0, hI.x]; exact hg), h0, h6, hv1]
  dsimp only
  have hLl := hI.Ll; simp at hLl
  obtain ⟨sk1, kl1⟩ := stk_push7 s.k L (5, 0, 0) (1, 0, 0) (4, 0, 0) (1, 0, 0) (3, (tg K.X (i + 1)), 0) (13, 16, 0) (1, 0, 0)
    (stk_pop hI.stk) hI.kl (by omega)
  simp only at sk1 kl1
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 2) (L.length.toUInt64 + 7) (by decide) (by decide)
  have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) _ s.o
    (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0), (3, (tg K.X (i + 1)), 0), (13, 16, 0), (1, 0, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) hI.ol
  have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) 0 = (i + 2).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have hr3_1 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  -- operand a
  refine Reach.bind (IH (i + 2) (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0), (3, (tg K.X (i + 1)), 0), (13, 16, 0)]) F
    (by simpa using hI1) hra (by simp; omega)) ?_
  rintro s2 ⟨ca, i1, Ea, hca, hI2, ho2, hr2, hi1, hd2⟩
  obtain ⟨ea, r3a⟩ := hd2 (by simp)
  subst ea
  -- operand b
  refine Reach.bind (v_right hX 16 (IH i1 (by omega)) (by omega) s2 (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0), (3, (tg K.X (i + 1)), 0)]) F
    (by simpa using hI2) hr2 (by simp; omega)) ?_
  rintro s3 ⟨cb, i2, Eb, hcb, hI3, ho3, hr3, hi2, hd3⟩
  obtain ⟨eb, r3b⟩ := hd3 (by simp)
  subst eb
  simp only [List.map_nil, List.append_nil] at hI3
  -- compare item
  have hI3' : Inv K s3 ((L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0)]) ++ [(3, (tg K.X (i + 1)), 0)]) F := by simpa using hI3
  refine Reach.step (live_of hI3' (by simp)) ?_
  obtain ⟨n3, c3, a3, -⟩ := top_item hI3'
  simp only [List.length_append, List.length_cons, List.length_nil] at n3
  have hidx : ((L.length + 4).toUInt64 - 2) * 3 + 1 = (3 * (L.length + 2) + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst : st s3 = ⟨s3.x, g15 s3.r 6 (L.length + 4).toUInt64, g83 (g83 s3.o
      (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0,
      bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1), s3.t, s3.f⟩ := by
    unfold st; rw [g37_t3 _ _ _ _ _ _ c3, a3, n3, hidx]
  rw [hst]
  have ho3' : s3.o = s.o ++ ca ++ cb := by rw [ho3, ho2]
  by_cases hbig : 2 ^ 24 ≤ (g83 (g83 s3.o (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0).length
  · exact Reach.toobig ⟨hbig, by have := hI3.ol; simp [g83, bpush]; omega⟩
  obtain ⟨q1, q2, q3⟩ := r6set s3.r hI3.rl (L.length + 4).toUInt64
  have sk4 : Stk (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
      (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)]) := by
    have hp := stk_pop hI3'.stk
    have := stk_set hp (L.length + 2) (4, 0, 0) (by simp) (bsize s3.o + 1)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0)]).set (L.length + 2) ((4 : UInt64), bsize s3.o + 1, (0 : UInt64)) =
        L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI4 := inv_mk hI3' (g15 s3.r 6 (L.length + 4).toUInt64) (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
    (g83 (g83 s3.o (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0)
    (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)])
    (fun j a b => q3 j b) q1 (by simp only [g15]; rw [q2]; simp) sk4 (by rw [BufL.length_bset]; exact hI3.kl) (by simp; omega) (by omega)
  have hr4 : bget (g15 s3.r 6 (L.length + 4).toUInt64) 0 = i2.toUInt64 := by simp only [g15]; rw [q3 0 (by decide), hr3]
  -- then branch
  refine Reach.bind (IH i2 (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0)]) F
    (by simpa using hI4) hr4 (by simp; omega)) ?_
  rintro s5 ⟨ct, i3, Et, hct, hI5, ho5, hr5, hi3, hd5⟩
  obtain ⟨et, r3t⟩ := hd5 (by simp)
  subst et
  simp only [List.map_nil, List.append_nil] at hI5
  -- item 4: patch the compare's jump to here + 1, leave the end placeholder
  have hI5' : Inv K s5 ((L ++ [(5, 0, 0), (1, 0, 0)]) ++ [(4, bsize s3.o + 1, 0)]) F := by simpa using hI5
  refine Reach.step (live_of hI5' (by simp)) ?_
  obtain ⟨n5, c5, a5, -⟩ := top_item hI5'
  simp only [List.length_append, List.length_cons, List.length_nil] at n5
  have hidx5 : ((L.length + 2).toUInt64 - 2) * 3 + 1 = (3 * L.length + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst5 : st s5 = ⟨s5.x, if g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1 then g15 s5.r 6 (L.length + 2).toUInt64
      else g16 (g15 s5.r 6 (L.length + 2).toUInt64),
      bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))),
      bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o), s5.t, s5.f⟩ := by
    rw [st_t4 s5 _ _ n5 c5 a5, hidx5]
  rw [hst5]
  obtain ⟨p1, p2, p3⟩ := r6set s5.r hI5.rl (L.length + 2).toUInt64
  by_cases hg' : ¬ (g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ p1)
  have hg1 := Classical.not_not.mp hg'
  rw [ite_eq_left hg1]
  -- the code so far
  have hA : s5.o = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++ 0 :: ct := by
    rw [ho5, ho3', ifHd, ifHdM_C]; simp [g83, bpush, List.append_assoc]
  have hl3 : s3.o.length = s.o.length + ca.length + cb.length := by rw [ho3']; simp [Nat.add_assoc]
  have hol3 := hI3.ol
  have hpj : bsize s3.o + 1 = (s.o.length + ca.length + cb.length + 1).toUInt64 := by
    rw [ulen _ _ hl3]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have j1 : JOk (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHd]; omega
    unfold JOk; rw [← hpj, ← ulen _ _ hl5]; simpa using hg1
  have hP : (bsize s3.o + 1).toNat = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))).length := by
    rw [hpj, U64.toU_toNat _ (by omega)]; simp [ifHd]; omega
  have ho6 : bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))) =
      (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHd]; omega
    rw [ulen _ _ hl5, show g83 s5.o 0 = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++ 0 :: (ct ++ [0]) by rw [g83, bpush, hA]; simp,
      bset_mid _ _ _ _ _ hP, jw, ← hpj]
  rw [ho6]
  by_cases hbig6 : 2 ^ 24 ≤ ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length
  · exact Reach.toobig ⟨hbig6, by have := hI5.ol; rw [hA] at this; simp [ifHd] at this ⊢; omega⟩
  have sk6 : Stk (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o)) (L ++ [(5, bsize s5.o, 0), (1, 0, 0)]) := by
    have hp := stk_pop hI5'.stk
    have := stk_set hp L.length (5, 0, 0) (by simp) (bsize s5.o)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 0, 0)]).set L.length ((5 : UInt64), bsize s5.o, (0 : UInt64)) =
        L ++ [(5, bsize s5.o, 0), (1, 0, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI6 := inv_mk hI5' (g15 s5.r 6 (L.length + 2).toUInt64) (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o))
    ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]))
    (L ++ [(5, bsize s5.o, 0), (1, 0, 0)]) (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]; simp) sk6
    (by rw [BufL.length_bset]; exact hI5.kl) (by simp; omega) (by omega)
  have hr6 : bget (g15 s5.r 6 (L.length + 2).toUInt64) 0 = i3.toUInt64 := by simp only [g15]; rw [p3 0 (by decide), hr5]
  -- else branch
  refine Reach.bind (IH i3 (by omega) (by omega) _ (L ++ [(5, bsize s5.o, 0)]) F (by simpa using hI6) hr6 (by simp; omega)) ?_
  rintro s7 ⟨ce, i4, Ee, hce, hI7, ho7, hr7, hi4, hd7⟩
  -- item 5: patch the end placeholder
  have hI7' : Inv K s7 (L ++ [(5, bsize s5.o, 0)]) (F ++ Ee.map Nat.toUInt64) := hI7
  refine Reach.step (live_of hI7' (by simp)) ?_
  obtain ⟨n7, c7, a7, -⟩ := top_item hI7'
  have hst7 : st s7 = ⟨s7.x, if g14 (bsize s5.o) (bsize s7.o) == 1 then g15 s7.r 6 L.length.toUInt64
      else g16 (g15 s7.r 6 L.length.toUInt64), bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)), s7.k, s7.t, s7.f⟩ := by
    rw [st_t5 s7 _ _ n7 c7 a7]
  rw [hst7]
  obtain ⟨w1, w2, w3⟩ := r6set s7.r hI7.rl L.length.toUInt64
  by_cases hg7 : ¬ (g14 (bsize s5.o) (bsize s7.o) == 1) = true
  · rw [ite_eq_right hg7]; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg7)]
  have e1 : bsize s5.o = (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64 :=
    ulen _ _ (by rw [hA]; simp [ifHd]; omega)
  have e2 : bsize s7.o = (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length).toUInt64 :=
    ulen _ _ (by rw [ho7]; simp [ifHd]; omega)
  have j2 : JOk (s.o.length + ca.length + cb.length + 2 + ct.length)
      (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length) := by
    unfold JOk; rw [← e1, ← e2]; simpa using Classical.not_not.mp hg7
  have hQ : (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64.toNat = ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct).length := by
    have hl : s5.o.length < 2 ^ 24 := hI5.ol
    have : s5.o.length = s.o.length + ca.length + cb.length + 2 + ct.length := by rw [hA]; simp [ifHd]; omega
    rw [U64.toU_toNat _ (by omega)]; simp [ifHd]; omega
  have ho8 : bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)) = s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce) := by
    rw [e1, e2, ho7, show ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])) ++ ce =
        ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct) ++ 0 :: ce by simp]
    rw [bset_mid _ _ _ _ _ hQ]
    simp only [jw, List.append_assoc, List.cons_append, List.nil_append]
  rw [ho8]
  by_cases hbig8 : 2 ^ 24 ≤ (s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)).length
  · exact Reach.toobig ⟨hbig8, by have := hI7.ol; rw [ho7] at this; simp [ifHd] at this ⊢; omega⟩
  have hI8 := inv_mk hI7' (g15 s7.r 6 L.length.toUInt64) s7.k
    (s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)) L (fun j a b => w3 j b) w1
    (by simp only [g15]; rw [w2]) (stk_pop hI7'.stk) hI7.kl (by omega) (by omega)
  refine Reach.done ⟨_, i4, [] ++ [] ++ [] ++ Ee, ?_, ?_, rfl, ?_, by omega, fun hd => ?_⟩
  · have hca' : CG K (L.length + 6) (i + 2) s.o.length ca i1 [] := by simpa using hca
    have hcb' : CR K (L.length + 5) i1 (s.o.length + ca.length) 16 cb i2 [] := by
      have : s2.o.length = s.o.length + ca.length := by rw [ho2]; simp
      simpa [this] using hcb
    have hct' : CG K (L.length + 3) i2 (s.o.length + ca.length + cb.length + 2) ct i3 [] := by
      have : (g83 (g83 s3.o (if (tg K.X (i + 1) == 1) = true then g4 0 5 6 8 else if (tg K.X (i + 1) == 3) = true then g4 4 5 6 8 else if (tg K.X (i + 1) == 4) = true then g4 6 6 5 8 else g4 6 5 6 8)) 0).length =
          s.o.length + ca.length + cb.length + 2 := by rw [g83, bpush, g83, bpush, List.length_append, List.length_append, ho3']; simp; omega
      simp only at hct; rw [this] at hct; simpa using hct
    have hce' : CG K (L.length + 1) i3 (s.o.length + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee := by
      have : (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length =
          s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by simp [ifHd]; omega
      simp only at hce; rw [this] at hce; simpa using hce
    exact .ite ht hb (fun h => hg (g57_of_spat K.X i (by omega) h)) hca' hcb' hct' hce' j1 j2
  · simpa using hI8
  · simp only [g15]; rw [w3 0 (by decide), hr7]
  · obtain ⟨ee, r3e⟩ := hd7 (by simp; omega)
    subst ee
    refine ⟨rfl, ?_⟩
    simp only [g15]
    rw [w3 3 (by decide), r3e]; simp only [g15]
    rw [p3 3 (by decide), r3t]; simp only [g15]
    rw [q3 3 (by decide), r3b, r3a, hr3_1]


/-- A2': the signed IF (value mode) -/
theorem v_sif {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 4)
    (hg : g57 K.X i.toUInt64 = 1) : VS K i := by
  have hsp := spat_of K.X i (by omega) hg
  have sp1 := hsp.1
  have sp15 := hsp.2.2.2.2.2.2.2.2.2.2.2.2
  have hi15 : i + 15 < K.X.length := tg_lt _ _ (by rw [sp15]; decide)
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 4 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv5 : bget s.x (i.toUInt64 + 5) = tg K.X (i + 5) := by rw [hI.x]; exact tg_u1 _ i 5 (by omega)
  have hv12 : bget s.x (i.toUInt64 + 12) = tg K.X (i + 12) := by rw [hI.x]; exact tg_u1 _ i 12 (by omega)
  have h1 : bget (bset s.r 6 L.length.toUInt64) 1 = K.p := by
    rw [rget _ hI.rl 6 1 _ (by decide), ite_eq_right (by decide), hI.r1]
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  rw [g36_sif _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1, sp1]; decide) (by rw [h0, hI.x]; exact hg), g58_eq, h0, h6,
    hv5, hv12, h1, g43_ok _ _ _ _ h7, g43_ok _ _ _ _ h7]
  by_cases hsan : ¬ SlotOk K (tg K.X (i + 5)) 1
  · have hsa' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 5) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 5) + 1) := hsan
    rw [ite_eq_right hsa']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)
  have hsa : SlotOk K (tg K.X (i + 5)) 1 := Classical.not_not.mp hsan
  have hsa' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 5) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 5) + 1 := hsa
  rw [ite_eq_left hsa']
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  by_cases hsbn : ¬ SlotOk K (tg K.X (i + 12)) 1
  · have hsb' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 12) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 12) + 1) := hsbn
    rw [ite_eq_right hsb']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)
  have hsb : SlotOk K (tg K.X (i + 12)) 1 := Classical.not_not.mp hsbn
  have hsb' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 12) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 12) + 1 := hsb
  rw [ite_eq_left hsb']
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  rw [pi_g25 256 K.p (tg K.X (i + 5)) 1 s.o, sB_eq K.p (tg K.X (i + 12)), List.length_append]
  generalize hca : em (g25 256 K.p (tg K.X (i + 5)) 1) s.o.length = ca
  generalize hcb : em (sB K.p (tg K.X (i + 12))) (s.o.length + ca.length) = cb
  have hca5 : ca.length ≤ 1280 := by
    rw [← hca]; exact em_le _ _ 1280 (fun o => by have := g25_len 256 K.p (tg K.X (i + 5)) 1 o; omega)
  have hcb5 : cb.length ≤ 3 := by
    rw [← hcb]; exact em_le _ _ 3 (fun o => by simp [sB, g83, bpush])
  by_cases hbig : 2 ^ 24 ≤ (s.o ++ ca ++ cb).length
  · exact Reach.toobig ⟨hbig, by have := hI.ol; simp; omega⟩
  have hLl := hI.Ll; simp at hLl
  obtain ⟨sk1, kl1⟩ := stk_push5 s.k L (5, 0, 0) (1, 0, 0) (4, 0, 0) (1, 0, 0) (3, 3, 0) (stk_pop hI.stk) hI.kl (by omega)
  simp only at sk1 kl1
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 16) (L.length.toUInt64 + 5) (by decide) (by decide)
  have hI3 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) _
    (s.o ++ ca ++ cb) (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0), (3, 3, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) (by omega)
  have hr3 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) 0 =
      (i + 16).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have hr3_1 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  generalize hs3 : (⟨s.x, g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5),
    s.o ++ ca ++ cb, g18 (g18 (g18 (g18 (g18 s.k L.length.toUInt64 5 0 0) (L.length.toUInt64 + 1) 1 0 0)
      (L.length.toUInt64 + 2) 4 0 0) (L.length.toUInt64 + 3) 1 0 0) (L.length.toUInt64 + 4) 3 3 0, s.t, s.f⟩ : GS) = s3 at hI3
  have hr3s : bget s3.r 0 = (i + 16).toUInt64 := by rw [← hs3]; exact hr3
  have hr3_1s : bget s3.r 3 = bget s.r 3 := by rw [← hs3]; exact hr3_1
  show Reach s3 _
  -- compare item
  have hI3' : Inv K s3 ((L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0)]) ++ [(3, 3, 0)]) F := by simpa using hI3
  refine Reach.step (live_of hI3' (by simp)) ?_
  obtain ⟨n3, c3, a3, -⟩ := top_item hI3'
  simp only [List.length_append, List.length_cons, List.length_nil] at n3
  have hidx : ((L.length + 4).toUInt64 - 2) * 3 + 1 = (3 * (L.length + 2) + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst : st s3 = ⟨s3.x, g15 s3.r 6 (L.length + 4).toUInt64, g83 (g83 s3.o
      (g4 4 5 6 8)) 0,
      bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1), s3.t, s3.f⟩ := by
    unfold st; rw [g37_t3 _ _ _ _ _ _ c3, a3, n3, hidx]; rfl
  rw [hst]
  have ho3' : s3.o = s.o ++ ca ++ cb := by rw [← hs3]
  by_cases hbig : 2 ^ 24 ≤ (g83 (g83 s3.o (g4 4 5 6 8)) 0).length
  · exact Reach.toobig ⟨hbig, by have := hI3.ol; simp [g83, bpush]; omega⟩
  obtain ⟨q1, q2, q3⟩ := r6set s3.r hI3.rl (L.length + 4).toUInt64
  have sk4 : Stk (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
      (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)]) := by
    have hp := stk_pop hI3'.stk
    have := stk_set hp (L.length + 2) (4, 0, 0) (by simp) (bsize s3.o + 1)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 0, 0), (4, 0, 0), (1, 0, 0)]).set (L.length + 2) ((4 : UInt64), bsize s3.o + 1, (0 : UInt64)) =
        L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI4 := inv_mk hI3' (g15 s3.r 6 (L.length + 4).toUInt64) (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
    (g83 (g83 s3.o (g4 4 5 6 8)) 0)
    (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0), (1, 0, 0)])
    (fun j a b => q3 j b) q1 (by simp only [g15]; rw [q2]; simp) sk4 (by rw [BufL.length_bset]; exact hI3.kl) (by simp; omega) (by omega)
  have hr4 : bget (g15 s3.r 6 (L.length + 4).toUInt64) 0 = (i + 16).toUInt64 := by simp only [g15]; rw [q3 0 (by decide), hr3s]
  -- then branch
  refine Reach.bind (IH (i + 16) (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 0, 0), (4, bsize s3.o + 1, 0)]) F
    (by simpa using hI4) hr4 (by simp; omega)) ?_
  rintro s5 ⟨ct, i3, Et, hct, hI5, ho5, hr5, hi3, hd5⟩
  obtain ⟨et, r3t⟩ := hd5 (by simp)
  subst et
  simp only [List.map_nil, List.append_nil] at hI5
  -- item 4: patch the compare's jump to here + 1, leave the end placeholder
  have hI5' : Inv K s5 ((L ++ [(5, 0, 0), (1, 0, 0)]) ++ [(4, bsize s3.o + 1, 0)]) F := by simpa using hI5
  refine Reach.step (live_of hI5' (by simp)) ?_
  obtain ⟨n5, c5, a5, -⟩ := top_item hI5'
  simp only [List.length_append, List.length_cons, List.length_nil] at n5
  have hidx5 : ((L.length + 2).toUInt64 - 2) * 3 + 1 = (3 * L.length + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst5 : st s5 = ⟨s5.x, if g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1 then g15 s5.r 6 (L.length + 2).toUInt64
      else g16 (g15 s5.r 6 (L.length + 2).toUInt64),
      bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))),
      bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o), s5.t, s5.f⟩ := by
    rw [st_t4 s5 _ _ n5 c5 a5, hidx5]
  rw [hst5]
  obtain ⟨p1, p2, p3⟩ := r6set s5.r hI5.rl (L.length + 2).toUInt64
  by_cases hg' : ¬ (g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ p1)
  have hg1 := Classical.not_not.mp hg'
  rw [ite_eq_left hg1]
  -- the code so far
  have hA : s5.o = (s.o ++ ca ++ cb ++ ifHdS) ++ 0 :: ct := by
    rw [ho5, ho3', ifHdS_C]; simp [g83, bpush, List.append_assoc]
  have hl3 : s3.o.length = s.o.length + ca.length + cb.length := by rw [ho3']; simp [Nat.add_assoc]
  have hol3 := hI3.ol
  have hpj : bsize s3.o + 1 = (s.o.length + ca.length + cb.length + 1).toUInt64 := by
    rw [ulen _ _ hl3]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have j1 : JOk (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHdS]; omega
    unfold JOk; rw [← hpj, ← ulen _ _ hl5]; simpa using hg1
  have hP : (bsize s3.o + 1).toNat = (s.o ++ ca ++ cb ++ ifHdS).length := by
    rw [hpj, U64.toU_toNat _ (by omega)]; simp [ifHdS]; omega
  have ho6 : bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))) =
      (s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHdS]; omega
    rw [ulen _ _ hl5, show g83 s5.o 0 = (s.o ++ ca ++ cb ++ ifHdS) ++ 0 :: (ct ++ [0]) by rw [g83, bpush, hA]; simp,
      bset_mid _ _ _ _ _ hP, jw, ← hpj]
  rw [ho6]
  by_cases hbig6 : 2 ^ 24 ≤ ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length
  · exact Reach.toobig ⟨hbig6, by have := hI5.ol; rw [hA] at this; simp [ifHdS] at this ⊢; omega⟩
  have sk6 : Stk (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o)) (L ++ [(5, bsize s5.o, 0), (1, 0, 0)]) := by
    have hp := stk_pop hI5'.stk
    have := stk_set hp L.length (5, 0, 0) (by simp) (bsize s5.o)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 0, 0)]).set L.length ((5 : UInt64), bsize s5.o, (0 : UInt64)) =
        L ++ [(5, bsize s5.o, 0), (1, 0, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI6 := inv_mk hI5' (g15 s5.r 6 (L.length + 2).toUInt64) (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o))
    ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]))
    (L ++ [(5, bsize s5.o, 0), (1, 0, 0)]) (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]; simp) sk6
    (by rw [BufL.length_bset]; exact hI5.kl) (by simp; omega) (by omega)
  have hr6 : bget (g15 s5.r 6 (L.length + 2).toUInt64) 0 = i3.toUInt64 := by simp only [g15]; rw [p3 0 (by decide), hr5]
  -- else branch
  refine Reach.bind (IH i3 (by omega) (by omega) _ (L ++ [(5, bsize s5.o, 0)]) F (by simpa using hI6) hr6 (by simp; omega)) ?_
  rintro s7 ⟨ce, i4, Ee, hce, hI7, ho7, hr7, hi4, hd7⟩
  -- item 5: patch the end placeholder
  have hI7' : Inv K s7 (L ++ [(5, bsize s5.o, 0)]) (F ++ Ee.map Nat.toUInt64) := hI7
  refine Reach.step (live_of hI7' (by simp)) ?_
  obtain ⟨n7, c7, a7, -⟩ := top_item hI7'
  have hst7 : st s7 = ⟨s7.x, if g14 (bsize s5.o) (bsize s7.o) == 1 then g15 s7.r 6 L.length.toUInt64
      else g16 (g15 s7.r 6 L.length.toUInt64), bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)), s7.k, s7.t, s7.f⟩ := by
    rw [st_t5 s7 _ _ n7 c7 a7]
  rw [hst7]
  obtain ⟨w1, w2, w3⟩ := r6set s7.r hI7.rl L.length.toUInt64
  by_cases hg7 : ¬ (g14 (bsize s5.o) (bsize s7.o) == 1) = true
  · rw [ite_eq_right hg7]; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg7)]
  have e1 : bsize s5.o = (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64 :=
    ulen _ _ (by rw [hA]; simp [ifHdS]; omega)
  have e2 : bsize s7.o = (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length).toUInt64 :=
    ulen _ _ (by rw [ho7]; simp [ifHdS]; omega)
  have j2 : JOk (s.o.length + ca.length + cb.length + 2 + ct.length)
      (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length) := by
    unfold JOk; rw [← e1, ← e2]; simpa using Classical.not_not.mp hg7
  have hQ : (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64.toNat = ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct).length := by
    have hl : s5.o.length < 2 ^ 24 := hI5.ol
    have : s5.o.length = s.o.length + ca.length + cb.length + 2 + ct.length := by rw [hA]; simp [ifHdS]; omega
    rw [U64.toU_toNat _ (by omega)]; simp [ifHdS]; omega
  have ho8 : bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)) = s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce) := by
    rw [e1, e2, ho7, show ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])) ++ ce =
        ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct) ++ 0 :: ce by simp]
    rw [bset_mid _ _ _ _ _ hQ]
    simp only [jw, List.append_assoc, List.cons_append, List.nil_append]
  rw [ho8]
  by_cases hbig8 : 2 ^ 24 ≤ (s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)).length
  · exact Reach.toobig ⟨hbig8, by have := hI7.ol; rw [ho7] at this; simp [ifHdS] at this ⊢; omega⟩
  have hI8 := inv_mk hI7' (g15 s7.r 6 L.length.toUInt64) s7.k
    (s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)) L (fun j a b => w3 j b) w1
    (by simp only [g15]; rw [w2]) (stk_pop hI7'.stk) hI7.kl (by omega) (by omega)
  refine Reach.done ⟨_, i4, [] ++ Ee, ?_, ?_, rfl, ?_, by omega, fun hd => ?_⟩
  · have hct' : CG K (L.length + 3) (i + 16) (s.o.length + ca.length + cb.length + 2) ct i3 [] := by
      have : (g83 (g83 s3.o (g4 4 5 6 8)) 0).length =
          s.o.length + ca.length + cb.length + 2 := by rw [g83, bpush, g83, bpush, List.length_append, List.length_append, ho3']; simp; omega
      simp only at hct; rw [this] at hct; simpa using hct
    have hce' : CG K (L.length + 1) i3 (s.o.length + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee := by
      have : (s.o ++ ca ++ cb ++ ifHdS ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length =
          s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by simp [ifHdS]; omega
      simp only at hce; rw [this] at hce; simpa using hce
    exact .sIte ht hsp hsa hsb hca.symm hcb.symm hct' hce' j1 j2
  · simpa using hI8
  · simp only [g15]; rw [w3 0 (by decide), hr7]
  · obtain ⟨ee, r3e⟩ := hd7 (by simp; omega)
    subst ee
    refine ⟨rfl, ?_⟩
    simp only [g15]
    rw [w3 3 (by decide), r3e]; simp only [g15]
    rw [p3 3 (by decide), r3t]; simp only [g15]
    rw [q3 3 (by decide), hr3_1s]



theorem g36_pair (x r o k : Buf) (hc : bget x (bget r 0) = 6) :
    g36 x r o k 0 = (if bget x (bget r 0 + 1) < 251 then
      g78 x (g15 r 0 (bget r 0 + 2)) o k (bget r 6) (bget x (bget r 0 + 1))
      else (g16 r, (o, k))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 6 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

theorem g36_call (x r o k : Buf) (hc : bget x (bget r 0) = 8) :
    g36 x r o k 0 = (if bget x (bget r 0 + 2) < 251 then
      g78 x (g15 r 0 (bget r 0 + 3)) o (g18 k (bget r 6) 7 (bget x (bget r 0 + 1)) 0) (bget r 6 + 1) (bget x (bget r 0 + 2))
      else (g16 r, (o, k))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 7 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

theorem g36_prim (x r o k : Buf) (hc : bget x (bget r 0) = 9) (hb : g86 (bget x (bget r 0 + 1)) = 1) :
    g36 x r o k 0 = g78 x (g15 r 0 (bget r 0 + 2)) o
        (g18 k (bget r 6) 8 (bget x (bget r 0 + 1)) 0) (bget r 6 + 1) (g33 (bget x (bget r 0 + 1))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 8 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]

theorem g36_prim_bad (x r o k : Buf) (y : UInt64) (hc : bget x (bget r 0) = 9) (hb : g86 (bget x (bget r 0 + 1)) = 0) :
    g36 x r o k y = (g16 r, (o, k)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 8 := by simp [c, c0, i, hc]
  have ha : (a == 0) = true := by simp [a, hc, b, i, hb]
  rw [ite_eq_left ha]

theorem g37_t7 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 7) :
    g37 x r o k t f = (match (if bget k ((bget r 6 - 1) * 3 + 1) < bsize t then
        g19 (g15 r 6 (bget r 6 - 1)) o 1 (bget t (bget k ((bget r 6 - 1) * 3 + 1)))
        else (g16 (g15 r 6 (bget r 6 - 1)), o)) with
      | (r2, o2) => (r2, (o2, (k, f)))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide)]

theorem g37_t8 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 8) :
    g37 x r o k t f = (g15 r 6 (bget r 6 - 1), (g32 o (bget k ((bget r 6 - 1) * 3 + 1)) (bget (g15 r 6 (bget r 6 - 1)) 9), (k, f))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hy : y = bget k (n * 3 + 2) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hy hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide)]

theorem stk_g27 : ∀ (F : Nat) (k : Buf) (L : List Item) (q : Nat), q ≤ F → Stk k L → k.length < 2 ^ 62 →
    L.length + q < 2 ^ 60 →
    Stk (g27 F k L.length.toUInt64 q.toUInt64) (L ++ List.replicate q (1, 0, 0)) ∧
    (g27 F k L.length.toUInt64 q.toUInt64).length < 2 ^ 62
  | F, k, L, 0, _, hs, hk, _ => by cases F <;> simp [g27, hs, hk]
  | F + 1, k, L, q + 1, hq, hs, hk, hL => by
    have hne : ¬ ((q + 1).toUInt64 == 0) = true := by
      simp [Nat.toUInt64, UInt64.ofNat_add]; intro h; have := congrArg UInt64.toNat h; simp at this; omega
    obtain ⟨s1, l1⟩ := stk_push k L 1 0 0 hs hk (by omega)
    have e1 : L.length.toUInt64 + 1 = (L ++ [(1, 0, 0)]).length.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
    have e2 : (q + 1).toUInt64 - 1 = q.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
    simp only [g27, hne, ite_false, Bool.false_eq_true, e1, e2]
    obtain ⟨s2, l2⟩ := stk_g27 F _ _ q (by omega) s1 (by rw [l1]; omega) (by simp; omega)
    refine ⟨?_, l2⟩
    have : L ++ [(1, 0, 0)] ++ List.replicate q ((1 : UInt64), (0 : UInt64), (0 : UInt64)) = L ++ List.replicate (q + 1) (1, 0, 0) := by
      simp [List.replicate_succ]
    rw [← this]; exact s2
  | 0, k, L, q + 1, hq, _, _, _ => absurd hq (by omega)


/-- the postcondition of n consecutive value visits -/
def SPost (K : Cx) (s0 : GS) (L : List Item) (F : List UInt64) (i n : Nat) (s' : GS) : Prop :=
  ∃ c i' E, CGs K L.length i s0.o.length n c i' E ∧ Inv K s' L (F ++ E.map Nat.toUInt64) ∧ s'.o = s0.o ++ c ∧
    bget s'.r 0 = i'.toUInt64 ∧ (i ≤ i' ∧ i' ≤ K.X.length + 3) ∧ (2 ≤ L.length → E = [] ∧ bget s'.r 3 = bget s0.r 3)

/-- n operand visits (pushed by g27) -/
theorem seq {K i0} (hV : ∀ j, i0 ≤ j → VS K j) : ∀ (n i : Nat) (s : GS) (L : List Item) (F : List UInt64), i0 ≤ i →
    i ≤ K.X.length + 3 → Inv K s (L ++ List.replicate n (1, 0, 0)) F → bget s.r 0 = i.toUInt64 →
    L.length + n + 300 * (K.X.length - i) + 300 < 2 ^ 60 → Reach s (SPost K s L F i n)
  | 0, i, s, L, F, _, hiX, hI, hr0, _ => .done ⟨[], i, [], .nil, by simpa using hI, by simp, hr0, ⟨Nat.le_refl _, hiX⟩, fun _ => ⟨rfl, rfl⟩⟩
  | n + 1, i, s, L, F, hi, hiX, hI, hr0, hB => by
    have hI' : Inv K s ((L ++ List.replicate n (1, 0, 0)) ++ [(1, 0, 0)]) F := by
      rw [List.append_assoc, ← List.replicate_succ']; exact hI
    refine Reach.bind (hV i hi hiX s _ F hI' hr0 (by simp; omega)) ?_
    rintro s2 ⟨c, i1, E, hc, hI2, ho2, hr2, hi1, hd2⟩
    refine Reach.bind (seq hV n i1 s2 L (F ++ E.map Nat.toUInt64) (by omega) (by omega) hI2 hr2 (by omega)) ?_
    rintro s3 ⟨cs, i2, Es, hcs, hI3, ho3, hr3, hi2, hd3⟩
    refine Reach.done ⟨c ++ cs, i2, E ++ Es, ?_, by rw [List.map_append, ← List.append_assoc]; exact hI3,
      by rw [ho3, ho2, List.append_assoc], hr3, by omega, fun hd => ?_⟩
    · have hc' : CG K (L.length + n) i s.o.length c i1 E := by simpa using hc
      have hcs' : CGs K L.length i1 (s.o.length + c.length) n cs i2 Es := by
        have : s2.o.length = s.o.length + c.length := by rw [ho2]; simp
        rw [← this]; exact hcs
      exact .cons hc' hcs'
    · obtain ⟨e1, r1⟩ := hd2 (by simp; omega)
      obtain ⟨e2, r2⟩ := hd3 hd
      exact ⟨by rw [e1, e2]; rfl, by rw [r2, r1]⟩

theorem u_small (q : UInt64) (h : q < 251) : q.toNat < 251 ∧ q.toNat.toUInt64 = q := by
  refine ⟨UInt64.lt_iff_toNat_lt.mp h, by simp [Nat.toUInt64]⟩

/-! ## the operands' leading leaves (g74 … g78) -/

theorem u8n (n : Nat) (_h : n < 2 ^ 32) : ((n.toUInt64 <<< 3 : UInt64) = (8 * n).toUInt64) := by
  apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
theorem usub (a b : Nat) (h : b ≤ a) (_ : a < 2 ^ 63) : a.toUInt64 - b.toUInt64 = (a - b).toUInt64 := by
  apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_sub]; omega
theorem u0 (n : Nat) (_ : n < 2 ^ 63) : (n.toUInt64 == 0) = decide (n = 0) := by
  by_cases e : n = 0
  · subst e; rfl
  · have : n.toUInt64 ≠ 0 := fun q => e (by have := congrArg UInt64.toNat q; simp [Nat.toUInt64] at this; omega)
    simp [this, e]

theorem slotB (K : Cx) {s w : UInt64} (h : SlotOk K s w) : 1 ≤ w.toNat ∧ s.toNat < 251 ∧ w.toNat < 251 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have a1 : w.toNat ≠ 0 := fun q => h1 (UInt64.toNat.inj q)
  exact ⟨by omega, UInt64.lt_iff_toNat_lt.mp h2, UInt64.lt_iff_toNat_lt.mp h3⟩

/-- a leaf is a constant or a LOCAL: its AST length is 1 + its tag -/
theorem leafW_tag {K : Cx} {i : Nat} (h : leafW K i ≠ []) : (tg K.X i = 1 ∧ leafW K i = [.c (tg K.X (i + 1))]) ∨
    (tg K.X i = 2 ∧ SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) ∧ leafW K i = slotsW (tg K.X (i + 1)).toNat (tg K.X (i + 2)).toNat) := by
  unfold leafW at h ⊢
  by_cases h1 : tg K.X i = 1
  · exact .inl ⟨h1, by simp [h1]⟩
  · by_cases h2 : tg K.X i = 2 ∧ SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
    · exact .inr ⟨h2.1, h2.2, by rw [ite_eq_right h1, ite_eq_left h2]⟩
    · simp [h1, h2] at h

theorem g74_eq {K : Cx} (r : Buf) (i : Nat) (hi : i + 2 < 2 ^ 64) (h7 : bget r 7 = K.ns) :
    g74 K.X r i.toUInt64 = (leafW K i).length.toUInt64 := by
  have e0 := tg_u K.X i (by omega)
  have e1 : bget K.X (i.toUInt64 + 1) = tg K.X (i + 1) := tg_u1 _ i 1 (by omega)
  have e2 : bget K.X (i.toUInt64 + 2) = tg K.X (i + 2) := tg_u1 _ i 2 (by omega)
  unfold g74 leafW; simp only [e0, e1, e2, g43_ok _ _ _ _ h7]
  by_cases h1 : tg K.X i = 1
  · simp [h1]
  by_cases h2 : tg K.X i = 2
  · by_cases h3 : SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
    · have h3' := h3; unfold SlotOk at h3'; simp [h2, h3, h3', Nat.toUInt64]
    · have h3' := h3; unfold SlotOk at h3'; rw [ite_eq_right h3']; simp [h2, h3]
  · simp [h1, h2]

theorem leafW_len {K : Cx} (i : Nat) : (leafW K i).length < 251 := by
  by_cases h : leafW K i = []
  · simp [h]
  rcases leafW_tag h with ⟨_, e⟩ | ⟨_, hs, e⟩
  · simp [e]
  · have := slotB K hs; rw [e, slotsW_len]; omega

/-- where the group ends: behind the leaves, inside the AST, at most n operands left -/
theorem lead_b {K : Cx} : ∀ (n b i : Nat), (lead K n b i).1.length ≤ b ∧ i ≤ (lead K n b i).2.1 ∧
    (i ≤ K.X.length + 3 → (lead K n b i).2.1 ≤ K.X.length + 3) ∧ (lead K n b i).2.2 ≤ n
  | 0, b, i => by simp [lead]
  | n + 1, b, i => by
    unfold lead
    by_cases h : leafW K i ≠ [] ∧ (leafW K i).length ≤ b
    · rw [ite_eq_left h]
      obtain ⟨a1, a2, a3, a4⟩ := lead_b (K := K) n (b - (leafW K i).length) (i + 1 + (tg K.X i).toNat)
      have hi : i < K.X.length := tg_lt K.X i (by rcases leafW_tag h.1 with ⟨e, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> decide)
      have ht : (tg K.X i).toNat ≤ 2 := by rcases leafW_tag h.1 with ⟨e, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> decide
      simp only [List.length_append]
      exact ⟨by omega, by omega, fun _ => a3 (by omega), by omega⟩
    · rw [ite_eq_right h]; simp

theorem g75_eq {K : Cx} (hX : K.X.length < 2 ^ 31) (r : Buf) (h7 : bget r 7 = K.ns) :
    ∀ (F n b i : Nat), n < F → n < 251 → b ≤ 240 → i ≤ K.X.length + 3 → g75 F K.X r i.toUInt64 n.toUInt64 b.toUInt64 =
      ((b - (lead K n b i).1.length).toUInt64, ((lead K n b i).2.1.toUInt64, (lead K n b i).2.2.toUInt64))
  | 0, n, b, i, h, _, _, _ => absurd h (by omega)
  | F + 1, 0, b, i, _, _, _, _ => by simp [g75, lead]
  | F + 1, n + 1, b, i, hF, hn, hb, hi => by
    have hne : ((n + 1).toUInt64 == 0) = false := by rw [u0 _ (by omega)]; simp
    have hl := leafW_len (K := K) i
    have hc : ((leafW K i).length.toUInt64 - 1 < b.toUInt64) ↔ (leafW K i ≠ [] ∧ (leafW K i).length ≤ b) := by
      rw [UInt64.lt_iff_toNat_lt, ← List.length_pos_iff]
      simp [Nat.toUInt64, UInt64.toNat_sub]; omega
    unfold g75 lead
    rw [hne, g74_eq r i (by omega) h7]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h : leafW K i ≠ [] ∧ (leafW K i).length ≤ b
    · rw [ite_eq_left (hc.2 h), ite_eq_left h, tg_u _ _ (by omega)]
      have ht : (tg K.X i).toNat ≤ 2 := by rcases leafW_tag h.1 with ⟨e, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> decide
      have hiX : i < K.X.length := tg_lt K.X i (by rcases leafW_tag h.1 with ⟨e, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> decide)
      have e1 : i.toUInt64 + 1 + tg K.X i = (i + 1 + (tg K.X i).toNat).toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
      have e2 : (n + 1).toUInt64 - 1 = n.toUInt64 := usub (n + 1) 1 (by omega) (by omega)
      rw [e1, e2, usub _ _ h.2 (by omega), g75_eq hX r h7 F n _ _ (by omega) (by omega) (by omega) (by omega)]
      simp only [List.length_append]
      rw [Nat.sub_sub]
    · rw [ite_eq_right (fun q => h (hc.1 q)), ite_eq_right h]; simp

theorem grpB_app (p : UInt64) (t : Nat) : ∀ (a b : List PW) (o : Buf), grpB p t (a ++ b) o = grpB p t b (grpB p (b.length + t) a o)
  | [], b, o => rfl
  | w :: a, b, o => by simp only [List.cons_append, grpB, grpB_app p t a b, List.length_append, Nat.add_assoc]

theorem g76_eq (p : UInt64) (t : Nat) (ht : t < 1000) : ∀ (n w s : Nat) (o : Buf), w ≤ n → s + w < 600 →
    g76 n p s.toUInt64 w.toUInt64 (8 * (w + t)).toUInt64 o = grpB p t (slotsW s w) o
  | 0, w, s, o, h, _ => by have : w = 0 := by omega
                           subst this; simp [g76, slotsW, grpB]
  | n + 1, 0, s, o, _, _ => by simp [g76, slotsW, grpB]
  | n + 1, w + 1, s, o, h, hs => by
    have hne : ((w + 1).toUInt64 == 0) = false := by rw [u0 _ (by omega)]; simp
    have e1 : s.toUInt64 + 1 = (s + 1).toUInt64 := by simp
    have e2 : (w + 1).toUInt64 - 1 = w.toUInt64 := usub (w + 1) 1 (by omega) (by omega)
    have e3 : (8 * (w + 1 + t)).toUInt64 - 8 = (8 * (w + t)).toUInt64 := by
      rw [show 8 * (w + t) = 8 * (w + 1 + t) - 8 by omega]; exact usub (8 * (w + 1 + t)) 8 (by omega) (by omega)
    simp only [g76, hne, Bool.false_eq_true, ite_false, slotsW, grpB, slotsW_len, pwB]
    rw [e1, e2, e3, g76_eq p t ht n w (s + 1) _ (by omega) (by omega)]

theorem g77_eq {K : Cx} (hX : K.X.length < 2 ^ 31) : ∀ (F n b i : Nat) (o : Buf), n < F → b ≤ 240 →
    i ≤ K.X.length + 3 →
    g77 F K.X K.p i.toUInt64 (8 * (lead K n b i).1.length).toUInt64 o = grpB K.p 0 (lead K n b i).1 o
  | 0, n, b, i, o, h, _, _ => absurd h (by omega)
  | F + 1, 0, b, i, o, _, _, _ => by simp [g77, lead, grpB]
  | F + 1, n + 1, b, i, o, hF, hb, hi => by
    unfold lead
    by_cases h : leafW K i ≠ [] ∧ (leafW K i).length ≤ b
    rotate_left
    · rw [ite_eq_right h]; simp [g77, grpB]
    rw [ite_eq_left h]
    have hiX : i < K.X.length := tg_lt K.X i (by rcases leafW_tag h.1 with ⟨e, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> decide)
    have hlb := (lead_b (K := K) n (b - (leafW K i).length) (i + 1 + (tg K.X i).toNat)).1
    have hpos := List.length_pos_iff.mpr h.1
    have hle := h.2
    simp only [List.length_append]
    unfold g77
    rw [u0 _ (by omega), decide_eq_false (by omega), tg_u _ _ (by omega), show i.toUInt64 + 1 = i.toUInt64 + (1 : Nat).toUInt64 from rfl,
      show i.toUInt64 + 2 = i.toUInt64 + (2 : Nat).toUInt64 from rfl, tg_u1 _ _ _ (by omega), tg_u1 _ _ _ (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [grpB_app]
    rcases leafW_tag h.1 with ⟨e, ew⟩ | ⟨e, hs, ew⟩
    · have IH := fun o => g77_eq hX F n (b - (leafW K i).length) (i + 1 + (tg K.X i).toNat) o (by omega) (by omega) (by rw [e]; simp; omega)
      rw [ew, e] at IH hlb
      simp only [List.length_cons, List.length_nil] at IH hlb
      rw [ew, e]
      simp only [List.length_cons, List.length_nil, grpB, pwB, beq_self_eq_true, ite_true]
      have e2 : i.toUInt64 + (2 : Nat).toUInt64 = (i + 1 + (1 : UInt64).toNat).toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]; ac_rfl
      rw [e2, show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, usub _ _ (by omega) (by omega), 
        show 8 * (0 + 1 + (lead K n (b - (0 + 1)) (i + 1 + (1 : UInt64).toNat)).1.length) - 8 =
          8 * (lead K n (b - (0 + 1)) (i + 1 + (1 : UInt64).toNat)).1.length by omega, IH]
      simp
    · have hsb := slotB K hs
      have IH := fun o => g77_eq hX F n (b - (leafW K i).length) (i + 1 + (tg K.X i).toNat) o (by omega) (by omega) (by rw [e]; simp; omega)
      have hw : (leafW K i).length = (tg K.X (i + 2)).toNat := by rw [ew, slotsW_len]
      rw [hw] at IH hlb hle
      rw [e] at IH hlb
      rw [hw, e, ew, ite_eq_right (by decide)]
      have q3 : (tg K.X (i + 2)) <<< 3 = (8 * (tg K.X (i + 2)).toNat).toUInt64 := by
        rw [← u8n _ (by omega)]; simp [Nat.toUInt64]
      have G := g76_eq K.p (lead K n (b - (tg K.X (i + 2)).toNat) (i + 1 + (2 : UInt64).toNat)).1.length (by omega) 256 (tg K.X (i + 2)).toNat
        (tg K.X (i + 1)).toNat o (by omega) (by omega)
      simp only [U64.toNat_toU] at G
      have e2 : i.toUInt64 + 3 = (i + 1 + (2 : UInt64).toNat).toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]; ac_rfl
      rw [q3, usub _ _ (by omega) (by omega), ← Nat.mul_sub, Nat.add_sub_cancel_left, G, e2, IH]; rfl

theorem pi_pwB (p : UInt64) : ∀ w, PI (pwB p w)
  | .c v => pi_g23 5 v
  | .s _ => pi_bpush _
theorem pi_grpB (p : UInt64) (t : Nat) : ∀ ws, PI (grpB p t ws)
  | [] => pi_id
  | w :: ws => fun o => by
    have := pi_comp (pi_comp (pi_pwB p w) (pi_bpush (g12 5 31 (8 * (ws.length + t)).toUInt64))) (pi_grpB p t ws) o
    simpa only [grpB, em] using this
theorem pi_grpE (p : UInt64) (ws : List PW) : PI (grpE p ws) := by
  by_cases h : ws = []
  · subst h; intro o; simp [grpE, em]
  · have hh : PI (fun o => g83 (g83 (g83 o (g10 31 31 (g_0 - (8 * ws.length).toUInt64))) (g4 7 31 30 8)) (g13 0 (bsize o + 2) 1)) := by
      intro o; simp [em, g83, bpush, bsize]
    have := pi_comp hh (pi_grpB p 0 ws)
    intro o; have e := this o; simp only [em, grpE, h, ite_false] at e ⊢; exact e
theorem pwB_len (p : UInt64) (w : PW) (o : Buf) : (pwB p w o).length ≤ o.length + 17 := by
  cases w with
  | c v => exact g23_len o 5 v
  | s k => simp [pwB, g83, bpush]
theorem grpB_len (p : UInt64) (t : Nat) : ∀ ws o, (grpB p t ws o).length ≤ o.length + 18 * ws.length
  | [], o => by simp [grpB]
  | w :: ws, o => by
    have := grpB_len p t ws (g83 (pwB p w o) (g12 5 31 (8 * (ws.length + t)).toUInt64)); have := pwB_len p w o
    simp only [grpB, List.length_cons, g83, bpush, List.length_append, List.length_nil] at *; omega
theorem grpE_len (p : UInt64) (ws : List PW) (o : Buf) : (grpE p ws o).length ≤ o.length + 18 * ws.length + 3 := by
  unfold grpE; split
  · omega
  · refine Nat.le_trans (grpB_len _ _ _ _) ?_; simp [g83, bpush]; omega

/-- **g78**: the group's code, the cursor and the items of the operands left -/
theorem g78_eq {K : Cx} (hX : K.X.length < 2 ^ 31) (r o k : Buf) (N : UInt64) (i n : Nat) (hn : n < 251)
    (hi : i ≤ K.X.length + 3) (h0 : bget r 0 = i.toUInt64) (h1 : bget r 1 = K.p) (h7 : bget r 7 = K.ns) :
    g78 K.X r o k N n.toUInt64 = (g15 (g15 r 0 (lead K n cap i).2.1.toUInt64) 6 (N + (lead K n cap i).2.2.toUInt64),
      (grpE K.p (lead K n cap i).1 o, g27 256 k N (lead K n cap i).2.2.toUInt64)) := by
  have hb := (lead_b (K := K) n cap i).1
  unfold cap at hb ⊢
  have E := g75_eq hX r h7 256 n 240 i (by omega) hn (by omega) hi
  have hu : (240 : UInt64) = (240 : Nat).toUInt64 := rfl
  unfold g78
  simp only [h0, h1, hu, E]
  have hd : ((240 : Nat).toUInt64 - (240 - (lead K n 240 i).1.length).toUInt64) <<< 3 = (8 * (lead K n 240 i).1.length).toUInt64 := by
    rw [usub _ _ (by omega) (by omega), u8n _ (by omega)]; congr 1; omega
  rw [hd, g77_eq hX 256 n 240 i _ (by omega) (by omega) hi, u0 _ (by omega)]
  unfold grpE
  by_cases h : (lead K n 240 i).1 = []
  · simp [h, grpB]
  · have := List.length_pos_iff.mpr h
    rw [decide_eq_false (by omega)]
    simp only [h, Bool.false_eq_true, ite_false]

/-- the postcondition of n operands that start at i: the group's code and the visits' code are out, the items gone -/
def OPost (K : Cx) (o : Buf) (r3 : UInt64) (L : List Item) (F : List UInt64) (i n : Nat) (s' : GS) : Prop :=
  ∃ c i' E, CGo K L.length i o.length n c i' E ∧ Inv K s' L (F ++ E.map Nat.toUInt64) ∧ s'.o = o ++ c ∧
    bget s'.r 0 = i'.toUInt64 ∧ (i ≤ i' ∧ i' ≤ K.X.length + 3) ∧ (2 ≤ L.length → E = [] ∧ bget s'.r 3 = r3)

/-- **the operands of a PAIR / CALL / PRIM** (g78, then the visits it leaves): the visit wrote only r[0], r[6], k and o before -/
theorem ops {K i0} (hX : K.X.length < 2 ^ 31) (hV : ∀ j, i0 ≤ j → VS K j) {s L0 F} (hI : Inv K s L0 F) (r o k : Buf)
    (L : List Item) (i n : Nat) (hi : i0 ≤ i) (hiX : i ≤ K.X.length + 3) (hn : n < 251)
    (hr : ∀ j : UInt64, j ≠ 0 → j ≠ 6 → bget r j = bget s.r j) (hrl : r.length = 10) (h0 : bget r 0 = i.toUInt64)
    (hk : Stk k L) (hkl : k.length < 2 ^ 62) (ho : o.length < 2 ^ 25)
    (hB : L.length + n + 300 * (K.X.length - i) + 300 < 2 ^ 60) :
    Reach (match g78 s.x r o k L.length.toUInt64 n.toUInt64 with | (r2, (o2, k2)) => ⟨s.x, r2, o2, k2, s.t, s.f⟩)
      (OPost K o (bget s.r 3) L F i n) := by
  rw [hI.x, g78_eq hX r o k _ i n hn hiX h0 (by rw [hr 1 (by decide) (by decide), hI.r1]) (by rw [hr 7 (by decide) (by decide), hI.r7])]
  obtain ⟨-, b2, b3, b4⟩ := lead_b (K := K) n cap i
  have b1 := (lead_b (K := K) n cap i).1
  have b3 := b3 hiX
  have hL := grpE_len K.p (lead K n cap i).1 o
  unfold cap at b1 hL
  have e := pi_grpE K.p (lead K n cap i).1 o
  simp only
  by_cases hbig : 2 ^ 24 ≤ (grpE K.p (lead K n cap i).1 o).length
  · exact Reach.toobig ⟨hbig, by simp only [cap]; omega⟩
  obtain ⟨sk1, kl1⟩ := stk_g27 256 k L (lead K n cap i).2.2 (by omega) hk hkl (by omega)
  have hr1 := rset2 _ hrl 0 6 (lead K n cap i).2.1.toUInt64 (L.length.toUInt64 + (lead K n cap i).2.2.toUInt64) (by decide) (by decide)
  have hI1 := inv_mk hI (g15 (g15 r 0 (lead K n cap i).2.1.toUInt64) 6 (L.length.toUInt64 + (lead K n cap i).2.2.toUInt64))
    _ (grpE K.p (lead K n cap i).1 o) (L ++ List.replicate (lead K n cap i).2.2 (1, 0, 0))
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), hr j a b])
    (len2 _ hrl _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) (by omega)
  rw [hI.x] at hI1
  have hra : bget (g15 (g15 r 0 (lead K n cap i).2.1.toUInt64) 6 (L.length.toUInt64 + (lead K n cap i).2.2.toUInt64)) 0 =
      (lead K n cap i).2.1.toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]
  have hr3 : bget (g15 (g15 r 0 (lead K n cap i).2.1.toUInt64) 6 (L.length.toUInt64 + (lead K n cap i).2.2.toUInt64)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), hr 3 (by decide) (by decide)]
  refine Reach.bind (seq hV _ (lead K n cap i).2.1 _ L F (by omega) (by omega) hI1 hra (by omega)) ?_
  rintro s2 ⟨c, i2, E, hc, hI2, ho2, hr2, hi2, hd2⟩
  refine Reach.done ⟨ldC K i n o.length ++ c, i2, E, .mk ?_, hI2, ?_, hr2, by omega, fun hd => ?_⟩
  · have hl : (grpE K.p (lead K n cap i).1 o).length = o.length + (ldC K i n o.length).length := by
      rw [e]; simp [ldC]
    simp only [hl] at hc; exact hc
  · rw [ho2]; simp only [ldC]; rw [← List.append_assoc, ← e]
  · obtain ⟨e1, r3⟩ := hd2 hd
    exact ⟨e1, by rw [r3]; exact hr3⟩

/-- PAIR -/
theorem v_pair {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 6) :
    VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 6 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  rw [g36_pair _ _ _ _ (by rw [h0]; exact hx), h0, h6, hv1]
  by_cases hq' : ¬ tg K.X (i + 1) < 251
  · rw [ite_eq_right hq']; exact Reach.error (g16_err _ hl6)
  have hq : tg K.X (i + 1) < 251 := Classical.not_not.mp hq'
  rw [ite_eq_left hq]
  obtain ⟨qn, qe⟩ := u_small _ hq
  have hLl := hI.Ll; simp at hLl
  obtain ⟨q1, -, q3, q4⟩ := r06 s.r hI.rl L.length.toUInt64 (i.toUInt64 + 2)
  have hO := ops hX (i0 := i + 2) (fun j hj => IH j (by omega)) hI (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) s.o s.k L (i + 2)
    (tg K.X (i + 1)).toNat (Nat.le_refl _) (by omega) qn q4 q1 (by simp only [g15]; rw [q3]; simp [Nat.toUInt64, UInt64.ofNat_add])
    (stk_pop hI.stk) hI.kl (by have := hI.ol; omega) (by omega)
  rw [qe] at hO
  refine Reach.bind hO ?_
  rintro s2 ⟨c, i2, E, hc, hI2, ho2, hr2, hi2, hd2⟩
  exact Reach.done ⟨c, i2, E, .pair ht hq hc, hI2, ho2, hr2, by omega, hd2⟩


theorem g19_eq (r o : Buf) (d b : UInt64) :
    g19 r o d b = (if g14 (bsize o) b == 1 then r else g16 r, g83 o (g13 d (bsize o) b)) := by
  unfold g19
  extract_lets h
  by_cases hc : (g14 h b == 1) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem st_t7 (s : GS) (n D : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 7)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = D) (hD : D < bsize s.t) :
    st s = ⟨s.x, if g14 (bsize s.o) (bget s.t D) == 1 then g15 s.r 6 n else g16 (g15 s.r 6 n),
      g83 s.o (g13 1 (bsize s.o) (bget s.t D)), s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t7 _ _ _ _ _ _ hc, ha, hn, ite_eq_left hD, g19_eq]

theorem st_t7_bad (s : GS) (n D : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 7)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = D) (hD : ¬ D < bsize s.t) :
    st s = ⟨s.x, g16 (g15 s.r 6 n), s.o, s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t7 _ _ _ _ _ _ hc, ha, hn, ite_eq_right hD]

theorem st_t8 (s : GS) (n P : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 8)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = P) :
    st s = ⟨s.x, g15 s.r 6 n, g32 s.o P (bget (g15 s.r 6 n) 9), s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t8 _ _ _ _ _ _ hc, ha, hn]

/-- CALL -/
theorem v_call {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 8) :
    VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 8 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv2 : bget s.x (i.toUInt64 + 2) = tg K.X (i + 2) := by rw [hI.x]; exact tg_u1 _ i 2 (by omega)
  rw [g36_call _ _ _ _ (by rw [h0]; exact hx), h0, h6, hv1, hv2]
  by_cases hq' : ¬ tg K.X (i + 2) < 251
  · rw [ite_eq_right hq']; exact Reach.error (g16_err _ hl6)
  have hq : tg K.X (i + 2) < 251 := Classical.not_not.mp hq'
  rw [ite_eq_left hq]
  obtain ⟨qn, qe⟩ := u_small _ hq
  have hLl := hI.Ll; simp at hLl
  obtain ⟨sk0, kl0⟩ := stk_push s.k L 7 (tg K.X (i + 1)) 0 (stk_pop hI.stk) hI.kl (by omega)
  have e1 : L.length.toUInt64 + 1 = (L ++ [(7, tg K.X (i + 1), 0)]).length.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
  have hkl := hI.kl
  obtain ⟨q1, -, q3, q4⟩ := r06 s.r hI.rl L.length.toUInt64 (i.toUInt64 + 3)
  have hO := ops hX (i0 := i + 3) (fun j hj => IH j (by omega)) hI (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 3)) s.o _
    (L ++ [(7, tg K.X (i + 1), 0)]) (i + 3) (tg K.X (i + 2)).toNat (Nat.le_refl _) (by omega) qn q4 q1
    (by simp only [g15]; rw [q3]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk0 (by rw [kl0]; omega) (by have := hI.ol; omega) (by simp; omega)
  rw [qe, ← e1] at hO
  refine Reach.bind hO ?_
  rintro s2 ⟨c, i2, E, hc, hI2, ho2, hr2, hi2, hd2⟩
  refine Reach.step (live_of hI2 (by simp)) ?_
  obtain ⟨n2, c2, a2, -⟩ := top_item hI2
  have ht2 : s2.t = K.T := hI2.t
  by_cases hD' : ¬ tg K.X (i + 1) < bsize s2.t
  · rw [st_t7_bad s2 _ _ n2 c2 a2 hD']
    obtain ⟨p1, -, -⟩ := r6set s2.r hI2.rl L.length.toUInt64
    exact Reach.error (g16_err _ p1)
  have hD : tg K.X (i + 1) < bsize s2.t := Classical.not_not.mp hD'
  rw [st_t7 s2 _ _ n2 c2 a2 hD]
  obtain ⟨p1, p2, p3⟩ := r6set s2.r hI2.rl L.length.toUInt64
  by_cases hg' : ¬ (g14 (bsize s2.o) (bget s2.t (tg K.X (i + 1))) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ p1)
  rw [ite_eq_left (Classical.not_not.mp hg')]
  by_cases hbig : 2 ^ 24 ≤ (g83 s2.o (g13 1 (bsize s2.o) (bget s2.t (tg K.X (i + 1))))).length
  · exact Reach.toobig ⟨hbig, by have := hI2.ol; simp [g83, bpush]; omega⟩
  have hI3 := inv_mk hI2 (g15 s2.r 6 L.length.toUInt64) s2.k (g83 s2.o (g13 1 (bsize s2.o) (bget s2.t (tg K.X (i + 1))))) L
    (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]) (stk_pop hI2.stk) hI2.kl (by omega) (by omega)
  have hl2 : s2.o.length = s.o.length + c.length := by rw [ho2]; simp
  have jc : g14 (s.o.length + c.length).toUInt64 (bget K.T (tg K.X (i + 1))) = 1 := by
    rw [← ulen _ _ hl2, ← ht2]; simpa using Classical.not_not.mp hg'
  refine Reach.done ⟨c ++ [g13 1 (s.o.length + c.length).toUInt64 (bget K.T (tg K.X (i + 1)))], i2, E, ?_, hI3, ?_, ?_, by omega,
    fun hd => ?_⟩
  · exact .call ht hq (by rw [← ht2]; exact hD) (by simpa using hc) jc
  · simp only; rw [g83, bpush, ulen _ _ hl2, ho2, ht2]; simp
  · simp only [g15]; rw [p3 0 (by decide), hr2]
  · obtain ⟨e, r3⟩ := hd2 (by simp; omega)
    refine ⟨e, ?_⟩
    simp only [g15]; rw [p3 3 (by decide), r3]


theorem g33_lt (p : UInt64) : g33 p < 4 := by
  unfold g33
  repeat (first | split | decide)

theorem g86_01 (p : UInt64) : g86 p = 0 ∨ g86 p = 1 := by
  unfold g86; repeat (first | (split; exact .inr rfl) | split | exact .inl rfl)

/-- PRIM -/
theorem v_prim {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 9) :
    VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 9 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  by_cases hb' : ¬ g86 (tg K.X (i + 1)) = 1
  · rw [g36_prim_bad _ _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact (g86_01 _).resolve_right hb')]
    exact Reach.error (g16_err _ hl6)
  have hb : g86 (tg K.X (i + 1)) = 1 := Classical.not_not.mp hb'
  rw [g36_prim _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb), h0, h6, hv1]
  have hq : g33 (tg K.X (i + 1)) < 251 := by
    have := g33_lt (tg K.X (i + 1)); rw [UInt64.lt_iff_toNat_lt] at this ⊢; simp at this ⊢; omega
  obtain ⟨qn, qe⟩ := u_small _ hq
  have hLl := hI.Ll; simp at hLl
  have hol := hI.ol
  obtain ⟨sk0, kl0⟩ := stk_push s.k L 8 (tg K.X (i + 1)) 0 (stk_pop hI.stk) hI.kl (by omega)
  have e1 : L.length.toUInt64 + 1 = (L ++ [(8, tg K.X (i + 1), 0)]).length.toUInt64 := by
    simp [Nat.toUInt64, UInt64.ofNat_add]
  have hkl := hI.kl
  obtain ⟨q1, -, q3, q4⟩ := r06 s.r hI.rl L.length.toUInt64 (i.toUInt64 + 2)
  have hO := ops hX (i0 := i + 2) (fun j hj => IH j (by omega)) hI (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2))
    s.o _ (L ++ [(8, tg K.X (i + 1), 0)]) (i + 2) (g33 (tg K.X (i + 1))).toNat (Nat.le_refl _)
    (by omega) qn q4 q1 (by simp only [g15]; rw [q3]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk0 (by rw [kl0]; omega)
    (by simp; omega) (by simp; omega)
  rw [qe, ← e1] at hO
  refine Reach.bind hO ?_
  rintro s2 ⟨c, i2, E, hc, hI2, ho2, hr2, hi2, hd2⟩
  refine Reach.step (live_of hI2 (by simp)) ?_
  obtain ⟨n2, c2, a2, -⟩ := top_item hI2
  rw [st_t8 s2 _ _ n2 c2 a2]
  obtain ⟨p1, p2, p3⟩ := r6set s2.r hI2.rl L.length.toUInt64
  have hu : bget (g15 s2.r 6 L.length.toUInt64) 9 = K.u := by simp only [g15]; rw [p3 9 (by decide), hI2.r9]
  rw [hu]
  have e := pi_g32 (tg K.X (i + 1)) K.u s2.o
  simp only at e
  rw [e]
  have hFl : ∀ o : Buf, (g32 o (tg K.X (i + 1)) K.u).length ≤ o.length + 69 := fun o => by
    have := g32_len o (tg K.X (i + 1)) K.u; omega
  by_cases hbig : 2 ^ 24 ≤ (s2.o ++ em (fun o => g32 o (tg K.X (i + 1)) K.u) s2.o.length).length
  · exact Reach.toobig ⟨hbig, by have := hI2.ol; have := em_le (fun o => g32 o (tg K.X (i + 1)) K.u) s2.o.length 69 hFl; simp; omega⟩
  have hI3 := inv_mk hI2 (g15 s2.r 6 L.length.toUInt64) s2.k (s2.o ++ em (fun o => g32 o (tg K.X (i + 1)) K.u) s2.o.length) L
    (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]) (stk_pop hI2.stk) hI2.kl (by omega) (by omega)
  have hl2 : s2.o.length = s.o.length + c.length := by rw [ho2]; simp
  refine Reach.done ⟨c ++
      em (fun o => g32 o (tg K.X (i + 1)) K.u) (s.o.length + c.length),
    i2, E, ?_, hI3, ?_, ?_, by omega, fun hd => ?_⟩
  · exact .prim ht hb (by simpa using hc)
  · simp only; rw [hl2, ho2]; simp
  · simp only [g15]; rw [p3 0 (by decide), hr2]
  · obtain ⟨e, r3⟩ := hd2 (by simp; omega)
    refine ⟨e, ?_⟩
    simp only [g15]; rw [p3 3 (by decide), r3]


/-! ## tail mode (loop arms) -/

/-- g36's tag normalization and operator-range flag -/
def nt (c0 : UInt64) : UInt64 := if c0 < 7 then c0 else if c0 == 7 then 999 else if c0 < 12 then c0 - 1 else 999
def rngA (c b : UInt64) : UInt64 :=
  if c == 3 then (if b - 1 < 10 then g_1 else g_0) else if c == 4 then (if b - 1 < 4 then g_1 else g_0)
  else if c == 8 then g86 b else g_1

theorem nt_toNat (t : UInt64) : (nt t).toNat =
    if t.toNat < 7 then t.toNat else if t.toNat = 7 then 999 else if t.toNat < 12 then t.toNat - 1 else 999 := by
  unfold nt
  by_cases h1 : t < 7
  · have : t.toNat < 7 := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1, ite_eq_left this]
  · have : ¬ t.toNat < 7 := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right this]
    by_cases h2 : (t == 7) = true
    · have : t.toNat = 7 := by simp at h2; subst h2; rfl
      rw [ite_eq_left h2, ite_eq_left this]; rfl
    · have : ¬ t.toNat = 7 := fun h => h2 (by simp; exact UInt64.toNat.inj h)
      rw [ite_eq_right h2, ite_eq_right this]
      by_cases h3 : t < 12
      · have h3' : t.toNat < 12 := UInt64.lt_iff_toNat_lt.mp h3
        rw [ite_eq_left h3, ite_eq_left h3', UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
      · have : ¬ t.toNat < 12 := fun h => h3 (UInt64.lt_iff_toNat_lt.mpr h)
        rw [ite_eq_right h3, ite_eq_right this]; rfl

/-- the tags that g36 visits as values in tail mode -/
theorem nt_tail (t : UInt64) (h4 : t ≠ 4) (h5 : t ≠ 5) (h11 : t ≠ 11) : nt t ≠ 4 ∧ nt t ≠ 5 ∧ nt t ≠ 10 := by
  have e := nt_toNat t
  have n4 : t.toNat ≠ 4 := fun h => h4 (UInt64.toNat.inj (by rw [h]; rfl))
  have n5 : t.toNat ≠ 5 := fun h => h5 (UInt64.toNat.inj (by rw [h]; rfl))
  have n11 : t.toNat ≠ 11 := fun h => h11 (UInt64.toNat.inj (by rw [h]; rfl))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at e; simp at e; split at e <;> (try split at e) <;> (try split at e) <;> omega)

theorem g36_tval (x r o k : Buf) (hz : nt (bget x (bget r 0)) ≠ 4 ∧ nt (bget x (bget r 0)) ≠ 5 ∧ nt (bget x (bget r 0)) ≠ 10) :
    g36 x r o k 1 = (if rngA (nt (bget x (bget r 0))) (bget x (bget r 0 + 1)) == 0 then (g16 r, (o, k)) else
      (g15 r 6 (bget r 6 + 2), (o, g18 (g18 k (bget r 6) 9 0 0) (bget r 6 + 1) 1 0 0))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hi : i = bget r 0 := rfl
  have hn : n = bget r 6 := rfl
  have hc0 : c0 = bget x i := rfl
  have hc : c = nt c0 := rfl
  have hb : b = bget x (i + 1) := rfl
  have ha : a = rngA c b := rfl
  have hz' : z = (if c == 4 then g_1 else if c == 5 then g_1 else if c == 10 then g_1 else g_0) := rfl
  clear_value i n c0 c z b a
  subst hi hn hc0 hc hb ha hz'
  rw [ite_eq_right (show ¬ (nt (bget x (bget r 0)) == 4) = true by simpa using hz.1),
    ite_eq_right (show ¬ (nt (bget x (bget r 0)) == 5) = true by simpa using hz.2.1), ite_eq_right (show ¬ (nt (bget x (bget r 0)) == 5) = true by simpa using hz.2.1),
    ite_eq_right (show ¬ (nt (bget x (bget r 0)) == 10) = true by simpa using hz.2.2)]
  by_cases h : (rngA (nt (bget x (bget r 0))) (bget x (bget r 0 + 1)) == 0) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ ((g_0 == 1) = true) by decide), ite_eq_left (show ((1 : UInt64) == 1) = true by decide), ite_eq_left (show (g_0 == 0) = true by decide)]

theorem g36_tcont (x r o k : Buf) (hc : bget x (bget r 0) = 11) :
    g36 x r o k 1 = (g15 (g15 r 0 (bget r 0 + 1)) 6 (bget r 6 + 2), (o, g18 (g18 k (bget r 6) 10 0 0) (bget r 6 + 1) 1 0 0)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc' : c = 10 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc', g_1]
  have hz : (z == 0) = false := by simp [z, hc', g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc', g_0]), ite_eq_left (by decide), ite_eq_right (by simp [hz]), ite_eq_left (by simp [hc'])]

theorem g37_t9 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 9) :
    g37 x r o k t f = (if 65535 < bget (g15 r 6 (bget r 6 - 1)) 8 then (g16 (g15 r 6 (bget r 6 - 1)), (o, (k, f))) else
      (g15 (g15 r 6 (bget r 6 - 1)) 8 (bget (g15 r 6 (bget r 6 - 1)) 8 + 1), (g83 o 0,
        (k, g17 f (bget (g15 r 6 (bget r 6 - 1)) 8) (bsize o))))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

theorem g37_t10 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 10) :
    g37 x r o k t f =
      (if g14 (bsize (g26 256 (bget (g15 r 6 (bget r 6 - 1)) 1) 1 (bget (g15 r 6 (bget r 6 - 1)) 1 - 1) 8 o))
          (bget (g15 r 6 (bget r 6 - 1)) 3) == 1 then g15 r 6 (bget r 6 - 1) else g16 (g15 r 6 (bget r 6 - 1)),
        (g83 (g26 256 (bget (g15 r 6 (bget r 6 - 1)) 1) 1 (bget (g15 r 6 (bget r 6 - 1)) 1 - 1) 8 o)
          (g13 0 (bsize (g26 256 (bget (g15 r 6 (bget r 6 - 1)) 1) 1 (bget (g15 r 6 (bget r 6 - 1)) 1 - 1) 8 o))
            (bget (g15 r 6 (bget r 6 - 1)) 3)), (k, f))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [g19_eq]


theorem fx_push (f : Buf) (F : List UInt64) (v : UInt64) (hF : Fx f F) (hl : F.length ≤ 65535) (hf : f.length ≤ 65536) :
    Fx (g17 f F.length.toUInt64 v) (F ++ [v]) ∧ (g17 f F.length.toUInt64 v).length ≤ 65536 := by
  have hu : F.length.toUInt64.toNat = F.length := U64.toU_toNat _ (by omega)
  have hle : F.length.toUInt64.toNat ≤ f.length := by rw [hu]; exact hF.1
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [g17_len _ _ _ hle (by omega), hu]; simp; omega
  · rw [g17_get _ _ _ hle (by omega), hu]
    by_cases hjF : j = F.length
    · subst hjF; simp
    · rw [ite_eq_right hjF]; simp at hj
      rw [hF.2 j (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < F.length)]
  · rw [g17_len _ _ _ hle (by omega), hu]; omega

/-- rebuild Inv after an item that writes r[0], r[6], r[8], k, o and f -/
theorem inv_mk2 {K s L0 F} (hI : Inv K s L0 F) (r' k' o' f' : Buf) (L' : List Item) (F' : List UInt64)
    (hr : ∀ j : UInt64, j ≠ 0 → j ≠ 6 → j ≠ 8 → bget r' j = bget s.r j) (hrl : r'.length = 10)
    (h6 : bget r' 6 = L'.length.toUInt64) (hk : Stk k' L') (hkl : k'.length < 2 ^ 62) (hLl : L'.length < 2 ^ 60)
    (hfx : Fx f' F') (h8 : bget r' 8 = F'.length.toUInt64) (hfl : f'.length ≤ 65536)
    (ho : o'.length < 2 ^ 24) : Inv K ⟨s.x, r', o', k', s.t, f'⟩ L' F' where
  x := hI.x
  t := hI.t
  rl := hrl
  r1 := by rw [hr 1 (by decide) (by decide) (by decide)]; exact hI.r1
  r2 := by rw [hr 2 (by decide) (by decide) (by decide)]; exact hI.r2
  r7 := by rw [hr 7 (by decide) (by decide) (by decide)]; exact hI.r7
  r9 := by rw [hr 9 (by decide) (by decide) (by decide)]; exact hI.r9
  r4 := by rw [hr 4 (by decide) (by decide) (by decide)]; exact hI.r4
  r5 := by rw [hr 5 (by decide) (by decide) (by decide)]; exact hI.r5
  r6 := h6
  stk := hk
  kl := hkl
  Ll := hLl
  fx := hfx
  r8 := h8
  fl := hfl
  ol := ho

theorem st_t9 (s : GS) (n : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 9) :
    st s = if 65535 < bget (g15 s.r 6 n) 8 then ⟨s.x, g16 (g15 s.r 6 n), s.o, s.k, s.t, s.f⟩ else
      ⟨s.x, g15 (g15 s.r 6 n) 8 (bget (g15 s.r 6 n) 8 + 1), g83 s.o 0, s.k, s.t, g17 s.f (bget (g15 s.r 6 n) 8) (bsize s.o)⟩ := by
  unfold st; rw [g37_t9 _ _ _ _ _ _ hc, hn]
  by_cases h : 65535 < bget (g15 s.r 6 n) 8
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- the tail-visit postcondition -/
def TPost (K : Cx) (hd : Nat) (s0 : GS) (L : List Item) (F : List UInt64) (i : Nat) (s' : GS) : Prop :=
  ∃ c i' E, CT K hd L.length i s0.o.length c i' E ∧ Inv K s' L (F ++ E.map Nat.toUInt64) ∧ s'.o = s0.o ++ c ∧
    bget s'.r 0 = i'.toUInt64 ∧ (i < i' ∧ i' ≤ K.X.length + 3) ∧ bget s'.r 3 = bget s0.r 3

/-- tail visit at AST word i, loop head hd -/
def TS (K : Cx) (hd i : Nat) : Prop := i ≤ K.X.length + 3 → ∀ s L F, 1 ≤ L.length → Inv K s (L ++ [(1, 1, 0)]) F → bget s.r 0 = i.toUInt64 →
  bget s.r 3 = hd.toUInt64 → L.length + 1 + 300 * (K.X.length - i) + 300 < 2 ^ 60 → Reach s (TPost K hd s L F i)

/-- a value node in tail position: the value, then an exit placeholder recorded in f -/
theorem t_val {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i ≤ K.X.length + 3) (hV : VS K i)
    (h4 : tg K.X i ≠ 4) (h5 : tg K.X i ≠ 5) (h11 : tg K.X i ≠ 11) : TS K hd i := by
  intro hiX s L F hL1 hI hr0 hr3 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = tg K.X i := by rw [hI.x, tg_u _ _ (by omega)]
  rw [g36_tval _ _ _ _ (by rw [h0, hx]; exact nt_tail _ h4 h5 h11), h0, h6]
  by_cases ha : (rngA (nt (bget s.x i.toUInt64)) (bget s.x (i.toUInt64 + 1)) == 0) = true
  · rw [ite_eq_left ha]; exact Reach.error (g16_err _ hl6)
  rw [ite_eq_right ha]
  have hLl := hI.Ll; simp at hLl
  have q1 : L.length.toUInt64 + 1 = (L ++ [(9, 0, 0)]).length.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
  obtain ⟨sk0, kl0⟩ := stk_push_at s.k L _ 9 0 0 rfl (stk_pop hI.stk) hI.kl (by omega)
  obtain ⟨sk1, kl1⟩ := stk_push_at _ _ _ 1 0 0 q1 sk0 kl0 (by simp; omega)
  obtain ⟨p1, p2, p3⟩ := r6set (bset s.r 6 L.length.toUInt64) hl6 (L.length.toUInt64 + 2)
  have hI1 := inv_mk hI (g15 (bset s.r 6 L.length.toUInt64) 6 (L.length.toUInt64 + 2)) _ s.o (L ++ [(9, 0, 0), (1, 0, 0)])
    (fun j a b => by simp only [g15]; rw [p3 j b, rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)]) p1
    (by simp only [g15]; rw [p2]; simp [Nat.toUInt64, UInt64.ofNat_add]) (by simpa using sk1) kl1 (by simp; omega) hI.ol
  have hra : bget (g15 (bset s.r 6 L.length.toUInt64) 6 (L.length.toUInt64 + 2)) 0 = i.toUInt64 := by
    simp only [g15]; rw [p3 0 (by decide), h0]
  have hr31 : bget (g15 (bset s.r 6 L.length.toUInt64) 6 (L.length.toUInt64 + 2)) 3 = bget s.r 3 := by
    simp only [g15]; rw [p3 3 (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  refine Reach.bind (hV (by omega) _ (L ++ [(9, 0, 0)]) F (by simpa using hI1) hra (by simp; omega)) ?_
  rintro s2 ⟨c, i', E, hc, hI2, ho2, hr2, hi', hd2⟩
  obtain ⟨eE, r32⟩ := hd2 (by simp; omega)
  subst eE
  simp only [List.map_nil, List.append_nil] at hI2
  refine Reach.step (live_of hI2 (by simp)) ?_
  obtain ⟨n2, c2, -, -⟩ := top_item hI2
  rw [st_t9 s2 _ n2 c2]
  obtain ⟨w1, w2, w3⟩ := r6set s2.r hI2.rl L.length.toUInt64
  have hq : bget (g15 s2.r 6 L.length.toUInt64) 8 = F.length.toUInt64 := by simp only [g15]; rw [w3 8 (by decide), hI2.r8]
  rw [hq]
  have hfl := hI2.fx.1
  have hF : F.length ≤ 65536 := Nat.le_trans hfl hI2.fl
  by_cases hbigF : 65535 < F.length.toUInt64
  · rw [ite_eq_left hbigF]; exact Reach.error (g16_err _ w1)
  rw [ite_eq_right hbigF]
  have hF' : F.length ≤ 65535 := by
    have : ¬ (65535 : UInt64).toNat < F.length.toUInt64.toNat := fun h => hbigF (UInt64.lt_iff_toNat_lt.mpr h)
    rw [U64.toU_toNat _ (by omega)] at this; simp at this; omega
  by_cases hbig : 2 ^ 24 ≤ (g83 s2.o 0).length
  · exact Reach.toobig ⟨hbig, by have := hI2.ol; simp [g83, bpush]; omega⟩
  obtain ⟨fx3, fl3⟩ := fx_push s2.f F (bsize s2.o) hI2.fx hF' hI2.fl
  have hr8 := rset2 _ hI2.rl 6 8 L.length.toUInt64 (F.length.toUInt64 + 1) (by decide) (by decide)
  have hI3 := inv_mk2 hI2 (g15 (g15 s2.r 6 L.length.toUInt64) 8 (F.length.toUInt64 + 1)) s2.k (g83 s2.o 0)
    (g17 s2.f F.length.toUInt64 (bsize s2.o)) L (F ++ [bsize s2.o])
    (fun j a b c => by simp only [g15]; rw [hr8, ite_eq_right (Ne.symm c), ite_eq_right (Ne.symm b)])
    (len2 _ hI2.rl _ _ _ _) (by simp only [g15]; rw [hr8, ite_eq_right (by decide), ite_eq_left rfl])
    (stk_pop hI2.stk) hI2.kl (by omega) fx3 (by simp only [g15]; rw [hr8, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) fl3
    (by omega)
  have hl2 : s2.o.length = s.o.length + c.length := by rw [ho2]; simp
  refine Reach.done ⟨c ++ [0], i', [s.o.length + c.length], ?_, ?_, ?_, ?_, by omega, ?_⟩
  · exact .val h4 h5 h11 (by simpa using hc)
  · have : bsize s2.o = (s.o.length + c.length).toUInt64 := ulen _ _ hl2
    simp only [List.map_cons, List.map_nil]; rw [← this]; exact hI3
  · simp only; rw [g83, bpush, ho2]; simp
  · simp only [g15]; rw [hr8, ite_eq_right (by decide), ite_eq_right (by decide), hr2]
  · simp only [g15]; rw [hr8, ite_eq_right (by decide), ite_eq_right (by decide), r32, hr31]


theorem st_t10 (s : GS) (n : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 10) :
    st s = ⟨s.x, if g14 (bsize (g26 256 (bget (g15 s.r 6 n) 1) 1 (bget (g15 s.r 6 n) 1 - 1) 8 s.o)) (bget (g15 s.r 6 n) 3) == 1
        then g15 s.r 6 n else g16 (g15 s.r 6 n),
      g83 (g26 256 (bget (g15 s.r 6 n) 1) 1 (bget (g15 s.r 6 n) 1 - 1) 8 s.o)
        (g13 0 (bsize (g26 256 (bget (g15 s.r 6 n) 1) 1 (bget (g15 s.r 6 n) 1 - 1) 8 s.o)) (bget (g15 s.r 6 n) 3)),
      s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t10 _ _ _ _ _ _ hc, hn]

/-- CONTINUE (tail mode): the new state, stored into slots 1…p−1, then the jump to the loop head -/
theorem t_cont {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j) (ht : tg K.X i = 11) :
    TS K hd i := by
  intro hiX s L F hL1 hI hr0 hr3 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 11 := by rw [hI.x, tg_u _ _ (by omega), ht]
  rw [g36_tcont _ _ _ _ (by rw [h0]; exact hx), h0, h6]
  have hLl := hI.Ll; simp at hLl
  have q1 : L.length.toUInt64 + 1 = (L ++ [(10, 0, 0)]).length.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
  obtain ⟨sk0, kl0⟩ := stk_push_at s.k L _ 10 0 0 rfl (stk_pop hI.stk) hI.kl (by omega)
  obtain ⟨sk1, kl1⟩ := stk_push_at _ _ _ 1 0 0 q1 sk0 kl0 (by simp; omega)
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 1) (L.length.toUInt64 + 2) (by decide) (by decide)
  have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 1)) 6 (L.length.toUInt64 + 2)) _ s.o
    (L ++ [(10, 0, 0), (1, 0, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) (by simpa using sk1) kl1
    (by simp; omega) hI.ol
  have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 1)) 6 (L.length.toUInt64 + 2)) 0 = (i + 1).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have hr31 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 1)) 6 (L.length.toUInt64 + 2)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  refine Reach.bind (IH (i + 1) (by omega) (by omega) _ (L ++ [(10, 0, 0)]) F (by simpa using hI1) hra (by simp; omega)) ?_
  rintro s2 ⟨c, i', E, hc, hI2, ho2, hr2, hi', hd2⟩
  obtain ⟨eE, r32⟩ := hd2 (by simp; omega)
  subst eE
  simp only [List.map_nil, List.append_nil] at hI2
  refine Reach.step (live_of hI2 (by simp)) ?_
  obtain ⟨n2, c2, -, -⟩ := top_item hI2
  rw [st_t10 s2 _ n2 c2]
  obtain ⟨w1, w2, w3⟩ := r6set s2.r hI2.rl L.length.toUInt64
  have hp : bget (g15 s2.r 6 L.length.toUInt64) 1 = K.p := by simp only [g15]; rw [w3 1 (by decide), hI2.r1]
  have hh : bget (g15 s2.r 6 L.length.toUInt64) 3 = hd.toUInt64 := by
    simp only [g15]; rw [w3 3 (by decide), r32, hr31, hr3]
  rw [hp, hh]
  have e := pi_g26 256 K.p 1 (K.p - 1) 8 s2.o
  rw [e]
  have hl2 : s2.o.length = s.o.length + c.length := by rw [ho2]; simp
  have hb : bsize (s2.o ++ em (g26 256 K.p 1 (K.p - 1) 8) s2.o.length) =
      (s.o.length + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length)).length).toUInt64 :=
    ulen _ _ (by simp [hl2])
  rw [hb]
  by_cases hg' : ¬ (g14 (s.o.length + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length)).length).toUInt64
      hd.toUInt64 == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg')]
  by_cases hbig : 2 ^ 24 ≤ (g83 (s2.o ++ em (g26 256 K.p 1 (K.p - 1) 8) s2.o.length)
      (g13 0 (s.o.length + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length)).length).toUInt64 hd.toUInt64)).length
  · exact Reach.toobig ⟨hbig, by have := hI2.ol; have := em_le (g26 256 K.p 1 (K.p - 1) 8) s2.o.length 768 (fun o => by have := g26_len 256 K.p 1 (K.p - 1) 8 o; omega); simp [g83, bpush]; omega⟩
  have hI3 := inv_mk hI2 (g15 s2.r 6 L.length.toUInt64) s2.k (g83 (s2.o ++ em (g26 256 K.p 1 (K.p - 1) 8) s2.o.length)
      (g13 0 (s.o.length + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length)).length).toUInt64 hd.toUInt64))
    L (fun j a b => w3 j b) w1 (by simp only [g15]; rw [w2])
    (stk_pop hI2.stk) hI2.kl (by omega) (by omega)
  refine Reach.done ⟨c ++ em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length) ++
    [jw 0 (s.o.length + c.length + (em (g26 256 K.p 1 (K.p - 1) 8) (s.o.length + c.length)).length) hd], i', [], ?_, ?_, ?_, ?_,
    by omega, ?_⟩
  · exact .cont ht (by simpa using hc) (by unfold JOk; simpa using Classical.not_not.mp hg')
  · simpa using hI3
  · simp only; rw [g83, bpush, hl2, ho2]; simp [jw]
  · simp only [g15]; rw [w3 0 (by decide), hr2]
  · simp only [g15]; rw [w3 3 (by decide), r32, hr31]


theorem g36_tif (x r o k : Buf) (hc : bget x (bget r 0) = 4) (hb : bget x (bget r 0 + 1) - 1 < 4)
    (hg : g57 x (bget r 0) ≠ 1) :
    g36 x r o k 1 = (g15 (g15 r 0 (bget r 0 + 2)) 6 (bget r 6 + 7),
      (o, g18 (g18 (g18 (g18 (g18 (g18 (g18 k (bget r 6) 5 0 0) (bget r 6 + 1) 1 1 0) (bget r 6 + 2) 4 0 0) (bget r 6 + 3) 1 1 0)
        (bget r 6 + 4) 3 (bget x (bget r 0 + 1)) 0) (bget r 6 + 5) 13 16 0) (bget r 6 + 6) 1 0 0)) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 4 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb, g_1]
  have hz : (z == 0) = false := by simp [z, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_left (by decide), ite_eq_right (by simp [hz]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc]),
    ite_eq_right (by simp [i, hg])]

/-- A2': the signed IF (g57 = 1) in tail mode is g58 -/
theorem g36_tsif (x r o k : Buf) (hc : bget x (bget r 0) = 4) (hb : bget x (bget r 0 + 1) - 1 < 4)
    (hg : g57 x (bget r 0) = 1) : g36 x r o k 1 = g58 x r o k 1 := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 4 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, b, i, hb, g_1]
  have hz : (z == 0) = false := by simp [z, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_left (by decide), ite_eq_right (by simp [hz]), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc]),
    ite_eq_left (by simp [i, hg])]

theorem t_if {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j)
    (IHT : ∀ j, i < j → TS K hd j) (ht : tg K.X i = 4) (hg : g57 K.X i.toUInt64 ≠ 1) : TS K hd i := by
  intro hiX s L F hL1 hI hr0 hhd hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 4 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  by_cases hb' : ¬ tg K.X (i + 1) - 1 < 4
  · rw [g36_if_bad _ _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb')]
    exact Reach.error (g16_err _ hl6)
  have hb : tg K.X (i + 1) - 1 < 4 := Classical.not_not.mp hb'
  rw [g36_tif _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1]; exact hb) (by rw [h0, hI.x]; exact hg), h0, h6, hv1]
  dsimp only
  have hLl := hI.Ll; simp at hLl
  obtain ⟨sk1, kl1⟩ := stk_push7 s.k L (5, 0, 0) (1, 1, 0) (4, 0, 0) (1, 1, 0) (3, (tg K.X (i + 1)), 0) (13, 16, 0) (1, 0, 0)
    (stk_pop hI.stk) hI.kl (by omega)
  simp only at sk1 kl1
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 2) (L.length.toUInt64 + 7) (by decide) (by decide)
  have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) _ s.o
    (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0), (3, (tg K.X (i + 1)), 0), (13, 16, 0), (1, 0, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) hI.ol
  have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) 0 = (i + 2).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have hr3_1 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 2)) 6 (L.length.toUInt64 + 7)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  -- operand a
  refine Reach.bind (IH (i + 2) (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0), (3, (tg K.X (i + 1)), 0), (13, 16, 0)]) F
    (by simpa using hI1) hra (by simp; omega)) ?_
  rintro s2 ⟨ca, i1, Ea, hca, hI2, ho2, hr2, hi1, hd2⟩
  obtain ⟨ea, r3a⟩ := hd2 (by simp)
  subst ea
  -- operand b
  refine Reach.bind (v_right hX 16 (IH i1 (by omega)) (by omega) s2 (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0), (3, (tg K.X (i + 1)), 0)]) F
    (by simpa using hI2) hr2 (by simp; omega)) ?_
  rintro s3 ⟨cb, i2, Eb, hcb, hI3, ho3, hr3, hi2, hd3⟩
  obtain ⟨eb, r3b⟩ := hd3 (by simp)
  subst eb
  simp only [List.map_nil, List.append_nil] at hI3
  -- compare item
  have hI3' : Inv K s3 ((L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0)]) ++ [(3, (tg K.X (i + 1)), 0)]) F := by simpa using hI3
  refine Reach.step (live_of hI3' (by simp)) ?_
  obtain ⟨n3, c3, a3, -⟩ := top_item hI3'
  simp only [List.length_append, List.length_cons, List.length_nil] at n3
  have hidx : ((L.length + 4).toUInt64 - 2) * 3 + 1 = (3 * (L.length + 2) + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst : st s3 = ⟨s3.x, g15 s3.r 6 (L.length + 4).toUInt64, g83 (g83 s3.o
      (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0,
      bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1), s3.t, s3.f⟩ := by
    unfold st; rw [g37_t3 _ _ _ _ _ _ c3, a3, n3, hidx]
  rw [hst]
  have ho3' : s3.o = s.o ++ ca ++ cb := by rw [ho3, ho2]
  by_cases hbig : 2 ^ 24 ≤ (g83 (g83 s3.o (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0).length
  · exact Reach.toobig ⟨hbig, by have := hI3.ol; simp [g83, bpush]; omega⟩
  obtain ⟨q1, q2, q3⟩ := r6set s3.r hI3.rl (L.length + 4).toUInt64
  have sk4 : Stk (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
      (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)]) := by
    have hp := stk_pop hI3'.stk
    have := stk_set hp (L.length + 2) (4, 0, 0) (by simp) (bsize s3.o + 1)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0)]).set (L.length + 2) ((4 : UInt64), bsize s3.o + 1, (0 : UInt64)) =
        L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI4 := inv_mk hI3' (g15 s3.r 6 (L.length + 4).toUInt64) (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
    (g83 (g83 s3.o (if (tg K.X (i + 1)) == 1 then g4 0 5 6 8 else if (tg K.X (i + 1)) == 3 then g4 4 5 6 8 else if (tg K.X (i + 1)) == 4 then g4 6 6 5 8 else g4 6 5 6 8)) 0)
    (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)])
    (fun j a b => q3 j b) q1 (by simp only [g15]; rw [q2]; simp) sk4 (by rw [BufL.length_bset]; exact hI3.kl) (by simp; omega) (by omega)
  have hr4 : bget (g15 s3.r 6 (L.length + 4).toUInt64) 0 = i2.toUInt64 := by simp only [g15]; rw [q3 0 (by decide), hr3]
  -- then branch
  refine Reach.bind (IHT i2 (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0)]) F (by simp)
    (by simpa using hI4) hr4 (by simp only [g15]; rw [q3 3 (by decide), r3b, r3a, hr3_1, hhd]) (by simp; omega)) ?_
  rintro s5 ⟨ct, i3, Et, hct, hI5, ho5, hr5, hi3, r3t⟩
  -- item 4: patch the compare's jump to here + 1, leave the end placeholder
  have hI5' : Inv K s5 ((L ++ [(5, 0, 0), (1, 1, 0)]) ++ [(4, bsize s3.o + 1, 0)]) (F ++ Et.map Nat.toUInt64) := by simpa using hI5
  refine Reach.step (live_of hI5' (by simp)) ?_
  obtain ⟨n5, c5, a5, -⟩ := top_item hI5'
  simp only [List.length_append, List.length_cons, List.length_nil] at n5
  have hidx5 : ((L.length + 2).toUInt64 - 2) * 3 + 1 = (3 * L.length + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst5 : st s5 = ⟨s5.x, if g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1 then g15 s5.r 6 (L.length + 2).toUInt64
      else g16 (g15 s5.r 6 (L.length + 2).toUInt64),
      bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))),
      bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o), s5.t, s5.f⟩ := by
    rw [st_t4 s5 _ _ n5 c5 a5, hidx5]
  rw [hst5]
  obtain ⟨p1, p2, p3⟩ := r6set s5.r hI5.rl (L.length + 2).toUInt64
  by_cases hg' : ¬ (g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ p1)
  have hg1 := Classical.not_not.mp hg'
  rw [ite_eq_left hg1]
  -- the code so far
  have hA : s5.o = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++ 0 :: ct := by
    rw [ho5, ho3', ifHd, ifHdM_C]; simp [g83, bpush, List.append_assoc]
  have hl3 : s3.o.length = s.o.length + ca.length + cb.length := by rw [ho3']; simp [Nat.add_assoc]
  have hol3 := hI3.ol
  have hpj : bsize s3.o + 1 = (s.o.length + ca.length + cb.length + 1).toUInt64 := by
    rw [ulen _ _ hl3]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have j1 : JOk (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHd]; omega
    unfold JOk; rw [← hpj, ← ulen _ _ hl5]; simpa using hg1
  have hP : (bsize s3.o + 1).toNat = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))).length := by
    rw [hpj, U64.toU_toNat _ (by omega)]; simp [ifHd]; omega
  have ho6 : bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))) =
      (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHd]; omega
    rw [ulen _ _ hl5, show g83 s5.o 0 = (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++ 0 :: (ct ++ [0]) by rw [g83, bpush, hA]; simp,
      bset_mid _ _ _ _ _ hP, jw, ← hpj]
  rw [ho6]
  by_cases hbig6 : 2 ^ 24 ≤ ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length
  · exact Reach.toobig ⟨hbig6, by have := hI5.ol; rw [hA] at this; simp [ifHd] at this ⊢; omega⟩
  have sk6 : Stk (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o)) (L ++ [(5, bsize s5.o, 0), (1, 1, 0)]) := by
    have hp := stk_pop hI5'.stk
    have := stk_set hp L.length (5, 0, 0) (by simp) (bsize s5.o)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 1, 0)]).set L.length ((5 : UInt64), bsize s5.o, (0 : UInt64)) =
        L ++ [(5, bsize s5.o, 0), (1, 1, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI6 := inv_mk hI5' (g15 s5.r 6 (L.length + 2).toUInt64) (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o))
    ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]))
    (L ++ [(5, bsize s5.o, 0), (1, 1, 0)]) (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]; simp) sk6
    (by rw [BufL.length_bset]; exact hI5.kl) (by simp; omega) (by omega)
  have hr6 : bget (g15 s5.r 6 (L.length + 2).toUInt64) 0 = i3.toUInt64 := by simp only [g15]; rw [p3 0 (by decide), hr5]
  -- else branch
  refine Reach.bind (IHT i3 (by omega) (by omega) _ (L ++ [(5, bsize s5.o, 0)]) (F ++ Et.map Nat.toUInt64) (by simp) (by simpa using hI6) hr6
    (by simp only [g15]; rw [p3 3 (by decide), r3t]; simp only [g15]; rw [q3 3 (by decide), r3b, r3a, hr3_1, hhd])
    (by simp; omega)) ?_
  rintro s7 ⟨ce, i4, Ee, hce, hI7, ho7, hr7, hi4, r3e⟩
  -- item 5: patch the end placeholder
  have hI7' : Inv K s7 (L ++ [(5, bsize s5.o, 0)]) (F ++ Et.map Nat.toUInt64 ++ Ee.map Nat.toUInt64) := hI7
  refine Reach.step (live_of hI7' (by simp)) ?_
  obtain ⟨n7, c7, a7, -⟩ := top_item hI7'
  have hst7 : st s7 = ⟨s7.x, if g14 (bsize s5.o) (bsize s7.o) == 1 then g15 s7.r 6 L.length.toUInt64
      else g16 (g15 s7.r 6 L.length.toUInt64), bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)), s7.k, s7.t, s7.f⟩ := by
    rw [st_t5 s7 _ _ n7 c7 a7]
  rw [hst7]
  obtain ⟨w1, w2, w3⟩ := r6set s7.r hI7.rl L.length.toUInt64
  by_cases hg7 : ¬ (g14 (bsize s5.o) (bsize s7.o) == 1) = true
  · rw [ite_eq_right hg7]; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg7)]
  have e1 : bsize s5.o = (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64 :=
    ulen _ _ (by rw [hA]; simp [ifHd]; omega)
  have e2 : bsize s7.o = (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length).toUInt64 :=
    ulen _ _ (by rw [ho7]; simp [ifHd]; omega)
  have j2 : JOk (s.o.length + ca.length + cb.length + 2 + ct.length)
      (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length) := by
    unfold JOk; rw [← e1, ← e2]; simpa using Classical.not_not.mp hg7
  have hQ : (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64.toNat = ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct).length := by
    have hl : s5.o.length < 2 ^ 24 := hI5.ol
    have : s5.o.length = s.o.length + ca.length + cb.length + 2 + ct.length := by rw [hA]; simp [ifHd]; omega
    rw [U64.toU_toNat _ (by omega)]; simp [ifHd]; omega
  have ho8 : bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)) = s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce) := by
    rw [e1, e2, ho7, show ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])) ++ ce =
        ((s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1))) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct) ++ 0 :: ce by simp]
    rw [bset_mid _ _ _ _ _ hQ]
    simp only [jw, List.append_assoc, List.cons_append, List.nil_append]
  rw [ho8]
  by_cases hbig8 : 2 ^ 24 ≤ (s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)).length
  · exact Reach.toobig ⟨hbig8, by have := hI7.ol; rw [ho7] at this; simp [ifHd] at this ⊢; omega⟩
  have hI8 := inv_mk hI7' (g15 s7.r 6 L.length.toUInt64) s7.k
    (s.o ++ (ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)) L (fun j a b => w3 j b) w1
    (by simp only [g15]; rw [w2]) (stk_pop hI7'.stk) hI7.kl (by omega) (by omega)
  refine Reach.done ⟨_, i4, [] ++ [] ++ Et ++ Ee, ?_, ?_, rfl, ?_, by omega, ?_⟩
  · have hca' : CG K (L.length + 6) (i + 2) s.o.length ca i1 [] := by simpa using hca
    have hcb' : CR K (L.length + 5) i1 (s.o.length + ca.length) 16 cb i2 [] := by
      have : s2.o.length = s.o.length + ca.length := by rw [ho2]; simp
      simpa [this] using hcb
    have hct' : CT K hd (L.length + 3) i2 (s.o.length + ca.length + cb.length + 2) ct i3 Et := by
      have : (g83 (g83 s3.o (if (tg K.X (i + 1) == 1) = true then g4 0 5 6 8 else if (tg K.X (i + 1) == 3) = true then g4 4 5 6 8 else if (tg K.X (i + 1) == 4) = true then g4 6 6 5 8 else g4 6 5 6 8)) 0).length =
          s.o.length + ca.length + cb.length + 2 := by rw [g83, bpush, g83, bpush, List.length_append, List.length_append, ho3']; simp; omega
      simp only at hct; rw [this] at hct; simpa using hct
    have hce' : CT K hd (L.length + 1) i3 (s.o.length + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee := by
      have : (s.o ++ ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length =
          s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by simp [ifHd]; omega
      simp only at hce; rw [this] at hce; simpa using hce
    exact .ite ht hb (fun h => hg (g57_of_spat K.X i (by omega) h)) hca' hcb' hct' hce' j1 j2
  · simpa using hI8
  · simp only [g15]; rw [w3 0 (by decide), hr7]
  · simp only [g15]
    rw [w3 3 (by decide), r3e]; simp only [g15]
    rw [p3 3 (by decide), r3t]; simp only [g15]
    rw [q3 3 (by decide), r3b, r3a, hr3_1]


/-- A2': the signed IF (tail mode) -/
theorem t_sif {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length)
    (IHT : ∀ j, i < j → TS K hd j) (ht : tg K.X i = 4) (hg : g57 K.X i.toUInt64 = 1) : TS K hd i := by
  have hsp := spat_of K.X i (by omega) hg
  have sp1 := hsp.1
  have sp15 := hsp.2.2.2.2.2.2.2.2.2.2.2.2
  have hi15 : i + 15 < K.X.length := tg_lt _ _ (by rw [sp15]; decide)
  intro hiX s L F hL1 hI hr0 hhd hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = 4 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv5 : bget s.x (i.toUInt64 + 5) = tg K.X (i + 5) := by rw [hI.x]; exact tg_u1 _ i 5 (by omega)
  have hv12 : bget s.x (i.toUInt64 + 12) = tg K.X (i + 12) := by rw [hI.x]; exact tg_u1 _ i 12 (by omega)
  have h1 : bget (bset s.r 6 L.length.toUInt64) 1 = K.p := by
    rw [rget _ hI.rl 6 1 _ (by decide), ite_eq_right (by decide), hI.r1]
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  rw [g36_tsif _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hv1, sp1]; decide) (by rw [h0, hI.x]; exact hg), g58_eq, h0, h6,
    hv5, hv12, h1, g43_ok _ _ _ _ h7, g43_ok _ _ _ _ h7]
  by_cases hsan : ¬ SlotOk K (tg K.X (i + 5)) 1
  · have hsa' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 5) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 5) + 1) := hsan
    rw [ite_eq_right hsa']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)
  have hsa : SlotOk K (tg K.X (i + 5)) 1 := Classical.not_not.mp hsan
  have hsa' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 5) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 5) + 1 := hsa
  rw [ite_eq_left hsa']
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  by_cases hsbn : ¬ SlotOk K (tg K.X (i + 12)) 1
  · have hsb' : ¬ ((1 : UInt64) ≠ 0 ∧ tg K.X (i + 12) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 12) + 1) := hsbn
    rw [ite_eq_right hsb']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)
  have hsb : SlotOk K (tg K.X (i + 12)) 1 := Classical.not_not.mp hsbn
  have hsb' : (1 : UInt64) ≠ 0 ∧ tg K.X (i + 12) < 251 ∧ (1 : UInt64) < 251 ∧ ¬K.ns < tg K.X (i + 12) + 1 := hsb
  rw [ite_eq_left hsb']
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  rw [pi_g25 256 K.p (tg K.X (i + 5)) 1 s.o, sB_eq K.p (tg K.X (i + 12)), List.length_append]
  generalize hca : em (g25 256 K.p (tg K.X (i + 5)) 1) s.o.length = ca
  generalize hcb : em (sB K.p (tg K.X (i + 12))) (s.o.length + ca.length) = cb
  have hca5 : ca.length ≤ 1280 := by
    rw [← hca]; exact em_le _ _ 1280 (fun o => by have := g25_len 256 K.p (tg K.X (i + 5)) 1 o; omega)
  have hcb5 : cb.length ≤ 3 := by
    rw [← hcb]; exact em_le _ _ 3 (fun o => by simp [sB, g83, bpush])
  by_cases hbig : 2 ^ 24 ≤ (s.o ++ ca ++ cb).length
  · exact Reach.toobig ⟨hbig, by have := hI.ol; simp; omega⟩
  have hLl := hI.Ll; simp at hLl
  obtain ⟨sk1, kl1⟩ := stk_push5 s.k L (5, 0, 0) (1, 1, 0) (4, 0, 0) (1, 1, 0) (3, 3, 0) (stk_pop hI.stk) hI.kl (by omega)
  simp only at sk1 kl1
  have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 16) (L.length.toUInt64 + 5) (by decide) (by decide)
  have hI3 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) _
    (s.o ++ ca ++ cb) (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0), (3, 3, 0)])
    (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
    (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
    (by simp; omega) (by omega)
  have hr3 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) 0 =
      (i + 16).toUInt64 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have hr3_1 : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5)) 3 = bget s.r 3 := by
    simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  generalize hs3 : (⟨s.x, g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 16)) 6 (L.length.toUInt64 + 5),
    s.o ++ ca ++ cb, g18 (g18 (g18 (g18 (g18 s.k L.length.toUInt64 5 0 0) (L.length.toUInt64 + 1) 1 1 0)
      (L.length.toUInt64 + 2) 4 0 0) (L.length.toUInt64 + 3) 1 1 0) (L.length.toUInt64 + 4) 3 3 0, s.t, s.f⟩ : GS) = s3 at hI3
  have hr3s : bget s3.r 0 = (i + 16).toUInt64 := by rw [← hs3]; exact hr3
  have hr3_1s : bget s3.r 3 = bget s.r 3 := by rw [← hs3]; exact hr3_1
  show Reach s3 _
  -- compare item
  have hI3' : Inv K s3 ((L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0)]) ++ [(3, 3, 0)]) F := by simpa using hI3
  refine Reach.step (live_of hI3' (by simp)) ?_
  obtain ⟨n3, c3, a3, -⟩ := top_item hI3'
  simp only [List.length_append, List.length_cons, List.length_nil] at n3
  have hidx : ((L.length + 4).toUInt64 - 2) * 3 + 1 = (3 * (L.length + 2) + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst : st s3 = ⟨s3.x, g15 s3.r 6 (L.length + 4).toUInt64, g83 (g83 s3.o
      (g4 4 5 6 8)) 0,
      bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1), s3.t, s3.f⟩ := by
    unfold st; rw [g37_t3 _ _ _ _ _ _ c3, a3, n3, hidx]; rfl
  rw [hst]
  have ho3' : s3.o = s.o ++ ca ++ cb := by rw [← hs3]
  by_cases hbig : 2 ^ 24 ≤ (g83 (g83 s3.o (g4 4 5 6 8)) 0).length
  · exact Reach.toobig ⟨hbig, by have := hI3.ol; simp [g83, bpush]; omega⟩
  obtain ⟨q1, q2, q3⟩ := r6set s3.r hI3.rl (L.length + 4).toUInt64
  have sk4 : Stk (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
      (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)]) := by
    have hp := stk_pop hI3'.stk
    have := stk_set hp (L.length + 2) (4, 0, 0) (by simp) (bsize s3.o + 1)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 1, 0), (4, 0, 0), (1, 1, 0)]).set (L.length + 2) ((4 : UInt64), bsize s3.o + 1, (0 : UInt64)) =
        L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI4 := inv_mk hI3' (g15 s3.r 6 (L.length + 4).toUInt64) (bset s3.k ((3 * (L.length + 2) + 1).toUInt64) (bsize s3.o + 1))
    (g83 (g83 s3.o (g4 4 5 6 8)) 0)
    (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0), (1, 1, 0)])
    (fun j a b => q3 j b) q1 (by simp only [g15]; rw [q2]; simp) sk4 (by rw [BufL.length_bset]; exact hI3.kl) (by simp; omega) (by omega)
  have hr4 : bget (g15 s3.r 6 (L.length + 4).toUInt64) 0 = (i + 16).toUInt64 := by simp only [g15]; rw [q3 0 (by decide), hr3s]
  -- then branch
  refine Reach.bind (IHT (i + 16) (by omega) (by omega) _ (L ++ [(5, 0, 0), (1, 1, 0), (4, bsize s3.o + 1, 0)]) F (by simp)
    (by simpa using hI4) hr4 (by simp only [g15]; rw [q3 3 (by decide), hr3_1s, hhd]) (by simp; omega)) ?_
  rintro s5 ⟨ct, i3, Et, hct, hI5, ho5, hr5, hi3, r3t⟩
  -- item 4: patch the compare's jump to here + 1, leave the end placeholder
  have hI5' : Inv K s5 ((L ++ [(5, 0, 0), (1, 1, 0)]) ++ [(4, bsize s3.o + 1, 0)]) (F ++ Et.map Nat.toUInt64) := by simpa using hI5
  refine Reach.step (live_of hI5' (by simp)) ?_
  obtain ⟨n5, c5, a5, -⟩ := top_item hI5'
  simp only [List.length_append, List.length_cons, List.length_nil] at n5
  have hidx5 : ((L.length + 2).toUInt64 - 2) * 3 + 1 = (3 * L.length + 1).toUInt64 := by
    apply UInt64.toNat.inj; simp [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add]; omega
  have hst5 : st s5 = ⟨s5.x, if g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1 then g15 s5.r 6 (L.length + 2).toUInt64
      else g16 (g15 s5.r 6 (L.length + 2).toUInt64),
      bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))),
      bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o), s5.t, s5.f⟩ := by
    rw [st_t4 s5 _ _ n5 c5 a5, hidx5]
  rw [hst5]
  obtain ⟨p1, p2, p3⟩ := r6set s5.r hI5.rl (L.length + 2).toUInt64
  by_cases hg' : ¬ (g14 (bsize s3.o + 1) (bsize (g83 s5.o 0)) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ p1)
  have hg1 := Classical.not_not.mp hg'
  rw [ite_eq_left hg1]
  -- the code so far
  have hA : s5.o = (s.o ++ ca ++ cb ++ ifHdS) ++ 0 :: ct := by
    rw [ho5, ho3', ifHdS_C]; simp [g83, bpush, List.append_assoc]
  have hl3 : s3.o.length = s.o.length + ca.length + cb.length := by rw [ho3']; simp [Nat.add_assoc]
  have hol3 := hI3.ol
  have hpj : bsize s3.o + 1 = (s.o.length + ca.length + cb.length + 1).toUInt64 := by
    rw [ulen _ _ hl3]; simp [Nat.toUInt64, UInt64.ofNat_add]
  have j1 : JOk (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHdS]; omega
    unfold JOk; rw [← hpj, ← ulen _ _ hl5]; simpa using hg1
  have hP : (bsize s3.o + 1).toNat = (s.o ++ ca ++ cb ++ ifHdS).length := by
    rw [hpj, U64.toU_toNat _ (by omega)]; simp [ifHdS]; omega
  have ho6 : bset (g83 s5.o 0) (bsize s3.o + 1) (g13 0 (bsize s3.o + 1) (bsize (g83 s5.o 0))) =
      (s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]) := by
    have hl5 : (g83 s5.o 0).length = s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by
      rw [g83, bpush, hA]; simp [ifHdS]; omega
    rw [ulen _ _ hl5, show g83 s5.o 0 = (s.o ++ ca ++ cb ++ ifHdS) ++ 0 :: (ct ++ [0]) by rw [g83, bpush, hA]; simp,
      bset_mid _ _ _ _ _ hP, jw, ← hpj]
  rw [ho6]
  by_cases hbig6 : 2 ^ 24 ≤ ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length
  · exact Reach.toobig ⟨hbig6, by have := hI5.ol; rw [hA] at this; simp [ifHdS] at this ⊢; omega⟩
  have sk6 : Stk (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o)) (L ++ [(5, bsize s5.o, 0), (1, 1, 0)]) := by
    have hp := stk_pop hI5'.stk
    have := stk_set hp L.length (5, 0, 0) (by simp) (bsize s5.o)
    simp only [bset]
    rw [U64.toU_toNat _ (by omega)]
    have e : (L ++ [(5, 0, 0), (1, 1, 0)]).set L.length ((5 : UInt64), bsize s5.o, (0 : UInt64)) =
        L ++ [(5, bsize s5.o, 0), (1, 1, 0)] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [← e]; simpa using this
  have hI6 := inv_mk hI5' (g15 s5.r 6 (L.length + 2).toUInt64) (bset s5.k (3 * L.length + 1).toUInt64 (bsize s5.o))
    ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0]))
    (L ++ [(5, bsize s5.o, 0), (1, 1, 0)]) (fun j a b => p3 j b) p1 (by simp only [g15]; rw [p2]; simp) sk6
    (by rw [BufL.length_bset]; exact hI5.kl) (by simp; omega) (by omega)
  have hr6 : bget (g15 s5.r 6 (L.length + 2).toUInt64) 0 = i3.toUInt64 := by simp only [g15]; rw [p3 0 (by decide), hr5]
  -- else branch
  refine Reach.bind (IHT i3 (by omega) (by omega) _ (L ++ [(5, bsize s5.o, 0)]) (F ++ Et.map Nat.toUInt64) (by simp) (by simpa using hI6) hr6
    (by simp only [g15]; rw [p3 3 (by decide), r3t]; simp only [g15]; rw [q3 3 (by decide), hr3_1s, hhd])
    (by simp; omega)) ?_
  rintro s7 ⟨ce, i4, Ee, hce, hI7, ho7, hr7, hi4, r3e⟩
  -- item 5: patch the end placeholder
  have hI7' : Inv K s7 (L ++ [(5, bsize s5.o, 0)]) (F ++ Et.map Nat.toUInt64 ++ Ee.map Nat.toUInt64) := hI7
  refine Reach.step (live_of hI7' (by simp)) ?_
  obtain ⟨n7, c7, a7, -⟩ := top_item hI7'
  have hst7 : st s7 = ⟨s7.x, if g14 (bsize s5.o) (bsize s7.o) == 1 then g15 s7.r 6 L.length.toUInt64
      else g16 (g15 s7.r 6 L.length.toUInt64), bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)), s7.k, s7.t, s7.f⟩ := by
    rw [st_t5 s7 _ _ n7 c7 a7]
  rw [hst7]
  obtain ⟨w1, w2, w3⟩ := r6set s7.r hI7.rl L.length.toUInt64
  by_cases hg7 : ¬ (g14 (bsize s5.o) (bsize s7.o) == 1) = true
  · rw [ite_eq_right hg7]; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg7)]
  have e1 : bsize s5.o = (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64 :=
    ulen _ _ (by rw [hA]; simp [ifHdS]; omega)
  have e2 : bsize s7.o = (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length).toUInt64 :=
    ulen _ _ (by rw [ho7]; simp [ifHdS]; omega)
  have j2 : JOk (s.o.length + ca.length + cb.length + 2 + ct.length)
      (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length) := by
    unfold JOk; rw [← e1, ← e2]; simpa using Classical.not_not.mp hg7
  have hQ : (s.o.length + ca.length + cb.length + 2 + ct.length).toUInt64.toNat = ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct).length := by
    have hl : s5.o.length < 2 ^ 24 := hI5.ol
    have : s5.o.length = s.o.length + ca.length + cb.length + 2 + ct.length := by rw [hA]; simp [ifHdS]; omega
    rw [U64.toU_toNat _ (by omega)]; simp [ifHdS]; omega
  have ho8 : bset s7.o (bsize s5.o) (g13 0 (bsize s5.o) (bsize s7.o)) = s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce) := by
    rw [e1, e2, ho7, show ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])) ++ ce =
        ((s.o ++ ca ++ cb ++ ifHdS) ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: ct) ++ 0 :: ce by simp]
    rw [bset_mid _ _ _ _ _ hQ]
    simp only [jw, List.append_assoc, List.cons_append, List.nil_append]
  rw [ho8]
  by_cases hbig8 : 2 ^ 24 ≤ (s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)).length
  · exact Reach.toobig ⟨hbig8, by have := hI7.ol; rw [ho7] at this; simp [ifHdS] at this ⊢; omega⟩
  have hI8 := inv_mk hI7' (g15 s7.r 6 L.length.toUInt64) s7.k
    (s.o ++ (ca ++ cb ++ ifHdS ++
      [jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (s.o.length + ca.length + cb.length + 2 + ct.length)
        (s.o.length + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce)) L (fun j a b => w3 j b) w1
    (by simp only [g15]; rw [w2]) (stk_pop hI7'.stk) hI7.kl (by omega) (by omega)
  refine Reach.done ⟨_, i4, Et ++ Ee, ?_, ?_, rfl, ?_, by omega, ?_⟩
  · have hct' : CT K hd (L.length + 3) (i + 16) (s.o.length + ca.length + cb.length + 2) ct i3 Et := by
      have : (g83 (g83 s3.o (g4 4 5 6 8)) 0).length =
          s.o.length + ca.length + cb.length + 2 := by rw [g83, bpush, g83, bpush, List.length_append, List.length_append, ho3']; simp; omega
      simp only at hct; rw [this] at hct; simpa using hct
    have hce' : CT K hd (L.length + 1) i3 (s.o.length + ca.length + cb.length + 2 + ct.length + 1) ce i4 Ee := by
      have : (s.o ++ ca ++ cb ++ ifHdS ++
        jw 0 (s.o.length + ca.length + cb.length + 1) (s.o.length + ca.length + cb.length + 2 + ct.length + 1) :: (ct ++ [0])).length =
          s.o.length + ca.length + cb.length + 2 + ct.length + 1 := by simp [ifHdS]; omega
      simp only at hce; rw [this] at hce; simpa using hce
    exact .sIte ht hsp hsa hsb hca.symm hcb.symm hct' hce' j1 j2
  · simpa using hI8
  · simp only [g15]; rw [w3 0 (by decide), hr7]
  · simp only [g15]
    rw [w3 3 (by decide), r3e]; simp only [g15]
    rw [p3 3 (by decide), r3t]; simp only [g15]
    rw [q3 3 (by decide), hr3_1s]



theorem g36_tlet (x r o k : Buf) (hc : bget x (bget r 0) = 5) (hg : g59 x (bget r 0) ≠ 1) :
    g36 x r o k 1 = (if g43 r (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2)) == 1 then (g16 r, (o, k)) else
      (g15 (g15 r 0 (bget r 0 + 3)) 6 (bget r 6 + 3), (o, g18 (g18 (g18 k (bget r 6) 1 1 0) (bget r 6 + 1) 6
        (bget x (bget r 0 + 1)) (bget x (bget r 0 + 2))) (bget r 6 + 2) 1 0 0))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 5 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  have hz : (z == 0) = false := by simp [z, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, i, hg]), ite_eq_left (by decide), ite_eq_right (by simp [hz]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc])]

theorem t_free {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IHT : ∀ j, i < j → TS K hd j) (ht : tg K.X i = 5)
    (hg : g59 K.X i.toUInt64 = 1) : TS K hd i := by
  intro hiX s L F hL1 hI hr0 hhd hB
  have hp := (g59_iff K.X i (by omega)).1 hg
  have hi7 : i + 7 < K.X.length := tg_lt _ _ (by rw [hp.2.2.2.2]; decide)
  refine free_go hX hi ht hg hI hr0 fun ha hb s1 hI1 ho1 hr1 h31 => ?_
  refine Reach.bind (IHT (i + 8) (by omega) (by omega) s1 L F hL1 hI1 hr1 (h31.trans hhd) (by omega)) ?_
  rintro s4 ⟨cb, i2, Eb, hcb, hI4, ho4, hr4, hi2, r3⟩
  exact Reach.done ⟨_, i2, Eb, .free ht hp ha hb (by simpa [ho1, frC] using hcb), hI4, by rw [ho4, ho1]; simp [List.append_assoc], hr4, by omega, r3.trans h31⟩

theorem t_let {K hd i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (IH : ∀ j, i < j → VS K j)
    (IHT : ∀ j, i < j → TS K hd j) (ht : tg K.X i = 5) (hg : g59 K.X i.toUInt64 ≠ 1) : TS K hd i := by
  intro hiX s L F hL1 hI hr0 hhd hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have h7 : bget (bset s.r 6 L.length.toUInt64) 7 = K.ns := by
    rw [rget _ hI.rl 6 7 _ (by decide), ite_eq_right (by decide), hI.r7]
  have hx : bget s.x i.toUInt64 = 5 := by rw [hI.x, tg_u _ _ (by omega), ht]
  have hv1 : bget s.x (i.toUInt64 + 1) = tg K.X (i + 1) := by rw [hI.x]; exact tg_u1 _ i 1 (by omega)
  have hv2 : bget s.x (i.toUInt64 + 2) = tg K.X (i + 2) := by rw [hI.x]; exact tg_u1 _ i 2 (by omega)
  rw [g36_tlet _ _ _ _ (by rw [h0]; exact hx) (by rw [h0, hI.x]; exact hg), h0, h6, hv1, hv2, g43_ok _ _ _ _ h7]
  by_cases hs : SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
  · have hs' : tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2) := hs
    rw [ite_eq_left hs']
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hLl := hI.Ll; simp at hLl
    have hsk := stk_pop hI.stk
    obtain ⟨sk1, kl1⟩ := stk_push3 s.k L (1, 1, 0) (6, tg K.X (i + 1), tg K.X (i + 2)) (1, 0, 0) hsk hI.kl (by omega)
    simp only at sk1 kl1
    have hr1 := rset2 _ hl6 0 6 (i.toUInt64 + 3) (L.length.toUInt64 + 3) (by decide) (by decide)
    have hI1 := inv_mk hI (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 3)) 6 (L.length.toUInt64 + 3)) _ s.o
      (L ++ [(1, 1, 0), (6, tg K.X (i + 1), tg K.X (i + 2)), (1, 0, 0)])
      (fun j a b => by simp only [g15]; rw [hr1, ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
      (len2 _ hl6 _ _ _ _) (by simp only [g15]; rw [hr1, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]) sk1 kl1
      (by simp; omega) hI.ol
    have hra : bget (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 3)) 6 (L.length.toUInt64 + 3)) 0 = (i + 3).toUInt64 := by
      simp only [g15]; rw [hr1, ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add]
    refine Reach.bind (IH (i + 3) (by omega) (by omega) _ (L ++ [(1, 1, 0), (6, tg K.X (i + 1), tg K.X (i + 2))]) F (by simpa using hI1) hra
      (by simp; omega)) ?_
    rintro s2 ⟨cv, i1, Ev, hcv, hI2, ho2, hr2, hi1, hd2⟩
    -- the slot-pop item
    have hI2' : Inv K s2 ((L ++ [(1, 1, 0)]) ++ [(6, tg K.X (i + 1), tg K.X (i + 2))]) (F ++ Ev.map Nat.toUInt64) := by simpa using hI2
    refine Reach.step (live_of hI2' (by simp)) ?_
    obtain ⟨n2, c2, a2, b2⟩ := top_item hI2'
    have hp2 : bget (g15 s2.r 6 (L ++ [(1, 1, 0)]).length.toUInt64) 1 = K.p := by
      simp only [g15]; rw [rget _ hI2.rl 6 1 _ (by decide), ite_eq_right (by decide), hI2.r1]
    have hst : st s2 = ⟨s2.x, g15 s2.r 6 (L ++ [(1, 1, 0)]).length.toUInt64,
        g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 s2.o, s2.k, s2.t, s2.f⟩ := by
      unfold st; rw [g37_t6 _ _ _ _ _ _ c2, a2, b2, n2, hp2]
    rw [hst]
    have e := pi_g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 s2.o
    rw [e]
    by_cases hbig : 2 ^ 24 ≤ (s2.o ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length).length
    · exact Reach.toobig ⟨hbig, by have := hI2.ol; have := em_le (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length 768 (fun o => by have := g26_len 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8 o; omega); simp; omega⟩
    have hI3 := inv_mk hI2' (g15 s2.r 6 (L ++ [(1, 1, 0)]).length.toUInt64) s2.k
      (s2.o ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) s2.o.length) (L ++ [(1, 1, 0)])
      (fun j a b => by simp only [g15]; rw [rget _ hI2.rl 6 j _ (by decide), ite_eq_right (Ne.symm b)])
      (by simp only [g15]; rw [BufL.length_bset]; exact hI2.rl)
      (by simp only [g15]; rw [rget _ hI2.rl 6 6 _ (by decide), ite_eq_left rfl]) (stk_pop hI2'.stk) hI2.kl (by simp; omega) (by omega)
    have hr3 : bget (g15 s2.r 6 (L ++ [(1, 1, 0)]).length.toUInt64) 0 = i1.toUInt64 := by
      simp only [g15]; rw [rget _ hI2.rl 6 0 _ (by decide), ite_eq_right (by decide), hr2]
    obtain ⟨ev, r3a⟩ := hd2 (by simp)
    refine Reach.bind (IHT i1 (by omega) (by omega) _ L (F ++ Ev.map Nat.toUInt64) hL1 hI3 hr3 (by
      simp only [g15]; rw [rget _ hI2.rl 6 3 _ (by decide), ite_eq_right (by decide), r3a]
      simp only [g15]
      rw [rset2 _ hl6 0 6 _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide),
        ite_eq_right (by decide), hhd]) (by omega)) ?_
    rintro s4 ⟨cb, i2, Eb, hcb, hI4, ho4, hr4, hi2, r3b⟩
    have hem : s2.o.length = s.o.length + cv.length := by rw [ho2]; simp
    refine Reach.done ⟨cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (s.o.length + cv.length) ++ cb, i2, Ev ++ Eb,
      ?_, ?_, ?_, hr4, by omega, ?_⟩
    · have hcv' : CG K (L.length + 2) (i + 3) s.o.length cv i1 Ev := by simpa using hcv
      have hcb' : CT K hd L.length i1 (s.o.length + cv.length +
          (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (s.o.length + cv.length)).length) cb i2 Eb := by
        simpa [hem, Nat.add_assoc] using hcb
      exact .lett ht (fun h => hg (g59_of K.X i (by omega) h)) hs hcv' hcb'
    · rw [List.map_append, ← List.append_assoc]; exact hI4
    · rw [ho4, ho2]; simp [List.append_assoc]
    · rw [r3b]; simp only [g15]; rw [rget _ hI2.rl 6 3 _ (by decide), ite_eq_right (by decide), r3a]
      simp only [g15]
      rw [rset2 _ hl6 0 6 _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), rget _ hI.rl 6 3 _ (by decide), ite_eq_right (by decide)]
  · have hs' : ¬ (tg K.X (i + 2) ≠ 0 ∧ tg K.X (i + 1) < 251 ∧ tg K.X (i + 2) < 251 ∧ ¬K.ns < tg K.X (i + 1) + tg K.X (i + 2)) := hs
    rw [ite_eq_right hs']
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact Reach.error (g16_err _ hl6)




theorem g36_loop (x r o k : Buf) (hc : bget x (bget r 0) = 10) :
    g36 x r o k 0 = (if bget r 6 == 1 then
      (g15 (g15 (g15 r 0 (bget r 0 + 1)) 3 (bsize o)) 6 (bget r 6 + 3),
        (g83 (g83 (g83 o (g11 5 8 (g24 (bget r 1) 0))) (g4 0 5 0 8)) 0,
         g18 (g18 (g18 k (bget r 6) 1 1 0) (bget r 6 + 1) 11 (bsize o + 2) 0) (bget r 6 + 2) 1 1 0))
      else (g16 r, (o, k))) := by
  unfold g36
  extract_lets i n c0 c z b a
  have hc : c = 9 := by simp [c, c0, i, hc]
  have ha : (a == 0) = false := by simp [a, hc, g_1]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hc, g_0]), ite_eq_right (by decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
    ite_eq_left (by simp [hc])]

theorem g37_t11 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 11) :
    g37 x r o k t f = (if g14 (bget k ((bget r 6 - 1) * 3 + 1)) (bsize o) == 1 then g15 r 6 (bget r 6 - 1)
        else g16 (g15 r 6 (bget r 6 - 1)),
      (g83 (g83 (bset o (bget k ((bget r 6 - 1) * 3 + 1)) (g13 0 (bget k ((bget r 6 - 1) * 3 + 1)) (bsize o)))
        (g10 5 5 g_901)) (g12 5 8 (g24 (bget (g15 r 6 (bget r 6 - 1)) 1) 0)), (k, f))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hz : z = bget k (n * 3 + 1) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hz hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [g20_eq]

theorem st_t11 (s : GS) (n Z : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 11)
    (ha : bget s.k ((bget s.r 6 - 1) * 3 + 1) = Z) :
    st s = ⟨s.x, if g14 Z (bsize s.o) == 1 then g15 s.r 6 n else g16 (g15 s.r 6 n),
      g83 (g83 (bset s.o Z (g13 0 Z (bsize s.o))) (g10 5 5 g_901)) (g12 5 8 (g24 (bget (g15 s.r 6 n) 1) 0)), s.k, s.t, s.f⟩ := by
  unfold st; rw [g37_t11 _ _ _ _ _ _ hc, ha, hn]


/-- rebuild Inv after an item that writes r[0], r[3], r[6], k and o -/
theorem inv_mk3 {K s L0 F} (hI : Inv K s L0 F) (r' k' o' : Buf) (L' : List Item)
    (hr : ∀ j : UInt64, j ≠ 0 → j ≠ 3 → j ≠ 6 → bget r' j = bget s.r j) (hrl : r'.length = 10)
    (h6 : bget r' 6 = L'.length.toUInt64) (hk : Stk k' L') (hkl : k'.length < 2 ^ 62) (hLl : L'.length < 2 ^ 60)
    (ho : o'.length < 2 ^ 24) : Inv K ⟨s.x, r', o', k', s.t, s.f⟩ L' F where
  x := hI.x
  t := hI.t
  rl := hrl
  r1 := by rw [hr 1 (by decide) (by decide) (by decide)]; exact hI.r1
  r2 := by rw [hr 2 (by decide) (by decide) (by decide)]; exact hI.r2
  r7 := by rw [hr 7 (by decide) (by decide) (by decide)]; exact hI.r7
  r9 := by rw [hr 9 (by decide) (by decide) (by decide)]; exact hI.r9
  r4 := by rw [hr 4 (by decide) (by decide) (by decide)]; exact hI.r4
  r5 := by rw [hr 5 (by decide) (by decide) (by decide)]; exact hI.r5
  r6 := h6
  stk := hk
  kl := hkl
  Ll := hLl
  fx := hI.fx
  r8 := by rw [hr 8 (by decide) (by decide) (by decide)]; exact hI.r8
  fl := hI.fl
  ol := ho

/-- LOOP: only as the def body (one item below, the ENDDEF) -/
theorem v_loop {K i} (hX : K.X.length < 2 ^ 31) (hi : i < K.X.length) (ht : tg K.X i = 10)
    (IHT : ∀ hd j, i < j → TS K hd j) : VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, h6⟩ := r6_get hI hr0 L.length.toUInt64
  have h1 : bget (bset s.r 6 L.length.toUInt64) 1 = K.p := by
    rw [rget _ hI.rl 6 1 _ (by decide), ite_eq_right (by decide), hI.r1]
  have hx : bget s.x i.toUInt64 = 10 := by rw [hI.x, tg_u _ _ (by omega), ht]
  rw [g36_loop _ _ _ _ (by rw [h0]; exact hx), h0, h6, h1]
  have hLl := hI.Ll; simp at hLl
  by_cases hL : L.length ≠ 1
  · have : ¬ (L.length.toUInt64 == 1) = true := by
      simp; intro h; have := congrArg UInt64.toNat h; rw [U64.toU_toNat _ (by omega)] at this; exact hL this
    rw [ite_eq_right this]; exact Reach.error (g16_err _ hl6)
  have hL1 : L.length = 1 := Classical.not_not.mp hL
  rw [ite_eq_left (by rw [hL1]; rfl)]
  -- the head
  obtain ⟨sk1, kl1⟩ := stk_push3 s.k L (1, 1, 0) (11, bsize s.o + 2, 0) (1, 1, 0) (stk_pop hI.stk) hI.kl (by omega)
  simp only at sk1 kl1
  have hO1 : g83 (g83 (g83 s.o (g11 5 8 (g24 K.p 0))) (g4 0 5 0 8)) 0 = (s.o ++ lpHd K.p) ++ [0] := by
    simp [g83, bpush, lpHd]
  rw [hO1]
  by_cases hbig : 2 ^ 24 ≤ ((s.o ++ lpHd K.p) ++ [0]).length
  · exact Reach.toobig ⟨hbig, by have := hI.ol; simp [lpHd]; omega⟩
  have hr3 : ∀ j : UInt64, bget (g15 (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 1)) 3 (bsize s.o)) 6
      (L.length.toUInt64 + 3)) j = if 6 = j then L.length.toUInt64 + 3 else if 3 = j then bsize s.o else
        if 0 = j then i.toUInt64 + 1 else bget (bset s.r 6 L.length.toUInt64) j := by
    intro j; simp only [g15]
    rw [rget _ (len2 _ hl6 _ _ _ _) 6 j _ (by decide), rset2 _ hl6 0 3 _ _ (by decide) (by decide)]
  have hI1 := inv_mk3 hI (g15 (g15 (g15 (bset s.r 6 L.length.toUInt64) 0 (i.toUInt64 + 1)) 3 (bsize s.o)) 6 (L.length.toUInt64 + 3))
    _ ((s.o ++ lpHd K.p) ++ [0]) (L ++ [(1, 1, 0), (11, bsize s.o + 2, 0), (1, 1, 0)])
    (fun j a b c => by rw [hr3, ite_eq_right (Ne.symm c), ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm a), rget _ hI.rl 6 j _ (by decide),
      ite_eq_right (Ne.symm c)])
    (by simp only [g15]; rw [BufL.length_bset]; exact len2 _ hl6 _ _ _ _) (by rw [hr3, ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add])
    sk1 kl1 (by simp; omega) (by omega)
  -- the zero arm (tail mode, head = h)
  refine Reach.bind (IHT s.o.length (i + 1) (by omega) (by omega) _ (L ++ [(1, 1, 0), (11, bsize s.o + 2, 0)]) F (by simp)
    (by simpa using hI1) (by rw [hr3, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; simp [Nat.toUInt64, UInt64.ofNat_add])
    (by rw [hr3, ite_eq_right (by decide), ite_eq_left rfl]; rfl) (by simp; omega)) ?_
  rintro s2 ⟨cz, i1, Ez, hcz, hI2, ho2, hr2, hi1, r3z⟩
  -- item 11: patch the head's jump to here, decrement the fuel
  have hI2' : Inv K s2 ((L ++ [(1, 1, 0)]) ++ [(11, bsize s.o + 2, 0)]) (F ++ Ez.map Nat.toUInt64) := by simpa using hI2
  refine Reach.step (live_of hI2' (by simp)) ?_
  obtain ⟨n2, c2, a2, -⟩ := top_item hI2'
  rw [st_t11 s2 _ _ n2 c2 a2]
  obtain ⟨w1, w2, w3⟩ := r6set s2.r hI2.rl (L ++ [(1, 1, 0)]).length.toUInt64
  by_cases hg' : ¬ (g14 (bsize s.o + 2) (bsize s2.o) == 1) = true
  · rw [ite_eq_right hg']; exact Reach.error (g16_err _ w1)
  rw [ite_eq_left (Classical.not_not.mp hg')]
  have hp2 : bget (g15 s2.r 6 (L ++ [(1, 1, 0)]).length.toUInt64) 1 = K.p := by simp only [g15]; rw [w3 1 (by decide), hI2.r1]
  rw [hp2]
  have hol := hI.ol
  have hP : (bsize s.o + 2).toNat = (s.o ++ lpHd K.p).length := by
    rw [bsize_u, show s.o.length.toUInt64 + 2 = (s.o.length + 2).toUInt64 by simp [Nat.toUInt64, UInt64.ofNat_add],
      U64.toU_toNat _ (by omega)]; simp [lpHd]
  have hl2 : s2.o.length = s.o.length + 3 + cz.length := by rw [ho2]; simp [lpHd]; omega
  have ho3 : g83 (g83 (bset s2.o (bsize s.o + 2) (g13 0 (bsize s.o + 2) (bsize s2.o))) (g10 5 5 g_901)) (g12 5 8 (g24 K.p 0)) =
      s.o ++ (lpHd K.p ++ [jw 0 (s.o.length + 2) (s.o.length + 3 + cz.length)] ++ cz ++ lpDec K.p) := by
    rw [ulen _ _ hl2, ho2, show (s.o ++ lpHd K.p) ++ [0] ++ cz = (s.o ++ lpHd K.p) ++ 0 :: cz by simp, bset_mid _ _ _ _ _ hP]
    simp [g83, bpush, jw, lpDec, bsize_u, Nat.toUInt64, UInt64.ofNat_add]
  rw [ho3]
  by_cases hbig3 : 2 ^ 24 ≤ (s.o ++ (lpHd K.p ++ [jw 0 (s.o.length + 2) (s.o.length + 3 + cz.length)] ++ cz ++ lpDec K.p)).length
  · exact Reach.toobig ⟨hbig3, by have := hI2.ol; rw [hl2] at this; simp [lpHd, lpDec]; omega⟩
  have hI3 := inv_mk hI2' (g15 s2.r 6 (L ++ [((1 : UInt64), (1 : UInt64), (0 : UInt64))]).length.toUInt64) s2.k
    (s.o ++ (lpHd K.p ++ [jw 0 (s.o.length + 2) (s.o.length + 3 + cz.length)] ++ cz ++ lpDec K.p)) (L ++ [(1, 1, 0)])
    (fun j a b => by simp only [g15]; exact w3 j b) (by simp only [g15]; exact w1) (by simp only [g15]; rw [w2]) (stk_pop hI2'.stk) hI2.kl (by simp; omega) (by omega)
  -- the step arm
  refine Reach.bind (IHT s.o.length i1 (by omega) (by omega) _ L (F ++ Ez.map Nat.toUInt64) (by omega) hI3
    (by simp only [g15]; rw [w3 0 (by decide), hr2])
    (by simp only [g15]; rw [w3 3 (by decide), r3z, hr3, ite_eq_right (by decide), ite_eq_left rfl]; rfl) (by omega)) ?_
  rintro s4 ⟨cs, i2, Es, hcs, hI4, ho4, hr4, hi2, r3s⟩
  refine Reach.done ⟨lpHd K.p ++ [jw 0 (s.o.length + 2) (s.o.length + 3 + cz.length)] ++ cz ++ lpDec K.p ++ cs, i2, Ez ++ Es,
    ?_, ?_, ?_, hr4, by omega, fun hd => absurd hd (by omega)⟩
  · rw [hL1]
    have hcz' : CT K s.o.length 3 (i + 1) (s.o.length + 3) cz i1 Ez := by
      have : ((s.o ++ lpHd K.p) ++ [0]).length = s.o.length + 3 := by simp [lpHd]
      simp only at hcz; rw [this] at hcz; simpa [hL1] using hcz
    have hcs' : CT K s.o.length 1 i1 (s.o.length + 3 + cz.length + 2) cs i2 Es := by
      have : (s.o ++ (lpHd K.p ++ [jw 0 (s.o.length + 2) (s.o.length + 3 + cz.length)] ++ cz ++ lpDec K.p)).length =
          s.o.length + 3 + cz.length + 2 := by simp [lpHd, lpDec]; omega
      simp only at hcs; rw [this] at hcs; simpa [hL1] using hcs
    refine .loop ht hcz' hcs' ?_
    unfold JOk
    rw [show (s.o.length + 2).toUInt64 = bsize s.o + 2 by simp [bsize_u, Nat.toUInt64, UInt64.ofNat_add], ← ulen _ _ hl2]
    simpa using Classical.not_not.mp hg'
  · rw [List.map_append, ← List.append_assoc]; exact hI4
  · rw [ho4]; simp [List.append_assoc]


/-! ## closing the induction: every cursor, both modes -/

theorem g36_bad (x r o k : Buf) (hc : nt (bget x (bget r 0)) ≠ 1 ∧ nt (bget x (bget r 0)) ≠ 2 ∧ nt (bget x (bget r 0)) ≠ 3 ∧
    nt (bget x (bget r 0)) ≠ 4 ∧ nt (bget x (bget r 0)) ≠ 5 ∧ nt (bget x (bget r 0)) ≠ 6 ∧ nt (bget x (bget r 0)) ≠ 7 ∧
    nt (bget x (bget r 0)) ≠ 8 ∧ nt (bget x (bget r 0)) ≠ 9) :
    g36 x r o k 0 = (g16 r, (o, k)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc
  unfold g36
  extract_lets i n c0 c z b a
  have hi : i = bget r 0 := rfl
  have hc0 : c0 = bget x i := rfl
  have hc : c = nt c0 := rfl
  have ha : a = rngA c b := rfl
  clear_value i n c0 c z b a
  subst hi hc0 hc ha
  have ha' : ¬ (rngA (nt (bget x (bget r 0))) b == 0) = true := by
    simp only [rngA]
    rw [ite_eq_right (by simpa using c3), ite_eq_right (by simpa using c4), ite_eq_right (by simpa using c8)]; decide
  rw [ite_eq_right ha', ite_eq_right (by rw [ite_eq_right (show ¬ (nt (bget x (bget r 0)) == 5) = true by simpa using c5)]; decide), ite_eq_right (by decide), ite_eq_right (by simpa using c1), ite_eq_right (by simpa using c2), ite_eq_right (by simpa using c3),
    ite_eq_right (by simpa using c4), ite_eq_right (by simpa using c5), ite_eq_right (by simpa using c6), ite_eq_right (by simpa using c7),
    ite_eq_right (by simpa using c8), ite_eq_right (by simpa using c9)]

theorem nt_val (t : UInt64) (v : Nat) (hv : 1 ≤ v ∧ v ≤ 9) (h : nt t = v.toUInt64) :
    t = (if v < 7 then v else v + 1).toUInt64 := by
  have e := nt_toNat t
  rw [h, U64.toU_toNat _ (by omega)] at e
  apply UInt64.toNat.inj
  rw [U64.toU_toNat _ (by split <;> omega)]
  split at e <;> (try split at e) <;> (try split at e) <;> split <;> omega

/-- a value visit of an invalid tag (0, 7, CONTINUE, ≥ 12) is an error -/
theorem v_bad {K i} (hX : K.X.length < 2 ^ 31) (hc : ∀ v : Nat, 1 ≤ v → v ≤ 9 → tg K.X i ≠ (if v < 7 then v else v + 1).toUInt64) :
    VS K i := by
  intro hiX s L F hI hr0 hB
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, -⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = tg K.X i := by rw [hI.x, tg_u _ _ (by omega)]
  have hn : ∀ v : Nat, 1 ≤ v → v ≤ 9 → nt (tg K.X i) ≠ v.toUInt64 := fun v h1 h2 h => hc v h1 h2 (nt_val _ v ⟨h1, h2⟩ h)
  rw [g36_bad _ _ _ _ (by rw [h0, hx]; exact ⟨hn 1 (by omega) (by omega), hn 2 (by omega) (by omega), hn 3 (by omega) (by omega),
    hn 4 (by omega) (by omega), hn 5 (by omega) (by omega), hn 6 (by omega) (by omega), hn 7 (by omega) (by omega),
    hn 8 (by omega) (by omega), hn 9 (by omega) (by omega)⟩)]
  exact Reach.error (g16_err _ hl6)

/-- **the g39 visit invariant**: from any state with a visit item on top, Gen's main loop either fails (error / code
too big) or finishes that node, having emitted exactly the reference code (CG / CT) -/
theorem visit_all (K : Cx) (hX : K.X.length < 2 ^ 31) (i : Nat) : VS K i ∧ ∀ hd, TS K hd i := by
  have IHa : ∀ j, i < j → VS K j ∧ ∀ hd, TS K hd j := fun j hj => by
    by_cases hb : j ≤ K.X.length + 3
    · exact visit_all K hX j
    · exact ⟨fun h => absurd h hb, fun _ h => absurd h hb⟩
  have IH : ∀ j, i < j → VS K j := fun j hj => (IHa j hj).1
  have IHT : ∀ hd j, i < j → TS K hd j := fun hd j hj => (IHa j hj).2 hd
  have hV : VS K i := by
    by_cases h1 : tg K.X i = 1
    · intro hiX s L F hI hr0 hB; exact v_const hI hr0 (by have := tg_lt _ _ (by rw [h1]; decide); omega) (tg_lt _ _ (by rw [h1]; decide)) h1
    by_cases h2 : tg K.X i = 2
    · intro hiX s L F hI hr0 hB; exact v_local hI hr0 (by have := tg_lt _ _ (by rw [h2]; decide); omega) (tg_lt _ _ (by rw [h2]; decide)) h2
    by_cases h3 : tg K.X i = 3
    · exact v_bin hX (tg_lt _ _ (by rw [h3]; decide)) IH h3
    by_cases h4 : tg K.X i = 4
    · by_cases hg : g57 K.X i.toUInt64 = 1
      · exact v_sif hX (tg_lt _ _ (by rw [h4]; decide)) IH h4 hg
      · exact v_if hX (tg_lt _ _ (by rw [h4]; decide)) IH h4 hg
    by_cases h5 : tg K.X i = 5
    · by_cases hg : g59 K.X i.toUInt64 = 1
      · exact v_free hX (tg_lt _ _ (by rw [h5]; decide)) IH h5 hg
      · exact v_let hX (tg_lt _ _ (by rw [h5]; decide)) IH h5 hg
    by_cases h6 : tg K.X i = 6
    · exact v_pair hX (tg_lt _ _ (by rw [h6]; decide)) IH h6
    by_cases h8 : tg K.X i = 8
    · exact v_call hX (tg_lt _ _ (by rw [h8]; decide)) IH h8
    by_cases h9 : tg K.X i = 9
    · exact v_prim hX (tg_lt _ _ (by rw [h9]; decide)) IH h9
    by_cases h10 : tg K.X i = 10
    · exact v_loop hX (tg_lt _ _ (by rw [h10]; decide)) h10 IHT
    refine v_bad hX fun v hv1 hv2 h => ?_
    rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h8 h
    · exact h9 h
    · exact h10 h
  refine ⟨hV, fun hd => ?_⟩
  by_cases h4 : tg K.X i = 4
  · by_cases hg : g57 K.X i.toUInt64 = 1
    · exact t_sif hX (tg_lt _ _ (by rw [h4]; decide)) (IHT hd) h4 hg
    · exact t_if hX (tg_lt _ _ (by rw [h4]; decide)) IH (IHT hd) h4 hg
  by_cases h5 : tg K.X i = 5
  · by_cases hg : g59 K.X i.toUInt64 = 1
    · exact t_free hX (tg_lt _ _ (by rw [h5]; decide)) (IHT hd) h5 hg
    · exact t_let hX (tg_lt _ _ (by rw [h5]; decide)) IH (IHT hd) h5 hg
  by_cases h11 : tg K.X i = 11
  · exact t_cont hX (tg_lt _ _ (by rw [h11]; decide)) IH h11
  intro hiX
  exact t_val hX hiX hV h4 h5 h11 hiX
termination_by K.X.length + 3 - i


/-! ## from `Reach` to the fuelled main loop g39 -/

/-- g39 on a state -/
def G (n : Nat) (s : GS) : Buf × Buf := g39 n s.x s.r s.o s.k s.t s.f

theorem g55_live (s : GS) (h : live s) : g55 s.x s.r s.o = 0 := by
  obtain ⟨h5, h4, hz, h6, -⟩ := h
  unfold g55
  rw [ite_eq_right (by simpa using h5), ite_eq_right (by simpa using h4), ite_eq_right hz, ite_eq_right (by simpa using h6)]; rfl

theorem g39_step (s : GS) (h : live s) (n : Nat) : G (n + 1) s = G n (st s) := by
  have h6 := h.2.2.2.1
  unfold G st
  rw [g39, g55_live s h, ite_eq_right (by decide)]
  unfold g54
  rw [ite_eq_right (by simpa using h6)]

theorem g39_iter : ∀ (m n : Nat) (s : GS), (∀ j < m, live (it j s)) → G (n + m) s = G n (it m s)
  | 0, n, s, _ => rfl
  | m + 1, n, s, h => by
    rw [show n + (m + 1) = (n + m) + 1 by omega, g39_step s (h 0 (by omega))]
    exact g39_iter m n (st s) (fun j hj => h (j + 1) (by omega))

theorem g16_4 (r : Buf) (h : 5 ≤ r.length) : bget (g16 r) 4 = 1 := by
  unfold g16; rw [BufL.bget_bset, ite_eq_left ⟨rfl, by simp; omega⟩]; rfl

/-- an error state stays an error -/
theorem g39_err (s : GS) (h : err s) : ∀ n, bget (G n s).1 4 = 1
  | 0 => by
    unfold G; rw [g39]
    have : 5 ≤ s.r.length := by
      unfold err bget at h; rcases Nat.lt_or_ge 4 s.r.length with h1 | h1
      · omega
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1] at h
    exact g16_4 _ this
  | n + 1 => by
    unfold err at h
    have h4 : (bget s.r 4 == 1) = true := by simp [h]
    unfold G; rw [g39]
    have hs : g55 s.x s.r s.o = 1 := by
      unfold g55; by_cases h5 : (bget s.r 5 == 1) = true
      · rw [ite_eq_left h5]; rfl
      · rw [ite_eq_right h5, ite_eq_left h4]; rfl
    rw [hs, ite_eq_left (by decide)]
    unfold g56
    by_cases h5 : (bget s.r 5 == 1) = true
    · rw [ite_eq_left h5]; exact h
    · rw [ite_eq_right h5, ite_eq_left h4]; exact h

/-- a too-big state keeps its code (and g42 then rejects it) -/
theorem g39_big (s : GS) (h : big s) : ∀ n, (G n s).2 = s.o
  | 0 => by unfold G; rw [g39]
  | n + 1 => by
    have hz : 16777215 < bsize s.o := by
      rw [bsize_u, UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by have := h.2; omega)]; simp; have := h.1; omega
    unfold G; rw [g39]
    have hs : g55 s.x s.r s.o = 1 := by
      unfold g55
      by_cases h5 : (bget s.r 5 == 1) = true
      · rw [ite_eq_left h5]; rfl
      · rw [ite_eq_right h5]
        by_cases h4 : (bget s.r 4 == 1) = true
        · rw [ite_eq_left h4]; rfl
        · rw [ite_eq_right h4, ite_eq_left hz]; rfl
    rw [hs, ite_eq_left (by decide)]
    unfold g56
    by_cases h5 : (bget s.r 5 == 1) = true
    · rw [ite_eq_left h5]
    · rw [ite_eq_right h5]
      by_cases h4 : (bget s.r 4 == 1) = true
      · rw [ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_left hz]

/-- **the bridge**: if the main loop ends without error and with code below 2^24 words, every `Reach` claim held -/
theorem reach_run {s : GS} {P : GS → Prop} (h : Reach s P) (N : Nat) (hok : bget (G N s).1 4 ≠ 1)
    (hsz : ¬ 16777215 < bsize (G N s).2) :
    ∃ m, m ≤ N ∧ P (it m s) ∧ G N s = G (N - m) (it m s) := by
  obtain ⟨m, hm, hp⟩ := h
  by_cases hNm : N < m
  · exfalso
    have e := g39_iter N 0 s (fun j hj => hm j (by omega))
    simp only [Nat.zero_add] at e
    rw [e] at hok
    have hl := hm N hNm
    unfold G at hok; rw [g39] at hok
    exact hok (g16_4 _ hl.2.2.2.2)
  have e := g39_iter m (N - m) s hm
  rw [show N - m + m = N by omega] at e
  rcases hp with hp | he | hb
  · exact ⟨m, by omega, hp, e⟩
  · exfalso
    rw [e] at hok; exact hok (g39_err _ he (N - m))
  · exfalso
    have := g39_big _ hb (N - m)
    rw [e, this] at hsz
    apply hsz
    rw [bsize_u, UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by have := hb.2; omega)]; simp; have := hb.1; omega


/-! ## the def level: header (g38), body, ENDDEF (exit fixups g28, epilogue g29) -/

/-- patch exit placeholders e (last first) to jump to the current end h -/
def patchR (h : UInt64) : Buf → List UInt64 → Buf
  | o, [] => o
  | o, e :: E => patchR h (bset o e (g13 0 e h)) E

theorem patchR_len (h : UInt64) : ∀ (E : List UInt64) (o : Buf), (patchR h o E).length = o.length
  | [], o => rfl
  | e :: E, o => by simp only [patchR]; rw [patchR_len h E]; exact BufL.length_bset _ _ _

/-- ENDDEF's fixup loop: f unchanged, every recorded exit patched, r unchanged or the error flag set -/
theorem g28_ok (n : Nat) : ∀ (F : List UInt64) (f r o : Buf), F.length ≤ n → F.length < 2 ^ 32 →
    (∀ j < F.length, f.getD j 0 = F.getD j 0) →
    (g28 n F.length.toUInt64 (f, (r, o))).1 = f ∧ (g28 n F.length.toUInt64 (f, (r, o))).2.2 = patchR (bsize o) o F.reverse ∧
    (((g28 n F.length.toUInt64 (f, (r, o))).2.1 = r ∧ ∀ e ∈ F, g14 e (bsize o) = 1) ∨
      (5 ≤ r.length → bget (g28 n F.length.toUInt64 (f, (r, o))).2.1 4 = 1)) := by
  induction n with
  | zero =>
    intro F f r o h _ _
    have : F = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [g28, patchR]
  | succ n ih =>
    intro F f r o h hl hF
    rcases List.eq_nil_or_concat F with h0 | ⟨F', e, h1⟩
    · subst h0; simp [g28, patchR]
    subst h1
    simp only [List.concat_eq_append] at *
    replace h : F'.length + 1 ≤ n + 1 := by simpa using h
    replace hl : F'.length + 1 < 2 ^ 32 := by simpa using hl
    have hne : ¬ ((F'.length + 1).toUInt64 == 0) = true := by
      simp [Nat.toUInt64]; intro h2; have := congrArg UInt64.toNat h2; simp at this; omega
    have e1 : (F'.length + 1).toUInt64 - 1 = F'.length.toUInt64 := by simp [Nat.toUInt64]
    have hv : bget f F'.length.toUInt64 = e := by
      simp only [bget]; rw [U64.toU_toNat _ (by omega), hF F'.length (by simp)]; simp
    have hF' : ∀ j < F'.length, f.getD j 0 = F'.getD j 0 := fun j hj => by
      rw [hF j (by simp; omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    rw [show (F' ++ [e]).length.toUInt64 = (F'.length + 1).toUInt64 by simp]
    rw [g28, ite_eq_right hne]
    simp only
    rw [e1, hv, g20_eq]
    obtain ⟨a1, a2, a3⟩ := ih F' f (if g14 e (bsize o) == 1 then r else g16 r) (bset o e (g13 0 e (bsize o))) (by omega) (by omega) hF'
    generalize hr' : (if (g14 e (bsize o) == 1) = true then r else g16 r) = r' at a1 a2 a3 ⊢
    refine ⟨a1, ?_, ?_⟩
    · rw [a2, BufL.bsize_bset]; simp [patchR]
    · by_cases hg : (g14 e (bsize o) == 1) = true
      · rw [ite_eq_left hg] at hr'; subst hr'
        rcases a3 with ⟨a3, a4⟩ | a3
        · refine .inl ⟨a3, fun e' he' => ?_⟩
          rcases List.mem_append.mp he' with h1 | h1
          · rw [← BufL.bsize_bset o e (g13 0 e (bsize o))]; exact a4 e' h1
          · simp at h1; subst h1; simpa using hg
        · exact .inr a3
      · rw [ite_eq_right hg] at hr'; subst hr'
        right; intro hr
        rcases a3 with ⟨a3, -⟩ | a3
        · rw [a3]; exact g16_4 _ hr
        · exact a3 (by unfold g16; rw [BufL.length_bset]; exact hr)

theorem pi_g29 : ∀ (n : Nat) (p q j : UInt64), PI (g29 n p q j)
  | 0, p, q, j => fun o => by simp [g29, em]
  | n + 1, p, q, j => by
    by_cases h1 : j + 1 < q
    · have := pi_comp (pi_comp (pi_bpush (g11 6 31 ((q - 1 - j) <<< 3))) (pi_bpush (g12 6 8 ((p <<< 3) + g_16 - ((j + 1) <<< 3)))))
        (pi_g29 n p q (j + 1))
      intro o; have e := this o; simp only [g29, h1, ite_true] at e ⊢; exact e
    by_cases hj : j < q
    · have := pi_comp (pi_bpush (g12 5 8 ((p <<< 3) + g_16 - ((j + 1) <<< 3)))) (pi_g29 n p q (j + 1))
      intro o; have e := this o; simp only [g29, h1, hj, ite_true, ite_false] at e ⊢; exact e
    · intro o; simp [g29, h1, hj, em, g83, bpush]

/-- g37 on the ENDDEF item (tag 12), given the fixup loop's result -/
theorem g37_t12 (x r o k t f : Buf) (hc : bget k ((bget r 6 - 1) * 3) = 12) (f1 r3 o3 : Buf)
    (hR : g28 65536 (bget (if bget x (bget (g15 r 6 (bget r 6 - 1)) 0) == 21 then
        g15 (g15 r 6 (bget r 6 - 1)) 0 (bget (g15 r 6 (bget r 6 - 1)) 0 + 1) else g16 (g15 r 6 (bget r 6 - 1))) 8)
      (f, ((if bget x (bget (g15 r 6 (bget r 6 - 1)) 0) == 21 then
        g15 (g15 r 6 (bget r 6 - 1)) 0 (bget (g15 r 6 (bget r 6 - 1)) 0 + 1) else g16 (g15 r 6 (bget r 6 - 1))), o)) = (f1, (r3, o3))) :
    g37 x r o k t f = (g15 r3 8 0, (g29 512
      (bget (if bget x (bget (g15 r 6 (bget r 6 - 1)) 0) == 21 then
        g15 (g15 r 6 (bget r 6 - 1)) 0 (bget (g15 r 6 (bget r 6 - 1)) 0 + 1) else g16 (g15 r 6 (bget r 6 - 1))) 1)
      (bget (if bget x (bget (g15 r 6 (bget r 6 - 1)) 0) == 21 then
        g15 (g15 r 6 (bget r 6 - 1)) 0 (bget (g15 r 6 (bget r 6 - 1)) 0 + 1) else g16 (g15 r 6 (bget r 6 - 1))) 2) 0
      (g83 (g83 o3 (g11 14 8 8)) (g11 15 8 0)), (k, f1))) := by
  unfold g37
  extract_lets n c z y r1
  have hn : n = bget r 6 - 1 := rfl
  have hc1 : c = bget k (n * 3) := rfl
  have hr1 : r1 = g15 r 6 n := rfl
  clear_value n c z y r1
  subst hn hr1
  rw [hc] at hc1
  subst hc1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rename_i i' r2' p' q' c2'
  have hR' : g28 65536 c2' (f, (r2', o)) = (f1, (r3, o3)) := hR
  rw [hR']


/-- the def prologue (g38): room for ra, s0 and the locals (one check), ra and s0 stored, s0 set -/
def proW (p ns : UInt64) (o : Buf) : Buf :=
  g83 (g83 (g83 (g83 (g83 (g83 o (g10 31 31 (g_0 - (((ns - p) <<< 3) + 16)))) (g4 7 31 30 8)) (g13 0 (bsize o + 2) 1))
    (g12 1 31 (((ns - p) <<< 3) + 8))) (g12 8 31 ((ns - p) <<< 3))) (g10 8 31 ((ns - p) <<< 3))

theorem pi_pro (p ns : UInt64) : PI (proW p ns) := by intro o; simp [em, proW, g83, bpush, bsize]
theorem proW_len (p ns : UInt64) (o : Buf) : (proW p ns o).length = o.length + 6 := by simp [proW, g83, bpush]

/-- a def header DEF id npw nslots kind nres at AST word i, def number = |t| -/
def HdOk (x t : Buf) (i : UInt64) : Prop :=
  bget x i = 20 ∧ bget x (i + 3) < 251 ∧ bget x (i + 2) < bget x (i + 3) + 1 ∧ bget x (i + 5) < 251 ∧ bget x (i + 1) = bsize t

theorem g38_ok (x r o k t : Buf) (h : HdOk x t (bget r 0)) :
    g38 x r o k t = (g15 (g15 (g15 (g15 (g15 r 0 (bget r 0 + 6)) 1 (bget x (bget r 0 + 2))) 7 (bget x (bget r 0 + 3))) 2
        (bget x (bget r 0 + 5))) 6 2,
      (proW (bget x (bget r 0 + 2)) (bget x (bget r 0 + 3)) o, (g18 (g18 k 0 12 0 0) 1 1 0 0, g83 t (bsize o)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold g38
  extract_lets i d p s q v z0 z1 z2 z3 z4
  have hz : (z4 == 0) = false := by
    simp [z4, z3, z2, z1, z0, v, i, d, p, s, q, h1, h2, h3, h4, h5, g_1]
  rw [ite_eq_right (by simp [hz])]
  rfl

theorem g38_bad (x r o k t : Buf) (h : ¬ HdOk x t (bget r 0)) : g38 x r o k t = (g16 r, (o, (k, t))) := by
  unfold g38
  extract_lets i d p s q v z0 z1 z2 z3 z4
  have hz : (z4 == 0) = true := by
    simp only [HdOk] at h
    by_cases h1 : bget x (bget r 0) = 20 <;> by_cases h2 : bget x (bget r 0 + 3) < 251 <;>
      by_cases h3 : bget x (bget r 0 + 2) < bget x (bget r 0 + 3) + 1 <;> by_cases h4 : bget x (bget r 0 + 5) < 251 <;>
      by_cases h5 : bget x (bget r 0 + 1) = bsize t <;>
      simp_all [z4, z3, z2, z1, z0, v, i, d, p, s, q, g_1, g_0]
  rw [ite_eq_left hz]


/-- `Run s P`: whenever the fuelled main loop from s ends without error and with small code, it passed a state with P -/
def Run (s : GS) (P : GS → Prop) : Prop :=
  ∀ N, bget (G N s).1 4 ≠ 1 → ¬ 16777215 < bsize (G N s).2 → ∃ m, m ≤ N ∧ ∃ s', P s' ∧ G N s = G (N - m) s'

theorem Run.ofReach {s : GS} {P : GS → Prop} (h : Reach s P) : Run s P := fun N h1 h2 => by
  obtain ⟨m, hm, hp, he⟩ := reach_run h N h1 h2
  exact ⟨m, hm, _, hp, he⟩

theorem Run.done {s : GS} {P : GS → Prop} (h : P s) : Run s P := fun N _ _ => ⟨0, by omega, s, h, by simp⟩

theorem Run.bind {s : GS} {P Q : GS → Prop} (h : Run s P) (hq : ∀ s', P s' → Run s' Q) : Run s Q := fun N h1 h2 => by
  obtain ⟨m, hm, s', hp, he⟩ := h N h1 h2
  rw [he] at h1 h2
  obtain ⟨m', hm', s'', hq', he'⟩ := hq s' hp (N - m) h1 h2
  exact ⟨m + m', by omega, s'', hq', by rw [he, he']; congr 1; omega⟩

theorem Run.error {s : GS} {P : GS → Prop} (h : err s) : Run s P := fun N h1 _ => absurd (g39_err s h N) h1

theorem Run.toobig {s : GS} {P : GS → Prop} (h : big s) : Run s P := fun N _ h2 => by
  exfalso; apply h2; rw [g39_big s h N, bsize_u, UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by have := h.2; omega)]
  simp; have := h.1; omega

/-- one g39 step that is not a `st` step (the def header, r[6] = 0) -/
theorem Run.stepDef {s : GS} {P : GS → Prop} (h0 : g55 s.x s.r s.o = 0) (h6 : bget s.r 6 = 0) (hl : 5 ≤ s.r.length)
    (h : Run (match g38 s.x s.r s.o s.k s.t with | (r1, (o1, (k1, t1))) => ⟨s.x, r1, o1, k1, t1, s.f⟩) P) : Run s P := by
  intro N h1 h2
  cases N with
  | zero => exfalso; apply h1; unfold G; rw [g39]; exact g16_4 _ hl
  | succ n =>
    have e : G (n + 1) s = G n (match g38 s.x s.r s.o s.k s.t with | (r1, (o1, (k1, t1))) => ⟨s.x, r1, o1, k1, t1, s.f⟩) := by
      unfold G; rw [g39, h0, ite_eq_right (by decide)]; unfold g54; rw [ite_eq_left (by simp [h6])]
    rw [e] at h1 h2
    obtain ⟨m, hm, s', hp, he⟩ := h n h1 h2
    exact ⟨m + 1, by omega, s', hp, by rw [e, he]; congr 1; omega⟩

theorem st_t12 (s : GS) (n : UInt64) (hn : bget s.r 6 - 1 = n) (hc : bget s.k ((bget s.r 6 - 1) * 3) = 12) (f1 r3 o3 : Buf)
    (hR : g28 65536 (bget (if bget s.x (bget (g15 s.r 6 n) 0) == 21 then g15 (g15 s.r 6 n) 0 (bget (g15 s.r 6 n) 0 + 1)
        else g16 (g15 s.r 6 n)) 8)
      (s.f, ((if bget s.x (bget (g15 s.r 6 n) 0) == 21 then g15 (g15 s.r 6 n) 0 (bget (g15 s.r 6 n) 0 + 1)
        else g16 (g15 s.r 6 n)), s.o)) = (f1, (r3, o3))) :
    st s = ⟨s.x, g15 r3 8 0, g29 512
      (bget (if bget s.x (bget (g15 s.r 6 n) 0) == 21 then g15 (g15 s.r 6 n) 0 (bget (g15 s.r 6 n) 0 + 1) else g16 (g15 s.r 6 n)) 1)
      (bget (if bget s.x (bget (g15 s.r 6 n) 0) == 21 then g15 (g15 s.r 6 n) 0 (bget (g15 s.r 6 n) 0 + 1) else g16 (g15 s.r 6 n)) 2)
      0 (g83 (g83 o3 (g11 14 8 8)) (g11 15 8 0)), s.k, s.t, f1⟩ := by
  subst hn
  unfold st; rw [g37_t12 _ _ _ _ _ _ hc f1 r3 o3 hR]


/-- the root visit at any cursor below 2^40 (past |X| + 3 the tag is 0: error) -/
theorem root_visit (K : Cx) (hX : K.X.length < 2 ^ 31) (i : Nat) (hi : i < 2 ^ 40) : ∀ s L F, Inv K s (L ++ [(1, 0, 0)]) F →
    bget s.r 0 = i.toUInt64 → L.length + 300 * (K.X.length - i) + 300 < 2 ^ 60 → Reach s (VPost K s L F L.length i) := by
  intro s L F hI hr0 hB
  by_cases hiX : i ≤ K.X.length + 3
  · exact (visit_all K hX i).1 hiX s L F hI hr0 hB
  have ht : tg K.X i = 0 := by simp [tg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : K.X.length ≤ i)]
  refine Reach.step (live_of hI (by simp)) ?_
  rw [st_visit hI]
  obtain ⟨hl6, h0, -⟩ := r6_get hI hr0 L.length.toUInt64
  have hx : bget s.x i.toUInt64 = tg K.X i := by rw [hI.x, tg_u _ _ (by omega)]
  have hn0 : nt 0 = 0 := rfl
  rw [g36_bad _ _ _ _ (by rw [h0, hx, ht, hn0]; decide)]
  exact Reach.error (g16_err _ hl6)

/-- the state at a def boundary -/
structure Bnd (X : Buf) (u : UInt64) (s : GS) : Prop where
  x : s.x = X
  rl : s.r.length = 10
  r4 : bget s.r 4 ≠ 1
  r5 : bget s.r 5 ≠ 1
  r6 : bget s.r 6 = 0
  r8 : bget s.r 8 = 0
  r9 : bget s.r 9 = u
  kl : s.k.length < 2 ^ 62
  fl : s.f.length ≤ 65536
  ol : s.o.length < 2 ^ 24
  tl : s.t.length < 2 ^ 32

/-- the def context of the header at AST word i (def table T including this def's start) -/
def dK (X : Buf) (u : UInt64) (T : Buf) (i : Nat) : Cx := ⟨X, tg X (i + 2), tg X (i + 3), u, T, tg X (i + 5)⟩

/-- **one def** compiles: header fields valid, the body (root visit, depth 1) is CG with exits E, ENDDEF at i1;
the code after it is: prologue ++ body (exits patched to the epilogue) ++ ld a4/a5 ++ copy-down epilogue; every exit
jump passed Gen's range check -/
def DefC (X : Buf) (u : UInt64) (T : Buf) (i : Nat) (o o' : Buf) (i' : Nat) : Prop :=
  tg X i = 20 ∧ tg X (i + 3) < 251 ∧ tg X (i + 2) < tg X (i + 3) + 1 ∧ tg X (i + 5) < 251 ∧ tg X (i + 1) = bsize T ∧
  ∃ c i1 E, CG (dK X u (g83 T (bsize o)) i) 1 (i + 6) (proW (tg X (i + 2)) (tg X (i + 3)) o).length c i1 E ∧
    tg X i1 = 21 ∧ i' = i1 + 1 ∧
    o' = g29 512 (tg X (i + 2)) (tg X (i + 5)) 0 (g83 (g83
      (patchR (bsize (proW (tg X (i + 2)) (tg X (i + 3)) o ++ c)) (proW (tg X (i + 2)) (tg X (i + 3)) o ++ c)
        (E.map Nat.toUInt64).reverse) (g11 14 8 8)) (g11 15 8 0)) ∧
    ∀ e ∈ E, JOk e (proW (tg X (i + 2)) (tg X (i + 3)) o ++ c).length

end GenRef
