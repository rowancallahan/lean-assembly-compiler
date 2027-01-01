-- SPDX-License-Identifier: GPL-2.0-only
import Boots1
import Returns
/-! # The same 25 rounds, from a start of which less is known
In Boots1.lean the run begins with `M0` and an empty input. What the base leaves at the first round is `M0` but for three places: how fast the clock goes (`0x1300008`), the end piece of a program of nano (`0x1370000`), and all from 32 MiB on; and the input is 512 bytes 0. Here: the rounds are the same (`near`), each record of them is one that the base takes (`fits_all`), and the two programs that check the tables and the gates say yes (`gives_all`). -/
set_option autoImplicit false
namespace Sys
/-- `m` gives the records `r`, whatever cell 1 (the length of the last output) and cell 6 (how fast the clock goes) are -/
def Blind2 (x : List UInt8) (r : List Rec) : Prop := ∀ (y : List UInt8), XAg [(8, 16), (48, 56)] y x → m y = r.flatMap enc
theorem split2 {y x : List UInt8} (h : XAg [(8, 16), (48, 56)] y x) (l : 56 ≤ x.length) :
    ∃ (a b c e f g i j a' b' c' e' f' g' i' j' : UInt8), y = x.take 8 ++ [a, b, c, e, f, g, i, j] ++ (x.drop 16).take 32 ++ [a', b', c', e', f', g', i', j'] ++ x.drop 56 := by
  obtain ⟨len, h⟩ := h
  have out : ∀ (i : Nat), (i < 8 ∨ (16 ≤ i ∧ i < 48) ∨ 56 ≤ i) → y.getD i 0 = x.getD i 0 := fun i o => h i fun ⟨p, m, a, b⟩ => by
    rcases List.mem_cons.1 m with e | m
    · rw [e] at a b; dsimp only at a b; omega
    · rw [List.mem_singleton.1 m] at a b; dsimp only at a b; omega
  refine ⟨y.getD 8 0, y.getD 9 0, y.getD 10 0, y.getD 11 0, y.getD 12 0, y.getD 13 0, y.getD 14 0, y.getD 15 0, y.getD 48 0, y.getD 49 0, y.getD 50 0, y.getD 51 0, y.getD 52 0, y.getD 53 0, y.getD 54 0, y.getD 55 0, ?_⟩
  have t8 : (x.take 8).length = 8 := by rw [List.length_take]; omega
  have t32 : ((x.drop 16).take 32).length = 32 := by rw [List.length_take, List.length_drop]; omega
  refine List.ext_getElem (by simp only [List.length_append, t8, t32, List.length_drop, List.length_cons, List.length_nil]; omega) fun i h1 h2 => ?_
  have G : ∀ (u : List UInt8) (i : Nat) (h : i < u.length), u[i] = u.getD i 0 := fun u i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [G _ _ h1, G _ _ h2]
  have L : ∀ (u v : List UInt8) (i : Nat), i < u.length → (u ++ v).getD i 0 = u.getD i 0 := fun u v i h => by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left h]
  have R : ∀ (u v : List UInt8) (i : Nat), u.length ≤ i → (u ++ v).getD i 0 = v.getD (i - u.length) 0 := fun u v i h => by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right h]
  have n1 : (x.take 8 ++ [y.getD 8 0, y.getD 9 0, y.getD 10 0, y.getD 11 0, y.getD 12 0, y.getD 13 0, y.getD 14 0, y.getD 15 0]).length = 16 := by rw [List.length_append, t8]; rfl
  have n2 : (x.take 8 ++ [y.getD 8 0, y.getD 9 0, y.getD 10 0, y.getD 11 0, y.getD 12 0, y.getD 13 0, y.getD 14 0, y.getD 15 0] ++ (x.drop 16).take 32).length = 48 := by rw [List.length_append, n1, t32]
  have n3 : (x.take 8 ++ [y.getD 8 0, y.getD 9 0, y.getD 10 0, y.getD 11 0, y.getD 12 0, y.getD 13 0, y.getD 14 0, y.getD 15 0] ++ (x.drop 16).take 32 ++ [y.getD 48 0, y.getD 49 0, y.getD 50 0, y.getD 51 0, y.getD 52 0, y.getD 53 0, y.getD 54 0, y.getD 55 0]).length = 56 := by rw [List.length_append, n2]; rfl
  by_cases c1 : i < 8
  · rw [L _ _ _ (by rw [n3]; omega), L _ _ _ (by rw [n2]; omega), L _ _ _ (by rw [n1]; omega), L _ _ _ (by rw [t8]; omega), out i (.inl c1)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, c1, if_true]
  by_cases c2 : i < 16
  · rw [L _ _ _ (by rw [n3]; omega), L _ _ _ (by rw [n2]; omega), L _ _ _ (by rw [n1]; omega), R _ _ _ (by rw [t8]; omega), t8]
    have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases c3 : i < 48
  · rw [L _ _ _ (by rw [n3]; omega), L _ _ _ (by rw [n2]; omega), R _ _ _ (by rw [n1]; omega), n1, out i (.inr (.inl ⟨by omega, c3⟩))]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show i - 16 < 32 by omega, if_true, List.getElem?_drop, show 16 + (i - 16) = i by omega]
  by_cases c4 : i < 56
  · rw [L _ _ _ (by rw [n3]; omega), R _ _ _ (by rw [n2]; omega), n2]
    have : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [R _ _ _ (by rw [n3]; omega), n3, out i (.inr (.inr (by omega)))]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 56 + (i - 56) = i by omega]
set_option hygiene false in
macro "blinds% " n:ident x:ident r:ident : command => `(
  theorem $n : Blind2 $x $r := fun y h => by
    have l : 56 ≤ ($x).length := by decide +kernel
    obtain ⟨a, b, c, e, f, g, i, j, a', b', c', e', f', g', i', j', rfl⟩ := split2 h l
    kernel_rfl)
blinds% c7 x7 r7
blinds% c8 x8 r8
blinds% c9 x9 r9
blinds% c10 x10 r10
blinds% c11 x11 r11
blinds% c12 x12 r12
blinds% c13 x13 r13
blinds% c14 x14 r14
blinds% c15 x15 r15
blinds% c16 x16 r16
blinds% c17 x17 r17
blinds% c18 x18 r18
blinds% c19 x19 r19
blinds% c20 x20 r20
blinds% c21 x21 r21
blinds% c22 x22 r22
blinds% c23 x23 r23
blinds% c24 x24 r24
/-- in the rounds 1 to 6 `sys` looks at cell 1: there only the clock is open -/
def BlindC (x : List UInt8) (r : List Rec) : Prop := ∀ (y : List UInt8), XAg [(48, 56)] y x → m y = r.flatMap enc
theorem g_same {y x : List UInt8} (h : XAg [(48, 56)] y x) (i : UInt64) (i1 : i.toNat < 64) (i2 : i.toNat ≠ 6) : g y i = g x i := by
  have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  refine UInt64.toNat_inj.1 ?_; unfold g; rw [l8_look _ _ (by omega), l8_look _ _ (by omega)]
  refine n8_congr fun j hj => h.2 _ fun ⟨p, m, a, b⟩ => ?_
  rw [List.mem_singleton.1 m] at a b; dsimp only at a b; omega
theorem tables_same {y x : List UInt8} (h : XAg [(48, 56)] y x) (i : UInt64) (o : List UInt8) : tables y i o = tables x i o := by
  have g7 := g_same h 7 (by decide) (by decide); have g8 := g_same h 8 (by decide) (by decide)
  unfold tables; rw [g7, g8]; rfl
theorem made_same {y x : List UInt8} (h : XAg [(48, 56)] y x) (o : List UInt8) : made y o = made x o := by
  have g7 := g_same h 7 (by decide) (by decide); have g1 := g_same h 1 (by decide) (by decide); have g11 := g_same h 11 (by decide) (by decide)
  unfold made; dsimp only; rw [g7, g1, g11, tables_same h]; rfl
theorem gates_same {y x : List UInt8} (h : XAg [(48, 56)] y x) (o : List UInt8) : gates y o = gates x o := by
  have g1 := g_same h 1 (by decide) (by decide)
  unfold gates; rw [g1]; rfl
theorem blind_c {x : List UInt8} {r : List Rec} (o : m x = r.flatMap enc) (k : (g x 4).toNat = (15 : UInt64).toNat ∨ (g x 4).toNat = (1 : UInt64).toNat ∨ (g x 4).toNat = (2 : UInt64).toNat) : BlindC x r := fun y h => by
  refine Eq.trans ?_ o
  have g4 := g_same h 4 (by decide) (by decide)
  rcases k with k | k | k
  · rw [m_15 (by rw [g4]; exact k), m_15 k, tables_same h]
  · rw [m_1 (by rw [g4]; exact k), m_1 k, made_same h]
  · rw [m_2 (by rw [g4]; exact k), m_2 k, gates_same h]
theorem c1 : BlindC x1 r1 := blind_c out_1 (.inl (by decide +kernel))
theorem c2 : BlindC x2 r2 := blind_c out_2 (.inr (.inl (by decide +kernel)))
theorem c3 : BlindC x3 r3 := blind_c out_3 (.inr (.inl (by decide +kernel)))
theorem c4 : BlindC x4 r4 := blind_c out_4 (.inr (.inl (by decide +kernel)))
theorem c5 : BlindC x5 r5 := blind_c out_5 (.inr (.inl (by decide +kernel)))
theorem c6 : BlindC x6 r6 := blind_c out_6 (.inr (.inr (by decide +kernel)))
/-- the input of the first round -/
def z0 : List UInt8 := List.replicate 512 0
theorem c0 : Blind2 z0 r0 := fun y h => by
  have l : 56 ≤ z0.length := by decide +kernel
  obtain ⟨a, b, c, e, f, g, i, j, a', b', c', e', f', g', i', j', rfl⟩ := split2 h l
  kernel_rfl
/-- where the start may differ from `M0` -/
def T0 : Rs × Rs := ([(0x1300008, 0x1300010), (0x1370000, 0x1370040), (0x2000000, 2 ^ 40)], [])
after% T1 T0 r0
after% T2 T1 r1
after% T3 T2 r2
after% T4 T3 r3
after% T5 T4 r4
after% T6 T5 r5
after% T7 T6 r6
after% T8 T7 r7
after% T9 T8 r8
after% T10 T9 r9
after% T11 T10 r10
after% T12 T11 r11
after% T13 T12 r12
after% T14 T13 r13
after% T15 T14 r14
after% T16 T15 r15
after% T17 T16 r16
after% T18 T17 r17
after% T19 T18 r18
after% T20 T19 r19
after% T21 T20 r20
after% T22 T21 r21
after% T23 T22 r22
after% T24 T23 r23
after% T25 T24 r24
/-! ## Each of them by its number -/
/-- where round `n` may differ from the one of Booted.lean; its memory, its input, its records, and the key that it gets -/
def Ts (n : Nat) : Rs × Rs := [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25].getD n T25
def Ms (n : Nat) : Mem := [M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, M13, M14, M15, M16, M17, M18, M19, M20, M21, M22, M23, M24, M25].getD n M25
def Xs (n : Nat) : List UInt8 := [z0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25].getD n x25
def Rcs (n : Nat) : List Rec := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24].getD n []
def want (i : Nat) : Nat := if 11 ≤ i then keyAt i else 0
/-- what is open in the input of round `n` -/
def gap (n : Nat) : Rs := if n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 then [(48, 56)] else [(8, 16), (48, 56)]
/-- a round that begins like number `n` -/
structure Begins1 (d : Nat → Nat → List UInt8) (n : Nat) (t : State) : Prop where
  disk : t.disk = d
  mem : Agree (Ts n).1 t.mem (Ms n)
  next : XAg (gap n) t.next (Xs n)
/-- only the clock, the length, the screen program's output, the end piece, and all from 32 MiB on -/
def loose (J : Rs) : Bool := J.all fun p => (decide (8 ≤ p.1) && decide (p.2 ≤ 16)) || (decide (48 ≤ p.1) && decide (p.2 ≤ 56)) || (decide (0x200000 ≤ p.1) && decide (p.2 ≤ 0x1200000)) || (decide (CEL + 8 ≤ p.1) && decide (p.2 ≤ CEL + 16)) || (decide (CEL + 48 ≤ p.1) && decide (p.2 ≤ CEL + 56)) ||
  (decide (0x1300008 ≤ p.1) && decide (p.2 ≤ 0x1300010)) || (decide (0x1370000 ≤ p.1) && decide (p.2 ≤ 0x1370040)) || decide (0x2000000 ≤ p.1)
def Loose (i : Nat) : Prop := (8 ≤ i ∧ i < 16) ∨ (48 ≤ i ∧ i < 56) ∨ (0x200000 ≤ i ∧ i < 0x1200000) ∨ (CEL + 8 ≤ i ∧ i < CEL + 16) ∨ (CEL + 48 ≤ i ∧ i < CEL + 56) ∨ (0x1300008 ≤ i ∧ i < 0x1300010) ∨ (0x1370000 ≤ i ∧ i < 0x1370040) ∨ (0x2000000 ≤ i)
theorem loose_in {J : Rs} (h : loose J = true) {i : Nat} (g : inJ J i) : Loose i := by
  obtain ⟨p, m, a, b⟩ := g
  have := List.all_eq_true.1 h p m; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; unfold Loose; omega
theorem most2 {J G : Rs} {y x : List UInt8} (h : XAg J y x) (e : J.all (fun p => G.any fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2)) = true) : XAg G y x := by
  refine ⟨h.1, fun i hi => h.2 i fun ⟨p, m, a, b⟩ => hi ?_⟩
  obtain ⟨q, m', g⟩ := List.any_eq_true.1 (List.all_eq_true.1 e p m); simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  exact ⟨q, m', by omega, by omega⟩
theorem loose_all : ∀ n < 26, loose (Ts n).1 = true := by decide +kernel
/-- **what such a round has in memory**: the same, but for the loose places -/
theorem Begins1.same {d : Nat → Nat → List UInt8} {n : Nat} {t : State} (h : Begins1 d n t) (hn : n < 26) (i : Nat) (o : ¬ Loose i) : t.mem i = Ms n i :=
  h.mem i (by unfold Loose at o; omega) fun g => o (loose_in (loose_all n hn) g)
section
variable {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q)
/-- the records of round `n` are ones that it can do -/
def Does (d : Nat → Nat → List UInt8) (n : Nat) : Prop := ∀ (key : Nat), (6 ≤ n ∨ n = 0 ∨ key = 0) → Cans key D0 d (Rcs n) (Ms n, Xs n)
theorem out_near {n : Nat} {t : State} (h : Begins1 d n t) (hn : n < 25) : m t.next = (Rcs n).flatMap enc := by
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0 _ h.next
  · exact c1 _ h.next
  · exact c2 _ h.next
  · exact c3 _ h.next
  · exact c4 _ h.next
  · exact c5 _ h.next
  · exact c6 _ h.next
  · exact c7 _ h.next
  · exact c8 _ h.next
  · exact c9 _ h.next
  · exact c10 _ h.next
  · exact c11 _ h.next
  · exact c12 _ h.next
  · exact c13 _ h.next
  · exact c14 _ h.next
  · exact c15 _ h.next
  · exact c16 _ h.next
  · exact c17 _ h.next
  · exact c18 _ h.next
  · exact c19 _ h.next
  · exact c20 _ h.next
  · exact c21 _ h.next
  · exact c22 _ h.next
  · exact c23 _ h.next
  · exact c24 _ h.next
include same in
theorem does {n : Nat} (hn : n < 25) : Does d n := fun key hk => by
  have e : ∀ {key : Nat} {l : List Rec} {s : Mem × List UInt8}, l.all easy = true → Cans key D0 d l s := cans_easy same
  by_cases z : n = 0 ∨ 6 ≤ n
  · have q : ∀ n < 25, (n = 0 ∨ 6 ≤ n) → (Rcs n).all easy = true := by decide +kernel
    exact e (q n hn z)
  obtain rfl : key = 0 := by omega
  have c : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl
  · exact tables_1 same
  · exact tables_2 same
  · exact tables_3 same
  · exact tables_4 same
  · exact gates_5 same
theorem okl_all : ∀ n < 25, okl (Rcs n) ((Ts n).1, gap n) = true := by decide +kernel
/-- the input after the round shows only the loose cells -/
theorem shows_all : ∀ n < 25, (sims (Rcs n) ((Ts n).1, gap n)).2.all (fun p => (gap (n + 1)).any fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2)) = true := by decide +kernel
theorem sims_all : ∀ n < 25, (sims (Rcs n) ((Ts n).1, gap n)).1 = (Ts (n + 1)).1 := by decide +kernel
/-- only the rounds from 11 on look for a key -/
theorem look_all : ∀ n < 11, (Rcs n).any (fun r => kd r == 5) = false := by decide +kernel
/-- **round after round** -/
theorem round_any (key : Nat) {n : Nat} (hn : n < 25) (D : Does d n) (hk : 6 ≤ n ∨ n = 0 ∨ key = 0) {t w : State} (h : Begins1 d n t) (R : Round t w) (k5 : 11 ≤ n → n8 w.mem (CEL + 16) = key) :
    (w.disk = d) ∧ (Agree (Ts (n + 1)).1 w.mem (acts key D0 (Rcs n) (Ms n, Xs n)).1) ∧ (XAg (gap (n + 1)) w.next (acts key D0 (Rcs n) (Ms n, Xs n)).2) := by
  have g := one_round (key := key) (d := d) (s := ((Ts n).1, gap n)) R (out_near h hn) (D key hk) rfl rfl ⟨h.disk, h.mem, h.next⟩ (okl_all n hn) fun a => by
    refine n8_digits (k5 ?_); refine Nat.le_of_not_lt fun l => ?_; rw [look_all n l] at a; cases a
  rw [sims_all n hn] at g; exact ⟨g.1, g.2.1, most2 g.2.2 (shows_all n hn)⟩
theorem p11 (key : Nat) : n8 (acts key D0 r11 (M11, x11)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p12 (key : Nat) : n8 (acts key D0 r12 (M12, x12)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p13 (key : Nat) : n8 (acts key D0 r13 (M13, x13)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p14 (key : Nat) : n8 (acts key D0 r14 (M14, x14)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p15 (key : Nat) : n8 (acts key D0 r15 (M15, x15)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p16 (key : Nat) : n8 (acts key D0 r16 (M16, x16)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p17 (key : Nat) : n8 (acts key D0 r17 (M17, x17)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p18 (key : Nat) : n8 (acts key D0 r18 (M18, x18)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p19 (key : Nat) : n8 (acts key D0 r19 (M19, x19)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p20 (key : Nat) : n8 (acts key D0 r20 (M20, x20)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p21 (key : Nat) : n8 (acts key D0 r21 (M21, x21)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p22 (key : Nat) : n8 (acts key D0 r22 (M22, x22)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p23 (key : Nat) : n8 (acts key D0 r23 (M23, x23)).1 (CEL + 32) = 3 := by kernel_rfl
theorem p24 (key : Nat) : n8 (acts key D0 r24 (M24, x24)).1 (CEL + 32) = 3 := by kernel_rfl
/-- in the rounds from 11 on, whatever key comes, the next one begins in phase 3 -/
theorem phases {n : Nat} (h1 : 11 ≤ n) (h2 : n < 25) (key : Nat) : n8 (acts key D0 (Rcs n) (Ms n, Xs n)).1 (CEL + 32) = 3 := by
  have c : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p11 key
  · exact p12 key
  · exact p13 key
  · exact p14 key
  · exact p15 key
  · exact p16 key
  · exact p17 key
  · exact p18 key
  · exact p19 key
  · exact p20 key
  · exact p21 key
  · exact p22 key
  · exact p23 key
  · exact p24 key
theorem next_all {n : Nat} (hn : n < 25) : ((acts (want n) D0 (Rcs n) (Ms n, Xs n)).1 = Ms (n + 1)) ∧ ((acts (want n) D0 (Rcs n) (Ms n, Xs n)).2 = Xs (n + 1)) := by
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by kernel_rfl, by decide +kernel⟩
  · exact ⟨rfl, in_1⟩
  · exact ⟨rfl, in_2⟩
  · exact ⟨rfl, in_3⟩
  · exact ⟨rfl, in_4⟩
  · exact ⟨rfl, in_5⟩
  · exact ⟨rfl, in_6⟩
  · exact ⟨rfl, in_7⟩
  · exact ⟨rfl, in_8⟩
  · exact ⟨rfl, in_9⟩
  · exact ⟨rfl, in_10⟩
  · exact ⟨rfl, in_11⟩
  · exact ⟨rfl, in_12⟩
  · exact ⟨rfl, in_13⟩
  · exact ⟨rfl, in_14⟩
  · exact ⟨rfl, in_15⟩
  · exact ⟨rfl, in_16⟩
  · exact ⟨rfl, in_17⟩
  · exact ⟨rfl, in_18⟩
  · exact ⟨rfl, in_19⟩
  · exact ⟨rfl, in_20⟩
  · exact ⟨rfl, in_21⟩
  · exact ⟨rfl, in_22⟩
  · exact ⟨rfl, in_23⟩
  · exact ⟨rfl, in_24⟩
include same in
/-- **the next round is the next one of Booted.lean**, if the key is the one that is wanted -/
theorem near_next {n : Nat} (hn : n < 25) {t w : State} (h : Begins1 d n t) (R : Round t w) (key : phase w = 3 → n8 w.mem (CEL + 16) = want n) : Begins1 d (n + 1) w := by
  have E : CEL = 0x1200000 := rfl
  have k5 : 11 ≤ n → n8 w.mem (CEL + 16) = want n := fun h11 => key (by
    obtain ⟨_, g, _⟩ := round_any _ hn (does same hn) (.inl (by omega)) h R fun _ => rfl
    refine Eq.trans (n8_congr fun i hi => g _ (by omega) fun z => ?_) (phases h11 hn (n8 w.mem (CEL + 16)))
    have := loose_in (loose_all (n + 1) (by omega)) z; unfold Loose at this; omega)
  obtain ⟨g1, g2, g3⟩ := round_any (want n) hn (does same hn) (by unfold want; by_cases c : 11 ≤ n; exact .inl (by omega); exact .inr (.inr (if_neg c))) h R k5
  obtain ⟨e1, e2⟩ := next_all hn; rw [e1] at g2; rw [e2] at g3
  exact ⟨g1, g2, g3⟩
include same in
theorem near {b : State} (h0 : Begins1 d 0 b) (t : Nat → State) (t0 : t 0 = b) : ∀ (n : Nat), n ≤ 25 → (∀ (i : Nat), i < n → Round (t i) (t (i + 1))) → (∀ (i : Nat), i < n → phase (t (i + 1)) = 3 → n8 (t (i + 1)).mem (CEL + 16) = want i) → Begins1 d n (t n) := by
  intro n; induction n with
  | zero => intro _ _ _; rw [t0]; exact h0
  | succ n ih => intro hn r k; exact near_next same (by omega) (ih (by omega) (fun i hi => r i (by omega)) fun i hi => k i (by omega)) (r n (by omega)) (k n (by omega))
/-! ## The records -/
/-- a record that the base takes: kind, places and lengths fit, and the disk is number 0 -/
def fits1 (r : Rec) : Bool := let k := kd r; let a := ra r; let b := rb r; let c := rc r; let N := 0x12000000
  (k == 1 && decide (a + c ≤ N) && decide (b + c ≤ N) && (decide (a + c ≤ b) || decide (b + c ≤ a))) || (k == 2 && decide (a + 8 ≤ N)) || (k == 3 && decide (a < 6) && decide (b ≤ 1048576)) || ((k == 4 || k == 15 || k == 6 || k == 14) && a == 0) || k == 5 || k == 12 || k == 16 ||
  (k == 8 && decide (a < 0x2000000)) || (k == 9) || (k == 10 && decide (a < 256)) || (k == 11 && decide (a + c ≤ N)) || (k == 13 && decide (a + c ≤ N))
theorem fits_all : ∀ n < 25, (Rcs n).all fits1 = true := by decide +kernel
theorem steps_exec_from {b : State} (l : List Rec) : ∀ {o : List UInt8} {s u : State}, Exec o b s → Steps l s u → Exec (o ++ l.flatMap enc) b u := by
  induction l with
  | nil => intro o s u h e; rw [List.flatMap_nil, List.append_nil, show u = s from e]; exact h
  | cons r l ih =>
    intro o s u h e; obtain ⟨v, g, e⟩ := e; rw [List.flatMap_cons, ← List.append_assoc]; obtain ⟨k, a, b', c⟩ := r
    exact ih (.snoc h (enc_length _) (by obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b' c; rw [f1, f2, f3, f4]; exact g)) e
theorem steps_exec (l : List Rec) {s u : State} (h : Steps l s u) : Exec (l.flatMap enc) s u := steps_exec_from (o := []) l (.nil _) h
/-- **the programs that check the tables and the gates give their 16 KiB** -/
theorem calls_give {key : Nat} {l : List Rec} {s : Rs × Rs} {t : State} {M : Mem} {x : List UInt8} (h : (t.disk = d) ∧ (Agree s.1 t.mem M) ∧ (XAg s.2 t.next x)) (c : Cans key D0 d l (M, x)) (ok : okl l s = true) (k5 : l.any (fun r => kd r == 5) = false) :
    ∀ (l1 l2 : List Rec) (q : Rec) (w : State), l = l1 ++ q :: l2 → (kd q = 3) → (ra q = 4 ∨ ra q = 5) → Exec (l1.flatMap enc) t w → (gives' (ra q) (slice w.mem 0 (rb q))).length = size' (ra q) := by
  induction l generalizing s t M x with
  | nil => intro l1 l2 q w e; simp at e
  | cons r l ih =>
    intro l1 l2 q w e k a E
    have E' := exec_steps l1 E
    unfold okl at ok; simp only [Bool.and_eq_true] at ok; obtain ⟨⟨ok1, _⟩, ok2⟩ := ok
    rw [List.any_cons, Bool.or_eq_false_iff] at k5
    cases l1 with
    | nil =>
      injection e with e1 e2; subst e1
      obtain rfl : w = t := E'
      have empty : cut s.1 0 (rb r) 0 = [] := by
        unfold okr at ok1; simp only [k, show ¬ (ra r = 0) by omega, show ¬ (ra r = 1) by omega, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.reduceEqDiff, false_and, or_false, false_or, true_and] at ok1
        exact ok1.2
      rw [slice_agree h.2.1 (show rb r < 4294967296 from Nat.mod_lt _ (by decide)) empty]
      have g := c.1; unfold Can at g; change (kd r = 1) ∨ (kd r = 2) ∨ (kd r = 3 ∧ ra r = 0) ∨ (kd r = 3 ∧ ra r = 1) ∨ (kd r = 3 ∧ (ra r = 4 ∨ ra r = 5) ∧ (gives' (ra r) (slice M 0 (rb r))).length = size' (ra r)) ∨ (kd r = 4 ∧ _) ∨ (kd r = 5) ∨ (kd r = 8) ∨ (kd r = 11) ∨ (kd r = 13) ∨ (kd r = 16) at g
      rcases g with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | h | h | h | h | h
      all_goals first | exact h | omega
    | cons r' l1 =>
      injection e with e1 e2; subst e1
      obtain ⟨u, o, st⟩ := E'
      obtain ⟨d1, am, ax⟩ := one_record (key := key) o c.1 h.1 h.2.1 h.2.2 ok1 fun z => by rw [z] at k5; exact absurd k5.1 (by decide)
      refine ih ⟨d1, am, ax⟩ c.2 ok2 k5.2 l1 l2 q w e2 k a ?_
      exact steps_exec l1 st
end
end Sys
