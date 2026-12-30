-- SPDX-License-Identifier: GPL-2.0-only
import ShellStar
/-! # nano/next/shell.lean: its state, written into bytes and read back
Each time the program asks for something it ends, and is started again with the answer. `stateB` is what it leaves; `load_eq`: read back, all is as it was, but the tape stands at another place. -/
namespace Script
open Shell (Word Piece State World Cmd)
open Parse (Ok OkW)
/-- the numbers in front, as `S` has them: `p`, `c` counted from the begin of the tape -/
def numsB (h l t : UInt64) (n : Nat) (s : S) : Text :=
  le4 h.toNat ++ (le4 s.st.toNat ++ (le4 s.tl.toNat ++ (le4 s.wk.toNat ++ (le4 s.hd.toNat ++ (le4 l.toNat ++ (le4 (s.p - t).toNat ++ (le4 s.q.toNat ++ (le4 (s.c - t).toNat ++ (le4 s.v.length ++ (le4 s.s.length ++ (le4 s.r.length ++ le4 n)))))))))))
def stateB (h l t : UInt64) (s : S) (T : Text) : Text := numsB h l t T.length s ++ (s.v ++ (s.s ++ (s.r ++ T)))
theorem state_eq {x : List UInt8} {h l t i e : UInt64} {T : Text} (sp : Seg x i e T) (s : S) (hv : s.v.length < 2 ^ 32) (hs : s.s.length < 2 ^ 32) (hr : s.r.length < 2 ^ 32) : state x h l t i e 0 s = stateB h l t s T := by
  have n : (e - i + 0).toNat = T.length := by have := sp.le; rw [UInt64.add_zero, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  unfold state; dsimp only
  rw [app_all _ _ hv, app_all _ _ hs, app_all _ _ hr, cut_eq _ _ _ sp sp.fuel]; unfold nums; simp only [w4_eq, n, Parse.len_eq hv, Parse.len_eq hs, Parse.len_eq hr]
  simp [stateB, numsB]
/-- an event: what came, a small number, a number -/
def eventB (k b : UInt8) (n : Nat) : Text := k :: b :: 0 :: 0 :: le4 n
theorem l4_eq (x : List UInt8) (p : UInt64) : Brain.l4 x p = b4 x p := rfl
/-- the program, with all that it reads first -/
def act (x : List UInt8) (k n h l t e : UInt64) (s : S) : List UInt8 :=
  if h == 0 then (if k == 5 then line x t s else ends x 1 s) else
  if h == 1 then
    if k == 1 && rd x e == 0 then goes x (e + 1) (e + n) l { s with p := e + 1, c := e + 1 } else
    if k == 1 && rd x e == 1 then refused x (e + 1) (e + n) s else more x t e s
  else if h == 2 then
    if k == 3 then ends x 7 s else
    let s := pay (if k == 1 then 65536 + 8 * n else 65536) s
    if s.ex != 0 then ends x 9 s else if k == 1 then fits x t e l n s else rest x t e l (alone s)
  else if h == 3 then
    if k == 1 && rd x e == 0 then sorts x t e l n s else
    if k == 1 && rd x e == 1 then rest x t e l (alone s) else ends x (if rd x e == 2 then 8 else 5) s
  else if h == 4 then
    let r := s.r
    rest x t e l { s with r := names (len' x) x (e + 1) (e + n) (Brain.app (len' r) r 0 s.q []) }
  else if k == 1 then goes x t e l { s with st := rd x 1, wk := most - n } else ends x 9 s
def readS (x : List UInt8) (t : UInt64) : S :=
  let a := 60 + b4 x 44
  let c := a + b4 x 48
  { st := b4 x 12, tl := b4 x 16, wk := b4 x 20, hd := b4 x 24, p := t + b4 x 32, q := b4 x 36, c := t + b4 x 40, ex := 0, v := cut (len' x) x 60 a [], s := cut (len' x) x a c [], r := cut (len' x) x c t [] }
theorem m_act (x : List UInt8) : m x = (let t := 60 + b4 x 44 + b4 x 48 + b4 x 52; act x (rd x 0) (b4 x 4) (b4 x 8) (b4 x 28) t (t + b4 x 56) (readS x t)) := rfl
/-- small numbers, so that four bytes hold them -/
structure Small (h l t : UInt64) (s : S) (T : Text) : Prop where
  h : h.toNat < 2 ^ 32
  st : s.st.toNat < 2 ^ 32
  tl : s.tl.toNat < 2 ^ 32
  wk : s.wk.toNat < 2 ^ 32
  hd : s.hd.toNat < 2 ^ 32
  l : l.toNat < 2 ^ 32
  p : (s.p - t).toNat < 2 ^ 32
  q : s.q.toNat < 2 ^ 32
  c : (s.c - t).toNat < 2 ^ 32
/-- **what was left is there again** -/
theorem load_eq {k b : UInt8} {n : Nat} {h l t : UInt64} {s : S} {T z : Text} (sm : Small h l t s T) (hn : n < 2 ^ 32) (hx : (eventB k b n ++ (stateB h l t s T ++ z)).length < 2 ^ 32) :
    let x := eventB k b n ++ (stateB h l t s T ++ z)
    ∃ t' e' : UInt64, m x = act x k.toUInt64 (UInt64.ofNat n) h l t' e' { s with p := t' + (s.p - t), c := t' + (s.c - t), ex := 0 } ∧ Seg x t' e' T ∧ Seg x e' (len x) z ∧ rd x 1 = b.toUInt64 := by
  intro x
  have a0 : Seg x 0 (len x) (k :: b :: 0 :: 0 :: (le4 n ++ (numsB h l t T.length s ++ (s.v ++ (s.s ++ (s.r ++ (T ++ z))))))) := (Seg.all x hx).of_eq (by simp [x, eventB, stateB])
  have L : x.length = 60 + s.v.length + s.s.length + s.r.length + T.length + z.length := by simp [x, eventB, stateB, numsB, le4]; omega
  have hx' : x.length < 2 ^ 32 := hx
  obtain ⟨-, r0, a1, -⟩ := Seg.cons a0; obtain ⟨-, r1, a2, -⟩ := Seg.cons a1; obtain ⟨-, -, a3, -⟩ := Seg.cons a2; obtain ⟨-, -, a4, -⟩ := Seg.cons a3
  simp only [numsB, List.append_assoc] at a4
  obtain ⟨n1, b1⟩ := b4_eq (show Seg x 4 _ _ from a4) hn
  obtain ⟨n2, b2⟩ := b4_eq (show Seg x 8 _ _ from b1) sm.h
  obtain ⟨n3, b3⟩ := b4_eq (show Seg x 12 _ _ from b2) sm.st
  obtain ⟨n4, b4'⟩ := b4_eq (show Seg x 16 _ _ from b3) sm.tl
  obtain ⟨n5, b5⟩ := b4_eq (show Seg x 20 _ _ from b4') sm.wk
  obtain ⟨n6, b6⟩ := b4_eq (show Seg x 24 _ _ from b5) sm.hd
  obtain ⟨n7, b7⟩ := b4_eq (show Seg x 28 _ _ from b6) sm.l
  obtain ⟨n8, b8⟩ := b4_eq (show Seg x 32 _ _ from b7) sm.p
  obtain ⟨n9, b9⟩ := b4_eq (show Seg x 36 _ _ from b8) sm.q
  obtain ⟨n10, b10⟩ := b4_eq (show Seg x 40 _ _ from b9) sm.c
  obtain ⟨n11, b11⟩ := b4_eq (show Seg x 44 _ _ from b10) (by omega)
  obtain ⟨n12, b12⟩ := b4_eq (show Seg x 48 _ _ from b11) (by omega)
  obtain ⟨n13, b13⟩ := b4_eq (show Seg x 52 _ _ from b12) (by omega)
  obtain ⟨n14, b14⟩ := b4_eq (show Seg x 56 _ _ from b13) (by omega)
  have c0 : Seg x 60 (len x) (s.v ++ (s.s ++ (s.r ++ (T ++ z)))) := b14
  have at_ : ∀ (i j : UInt64) (a r : Text), Seg x i (len x) (a ++ r) → j.toNat = a.length → Seg x i (i + j) a ∧ Seg x (i + j) (len x) r := fun i j a r h hj => by
    obtain ⟨k, k1, k2⟩ := h.append
    have : i + j = k := UInt64.toNat_inj.1 (by have := k1.le; have := k2.le; rw [UInt64.toNat_add, hj]; omega)
    rw [this]; exact ⟨k1, k2⟩
  obtain ⟨d1, d2⟩ := at_ _ _ _ _ c0 n11
  obtain ⟨d3, d4⟩ := at_ _ _ _ _ d2 n12
  obtain ⟨d5, d6⟩ := at_ _ _ _ _ d4 n13
  obtain ⟨d7, d8⟩ := at_ _ _ _ _ d6 n14
  have q : ∀ {a b : UInt64}, a.toNat = b.toNat → a = b := UInt64.toNat_inj.1
  refine ⟨_, _, ?_, d7, d8, r1⟩
  rw [m_act]; dsimp only
  rw [show rd x 0 = k.toUInt64 from r0, q (b := UInt64.ofNat n) (by rw [n1, UInt64.toNat_ofNat']; omega) (a := b4 x 4), q n2, q n7]
  congr 1
  unfold readS; dsimp only
  rw [q n3, q n4, q n5, q n6, q n8, q n9, q n10, cut_eq _ _ [] d1 d1.fuel, cut_eq _ _ [] d3 d3.fuel, cut_eq _ _ [] d5 d5.fuel]; rfl
/-- a place on the tape, in the new input -/
theorem moved {x x' : List UInt8} {t e t' e' p : UInt64} {T r : Text} (h : Seg x t e T) (h' : Seg x' t' e' T) (hp : Seg x p e r) (tp : t.toNat ≤ p.toNat) : Seg x' (t' + (p - t)) e' r := by
  have k : (p - t).toNat = p.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 tp)
  have l1 := h.le; have l2 := hp.le
  have s1 := h.skip (p - t) (by omega); have s2 := h'.skip (p - t) (by omega)
  rw [show t + (p - t) = p from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, k]; omega)] at s1
  rw [Seg.unique hp s1]; exact s2
theorem OkK.other {x x' : List UInt8} {t e t' e' : UInt64} {T : Text} (h : Seg x t e T) (h' : Seg x' t' e' T) (k : List K) : OkK x t e k → OkK x' t' e' k := by
  induction k with
  | nil => exact fun h => h
  | cons i k ih =>
    intro ok; cases i with
    | again i y a ws n =>
      obtain ⟨⟨a1, a2, a3, a4, l, j, a5, a6, a7⟩, a8⟩ := ok
      have l1 := h.le; have l2 := a7.le; have l3 := h'.le
      have k : (j - t).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
      exact ⟨⟨a1, a2, a3, a4, l, _, a5, by rw [UInt64.toNat_add, k]; omega, moved h h' a7 (by omega)⟩, ih a8⟩
    | cmd c => exact ⟨ok.1, ih ok.2⟩
    | ifok c => exact ⟨ok.1, ih ok.2⟩
    | ifnot c => exact ⟨ok.1, ih ok.2⟩
    | cond a b => exact ⟨ok.1, ok.2.1, ih ok.2.2⟩
    | other c => exact ⟨ok.1, ih ok.2⟩
    | close => exact ih ok
/-- the same place, after the program was started again -/
theorem Stands.other {x x' : List UInt8} {t e t' e' l : UInt64} {T : Text} (h : Seg x t e T) (h' : Seg x' t' e' T) {s : S} {P : Pos} (st : Stands x t e l s P) :
    Stands x' t' e' l { s with p := t' + (s.p - t), c := t' + (s.c - t) } P := by
  have l1 := h.le; have l3 := h'.le
  have at_ : ∀ {p r}, Seg x p e r → t.toNat ≤ p.toNat → (t' + (p - t)).toNat = t'.toNat + (p.toNat - t.toNat) := fun {p r} hp tp => by
    have l2 := hp.le; rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 tp)]; omega
  have sm : ∀ {k σ m p c}, Same t e l k s σ m → Same t' e' l k { s with p := p, c := c } σ m := fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, by omega⟩
  cases P with
  | run k σ => obtain ⟨a1, a2, a3, a4, a5⟩ := st; exact ⟨a1, sm a2, OkK.other h h' k a3, moved h h' a4 a5, by dsimp only; rw [at_ a4 a5]; omega⟩
  | pipe o n k σ => obtain ⟨a1, a2, a3, a4, a5, a6, a7, a9, a8⟩ := st; exact ⟨a1, sm a2, OkK.other h h' k a3, moved h h' a4 a8, a5, a6, a7, a9, by dsimp only; rw [at_ a4 a8]; omega⟩
  | stop why σ => exact st
  | word A o w li k σ =>
    obtain ⟨a1, ⟨m, a2, a2'⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := st
    refine ⟨a1, ⟨m, sm a2, ?_⟩, OkK.other h h' k a3, moved h h' a4 a12, a5, a6, a7, a8, a9, a10, a11, by dsimp only; rw [at_ a4 a12]; omega⟩
    cases A with
    | pipe n => exact a2'
    | each i y a =>
      obtain ⟨⟨-, -, -, -, ls, j, -, j1, j2⟩, -⟩ := a2'.2.2 [] 9 (by simp) (by simp [Shell.size])
      have := j2.le; have c1 : t.toNat ≤ s.c.toNat := by have := a2'.2.1; omega
      exact ⟨a2'.1, by have := a2'.2.1; dsimp only; rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 c1)]; omega, fun ws n hw hn => OkK.other h h' _ (a2'.2.2 ws n hw hn)⟩
end Script
