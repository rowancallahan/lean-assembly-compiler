-- SPDX-License-Identifier: GPL-2.0-only
import ProgramCall
import ShellSave
import CallTable
/-! # nano/next/call.lean: its state, written into bytes and read back
Like `shell` it ends each time it asks for something, and is started again with the answer. The words of the pipeline, `T`, always lie at byte 64 of its input. -/
namespace Call
open Script (le4 eventB b4_eq app_all cut_eq w4_eq)
open Brain (l4 w4 app bODY)
def numsB (s : C) : Text := le4 s.ph.toNat ++ (le4 s.lf.toNat ++ (le4 s.a.toNat ++ (le4 s.ni.toNat ++ (le4 s.ne.toNat ++ (le4 s.ng.toNat ++ (le4 s.g0.toNat ++ (le4 s.cu.toNat ++ (le4 s.mi.toNat ++ (le4 s.th.toNat ++ (le4 s.co.toNat ++ le4 s.st.toNat))))))))))
def stateB (s : C) (T : Text) : Text := numsB s ++ (le4 T.length ++ (le4 s.e.length ++ (T ++ s.e)))
theorem numsB_len (s : C) : (numsB s).length = 48 := by simp [numsB, le4]
theorem stateB_len (s : C) (T : Text) : (stateB s T).length = 56 + T.length + s.e.length := by simp [stateB, numsB_len, le4]; omega
theorem nums_eq (s : C) : nums s = numsB s := by unfold nums numsB; simp only [w4_eq]; simp
/-- both programs have their own `cut`, with the same text -/
theorem cut_is : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : Bytes), cut n x i e o = Script.cut n x i e o := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intro x i e o; rw [cut, Script.cut]; split; exact ih ..; rfl
theorem cut_at {x : List UInt8} {i e : UInt64} {l : Text} (h : Seg x i e l) (o : Text) : cut (len' x) x i e o = o ++ l := by rw [cut_is]; exact cut_eq _ _ _ h h.fuel
theorem state_eq {x : List UInt8} {e : UInt64} {T : Text} (h : Seg x wORDS e T) (s : C) (hs : s.e.length < 2 ^ 32) : state x e s = stateB s T := by
  have n : (e - wORDS).toNat = T.length := h.size
  unfold state; dsimp only
  rw [cut_at h, app_all _ _ hs]; simp only [w4_eq, n, Parse.len_eq hs, nums_eq]; simp [stateB]
/-- four bytes hold each of its numbers -/
structure Small (s : C) : Prop where
  ph : s.ph.toNat < 2 ^ 32
  lf : s.lf.toNat < 2 ^ 32
  a : s.a.toNat < 2 ^ 32
  ni : s.ni.toNat < 2 ^ 32
  ne : s.ne.toNat < 2 ^ 32
  ng : s.ng.toNat < 2 ^ 32
  g0 : s.g0.toNat < 2 ^ 32
  cu : s.cu.toNat < 2 ^ 32
  mi : s.mi.toNat < 2 ^ 32
  th : s.th.toNat < 2 ^ 32
  co : s.co.toNat < 2 ^ 32
  st : s.st.toNat < 2 ^ 32
/-- without the records and the bytes of the last answer -/
def C.bare (s : C) : C := { s with o := [], b := [] }
/-- **what was left is there again**: `z`: the bytes that it wanted to see -/
theorem load_eq {k b : UInt8} {n : Nat} {s : C} {T z : Text} (sm : Small s) (hk : k ≠ 5) (hn : n < 2 ^ 32) (hx : (eventB k b n ++ (stateB s T ++ z)).length < 2 ^ 32) :
    let x := eventB k b n ++ (stateB s T ++ z)
    ∃ e : UInt64, m x = event x e k.toUInt64 (UInt64.ofNat n) b.toUInt64 s.ph (about x (wORDS + s.a) e) (pay (cost s.ph k.toUInt64 (UInt64.ofNat n) s.ni) s.bare) ∧
      Seg x wORDS e T ∧ Seg x (e + l4 x 60) (len x) z ∧ Seg x e (e + l4 x 60) s.e := by
  intro x
  have a0 : Seg x 0 (len x) (k :: b :: 0 :: 0 :: (le4 n ++ (numsB s ++ (le4 T.length ++ (le4 s.e.length ++ (T ++ (s.e ++ z))))))) := (Seg.all x hx).of_eq (by simp [x, eventB, stateB])
  have L : x.length = 64 + T.length + s.e.length + z.length := by simp [x, eventB, stateB, numsB, le4]; omega
  have hx' : x.length < 2 ^ 32 := hx
  obtain ⟨-, r0, a1, -⟩ := Seg.cons a0; obtain ⟨-, r1, a2, -⟩ := Seg.cons a1; obtain ⟨-, -, a3, -⟩ := Seg.cons a2; obtain ⟨-, -, a4, -⟩ := Seg.cons a3
  simp only [numsB, List.append_assoc] at a4
  obtain ⟨n1, b1⟩ := b4_eq (show Seg x 4 _ _ from a4) hn
  obtain ⟨n2, b2⟩ := b4_eq (show Seg x 8 _ _ from b1) sm.ph
  obtain ⟨n3, b3⟩ := b4_eq (show Seg x 12 _ _ from b2) sm.lf
  obtain ⟨n4, b4'⟩ := b4_eq (show Seg x 16 _ _ from b3) sm.a
  obtain ⟨n5, b5⟩ := b4_eq (show Seg x 20 _ _ from b4') sm.ni
  obtain ⟨n6, b6⟩ := b4_eq (show Seg x 24 _ _ from b5) sm.ne
  obtain ⟨n7, b7⟩ := b4_eq (show Seg x 28 _ _ from b6) sm.ng
  obtain ⟨n8, b8⟩ := b4_eq (show Seg x 32 _ _ from b7) sm.g0
  obtain ⟨n9, b9⟩ := b4_eq (show Seg x 36 _ _ from b8) sm.cu
  obtain ⟨n10, b10⟩ := b4_eq (show Seg x 40 _ _ from b9) sm.mi
  obtain ⟨n11, b11⟩ := b4_eq (show Seg x 44 _ _ from b10) sm.th
  obtain ⟨n12, b12⟩ := b4_eq (show Seg x 48 _ _ from b11) sm.co
  obtain ⟨n13, b13⟩ := b4_eq (show Seg x 52 _ _ from b12) sm.st
  obtain ⟨n14, b14⟩ := b4_eq (show Seg x 56 _ _ from b13) (by omega)
  obtain ⟨n15, b15⟩ := b4_eq (show Seg x 60 _ _ from b14) (by omega)
  have c0 : Seg x 64 (len x) (T ++ (s.e ++ z)) := b15
  have at_ : ∀ (i j : UInt64) (a r : Text), Seg x i (len x) (a ++ r) → j.toNat = a.length → Seg x i (i + j) a ∧ Seg x (i + j) (len x) r := fun i j a r h hj => by
    obtain ⟨k, k1, k2⟩ := h.append
    have : i + j = k := UInt64.toNat_inj.1 (by have := k1.le; have := k2.le; rw [UInt64.toNat_add, hj]; omega)
    rw [this]; exact ⟨k1, k2⟩
  obtain ⟨d1, d2⟩ := at_ _ _ _ _ c0 n14
  obtain ⟨d3, d4⟩ := at_ _ _ _ _ d2 n15
  have q : ∀ {a b : UInt64}, a.toNat = b.toNat → a = b := UInt64.toNat_inj.1
  refine ⟨64 + l4 x 56, ?_, d1, d4, d3⟩
  have k5 : (k.toUInt64 == 5) = false := by rw [beq_eq_false_iff_ne]; exact fun z => hk (by have := (eqn k 5 (by decide)).mp z; exact this)
  unfold m; dsimp only
  rw [show rd x 0 = k.toUInt64 from r0, k5]; simp only [Bool.false_eq_true, if_false]
  rw [show rd x 1 = b.toUInt64 from r1, q (a := l4 x 4) (b := UInt64.ofNat n) (by show (Script.b4 x 4).toNat = _; rw [n1, UInt64.toNat_ofNat']; omega), q (a := l4 x 8) n2, q (a := l4 x 12) n3, q (a := l4 x 16) n4, q (a := l4 x 20) n5, q (a := l4 x 24) n6, q (a := l4 x 28) n7, q (a := l4 x 32) n8,
    q (a := l4 x 36) n9, q (a := l4 x 40) n10, q (a := l4 x 44) n11, q (a := l4 x 48) n12, q (a := l4 x 52) n13, cut_at (show Seg x (wORDS + l4 x 56) (wORDS + l4 x 56 + l4 x 60) s.e from d3)]
  rfl
end Call
