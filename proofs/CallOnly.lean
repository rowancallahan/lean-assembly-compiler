-- SPDX-License-Identifier: GPL-2.0-only
import CallProgs
/-! # nano/next/call.lean: the tools that take no files: only words, or only an input -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- an output that is too long gives only a message -/
def lim (n : Text) (g : Gave) : Gave := if g.output.length ≤ Operands.limit then g else Operands.big n g.work
/-- what does not change while a tool runs: `T`: the words of the pipeline; `n`: its name, `a`: where it begins, `y`: where the next one does; `said`: the messages before it -/
structure Same (T n : Text) (a y : Nat) (said : Text) (s : C) : Prop where
  fits : Fits s T
  at_ : s.a.toNat = a
  ends : a + n.length + 2 ≤ y ∧ y ≤ T.length
  g0 : s.g0.toNat = said.length
  low : Pot (said.length + 80) s.lf.toNat a
/-- **the output is copied to its place**, and the tool ends -/
theorem exit_copy {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) (r k : UInt64) (st : UInt8) {out : Text} (work : Nat) (hr : 0x200000 ≤ r.toNat ∧ r.toNat ≤ 0x500000)
    (hk : k.toNat = out.length) (ln : out.length ≤ 900001) (h : slice M r.toNat out.length = out) : ∃ N, Exit T n a y said (lim n ⟨st, out, ms, work⟩) M { s with ne := k, st := st.toUInt64, o := cp r rES k s.o } 1 N := by
  have G := (Made.none M s ho hb).copy r rES k (s' := { s with ne := k, st := st.toUInt64, o := cp r rES k s.o }) rfl rfl (by omega) (.inl (by show _ ≤ 0x600000; omega)) (.inr (.inl (by show 0x300000 ≤ 0x600000 ∧ 0x600000 + _ ≤ _; omega)))
  rw [hk, h] at G
  have f := S.fits
  have L := pot.1; have L' := pot.2
  refine ⟨_, ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, by show k.toNat < _; omega, f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, f.words, f.own⟩, G, by decide, by rw [show ({ s with ne := k, st := st.toUInt64, o := cp r rES k s.o } : C).b = s.b from rfl, hb]; decide, S.at_, S.ends, S.g0, S.low, ?_⟩
  have sd : ∀ s' : C, s'.ng = s.ng → Said (write M rES.toNat out) s' (said ++ ms) := fun s' q => ⟨by rw [q]; exact hs.ng, by rw [Base.slice_other _ _ _ _ _ (.inr (by show 0x600000 + _ ≤ 0x800000; omega))]; exact hs.at_⟩
  unfold lim; by_cases q : out.length ≤ Operands.limit
  · rw [if_pos q]; exact .inl ⟨hk, q, Base.slice_write _ _ _, rfl, sd _ rfl, pot⟩
  · rw [if_neg q]; exact .inr ⟨by show 900000 < k.toNat; rw [hk]; exact Nat.lt_of_not_le q, rfl, rfl, List.append_assoc _ _ _, ms, sd _ rfl⟩
/-- the same if it was too long for `call`, which then only counts -/
theorem exit_big {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s (said ++ ms)) {g : Gave} (h : 900000 < g.output.length) : ∃ N, Exit T n a y said (lim n g) M { s with ne := 900001 } 0 N := by
  have f := S.fits
  refine ⟨M, ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (900001 : UInt64).toNat < 2 ^ 32 by decide), f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩, (Made.none M s ho hb).same rfl rfl, by decide, by rw [show ({ s with ne := 900001 } : C).b = s.b from rfl, hb]; decide, S.at_, S.ends, S.g0, S.low, ?_⟩
  unfold lim; rw [if_neg (by exact Nat.not_le.2 h)]; exact .inr ⟨(show 900000 < (900001 : UInt64).toNat by decide), rfl, rfl, List.append_assoc _ _ _, ms, ⟨hs.ng, hs.at_⟩⟩
/-- it gives nothing, with status `st` -/
theorem exit_none {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) (st : UInt8) (work : Nat) :
    Exit T n a y said ⟨st, [], ms, work⟩ M { s with ne := 0, st := st.toUInt64 } 0 M := by
  have f := S.fits
  exact ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, f.words, f.own⟩, (Made.none M s ho hb).same rfl rfl, by decide,
    by rw [show ({ s with ne := 0, st := st.toUInt64 } : C).b = s.b from rfl, hb]; decide, S.at_, S.ends, S.g0, S.low, .inl ⟨rfl, by show 0 ≤ _; omega, rfl, rfl, ⟨hs.ng, hs.at_⟩, pot⟩⟩
/-- it gives nothing but the message `k` -/
theorem exit_no {T n : Text} {e : UInt64} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s said) (k : Fin 11) (work : Nat) {x : List UInt8} (hx : x.length < 2 ^ 32) :
    ∃ s' N, no x e (UInt64.ofNat k.val) s = ready x e s' ∧ s'.lf = s.lf ∧ Exit T n a y said ⟨2, [], sayT k.val, work⟩ M s' 1 N := by
  have f := S.fits; have L := sayT_len k; have p1 := S.low.1; have p2 := S.low.2; have en := S.ends; have fw := f.words
  obtain ⟨l, o, b, e1, e2, e3, e4, e5⟩ := say_ok (x := x) (s := { s with ne := 0, st := 2 }) (said := said) (Seg.none hx (Nat.zero_le _)) (nm := []) (i := 0) k ((Made.none M s ho hb).same rfl rfl) (by show s.b.length + 0 + 70 ≤ _; rw [hb]; decide) ⟨hs.ng, hs.at_⟩ (by show said.length + 0 + 70 ≤ _; omega)
  rw [List.nil_append] at e2 e3 e5
  refine ⟨{ s with ne := 0, ng := l, st := 2, o := o, b := b }, _, by unfold no; rw [e1], rfl, ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), by show l.toNat < _; rw [e3]; omega, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, (show (2 : UInt64).toNat < 2 ^ 32 by decide)⟩, f.words, f.own⟩,
    e4, by decide, by show b.length ≤ _; rw [e2, show ({ s with ne := 0, st := 2 } : C).b = s.b from rfl, hb]; show 0 + _ ≤ _; omega, S.at_, S.ends, S.g0, S.low, .inl ⟨rfl, by show 0 ≤ _; omega, rfl, rfl, e5, ?_⟩⟩
  refine ⟨?_, by omega⟩
  show 65536 * (said ++ sayT k.val).length + _ ≤ _; rw [List.length_append]; show _ + 80 * s.lf.toNat ≤ _; omega
theorem event_4 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 4) : event x e 1 n l 4 g s = gives x e 4 n l (e + l4 x 60) g s ∧ event x e 0 n l 4 g s = big x e s := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((4 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 7) = false from rfl,
    show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((1 : UInt64) != 1) = false from rfl, show ((0 : UInt64) != 1) = true from rfl, show ((4 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, if_true, Bool.false_and])
/-- where the output begins in what the program gave -/
def fromOf (p : UInt8) : UInt64 := if p = 102 then rAW + 1 else rAW
def Place3 (p : UInt8) : Prop := p = 102 ∨ p = 108 ∨ p = 110
theorem decode_len {p : UInt8} (hp : Place3 p) {o : Text} (ho : o ≠ []) : (decode p o).2.length = if p = 110 then o.length else o.length - 1 := by
  rcases hp with rfl | rfl | rfl <;> unfold decode Operands.fromHead Operands.fromEnd <;> simp
theorem decode_at {p : UInt8} (hp : Place3 p) {o : Text} (ho : o ≠ []) {M : Mem} (h : slice M rAW.toNat o.length = o) : slice M (fromOf p).toNat (decode p o).2.length = (decode p o).2 := by
  have k : 1 ≤ o.length := List.length_pos_iff.2 ho
  rw [decode_len hp ho]
  rcases hp with rfl | rfl | rfl
  · show slice M (0x200000 + 1) (o.length - 1) = o.tail; rw [← Base.slice_drop M _ _ 1 k]; show (slice M rAW.toNat _).drop 1 = _; rw [h, List.drop_one]
  · show slice M 0x200000 (o.length - 1) = o.dropLast; rw [← Base.slice_take M _ o.length _ (by omega)]; show (slice M rAW.toNat _).take _ = _; rw [h, List.dropLast_eq_take]
  · exact h
theorem seen_head {x : List UInt8} {q : UInt64} {o : Text} (ho : o ≠ []) (h : Seg x q (len x) (o.take 64)) : rd x q = (o.head?.getD 0).toUInt64 := by
  cases o with | nil => exact absurd rfl ho | cons b o => exact (Seg.cons h).2.1
/-- the status that `gives` sees, and the length of the output -/
theorem gives_sees {x : List UInt8} {q p' : UInt64} {p : UInt8} (e : p' = p.toUInt64) (hp : Place3 p) {o : Text} (ho : o ≠ []) (lo : o.length < 2 ^ 32) (h : Seg x q (len x) (o.take 64)) :
    (if p' == 102 then rd x q else if p' == 108 then (lastOf o).toUInt64 else 0) = (decode p o).1.toUInt64 ∧ (if p' == 102 then rAW + 1 else rAW) = fromOf p ∧ (if p' == 110 then UInt64.ofNat o.length else UInt64.ofNat o.length - 1).toNat = (decode p o).2.length := by
  have k : 1 ≤ o.length := List.length_pos_iff.2 ho
  have m : (UInt64.ofNat o.length).toNat = o.length := by rw [UInt64.toNat_ofNat']; omega
  have m1 : (UInt64.ofNat o.length - 1).toNat = o.length - 1 := by rw [sub_nat (by rw [m]; exact k), m]; rfl
  rw [decode_len hp ho, e]
  rcases hp with rfl | rfl | rfl
  · exact ⟨seen_head ho h, rfl, m1⟩
  · exact ⟨rfl, rfl, m1⟩
  · exact ⟨rfl, rfl, m⟩
/-- **what `call` makes of the output of a tool**, if its status is the tool's -/
theorem gives_as {T n : Text} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s said) (pot : Pot said.length s.lf.toNat y) {x : List UInt8} {e q h : UInt64} (hh : h = 2 ∨ h = 4) {g : Buf} {p : UInt8} (hp : Place3 p) (kg : kIND g ≠ 76 ∧ kIND g ≠ 70) (pg : pLACE g = p.toUInt64)
    {o : Text} (on : o ≠ []) (lo : o.length ≤ 900001) (hM : slice M rAW.toNat o.length = o) (sn : Seg x q (len x) (o.take 64)) (work : Nat) :
    ∃ s' N, gives x e h (UInt64.ofNat o.length) (lastOf o).toUInt64 q g s = ready x e s' ∧ s'.lf = s.lf ∧ Exit T n a y said (lim n (Operands.ofPair (decode p o) work)) M s' 1 N := by
  obtain ⟨g1, g2, g3⟩ := gives_sees pg hp on (by omega) sn
  obtain ⟨N, hN⟩ := exit_copy S ho hb (M := M) (ms := []) (by rwa [List.append_nil]) (by rwa [List.append_nil]) (fromOf p) _ (decode p o).1 (out := (decode p o).2) work (by unfold fromOf; split <;> decide) g3 (by rw [decode_len hp on]; split <;> omega) (decode_at hp on hM)
  refine ⟨_, N, ?_, ?_, hN⟩
  case refine_2 => rfl
  unfold gives; dsimp only
  rw [if_neg (show ¬ (kIND g == 76 || kIND g == 70) = true by simp [kg.1, kg.2]), g1, g2]
  rcases hh with rfl | rfl <;>
  simp only [show ((4 : UInt64) == 14) = false from rfl, show ((4 : UInt64) == 34) = false from rfl, show ((4 : UInt64) == 24) = false from rfl, show ((2 : UInt64) == 14) = false from rfl, show ((2 : UInt64) == 34) = false from rfl, show ((2 : UInt64) == 24) = false from rfl, Bool.false_and, Bool.false_eq_true, if_false]
theorem gives_4 {T n : Text} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) (h4 : s.ph = 4) {M : Mem} (hs : Said M s said) (pot : Pot said.length s.lf.toNat y) {x : List UInt8} {e : UInt64} {g : Buf} {p : UInt8} (hp : Place3 p) (kg : kIND g ≠ 76 ∧ kIND g ≠ 70) (pg : pLACE g = p.toUInt64)
    {o : Text} (on : o ≠ []) (lo : o.length ≤ 900001) (h : slice M rAW.toNat o.length = o) (sn : Seg x (e + l4 x 60) (len x) (o.take 64)) (work : Nat) :
    ∃ s' N, event x e 1 (UInt64.ofNat o.length) (lastOf o).toUInt64 4 g s = ready x e s' ∧ s'.lf = s.lf ∧ Exit T n a y said (lim n (Operands.ofPair (decode p o) work)) M s' 1 N := by
  rw [(event_4 h4).1]; exact gives_as S ho hb hs pot (.inr rfl) hp kg pg on lo h sn work
theorem big_4 {T n : Text} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) (h4 : s.ph = 4) {M : Mem} (hs : Said M s said) {x : List UInt8} {e k l : UInt64} {b : Buf} {g : Gave} (h : 900000 < g.output.length) :
    ∃ s' N, event x e 0 k l 4 b s = ready x e s' ∧ s'.lf = s.lf ∧ Exit T n a y said (lim n g) M s' 0 N := by
  obtain ⟨N, hN⟩ := exit_big S ho hb (M := M) (ms := []) (by rwa [List.append_nil]) h
  refine ⟨_, N, ?_, ?_, hN⟩
  · rw [(event_4 h4).2]; rfl
  · rfl
end Call
