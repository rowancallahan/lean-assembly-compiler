-- SPDX-License-Identifier: GPL-2.0-only
import CallEnds
import ShellAsk
/-! # nano/next/call.lean: its messages -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- its messages, by their numbers -/
def sayT (k : Nat) : Text := match k with
  | 0 => sayFile ++ [10] | 1 => Operands.sayBig ++ [10] | 2 => txt "more than 250 words for one tool\n" | 3 => txt "no name may begin with - here: write /NAME, or < FILE for the input\n" | 4 => txt "an input is wanted: a file, or |\n"
  | 5 => txt "two files are wanted\n" | 6 => txt "one file is wanted, and the patch as the input\n" | 7 => txt "only one file\n" | 8 => txt "printf: more than 1000 bytes of words\n" | 9 => txt "an input is wanted: < FILE, or |\n" | _ => Shell.takenOut ++ [10]
theorem says_eq (k : Fin 11) (o : Text) : says (UInt64.ofNat k.val) o = o ++ sayT k.val := by
  match k with
  | 0 => exact Script.puts_eq _ _ _ (by decide +kernel) | 1 => exact Script.puts_eq _ _ _ (by decide +kernel) | 2 => exact Script.puts_eq _ _ _ (by decide +kernel) | 3 => exact Script.puts_eq _ _ _ (by decide +kernel)
  | 4 => exact Script.puts_eq _ _ _ (by decide +kernel) | 5 => exact Script.puts_eq _ _ _ (by decide +kernel) | 6 => exact Script.puts_eq _ _ _ (by decide +kernel) | 7 => exact Script.puts_eq _ _ _ (by decide +kernel)
  | 8 => exact Script.puts_eq _ _ _ (by decide +kernel) | 9 => exact Script.puts_eq _ _ _ (by decide +kernel) | 10 => exact Script.puts_eq _ _ _ (by decide +kernel)
theorem sayT_len (k : Fin 11) : (sayT k.val).length ≤ 70 := by
  match k with | 0 => decide +kernel | 1 => decide +kernel | 2 => decide +kernel | 3 => decide +kernel | 4 => decide +kernel | 5 => decide +kernel | 6 => decide +kernel | 7 => decide +kernel | 8 => decide +kernel | 9 => decide +kernel | 10 => decide +kernel
/-- **one message more**: the bytes `nm` that stand at `i` .. `j - 1`, and message `k` -/
theorem say_ok {x : List UInt8} {i i' : UInt64} {nm : Text} (hn : Seg x i i' nm) (k : Fin 11) {s : C} {j M N} (h : Made j M s N) (hb : s.b.length + nm.length + 70 ≤ 0x100000) {said : Text} (hs : Said N s said) (hr : said.length + nm.length + 70 ≤ 900000) :
    ∃ l o b, say x i i' (UInt64.ofNat k.val) s = { s with ng := l, o := o, b := b } ∧ b.length = s.b.length + (nm ++ sayT k.val).length ∧ l.toNat = said.length + (nm ++ sayT k.val).length ∧ Made (j + 1) M { s with ng := l, o := o, b := b } (write N (0x800000 + said.length) (nm ++ sayT k.val)) ∧
      Said (write N (0x800000 + said.length) (nm ++ sayT k.val)) { s with ng := l, o := o, b := b } (said ++ (nm ++ sayT k.val)) := by
  have L := sayT_len k
  have e : says (UInt64.ofNat k.val) (cut (len' x) x i i' s.b) = s.b ++ (nm ++ sayT k.val) := by rw [cut_at hn, says_eq, List.append_assoc]
  have ll : (s.b ++ (nm ++ sayT k.val)).length < 2 ^ 32 := by simp only [List.length_append]; omega
  have lb : (len (s.b ++ (nm ++ sayT k.val)) - len s.b).toNat = (nm ++ sayT k.val).length := by
    rw [sub_nat (by rw [Parse.len_eq ll, Parse.len_eq (by omega)]; simp), Parse.len_eq ll, Parse.len_eq (by omega)]; simp
  have la : (mSG + s.ng).toNat = 0x800000 + said.length := by rw [UInt64.toNat_add, hs.ng]; show (0x800000 + _) % _ = _; omega
  have ln : (s.ng + (len (s.b ++ (nm ++ sayT k.val)) - len s.b)).toNat = said.length + (nm ++ sayT k.val).length := by rw [UInt64.toNat_add, lb, hs.ng]; simp; omega
  refine ⟨_, _, _, by unfold say; dsimp only; rw [e], by simp, ln, ?_, ln.trans (by simp), ?_⟩
  · have := h.put' (mSG + s.ng) (nm ++ sayT k.val) (s' := { s with ng := s.ng + (len (s.b ++ (nm ++ sayT k.val)) - len s.b), o := cp (bODY + len s.b) (mSG + s.ng) (len (s.b ++ (nm ++ sayT k.val)) - len s.b) s.o, b := s.b ++ (nm ++ sayT k.val) }) (by simp; omega) rfl rfl (.inr (.inl (by rw [la]; simp; omega)))
    rw [la] at this; exact this
  · rw [List.length_append (as := said), Base.slice_append, show mSG.toNat = 0x800000 from rfl, Base.slice_write, Base.slice_other _ _ _ _ _ (.inl (by omega))]; congr 1; exact hs.at_
/-- where the disk of a file was taken out, the pipeline ends with this message alone -/
theorem gone_ok {D P T R g x M} {e i i' : UInt64} (hx : Seg x wORDS e T) {nm : Text} (hn : Seg x i i' nm) (ln : nm.length ≤ 60000) {s : C} (f : Fits s T) (ho : s.o = []) (hb : s.b = []) (hm : m x = after x e e (say x i i' 10 { s with ne := 0, ng := 0, st := 2 }))
    (G : Gone R) (hg : g = true) : Goes D P T R g x M := by
  subst hg
  obtain ⟨l, o, b, e1, -, e2, e3, e4⟩ := say_ok (s := { s with ne := 0, ng := 0, st := 2 }) (M := M) (N := M) (j := 0) (said := []) hn 10 (Made.none M _ ho hb) (by rw [hb]; show 0 + _ + 70 ≤ _; omega) ⟨rfl, rfl⟩ (by show 0 + _ + 70 ≤ _; omega)
  rw [show (10 : UInt64) = UInt64.ofNat (10 : Fin 11).val from rfl, e1] at hm
  have L := sayT_len 10; have l2 : (nm ++ sayT (10 : Fin 11).val).length ≤ 60070 := by rw [List.length_append]; omega
  have F : Fits { s with ne := 0, ng := l, st := 2, o := o, b := b } T := ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), by show l.toNat < _; rw [e2]; show 0 + _ < _; omega, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, (show (2 : UInt64).toNat < 2 ^ 32 by decide)⟩, f.words, f.own⟩
  have hw : wORDS.toNat ≤ e.toNat := by have := hx.le; omega
  refine last_ok hx (by rw [UInt64.lt_iff_toNat_lt]; omega) F e3 (by decide) (st := 2) (out := []) hm rfl (by rw [sub_nat hw]; have := hx.le; omega) rfl (by decide) rfl e4 (by simpa using Nat.le_trans l2 (by decide)) (fun _ => ?_) (fun q => absurd q (Nat.not_lt_zero _))
  show R true (.done 2 (s.lf.toNat - 0) [] ([] ++ (nm ++ (Shell.takenOut ++ [10])))); rw [List.nil_append, ← List.append_assoc]; exact G.says nm _
/-- **a tool has ended**, and `ready` is called: `g` is what the specification says of it. `n`: its name, `a`: where it begins; `y`: where the next one does, or the end; `said`: the messages of those before it. Its work is paid already -/
structure Exit (T : Text) (n : Text) (a y : Nat) (said : Text) (g : Gave) (M : Mem) (s : C) (j : Nat) (N : Mem) : Prop where
  fits : Fits s T
  made : Made j M s N
  few : j ≤ 10
  room : s.b.length ≤ 0x80000
  at_ : s.a.toNat = a
  ends : a + n.length + 2 ≤ y ∧ y ≤ T.length
  g0 : s.g0.toNat = said.length
  low : Pot (said.length + 80) s.lf.toNat a
  got : (s.ne.toNat = g.output.length ∧ g.output.length ≤ 900000 ∧ slice N rES.toNat g.output.length = g.output ∧ s.st = g.status.toUInt64 ∧ Said N s (said ++ g.said) ∧ Pot (said ++ g.said).length s.lf.toNat y) ∨
    (900000 < s.ne.toNat ∧ g.status = 2 ∧ g.output = [] ∧ g.said = n ++ (Operands.sayBig ++ [10]) ∧ ∃ m, Said N s (said ++ m))
/-- an output that is too long gives only a message -/
theorem cap_ok {x : List UInt8} {e : UInt64} {T : Text} (hx : Seg x wORDS e T) {n : Text} {a y : Nat} {said : Text} {g : Gave} {M s j N} (E : Exit T n a y said g M s j N) {r : Text} (hn : Seg x (wORDS + s.a) e (21 :: (n ++ 15 :: r))) (hb : Big n) :
    ∃ (s' : C) (N' : Mem), cap x s = s' ∧ s'.lf = s.lf ∧ s'.a = s.a ∧ Fits s' T ∧ Made 11 M s' N' ∧ s'.ne.toNat = g.output.length ∧ g.output.length ≤ 900000 ∧ slice N' rES.toNat g.output.length = g.output ∧ s'.st = g.status.toUInt64 ∧ Said N' s' (said ++ g.said) ∧ Pot (said ++ g.said).length s.lf.toNat y := by
  obtain ⟨p1, p2⟩ := E.low; obtain ⟨y1, y2⟩ := E.ends; have w := E.fits.words
  rcases E.got with ⟨g1, g2, g3, g4, g5, g6⟩ | ⟨g1, g2, g3, g4, m, g5⟩
  · exact ⟨s, N, by unfold cap; dsimp only; rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, g1]; exact Nat.not_lt.2 g2)], rfl, rfl, E.fits, E.made.more (by have := E.few; omega), g1, g2, g3, g4, g5, g6⟩
  · obtain ⟨-, -, h0, -⟩ := Seg.cons hn
    have k := (past_any (w := 21 :: n) (r := r) hn (by simpa using hb.not15)).1
    obtain ⟨-, -, k, -⟩ := Seg.cons k
    have F0 := E.fits
    obtain ⟨l, o, b, e1, e2, e3, e4, e5⟩ := say_ok (s := { s with ne := 0, ng := s.g0, st := 2 }) (said := said) k 1 (E.made.same rfl rfl) (by have := E.room; show s.b.length + _ + _ ≤ _; omega) ⟨E.g0, by have := g5.at_; rw [List.length_append, Base.slice_append] at this; exact (List.append_inj this (by rw [Base.slice_len])).1⟩ (by omega)
    have L := sayT_len 1
    have L2 : (n ++ sayT (1 : Fin 11).val).length ≤ n.length + 28 := by rw [List.length_append]; exact Nat.add_le_add_left (by decide +kernel) _
    refine ⟨{ s with ne := 0, ng := l, st := 2, o := o, b := b }, _, ?_, rfl, rfl, ?_, e4.more (by have := E.few; omega), by rw [g3]; rfl, by rw [g3]; decide, by rw [g3]; rfl, by rw [g2]; rfl, by rw [g4]; exact e5, ?_⟩
    · unfold cap; dsimp only; rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; exact g1)]; exact e1
    · exact ⟨⟨F0.small.ph, F0.small.lf, F0.small.a, F0.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), by show l.toNat < _; rw [e3]; omega, F0.small.g0, F0.small.cu, F0.small.mi, F0.small.th, F0.small.co, (show (2 : UInt64).toNat < 2 ^ 32 by decide)⟩, F0.words, F0.own⟩
    · rw [g4]; refine ⟨?_, by omega⟩
      have : (said ++ (n ++ (Operands.sayBig ++ [10]))).length ≤ said.length + n.length + 28 := by rw [List.length_append]; exact Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left L2 _
      omega
end Call
