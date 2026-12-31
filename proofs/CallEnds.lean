-- SPDX-License-Identifier: GPL-2.0-only
import CallGo
/-! # nano/next/call.lean: how a tool ends, and the pipeline -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (answer tell who exec want cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- **what is to come of it**: `g` is what the specification says of all that is still to be done, `left` the work that is left, `said` the messages so far -/
structure Meets (R : Bool → End → Prop) (g : Gave) (left : Nat) (said : Text) : Prop where
  done : g.work ≤ left → R false (.done g.status (left - g.work) g.output (said ++ g.said))
  much : left < g.work → R false .much
/-- a disk was taken out: nothing but this message -/
structure Gone (R : Bool → End → Prop) : Prop where
  says : ∀ n left, R true (.done 2 left [] (n ++ Shell.takenOut ++ [10]))
  much : R true .much
/-- so many bytes of messages there can be: each word is in one at most, and for each message at least `look` was counted -/
def Pot (ng lf pos : Nat) : Prop := 65536 * ng + 80 * lf ≤ 65536 * pos + 80 * 2 ^ 26 ∧ pos ≤ 60000
/-- the messages so far are in their place -/
structure Said (N : Mem) (s : C) (said : Text) : Prop where
  ng : s.ng.toNat = said.length
  at_ : slice N mSG.toNat said.length = said
theorem w4_low (n : UInt64) {m : Nat} (h : n.toNat = m) (o : Text) : Brain.w4 n o = o ++ le4 m := by rw [Script.w4_eq, h]
/-- the last answer -/
theorem whole_eq {D P T R g x M} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (hT : T.length ≤ 60000) {st : UInt8} {out said : Text} (hm : m x = whole x e s) (hs : s.st = st.toUInt64) (hl : s.lf.toNat < 2 ^ 32) (ho : s.ni.toNat = out.length + 1) (h1 : out.length ≤ 900000)
    (o1 : slice M rES.toNat out.length = out) (hg : Said M s said) (h2 : said.length ≤ 900000) (r : R g (.done st s.lf.toNat out said)) : Goes D P T R g x M := by
  refine .over st s.lf out said ?_ hl h1 h2 o1 hg.at_ r
  rw [hm]; unfold whole endBytes; dsimp only
  have e1 : (s.ni - 1).toNat = out.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [ho]; show 1 ≤ _; omega)), ho]; rfl
  rw [cut_at hx, w4_low _ hx.size, w4_low _ e1, hs, show s.ng = UInt64.ofNat said.length from UInt64.toNat_inj.1 (by rw [hg.ng, UInt64.toNat_ofNat']; omega)]
  simp only [List.nil_append, List.append_assoc]
theorem pay_much {n : UInt64} {s : C} (h : s.lf < n) : pay n s = { s with ph := 9 } := if_pos h
theorem pay_ok {n : UInt64} {s : C} (h : ¬ s.lf < n) : pay n s = { s with lf := s.lf - n } := if_neg h
theorem sub_nat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)
/-- where it is asked for only so that it goes on -/
theorem next_only {D P N k b n z M' g'} (h : Hears D P .next N (eventB k b n) z M' g') : k = 4 ∧ g' = false ∧ Kept 0 0 N M' := by
  generalize hw : What.next = w at h; generalize he : eventB k b n = ev at h
  cases h <;> simp at hw
  exact ⟨by simp [eventB] at he; exact he.1, rfl, by assumption⟩
theorem pay_0 (s : C) : pay 0 s = s := by
  rw [pay_ok (by rw [UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_zero _)]; simp
/-- what lies in the places of `call` is still there -/
theorem Kept.slice {t n M M'} (h : Kept t n M M') (a k : Nat) (h1 : 0x300000 ≤ a) (h2 : a + k ≤ 0xA00000) (h3 : a + k ≤ t ∨ t + n ≤ a) : slice M' a k = slice M a k :=
  Base.slice_congr fun i a1 a2 => h i (by omega) (by omega) (by omega)
theorem Said.kept {N M' s said} (h : Said N s said) {t n} (k : Kept t n N M') (hl : said.length ≤ 900000) (h3 : 0x800000 + said.length ≤ t ∨ t + n ≤ 0x800000) {s' : C} (hs : s'.ng = s.ng) : Said M' s' said :=
  ⟨by rw [hs]; exact h.ng, by rw [k.slice mSG.toNat _ (by decide) (by show 0x800000 + _ ≤ _; omega) h3]; exact h.at_⟩
/-- **the last tool is ready** -/
theorem last_ok {D P T R g x M} {e y : UInt64} (hx : Seg x wORDS e T) (hy : ¬ y < e) {s : C} (f : Fits s T) {j N} (h : Made j M s N) (hj : j ≤ 16) {st : UInt8} {out said : Text} (hm : m x = after x e y s) (hs : s.st = st.toUInt64) (hya : (y - wORDS).toNat < 2 ^ 32)
    (ho : s.ne.toNat = out.length) (h1 : out.length ≤ 900000) (o1 : slice N rES.toNat out.length = out) (hg : Said N s said) (h2 : said.length ≤ 900000) (r : out.length ≤ s.lf.toNat → R g (.done st (s.lf.toNat - out.length) out said)) (rm : s.lf.toNat < out.length → R g .much) : Goes D P T R g x M := by
  have n1 : (s.ne + 1).toNat = out.length + 1 := by rw [UInt64.toNat_add, ho]; show (_ + 1) % _ = _; omega
  have F : ∀ (ph lf : UInt64), ph.toNat < 2 ^ 32 → lf.toNat < 2 ^ 32 → Fits { s with ph := ph, a := y - wORDS, ni := s.ne + 1, lf := lf } T := fun ph lf a b =>
    ⟨⟨a, b, hya, by rw [n1]; omega, f.small.ne, f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩
  unfold after at hm; dsimp only at hm; rw [if_neg hy, if_neg hy] at hm
  by_cases q : s.lf < s.ne
  · rw [pay_much (by exact q)] at hm
    exact too_much hx (F 9 s.lf (by decide) f.small.lf) (h.same rfl rfl) hj (fun a => absurd rfl a) hm rfl (rm (by rw [← ho]; exact UInt64.lt_iff_toNat_lt.1 q))
  · rw [pay_ok (by exact q)] at hm
    have q' : out.length ≤ s.lf.toNat := by rw [← ho]; rw [UInt64.lt_iff_toNat_lt] at q; omega
    have l1 : (s.lf - s.ne).toNat = s.lf.toNat - out.length := by rw [sub_nat (by omega), ho]
    refine go_on hx (F 8 (s.lf - s.ne) (by decide) (by rw [l1]; have := f.small.lf; omega)) (h.same rfl rfl) hj (fun a => absurd rfl a) (fun a => absurd a (by decide)) (fun a => absurd rfl a) hm (show (8 : UInt64) ≠ 9 by decide) ?_
    intro k' b n' z M' g' he hn x' e' c1 c2 c3
    obtain ⟨rfl, rfl, K⟩ := next_only he
    rw [show cost 8 (4 : UInt8).toUInt64 (UInt64.ofNat n') (s.ne + 1) = 0 from rfl, pay_0] at c3
    refine whole_eq c1 f.words (st := st) (out := out) (said := said) c3 hs (by show (s.lf - s.ne).toNat < _; rw [l1]; have := f.small.lf; omega) n1 h1 (by rw [K.slice rES.toNat _ (by decide) (by show 0x600000 + _ ≤ _; omega) (.inr (by decide))]; exact o1) (hg.kept K h2 (.inr (by decide)) rfl) h2 ?_
    rw [Bool.or_false]; show R g (.done st (s.lf - s.ne).toNat out said); rw [l1]; exact r q'
/-- **a tool is ready, and another one comes**: it is started with this output as its input -/
theorem more_ok {D P T R g x M} {e y : UInt64} (hx : Seg x wORDS e T) (hy : y < e) {s : C} (f : Fits s T) {j N} (h : Made j M s N) (hj : j ≤ 15) {out said : Text} (hm : m x = after x e y s) (hya : (y - wORDS).toNat < 2 ^ 32)
    (ho : s.ne.toNat = out.length) (h1 : out.length ≤ 900000) (o1 : slice N rES.toNat out.length = out) (hg : Said N s said) (h2 : said.length ≤ 900000) (rm : s.lf.toNat < out.length + (Shell.look + out.length) → R g .much)
    (go : ∀ x' e' M' (s' : C), Seg x' wORDS e' T → m x' = tool x' e' s' → Fits s' T → s'.o = [] → s'.b = [] → out.length + (Shell.look + out.length) ≤ s.lf.toNat → s'.lf.toNat = s.lf.toNat - (out.length + (Shell.look + out.length)) → s'.a = y - wORDS → s'.ni.toNat = out.length + 1 → slice M' iNP.toNat out.length = out → Said M' s' said → Goes D P T R g x' M') : Goes D P T R g x M := by
  have n1 : (s.ne + 1).toNat = out.length + 1 := by rw [UInt64.toNat_add, ho]; show (_ + 1) % _ = _; omega
  have F : ∀ (ph lf : UInt64), ph.toNat < 2 ^ 32 → lf.toNat < 2 ^ 32 → Fits { s with ph := ph, a := y - wORDS, ni := s.ne + 1, lf := lf } T := fun ph lf a b =>
    ⟨⟨a, b, hya, by rw [n1]; omega, f.small.ne, f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩
  have F' : ∀ {t : C} {o b : Text}, Fits t T → Fits { t with o := o, b := b } T := fun h => ⟨⟨h.small.ph, h.small.lf, h.small.a, h.small.ni, h.small.ne, h.small.ng, h.small.g0, h.small.cu, h.small.mi, h.small.th, h.small.co, h.small.st⟩, h.words, h.own⟩
  unfold after at hm; dsimp only at hm; rw [if_pos hy, if_pos hy] at hm
  have G := h.copy rES iNP s.ne (s' := { s with o := cp rES iNP s.ne s.o }) rfl rfl (by rw [ho]; show 0x600000 + _ ≤ _; omega) (.inr (by rw [ho]; show 0x300000 + _ ≤ 0x600000; omega)) (.inr (.inl (by rw [ho]; show 0x300000 ≤ 0x300000 ∧ 0x300000 + _ ≤ _; omega)))
  rw [ho, o1] at G
  by_cases q : s.lf < s.ne
  · rw [pay_much (by exact q)] at hm
    exact too_much hx (s := { s with ph := 9, a := y - wORDS, ni := s.ne + 1, o := cp rES iNP s.ne s.o }) (F' (F 9 s.lf (by decide) f.small.lf)) (G.same rfl rfl) (by omega) (fun a => absurd rfl a) hm rfl (rm (by rw [UInt64.lt_iff_toNat_lt] at q; omega))
  · rw [pay_ok (by exact q)] at hm
    have q' : out.length ≤ s.lf.toNat := by rw [← ho]; rw [UInt64.lt_iff_toNat_lt] at q; omega
    have l1 : (s.lf - s.ne).toNat = s.lf.toNat - out.length := by rw [sub_nat (by omega), ho]
    have l2 : (s.lf - s.ne).toNat < 2 ^ 32 := by rw [l1]; have := f.small.lf; omega
    refine go_on hx (s := { s with ph := 0, a := y - wORDS, ni := s.ne + 1, lf := s.lf - s.ne, o := cp rES iNP s.ne s.o }) (F' (F 0 (s.lf - s.ne) (by decide) l2)) (G.same rfl rfl) (by omega) (fun a => absurd rfl a) (fun a => absurd a (by decide)) (fun a => absurd rfl a) hm (show (0 : UInt64) ≠ 9 by decide) ?_
    intro k' b n' z M' g' he hn x' e' c1 c2 c3
    obtain ⟨rfl, rfl, K⟩ := next_only he
    have co : (cost 0 (4 : UInt8).toUInt64 (UInt64.ofNat n') (s.ne + 1)).toNat = Shell.look + out.length := by
      have : cost 0 (4 : UInt8).toUInt64 (UInt64.ofNat n') (s.ne + 1) = look + s.ne := by
        unfold cost; rw [if_pos (by decide), if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, n1]; exact Nat.succ_ne_zero _), UInt64.add_sub_cancel]
      rw [this, UInt64.toNat_add, ho]; show (65536 + _) % _ = 65536 + _; omega
    rw [Bool.or_false]
    have I : slice M' iNP.toNat out.length = out := by
      rw [K.slice iNP.toNat _ (by decide) (by show 0x300000 + _ ≤ _; omega) (.inr (by decide))]; exact Base.slice_write _ _ _
    have S : ∀ s' : C, s'.ng = s.ng → Said M' s' said := fun s' q => by
      refine Said.kept (N := write N iNP.toNat out) ⟨hg.ng, ?_⟩ K h2 (.inr (by decide)) q
      rw [Base.slice_other _ _ _ _ _ (.inr (by show 0x300000 + _ ≤ 0x800000; omega))]; exact hg.at_
    by_cases w : s.lf - s.ne < cost 0 (4 : UInt8).toUInt64 (UInt64.ofNat n') (s.ne + 1)
    · rw [pay_much (by exact w)] at c3
      rw [UInt64.lt_iff_toNat_lt, co, l1] at w
      exact too_much c1 (s := C.bare { s with ph := 9, a := y - wORDS, ni := s.ne + 1, lf := s.lf - s.ne }) (F' (F 9 (s.lf - s.ne) (by decide) l2)) (Made.none M' _ rfl rfl) (by decide) (fun a => absurd rfl a) c3 rfl (rm (by omega))
    · rw [pay_ok (by exact w)] at c3
      rw [UInt64.lt_iff_toNat_lt, co, l1] at w
      have l3 : (s.lf - s.ne - cost 0 (4 : UInt8).toUInt64 (UInt64.ofNat n') (s.ne + 1)).toNat = s.lf.toNat - (out.length + (Shell.look + out.length)) := by rw [sub_nat (by rw [co, l1]; omega), co, l1]; omega
      exact go x' e' M' _ c1 c3 (F' (F 0 _ (by decide) (l3.symm ▸ (by have := f.small.lf; omega : s.lf.toNat - (out.length + (Shell.look + out.length)) < 2 ^ 32)))) rfl rfl (by omega) l3 rfl n1 I (S _ rfl)
end Call
