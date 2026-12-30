-- SPDX-License-Identifier: GPL-2.0-only
import ShellTalk
/-! # nano/next/shell.lean: its state is kept from one start to the next, and how a script ends -/
namespace Script
open Shell (Word Piece State World Cmd Ran Gave)
open Parse (Ok OkW)
/-! ## Numbers that four bytes hold -/
def low (a : UInt64) : UInt64 := UInt64.ofNat (a.toNat % 2 ^ 32)
theorem low_nat (a : UInt64) : (low a).toNat = a.toNat % 2 ^ 32 := by unfold low; rw [UInt64.toNat_ofNat']; omega
theorem low_eq {a : UInt64} (h : a.toNat < 2 ^ 32) : low a = a := UInt64.toNat_inj.1 (by rw [low_nat]; exact Nat.mod_eq_of_lt h)
theorem le4_low (a : UInt64) : le4 (low a).toNat = le4 a.toNat := by
  have q : ∀ a b : Nat, a % 256 = b % 256 → a.toUInt8 = b.toUInt8 := fun a b h => UInt8.toNat_inj.1 (by simpa using h)
  rw [low_nat, le4, le4, q (_ % _) a.toNat (by omega), q (_ % _ / 256) (a.toNat / 256) (by omega), q (_ % _ / 65536) (a.toNat / 65536) (by omega), q (_ % _ / 16777216) (a.toNat / 16777216) (by omega)]
def tidy (t : UInt64) (s : S) : S := { s with st := low s.st, tl := low s.tl, wk := low s.wk, hd := low s.hd, p := t + low (s.p - t), q := low s.q, c := t + low (s.c - t) }
theorem add_sub (t a : UInt64) : t + a - t = a := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
theorem tidy_eq (h l t : UInt64) (s : S) (T : Text) : stateB h l t (tidy t s) T = stateB h l t s T := by
  unfold stateB numsB tidy; dsimp only; rw [add_sub, add_sub]; simp only [le4_low]
theorem tidy_small {h l : UInt64} (t : UInt64) (s : S) (T : Text) (hh : h.toNat < 2 ^ 32) (hl : l.toNat < 2 ^ 32) : Small h l t (tidy t s) T := by
  have b : ∀ a, (low a).toNat < 2 ^ 32 := fun a => by rw [low_nat]; exact Nat.mod_lt _ (by decide)
  refine ⟨hh, b _, b _, b _, b _, hl, ?_, b _, ?_⟩ <;> unfold tidy <;> dsimp only <;> rw [add_sub] <;> exact b _
theorem idle_eq {vars : Vars} {status : UInt8} {T : Text} (s : S) (hv : s.v = codeV vars) (hs : s.st = status.toUInt64) (hh : s.hd = 0) (h1 : s.s = []) (h2 : s.r = []) : Idle vars status T (stateB 0 0 0 s T) :=
  ⟨tidy 0 s, hv, by show low s.st = _; rw [hs, low_eq]; have := status.toNat_lt; simp; omega, by show low s.hd = _; rw [hh]; rfl, h1, h2, tidy_small 0 s T (by decide) (by decide), (tidy_eq 0 0 0 s T).symm⟩
/-! ## The end -/
def whyT (k : UInt64) : Text := if 4 ≤ k.toNat ∧ k.toNat ≤ 9 then reason k else txt "too long"
theorem puts_eq (o : Text) (s : String) (t : Text) (h : s.toUTF8.data.toList = t) : puts o s = o ++ t := by rw [puts, h]
theorem why_eq (k : UInt64) (o : Text) (h : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) : why k o = o ++ whyT k := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact puts_eq _ _ _ (by decide +kernel)
theorem mid_len (n m : Nat) (a : Text) (h : n < 2 ^ 32) (h' : (a : Text).length = n + m) (hm : n + m < 2 ^ 32) : len a - UInt64.ofNat n = UInt64.ofNat m := UInt64.toNat_inj.1 (by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [Parse.len_eq (by omega), UInt64.toNat_ofNat']; omega)), Parse.len_eq (by omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
theorem ends_eq {x : List UInt8} (hx : x.length < 2 ^ 32) {k : UInt64} (hk : k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) {s : S} {vars : Vars} {status : UInt8} (hv : s.v = codeV vars) (vl : (codeV vars).length ≤ 60000) (hs : k = 1 → s.st = status.toUInt64) :
    ∃ st, ends x k s = (Ask.over st (if k = 1 then [] else whyT k)).bytes ∧ Idle vars (if k = 1 then status else 2) [] st ∧ st.length ≤ 2 ^ 20 := by
  have a0 : Seg x 0 0 [] := Seg.none hx (by simp)
  have e1 := state_eq (h := 0) (l := 0) (t := 0) a0 { s with st := if k == 1 then s.st else 2, hd := 0, s := [], r := [] } (by dsimp only; rw [hv]; omega) (by simp) (by simp)
  have I : Idle vars (if k = 1 then status else 2) [] (stateB 0 0 0 { s with st := if k == 1 then s.st else 2, hd := 0, s := [], r := [] } []) := idle_eq _ hv (by dsimp only; by_cases q : k = 1; simp [q, hs q]; simp [q]) rfl rfl rfl
  have L : (stateB 0 0 0 { s with st := if k == 1 then s.st else 2, hd := 0, s := [], r := [] } []).length ≤ 100 + (codeV vars).length := by simp [stateB, numsB, le4, hv]; omega
  refine ⟨_, ?_, I, by omega⟩
  unfold ends; dsimp only; rw [e1]
  generalize stateB 0 0 0 { s with st := if k == 1 then s.st else 2, hd := 0, s := [], r := [] } [] = st at *
  by_cases q : k = 1
  · subst q; simp only [beq_self_eq_true, if_true, Ask.bytes, List.append_nil, UInt64.sub_self]; rfl
  · have wl : (whyT k).length < 100 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rw [if_neg (by simpa using q), if_neg q, why_eq k st (hk.resolve_left q)]; unfold Ask.bytes num
    rw [show len st = UInt64.ofNat st.length from rfl, mid_len st.length (whyT k).length _ (by omega) (by simp) (by omega)]
/-! ## Kept from one start to the next -/
theorem facts {x : List UInt8} {t e l : UInt64} {s : S} {P : Pos} (st : Stands x t e l s P) (np : ∀ why σ, P ≠ .stop why σ) (nr : ∀ k σ, P ≠ .run k σ) :
    (∃ k σ m, Same t e l k s σ m ∧ OkK x t e k) ∧ t.toNat ≤ s.p.toNat ∧ s.p.toNat ≤ e.toNat ∧ s.r.length ≤ 60000 := by
  cases P with
  | stop why σ => exact absurd rfl (np why σ)
  | run k σ => exact absurd rfl (nr k σ)
  | word A o w li k σ =>
    obtain ⟨a1, ⟨m, a2, a2'⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := st
    exact ⟨⟨k, σ, m, a2, a3⟩, a12, by have := a4.le; omega, by rw [a6]; simp; omega⟩
  | pipe o n k σ => obtain ⟨a1, a2, a3, a4, a5, a6, a7, a9, a8⟩ := st; exact ⟨⟨k, σ, n, a2, a3⟩, a8, by have := a4.le; omega, by rw [a5]; exact a6⟩
/-- the numbers that do not matter may be cut off -/
theorem tidy_stands {x : List UInt8} {t e l : UInt64} {s : S} {P : Pos} (hx : x.length < 2 ^ 32) (el : e.toNat ≤ x.length) (st : Stands x t e l s P) (np : ∀ why σ, P ≠ .stop why σ) (nr : ∀ k σ, P ≠ .run k σ) : Stands x t e l (tidy t s) P := by
  obtain ⟨⟨k, σ, m, sm, ok⟩, f2, f3, f4⟩ := facts st np nr
  have b1 := low_eq (a := s.st) (by rw [sm.st]; have := σ.status.toNat_lt; simp; omega)
  have b2 := low_eq (a := s.tl) (by rw [sm.tl]; have := sm.tm; omega)
  have b3 := low_eq (a := s.wk) (by rw [sm.wk]; have := sm.wm; omega)
  have b4 := low_eq (a := s.hd) (by rw [sm.hd]; have := sm.hm; omega)
  have sub : ∀ a : UInt64, t.toNat ≤ a.toNat → a.toNat ≤ e.toNat → t + low (a - t) = a := fun a h h' => by
    have : (a - t).toNat = a.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)
    rw [low_eq (by omega)]; exact UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, this]; omega)
  have b5 := sub s.p f2 f3
  have go : ∀ {k σ m}, Same t e l k s σ m → Same t e l k (tidy t s) σ m := fun h => by
    unfold tidy; rw [b1, b2, b3, b4]; exact ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩
  have pp : (tidy t s).p = s.p := b5
  cases P with
  | stop why σ => exact absurd rfl (np why σ)
  | run k σ => exact absurd rfl (nr k σ)
  | pipe o n k σ => obtain ⟨a1, a2, a3, a4, a5, a6, a7, a9, a8⟩ := st; exact ⟨a1, go a2, a3, by rw [pp]; exact a4, a5, a6, a7, a9, by rw [pp]; exact a8⟩
  | word A o w li k σ =>
    obtain ⟨a1, ⟨m, a2, a2'⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := st
    refine ⟨a1, ⟨m, go a2, ?_⟩, a3, by rw [pp]; exact a4, ?_, a6, a7, a8, a9, a10, a11, by rw [pp]; exact a12⟩
    · cases A with
      | pipe n => exact a2'
      | each i y a =>
        obtain ⟨⟨-, -, -, -, ls, j, -, j1, j2⟩, -⟩ := a2'.2.2 [] 9 (by simp) (by simp [Shell.size])
        have := j2.le; have c1 := a2'.2.1
        exact ⟨a2'.1, by rw [show (tidy t s).c = s.c from sub s.c (by omega) (by omega)]; exact c1, a2'.2.2⟩
    · show low s.q = _; rw [a5, low_eq (by rw [Parse.len_eq (by omega)]; omega)]
/-- what stands there now, stands there after the next start -/
theorem kept {x : List UInt8} {t e l : UInt64} {T : Text} (seg : Seg x t e T) {s : S} {P : Pos} (st : Stands x t e l s P) (h : UInt64) (hh : h.toNat < 2 ^ 32) (np : ∀ why σ, P ≠ .stop why σ) (nr : ∀ k σ, P ≠ .run k σ) :
    state x h l t t e 0 s = stateB h l t s T ∧ ∀ (k b : UInt8) (n : Nat) (z : Text), n < 2 ^ 32 → (eventB k b n ++ (stateB h l t s T ++ z)).length < 2 ^ 32 →
      let x' := eventB k b n ++ (stateB h l t s T ++ z)
      ∃ t' e' s', m x' = act x' k.toUInt64 (UInt64.ofNat n) h l t' e' s' ∧ Seg x' t' e' T ∧ Seg x' e' (len x') z ∧ rd x' 1 = b.toUInt64 ∧ s'.ex = 0 ∧ s'.r = s.r ∧ (s.q.toNat < 2 ^ 32 → s'.q = s.q) ∧ Stands x' t' e' l { s' with ex := s.ex } P := by
  obtain ⟨⟨k, σ, m, sm, ok⟩, f2, f3, f4⟩ := facts st np nr
  have sl := stack_len k ok; have hm := sm.hm; have vm := sm.vm; have lx := seg.le
  have ll : l.toNat < 2 ^ 32 := by rw [sm.l]; have := sm.lm; omega
  refine ⟨state_eq seg s (by rw [sm.v]; omega) (by rw [sm.s]; omega) (by omega), fun k b n z hn hx' => ?_⟩
  intro x'
  have st' := tidy_stands (by omega) (by omega) st np nr
  rw [show x' = eventB k b n ++ (stateB h l t (tidy t s) T ++ z) by rw [tidy_eq]]
  obtain ⟨t', e', g1, g2, g3, g4⟩ := load_eq (k := k) (b := b) (z := z) (tidy_small t s T hh ll) hn (by rw [tidy_eq]; exact hx')
  exact ⟨t', e', _, g1, g2, g3, g4, rfl, rfl, fun q => low_eq q, Stands.other seg g2 st'⟩
end Script
