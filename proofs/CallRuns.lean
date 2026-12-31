-- SPDX-License-Identifier: GPL-2.0-only
import CallAsks
/-! # nano/next/call.lean: a program that it runs -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- what may come when a program ran -/
theorem run_only {D P N k b n' z M' g' n p} (h : Hears D P (.run p n) N (eventB k b n') z M' g') (hn : n' < 2 ^ 32) :
    (k = 1 ∧ g' = false ∧ Kept 0 0 N M' ∧ ∃ o, P p.toNat (slice N 0 n.toNat) = some o ∧ o.length ≤ 900001 ∧ slice M' rAW.toNat o.length = o ∧ b = lastOf o ∧ n' = o.length ∧ z = o.take 64) ∨
    (k = 0 ∧ g' = false ∧ Kept 0 0 N M' ∧ ∀ o, P p.toNat (slice N 0 n.toNat) = some o → 900001 < o.length) := by
  generalize he : eventB k b n' = ev at h
  cases h <;> simp only [eventB, List.cons.injEq, true_and] at he
  case ran => exact .inl ⟨he.1, rfl, by assumption, _, by assumption, by assumption, by assumption, he.2.1, le4_inj hn (by omega) he.2.2, rfl⟩
  case failed => exact .inr ⟨he.1, rfl, by assumption, by assumption⟩
def Runs (h : UInt64) : Prop := h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 14 ∨ h = 24 ∨ h = 34
/-- the programs give what `prog` says -/
def Right (P : Nat → Text → Option Text) (prog : Nat → Text → Text) : Prop := ∀ p x, x.length ≤ 0x100000 → P p x = some (prog p x)
/-- **a program runs** on the `n` bytes `q` that lie at 0 then: it gives something, or that is too long -/
theorem run_ok {D P T R x M prog} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j N} (hM : Made j M s N) (hj : j ≤ 16) (hP : Right P prog) {p n : UInt64} {q : Text} (hq : slice N 0 n.toNat = q) (hn : n.toNat ≤ 0x100000) (pp : p.toNat < 2 ^ 32) (own : Own T p.toNat) (hh : Runs s.ph)
    (hm : m x = out x e 2 p n s)
    (got : ∀ x' e' M', (prog p.toNat q).length ≤ 900001 → Seg x' wORDS e' T → Seg x' (e' + l4 x' 60) (len x') ((prog p.toNat q).take 64) → Kept 0 0 N M' → slice M' rAW.toNat (prog p.toNat q).length = prog p.toNat q →
      m x' = event x' e' 1 (UInt64.ofNat (prog p.toNat q).length) (lastOf (prog p.toNat q)).toUInt64 s.ph (about x' (wORDS + s.a) e') s.bare → Goes D P T R false x' M')
    (much : ∀ x' e' M' n l, 900001 < (prog p.toNat q).length → Seg x' wORDS e' T → Kept 0 0 N M' → m x' = event x' e' 0 n l s.ph (about x' (wORDS + s.a) e') s.bare → Goes D P T R false x' M') : Goes D P T R false x M := by
  have h9 : s.ph ≠ 9 := by rcases hh with h | h | h | h | h | h <;> rw [h] <;> decide
  have W : what s.ph 2 p n = .run p n := by unfold what; rw [if_neg (by simpa using h9)]; rfl
  have pq : P p.toNat q = some (prog p.toNat q) := hP _ _ (by rw [← hq, Base.slice_len]; exact hn)
  have c0 : ∀ k n v, cost s.ph k n v = 0 := by intro k n v; rcases hh with h | h | h | h | h | h <;> rw [h] <;> rfl
  refine go_on hx f hM hj (fun _ _ => ⟨hn, pp⟩) (fun a => absurd a (by decide)) (fun _ _ => own) hm h9 ?_
  intro k' b n' z M' g' he hn' x' e' c1 c2 c3
  rw [W] at he; rw [c0, pay_0] at c3
  rcases run_only he hn' with ⟨rfl, rfl, K, o, h1, h2, h3, rfl, rfl, rfl⟩ | ⟨rfl, rfl, K, h1⟩
  · rw [hq, pq] at h1; cases h1; exact got x' e' M' h2 c1 c2 K h3 c3
  · rw [hq, pq] at h1; exact much x' e' M' _ _ (h1 _ rfl) c1 K c3
/-- the bytes that `runs` puts in front of the input; `w`: see there -/
def front (w : UInt64) (ws : List Text) (n : Nat) : Text := (if w = 110 then [] else [ws.length.toUInt8]) ++ (_root_.words ws ++ (if w = 4 then size4 n else []))
theorem app4_eq (n : UInt64) (o : Text) : app4 n o = o ++ size4 n.toNat := by
  have q : ∀ (a : UInt64) (m : Nat), a.toNat % 256 = m % 256 → a.toUInt8 = m.toUInt8 := fun a m h => UInt8.toNat_inj.1 (by simpa using h)
  simp only [app4, put_eq, List.append_assoc, List.cons_append, List.nil_append, size4]
  rw [q (n >>> 24) (n.toNat / 16777216) (by simp [Nat.shiftRight_eq_div_pow]), q (n >>> 16) (n.toNat / 65536) (by simp [Nat.shiftRight_eq_div_pow]), q (n >>> 8) (n.toNat / 256) (by simp [Nat.shiftRight_eq_div_pow]), q n n.toNat rfl]
theorem u8_nat (n : Nat) : (UInt64.ofNat n).toUInt8 = n.toUInt8 := by apply UInt8.toNat_inj.1; simp [Nat.toUInt8]
theorem runs_eq {x : List UInt8} {e p i i' r n h w : UInt64} {s : C} {ws : List Text} (hw : Seg x i i' (codeW ws)) (hb : ∀ u ∈ ws, Big u) : runs x e p i i' r n h w s =
    out x e 2 p (len (s.b ++ front w ws n.toNat) - len s.b + n) { s with ph := h, o := cp r (len (s.b ++ front w ws n.toNat) - len s.b) n (cp (bODY + len s.b) 0 (len (s.b ++ front w ws n.toNat) - len s.b) s.o), b := s.b ++ front w ws n.toNat } := by
  have : (let b := words (len' x) x i i' (if w == 110 then s.b else put s.b (count (len' x) x i i' 0)); if w == 4 then app4 n b else b) = s.b ++ front w ws n.toNat := by
    dsimp only; rw [words_eq hw hb, count_eq hw hb, app4_eq, put_eq, u8_nat]; unfold front
    by_cases a : w = 110 <;> by_cases b : w = 4 <;> simp [a, b]
  unfold runs; dsimp only at *; rw [this]
theorem words_len (ws : List Text) : (_root_.words ws).length = Shell.size ws := by
  induction ws with | nil => rfl | cons w ws ih => rw [show _root_.words (w :: ws) = w ++ [0] ++ _root_.words ws by simp [_root_.words], List.length_append, ih]; simp [Shell.size]
theorem front_len (w : UInt64) (ws : List Text) (n : Nat) : (front w ws n).length ≤ Shell.size ws + 5 := by
  unfold front; simp only [List.length_append, words_len]; split <;> split <;> simp [size4] <;> omega
theorem slice_low (N : Mem) (a : Text) (r n : Nat) (h : a.length ≤ r) (h' : a.length + n ≤ r) : slice (write (write N 0 a) a.length (slice (write N 0 a) r n)) 0 (a.length + n) = a ++ slice N r n := by
  rw [Base.slice_append, Nat.zero_add]; congr 1
  · rw [Base.slice_other _ _ _ _ _ (.inl (by omega))]; exact Base.slice_write _ _ _
  · have := Base.slice_write (write N 0 a) a.length (slice (write N 0 a) r n)
    rw [Base.slice_len] at this; rw [this]; exact Base.slice_other _ _ _ _ _ (.inr (by omega))
/-- **a program runs on words and on `n` bytes from `r` on** -/
theorem runs_ok {D P T R x M prog} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j N} (hM : Made j M s N) (hj : j ≤ 14) (hP : Right P prog) {p i i' r n h w : UInt64} {ws : List Text} (hw : Seg x i i' (codeW ws)) (hb : ∀ u ∈ ws, Big u) (hs : Shell.size ws ≤ 60000) (hr : 0x300000 ≤ r.toNat ∧ r.toNat ≤ 0x800000) (hn : n.toNat ≤ 920000) (sb : s.b.length ≤ 0x80000) (pp : p.toNat < 2 ^ 32) (own : Own T p.toNat) (hh : Runs h)
    (hm : m x = runs x e p i i' r n h w s)
    (got : ∀ x' e' M', (prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat)).length ≤ 900001 → Seg x' wORDS e' T → Seg x' (e' + l4 x' 60) (len x') ((prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat)).take 64) → Kept 0 0 N M' → slice M' rAW.toNat (prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat)).length = prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat) →
      m x' = event x' e' 1 (UInt64.ofNat (prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat)).length) (lastOf (prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat))).toUInt64 h (about x' (wORDS + s.a) e') { s with ph := h, o := [], b := [] } → Goes D P T R false x' M')
    (much : ∀ x' e' M' k l, 900001 < (prog p.toNat (front w ws n.toNat ++ slice N r.toNat n.toNat)).length → Seg x' wORDS e' T → Kept 0 0 N M' → m x' = event x' e' 0 k l h (about x' (wORDS + s.a) e') { s with ph := h, o := [], b := [] } → Goes D P T R false x' M') : Goes D P T R false x M := by
  have fl := front_len w ws n.toNat
  rw [runs_eq hw hb] at hm
  generalize hq : front w ws n.toNat = q at *
  have ll : (s.b ++ q).length < 2 ^ 32 := by simp only [List.length_append]; omega
  have lb : (len (s.b ++ q) - len s.b).toNat = q.length := by
    rw [sub_nat (by rw [Parse.len_eq ll, Parse.len_eq (by omega)]; simp), Parse.len_eq ll, Parse.len_eq (by omega)]; simp
  have ln : (len (s.b ++ q) - len s.b + n).toNat = q.length + n.toNat := by rw [UInt64.toNat_add, lb]; omega
  have G1 := hM.put' 0 q (s' := { s with o := cp (bODY + len s.b) 0 (len (s.b ++ q) - len s.b) s.o, b := s.b ++ q }) (by simp only [List.length_append]; omega) rfl rfl (.inl (by show 0 + _ ≤ _; omega))
  have G2 := G1.copy r (len (s.b ++ q) - len s.b) n (s' := { s with ph := h, o := cp r (len (s.b ++ q) - len s.b) n (cp (bODY + len s.b) 0 (len (s.b ++ q) - len s.b) s.o), b := s.b ++ q }) rfl rfl (by omega) (.inr (by rw [lb]; omega)) (.inl (by rw [lb]; omega))
  rw [lb] at G2
  have K : ∀ {M'}, Kept 0 0 (write (write N (0 : UInt64).toNat q) q.length (slice (write N (0 : UInt64).toNat q) r.toNat n.toNat)) M' → Kept 0 0 N M' := fun k i a b c => by
    rw [k i a b c, Base.write_off _ _ _ _ (by rw [Base.slice_len]; omega), Base.write_off _ _ _ _ (by show ¬(0 ≤ i ∧ i < 0 + _); omega)]
  have h32 : h.toNat < 2 ^ 32 := by rcases hh with h | h | h | h | h | h <;> rw [h] <;> decide
  refine run_ok hx (s := { s with ph := h, o := cp r (len (s.b ++ q) - len s.b) n (cp (bODY + len s.b) 0 (len (s.b ++ q) - len s.b) s.o), b := s.b ++ q }) (f.other _ _ h32 f.small.lf f.small.cu) G2 (by omega) hP
    (q := q ++ slice N r.toNat n.toNat) (by rw [ln]; exact slice_low N q _ _ (by omega) (by omega)) (by rw [ln]; omega) pp own hh hm ?_ ?_
  · intro x' e' M' a1 a2 a3 a4 a5 a6; exact got x' e' M' a1 a2 a3 (K a4) a5 a6
  · intro x' e' M' k l a1 a2 a3 a4; exact much x' e' M' k l a1 a2 (K a3) a4
end Call
