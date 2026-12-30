-- SPDX-License-Identifier: GPL-2.0-only
import Base
import Drawn
import Lengths
/-! # `drive` and the base together: reading and writing cells, going on with a phase, starting a program -/
namespace Base
open Drive (cp pk ce rcd)
theorem cp_eq (x : List UInt8) (a b n : UInt64) (o : List UInt8) : cp x a b n o = o ++ Base.rcd 1 a b n := rcd_eq ..
theorem pk_eq (x : List UInt8) (a v : UInt64) (o : List UInt8) : pk x a v o = o ++ Base.rcd 2 a v (v >>> 32) := rcd_eq ..
/-- the input of `drive`: the cells, and what it wanted to see -/
def seen (c : Cells) (v : List UInt8) : List UInt8 := c.bytes ++ v
theorem bytes_len (c : Cells) : c.bytes.length = 384 := by
  unfold Cells.bytes; rw [Step.flat_len _ 8 _ fun i _ => word_len _]; simp
theorem holds_bytes {w c} (h : Holds w c) : slice w CELLS 384 = c.bytes := by
  apply List.ext_getElem (by rw [slice_len, bytes_len])
  intro i h1 h2; rw [slice_len] at h1
  have g := Step.flat_get (fun i => word (c i)) 8 (List.range 48) (fun i _ => word_len _) (i / 8) (i % 8) (by simp; omega) (by omega)
  have e := congrArg (fun l => l.getD (i % 8) 0) (h (i / 8) (by omega)); rw [slice_get _ _ _ _ (by omega)] at e
  have : c.bytes.getD i 0 = w (CELLS + i) := by
    rw [show i = 8 * (i / 8) + i % 8 by omega]; unfold Cells.bytes; rw [g]; simp only [List.getElem_range]; rw [← e]; congr 1; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
  simp only [slice, List.getElem_map, List.getElem_range]; exact this.symm
theorem rd_seen (c : Cells) (v : List UInt8) (p : UInt64) (i j : Nat) (hi : i < 48) (hj : j < 8) (hp : p.toNat = 8 * i + j) : rd (seen c v) p = ((word (c i)).getD j 0).toUInt64 := by
  show ((seen c v).getD p.toNat 0).toUInt64 = _
  have g := Step.flat_get (fun i => word (c i)) 8 (List.range 48) (fun i _ => word_len _) i j (by simp; omega) hj
  rw [hp, seen, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_len]; omega), ← List.getD_eq_getElem?_getD, Cells.bytes, g, List.getElem_range]
/-- **a cell is read** -/
theorem g_seen (c : Cells) (v : List UInt8) (i : UInt64) (hi : i.toNat < 48) : Drive.g (seen c v) i = c i.toNat := by
  have a : ∀ k : UInt64, k.toNat < 8 → (8 * i + k).toNat = 8 * i.toNat + k.toNat := by intro k hk; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  have a2 : ∀ m k : UInt64, m.toNat + k.toNat < 8 → (8 * i + m + k).toNat = 8 * i.toNat + (m.toNat + k.toNat) := by intro m k hk; rw [UInt64.toNat_add, a m (by omega)]; omega
  have b : ∀ (j : Nat), j < 8 → ∀ q : UInt64, q.toNat = 8 * i.toNat + j → (rd (seen c v) q).toNat = ((word (c i.toNat)).getD j 0).toNat := by intro j hj q hq; rw [rd_seen c v q i.toNat j hi hj hq]; simp
  have z : (8 * i).toNat = 8 * i.toNat := by have := a 0 (by decide); simpa using this
  apply UInt64.toNat_inj.1
  unfold Drive.g Drive.l4
  simp only [UInt64.toNat_add, UInt64.toNat_mul]
  rw [b 0 (by omega) _ z, b 1 (by omega) _ (a 1 (by decide)), b 2 (by omega) _ (a 2 (by decide)), b 3 (by omega) _ (a 3 (by decide)),
    b 4 (by omega) _ (a 4 (by decide)), b 5 (by omega) _ (a2 4 1 (by decide)), b 6 (by omega) _ (a2 4 2 (by decide)), b 7 (by omega) _ (a2 4 3 (by decide))]
  generalize c i.toNat = w
  have h32 : ∀ k : UInt64, k.toNat < 32 → ((w >>> 32) >>> k).toUInt8.toNat = w.toNat / 4294967296 / 2 ^ k.toNat % 256 := by
    intro k hk; rw [byte_nat _ k (by omega), UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  simp only [word, four, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [byte_nat w 8 (by decide), byte_nat w 16 (by decide), byte_nat w 24 (by decide), h32 8 (by decide), h32 16 (by decide), h32 24 (by decide), UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := w.toNat_lt
  simp only [UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod]; omega
/-! ## Going on with a phase -/
/-- from `e` on nothing has changed but the cells; 2097152 is the end of the input, 4194304 of the output -/
def Kept (e : Nat) (w w' : Mem) : Prop := ∀ b m, e ≤ b → b + m ≤ CELLS ∨ CELLS + 384 ≤ b → slice w' b m = slice w b m
abbrev Keep := Kept 2097152
theorem Kept.refl {e} (w : Mem) : Kept e w w := fun _ _ _ _ => rfl
theorem Kept.trans {e} {a b c : Mem} (h : Kept e a b) (h' : Kept e b c) : Kept e a c := fun x m h1 h2 => by rw [h' x m h1 h2, h x m h1 h2]
theorem Kept.low {e} (w : Mem) (a : Nat) (l : List UInt8) (h : a + l.length ≤ e) : Kept e w (write w a l) := fun b m h1 _ => slice_other _ _ _ _ _ (by omega)
theorem Kept.cell {e} (w : Mem) (i : Nat) (v : UInt64) (h : i < 48) : Kept e w (write w (CELLS + 8 * i) (word v)) := fun b m _ h2 => slice_other _ _ _ _ _ (by rw [word_len]; omega)
/-- `drive` is started, sees the cells `c` and the bytes `v`, and the run leads to `out` -/
def Goes (O : Outside) (n : Int) (out : Option (State × List UInt8)) (s : State) (c : Cells) (v : List UInt8) : Prop := Holds s.mem c ∧ Comes O n s (Drive.m (seen c v)) out
/-- `drive` always answers -/
def Right (O : Outside) : Prop := ∀ x, x.length ≤ 1048576 → O.program 15 x = some (Drive.m x)
theorem low_of (a : UInt64) (h : a.toNat < 4294967296) : low a = a.toNat := Nat.mod_eq_of_lt h
theorem cells_at (i : UInt64) (hi : i.toNat < 48) : low (0x1200000 + 8 * i) = CELLS + 8 * i.toNat := by
  unfold low; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp [CELLS]; omega
/-- the record that writes a cell -/
def cel (i v : UInt64) : List UInt8 := Base.rcd 2 (0x1200000 + 8 * i) v (v >>> 32)
theorem ce_eq (x : List UInt8) (i v : UInt64) (o : List UInt8) : ce x i v o = o ++ cel i v := pk_eq ..
theorem run_ce {O n s c out r} (h : Holds s.mem c) (i v : UInt64) (hi : i.toNat < 48) (hr : Comes O n s (cel i v ++ r) out) :
    ∃ k < n, ∃ s', Holds s'.mem (set c i.toNat v) ∧ Keep s.mem s'.mem ∧ s'.drawn = s.drawn ∧ (∀ b m, b + m ≤ CELLS → slice s'.mem b m = slice s.mem b m) ∧ Comes O k s' r out := by
  unfold cel at hr
  have hr := run_pk (by rw [cells_at i hi]; simp only [CELLS, size]; omega) hr
  rw [cells_at i hi] at hr
  exact ⟨n - 1, by omega, { s with mem := write s.mem (CELLS + 8 * i.toNat) (word v) }, h.set i.toNat v, .cell _ _ _ hi, rfl, fun b m hb => slice_other _ _ _ _ _ (by omega), hr⟩
theorem run_nxt {O n s c out} (hO : Right O) (h : Holds s.mem c) (x : List UInt8) (f a z : UInt64) (ha : a.toNat + z.toNat ≤ size) (hz : z.toNat ≤ 1048576 - 384) (haz : z = 0 ∨ 2097152 ≤ a.toNat)
    (hc : z = 0 ∨ a.toNat + z.toNat ≤ CELLS ∨ CELLS + 384 ≤ a.toNat) (hr : Comes O n s (Drive.nxt x f a z []) out) :
    ∃ k < n, ∃ s', Goes O k out s' (set c 4 f) (slice s.mem a.toNat z.toNat) ∧ Keep s.mem s'.mem ∧ s'.drawn = s.drawn := by
  simp only [Drive.nxt, Drive.run, ce_eq, cp_eq, rcd_eq, List.nil_append, List.append_assoc] at hr
  obtain ⟨k1, l1, s1, h1, e1, d1, _, hr⟩ := run_ce h 4 f (by decide) hr
  have a4 : a.toNat < 4294967296 := by simp only [size] at ha; omega
  have hr := run_cp (by show CELLS + 384 ≤ size; decide) (by decide) (.inr (by show 0 + 384 ≤ CELLS; decide)) hr
  have hr := run_cp (by rw [low_of a a4, low_of z (by omega)]; exact ha) (by rw [low_of z (by omega), show low 384 = 384 from rfl]; simp only [size]; omega) (by
    rw [low_of a a4, low_of z (by omega), show low 384 = 384 from rfl]; rcases haz with q | q
    · rw [q]; show a.toNat + 0 ≤ 384 ∨ 384 + 0 ≤ a.toNat; omega
    · omega) hr
  rw [← List.append_nil (Base.rcd 3 15 (384 + z) 0)] at hr
  have z1 : low (384 + z) = 384 + z.toNat := by unfold low; rw [UInt64.toNat_add]; simp; omega
  rw [show low (Drive.cEL x) = CELLS from rfl, show low 0 = 0 from rfl, show low 384 = 384 from rfl, low_of a a4, low_of z (by omega), holds_bytes h1] at hr
  have len0 := bytes_len (set c 4 f)
  have ev : slice (write s1.mem 0 (set c 4 f).bytes) a.toNat z.toNat = slice s.mem a.toNat z.toNat := by
    rcases haz with q | q
    · rw [q]; rfl
    · rw [slice_other _ _ _ _ _ (by rw [len0]; omega)]
      rcases hc with p | p
      · rw [p]; rfl
      · exact e1 _ _ q p
  have K : Keep s1.mem (write (write s1.mem 0 (set c 4 f).bytes) 384 (slice (write s1.mem 0 (set c 4 f).bytes) a.toNat z.toNat)) :=
    (Kept.low _ _ _ (by rw [len0]; omega)).trans (Kept.low _ _ _ (by rw [slice_len]; omega))
  have inp : slice (write (write s1.mem 0 (set c 4 f).bytes) 384 (slice (write s1.mem 0 (set c 4 f).bytes) a.toNat z.toNat)) 0 (low (384 + z)) = seen (set c 4 f) (slice s.mem a.toNat z.toNat) := by
    rw [z1, ev]
    apply List.ext_getElem (by rw [slice_len, seen, List.length_append, len0, slice_len])
    intro i i1 i2; rw [slice_len] at i1
    simp only [slice, List.getElem_map, List.getElem_range, seen, Nat.zero_add]
    by_cases q : i < 384
    · rw [List.getElem_append_left (by rw [len0]; exact q), write, if_neg (by omega), write, if_pos (by rw [len0]; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len0]; omega)]; simp
    · rw [List.getElem_append_right (by rw [len0]; omega), write, if_pos (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp [len0]
  rw [show UInt64.toNat 4 = 4 from rfl] at h1 hr
  dsimp only at hr
  have hr := run_drive (l := Drive.m (seen (set c 4 f) (slice s.mem a.toNat z.toNat))) (by rw [z1]; omega) (by rw [inp]; exact hO _ (by rw [← inp, slice_len, z1]; omega)) (Drive.Long.m_some _) hr
  refine ⟨_, by omega, _, ⟨?_, hr⟩, e1.trans K, d1⟩
  exact (h1.other _ _ (.inr (by rw [len0]; simp [CELLS]))).other _ _ (.inr (by rw [slice_len]; simp [CELLS]; omega))
theorem Kept.more {e e' w w'} (h : Kept e w w') (l : e ≤ e') : Kept e' w w' := fun b m h1 h2 => h b m (by omega) h2
/-! ## Starting a program -/
/-- no program leaves more than nano's list can hold -/
def Short (O : Outside) : Prop := ∀ p x l, O.program p x = some l → l.length ≤ 2097152
theorem eight_eq (n : Nat) (h : n < 2 ^ 64) : eight n = word (UInt64.ofNat n) := by
  have w : (UInt64.ofNat n).toNat = n := by simp; omega
  have b : ∀ k : UInt64, k.toNat < 32 → ((UInt64.ofNat n) >>> k).toUInt8 = (n / 2 ^ k.toNat).toUInt8 ∧ ((UInt64.ofNat n >>> 32) >>> k).toUInt8 = (n / 2 ^ (32 + k.toNat)).toUInt8 := by
    intro k hk; constructor <;> apply UInt8.toNat_inj.1
    · rw [byte_nat _ k (by omega), w]; simp [Nat.toUInt8]
    · rw [byte_nat _ k (by omega), UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, w, Nat.div_div_eq_div_mul, show (32 : UInt64).toNat % 64 = 32 from rfl, ← Nat.pow_add]; simp [Nat.toUInt8]
  have b0 := b 0 (by decide); have b1 := b 8 (by decide); have b2 := b 16 (by decide); have b3 := b 24 (by decide)
  simp only [UInt64.shiftRight_zero] at b0
  simp only [word, four, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, eight]; rfl
theorem cell_eq (w : Mem) (i n : Nat) (h : n < 2 ^ 64) : cell w i n = write w (CELLS + 8 * i) (word (UInt64.ofNat n)) := by rw [cell, eight_eq n h]
/-- the cells after a program: 0, it gave up; 1, how long its output is -/
def ran (c : Cells) : Option (List UInt8) → Cells | none => set (set c 0 1) 1 0 | some l => set (set c 0 0) 1 (UInt64.ofNat l.length)
theorem after_holds {w c} (h : Holds w c) (r : Option (List UInt8)) (hr : ∀ l, r = some l → l.length ≤ 2097152) :
    Holds (after w r) (ran c r) ∧ Kept 4194304 w (after w r) ∧ ∀ l, r = some l → slice (after w r) OUT l.length = l := by
  cases r with
  | none =>
    refine ⟨?_, ?_, by simp⟩ <;> unfold after <;> dsimp only <;> rw [cell_eq _ _ _ (by decide), cell_eq _ _ _ (by decide)]
    · exact (h.set 0 1).set 1 0
    · exact (Kept.cell _ 0 _ (by decide)).trans (Kept.cell _ 1 _ (by decide))
  | some l =>
    have hl := hr l rfl
    have e : after w (some l) = write (write (write w OUT l) (CELLS + 8 * 0) (word 0)) (CELLS + 8 * 1) (word (UInt64.ofNat l.length)) := by
      unfold after; dsimp only; rw [cell_eq _ _ _ (by omega), cell_eq _ _ _ (by decide)]; rfl
    rw [e]; refine ⟨((h.other OUT l (.inr (by simp [OUT, CELLS]; omega))).set 0 0).set 1 _, ?_, ?_⟩
    · exact ((Kept.low _ _ _ (by simp [OUT]; omega)).trans (Kept.cell _ 0 _ (by decide))).trans (Kept.cell _ 1 _ (by decide))
    · intro l' q; cases q
      rw [slice_other _ _ _ _ _ (.inl (by simp [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp [OUT, CELLS]; omega)), slice_write]
theorem run_prog {O n s c out r} (hS : Short O) (h : Holds s.mem c) (a b : UInt64) (ha : low a ≠ 15) (h23 : low a < MANY) (hb : low b ≤ 1048576) (hr : Comes O n s (Base.rcd 3 a b 0 ++ r) out) :
    ∃ k < n, ∃ s', (let o := O.program (low a) (slice s.mem 0 (low b)); Holds s'.mem (ran c o) ∧ ∀ l, o = some l → slice s'.mem OUT l.length = l) ∧ Kept 4194304 s.mem s'.mem ∧ s'.drawn = s.drawn ∧ Comes O k s' r out := by
  have hr := run_run ha h23 hb hr
  obtain ⟨a1, a2, a3⟩ := after_holds h (O.program (low a) (slice s.mem 0 (low b))) (fun l q => hS _ _ _ q)
  exact ⟨n - 1, by omega, { s with mem := after s.mem (O.program (low a) (slice s.mem 0 (low b))) }, ⟨a1, a3⟩, a2, rfl, hr⟩
/-! ## `step` is called with its event and its state -/
/-- 4 bytes, the high one first, as `step` wants them -/
theorem rev_size (x : List UInt8) (n : UInt64) (h : n.toNat < 4294967296) : ∃ t, word (Drive.rev x n) = size4 n.toNat ++ t ∧ t.length = 4 := by
  have b0 := byte_nat (Drive.rev x n) 0 (by decide); have b1 := byte_nat (Drive.rev x n) 8 (by decide); have b2 := byte_nat (Drive.rev x n) 16 (by decide); have b3 := byte_nat (Drive.rev x n) 24 (by decide)
  have e : (Drive.rev x n).toNat = n.toNat / 16777216 % 256 + n.toNat / 65536 % 256 * 256 + n.toNat / 256 % 256 * 65536 + n.toNat % 256 * 16777216 := by
    unfold Drive.rev; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  refine ⟨four (Drive.rev x n >>> 32), ?_, rfl⟩
  rw [word]; congr 1; rw [e] at b0 b1 b2 b3
  simp only [UInt64.reduceToNat, Nat.reducePow, UInt64.shiftRight_zero] at b0 b1 b2 b3
  unfold four size4
  have c : ∀ m : Nat, (m.toUInt8).toNat = m % 256 := fun m => by simp [Nat.toUInt8]
  have l1 := Nat.mod_lt (n.toNat / 16777216) (by decide : 256 > 0); have l2 := Nat.mod_lt (n.toNat / 65536) (by decide : 256 > 0); have l3 := Nat.mod_lt (n.toNat / 256) (by decide : 256 > 0); have l4 := Nat.mod_lt n.toNat (by decide : 256 > 0)
  have c1 := c (n.toNat / 16777216); have c2 := c (n.toNat / 65536); have c3 := c (n.toNat / 256); have c4 := c n.toNat
  generalize n.toNat / 16777216 % 256 = A at *; generalize n.toNat / 65536 % 256 = B at *; generalize n.toNat / 256 % 256 = C at *; generalize n.toNat % 256 = D at *
  have e1 : (Drive.rev x n).toUInt8 = (n.toNat / 16777216).toUInt8 := UInt8.toNat_inj.1 (by rw [b0, c1]; omega)
  have e2 : (Drive.rev x n >>> 8).toUInt8 = (n.toNat / 65536).toUInt8 := UInt8.toNat_inj.1 (by rw [b1, c2]; omega)
  have e3 : (Drive.rev x n >>> 16).toUInt8 = (n.toNat / 256).toUInt8 := UInt8.toNat_inj.1 (by rw [b2, c3]; omega)
  have e4 : (Drive.rev x n >>> 24).toUInt8 = n.toNat.toUInt8 := UInt8.toNat_inj.1 (by rw [b3, c4]; omega)
  rw [e1, e2, e3, e4]
theorem slice_append (w : Mem) (a n m : Nat) : slice w a (n + m) = slice w a n ++ slice w (a + n) m := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 h2; simp only [slice, List.getElem_map, List.getElem_range]
  by_cases q : i < n
  · rw [List.getElem_append_left (by simpa using q)]; simp
  · rw [List.getElem_append_right (by simp; omega)]; simp; congr 1; omega
theorem step_app (x : List UInt8) (n s : UInt64) (o : List UInt8) : Drive.step x n s o = o ++ Drive.step x n s [] := by
  unfold Drive.step; split
  · simp [Drive.halt, rcd_eq]
  · simp only [Drive.nxt, Drive.run, ce_eq, cp_eq, pk_eq, rcd_eq, List.nil_append, List.append_assoc]
def EV : Nat := 0x1500000
def ST : Nat := 0x1400000
/-- **`step` gets the event and the state that lie in the memory**, and `drive` then sees its answer -/
theorem run_step {O n s c out} (hO : Right O) (hS : Short O) (h : Holds s.mem c) (x : List UInt8) (e z : UInt64) (hr : Comes O n s (Drive.step x e z []) out) (hb : 4 + e.toNat + z.toNat ≤ 1048576) :
    ∃ k < n, ∃ s', let o := O.program 0 (size4 e.toNat ++ slice s.mem EV e.toNat ++ slice s.mem ST z.toNat)
      Goes O k out s' (set (ran c o) 4 4) (slice s'.mem OUT 300) ∧ (∀ l, o = some l → slice s'.mem OUT l.length = l) ∧ Kept 4194304 s.mem s'.mem ∧ s'.drawn = s.drawn := by
  have hs : (4 + e + z).toNat = 4 + e.toNat + z.toNat := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  unfold Drive.step at hr; rw [if_neg (by rw [lt64, hs]; simp only [UInt64.reduceToNat]; omega)] at hr
  have lb : low (4 + e + z) = 4 + e.toNat + z.toNat := by rw [low_of _ (by omega), hs]
  have h4 : (4 + e).toNat = 4 + e.toNat := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have hn : Drive.nxt x 4 (Drive.oUT x) 300 (Drive.run x 0 (4 + e + z) (cp x (Drive.sTA x) (4 + e) z (cp x (Drive.eVE x) 4 e (pk x 0 (Drive.rev x e) [])))) =
      Base.rcd 2 0 (Drive.rev x e) (Drive.rev x e >>> 32) ++ (Base.rcd 1 (Drive.eVE x) 4 e ++ (Base.rcd 1 (Drive.sTA x) (4 + e) z ++ (Base.rcd 3 0 (4 + e + z) 0 ++ Drive.nxt x 4 (Drive.oUT x) 300 []))) := by
    simp only [Drive.nxt, Drive.run, ce_eq, cp_eq, pk_eq, rcd_eq, List.nil_append, List.append_assoc]
  rw [hn] at hr
  have le := low_of e (by omega); have lz := low_of z (by omega); have l4 := low_of (4 + e) (by omega)
  have hr := run_pk (by decide) hr
  have hr := run_cp (by rw [le, show low (Drive.eVE x) = EV from rfl]; simp only [EV, size]; omega) (by rw [le, show low 4 = 4 from rfl]; simp only [size]; omega) (.inr (by rw [le, show low 4 = 4 from rfl, show low (Drive.eVE x) = EV from rfl]; simp only [EV]; omega)) hr
  have hr := run_cp (by rw [lz, show low (Drive.sTA x) = ST from rfl]; simp only [ST, size]; omega) (by rw [lz, l4, h4]; simp only [size]; omega) (.inr (by rw [lz, l4, h4, show low (Drive.sTA x) = ST from rfl]; simp only [ST]; omega)) hr
  rw [show low 0 = 0 from rfl, show low (Drive.eVE x) = EV from rfl, show low 4 = 4 from rfl, show low (Drive.sTA x) = ST from rfl, low_of e (by omega), low_of z (by omega), low_of (4 + e) (by omega), h4] at hr
  dsimp only at hr
  obtain ⟨t, t1, t2⟩ := rev_size x e (by omega)
  rw [t1] at hr
  have s4 : (size4 e.toNat ++ t).length = 8 := by simp [size4, t2]
  have q1 : slice (write s.mem 0 (size4 e.toNat ++ t)) EV e.toNat = slice s.mem EV e.toNat := slice_other _ _ _ _ _ (.inr (by rw [s4]; decide))
  have q2 : slice (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) ST z.toNat = slice s.mem ST z.toNat := by
    rw [slice_other _ _ _ _ _ (.inr (by rw [slice_len]; simp [ST]; omega)), slice_other _ _ _ _ _ (.inr (by rw [s4]; decide))]
  rw [q1, q2] at hr
  have K : Kept 4194304 s.mem (write (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) (4 + e.toNat) (slice s.mem ST z.toNat)) :=
    ((Kept.low _ _ _ (by rw [s4]; omega)).trans (Kept.low _ _ _ (by rw [slice_len]; omega))).trans (Kept.low _ _ _ (by rw [slice_len]; omega))
  have H := ((h.other 0 (size4 e.toNat ++ t) (.inr (by rw [s4]; decide))).other 4 (slice s.mem EV e.toNat) (.inr (by rw [slice_len]; simp [CELLS]; omega))).other (4 + e.toNat) (slice s.mem ST z.toNat) (.inr (by rw [slice_len]; simp [CELLS]; omega))
  have inp : slice (write (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) (4 + e.toNat) (slice s.mem ST z.toNat)) 0 (4 + e.toNat + z.toNat) = size4 e.toNat ++ slice s.mem EV e.toNat ++ slice s.mem ST z.toNat := by
    rw [slice_append, slice_append]; simp only [Nat.zero_add]
    have a3 := slice_write (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) (4 + e.toNat) (slice s.mem ST z.toNat); rw [slice_len] at a3
    have a2 := slice_write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat); rw [slice_len] at a2
    have a1 := slice_part s.mem 0 0 4 (size4 e.toNat ++ t) (by rw [s4]; omega); rw [Nat.zero_add] at a1
    have b2 := slice_other (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) (4 + e.toNat) 4 e.toNat (slice s.mem ST z.toNat) (.inl (by omega))
    have b1 := slice_other (write (write s.mem 0 (size4 e.toNat ++ t)) 4 (slice s.mem EV e.toNat)) (4 + e.toNat) 0 4 (slice s.mem ST z.toNat) (.inl (by omega))
    have b0 := slice_other (write s.mem 0 (size4 e.toNat ++ t)) 4 0 4 (slice s.mem EV e.toNat) (.inl (by omega))
    rw [a3, b2, a2, b1, b0, a1]; simp [size4]
  obtain ⟨k4, l4, s4, ⟨p1, p2⟩, p3, p4, hr⟩ := run_prog hS H 0 (4 + e + z) (by decide) (by decide) (by rw [lb]; exact hb) hr
  dsimp only at p1 p2; rw [show low 0 = 0 from rfl, low_of (4 + e + z) (by omega), hs, inp] at p1 p2
  obtain ⟨k5, l5, s5, g1, g2, g3⟩ := run_nxt hO p1 x 4 0x200000 300 (by decide) (by decide) (.inr (by decide)) (.inr (.inl (by decide))) hr
  have o1 : ∀ m, m ≤ 2097152 → slice s5.mem OUT m = slice s4.mem OUT m := fun m hm => g2 _ _ (by decide) (.inl (by simp [OUT, CELLS]; omega))
  refine ⟨k5, by omega, s5, ?_, ?_, (K.trans p3).trans (g2.more (by decide)), g3.trans p4⟩
  · rw [o1 300 (by decide)]; exact g1
  · intro l q; rw [o1 _ (hS _ _ _ q)]; exact p2 l q
end Base
