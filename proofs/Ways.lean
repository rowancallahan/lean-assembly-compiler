-- SPDX-License-Identifier: GPL-2.0-only
import Effect
import Runs
import ProgramFat
import ProgramDir
import ProgramPath
import ProgramList
import ProgramOnce
import ProgramTree
import ProgramSwap
import Lengths
/-! # The ways through `drive`, from one answer of `step` to the next -/
namespace Base
open Step (kind payload state big4 call reply)
open Drive (cp ce)
/-- a byte of what `drive` wanted to see -/
theorem rd_view (c : Cells) (v : List UInt8) (p : UInt64) (i : Nat) (h : p.toNat = 384 + i) : rd (seen c v) p = (v.getD i 0).toUInt64 := by
  show ((seen c v).getD p.toNat 0).toUInt64 = _
  rw [h, seen, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_len]; omega), bytes_len, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
theorem b4_view (c : Cells) (v : List UInt8) (p : UInt64) (i : Nat) (h : p.toNat = 384 + i) (hi : i < 1000000) : (Drive.b4 (seen c v) p).toNat = big4 (v.drop i) := by
  have a : ∀ k : UInt64, k.toNat ≤ 3 → (p + k).toNat = 384 + (i + k.toNat) := fun k hk => by rw [UInt64.toNat_add]; omega
  have b : ∀ x : UInt8, x.toUInt64.toNat = x.toNat := fun x => by simp
  have d : ∀ j, (v.drop i).getD j 0 = v.getD (i + j) 0 := fun j => by simp [List.getD_eq_getElem?_getD]
  unfold Drive.b4 big4; simp only [UInt64.toNat_add, UInt64.toNat_mul]
  rw [rd_view c v p i h, rd_view c v (p + 1) (i + 1) (a 1 (by decide)), rd_view c v (p + 2) (i + 2) (a 2 (by decide)), rd_view c v (p + 3) (i + 3) (a 3 (by decide)), b, b, b, b, d, d, d, d]
  have h0 := (v.getD (i + 0) 0).toNat_lt; have h1 := (v.getD (i + 1) 0).toNat_lt; have h2 := (v.getD (i + 2) 0).toNat_lt; have h3 := (v.getD (i + 3) 0).toNat_lt
  simp only [UInt64.reduceToNat, Nat.add_zero] at *; omega
/-- the programs outside are ours. The ones without `'`: what they give; with `'`: that they do not give up. A tool may give up only where the answer would be refused anyway -/
structure Ours (O : Outside) : Prop where
  drive : Right O
  short : Short O
  step : ∀ x l, O.program 0 x = some l → l = Step.m x
  fat : ∀ x l, O.program 8 x = some l → l = Fat.m x
  pixels : ∀ x l, O.program 9 x = some l → l = Pixels.m x
  dir : ∀ x l, O.program 10 x = some l → l = Dir.m x
  path : ∀ x l, O.program 11 x = some l → l = Path.m x
  list : ∀ x l, O.program 12 x = some l → l = Entries.m x
  once : ∀ x l, O.program 13 x = some l → l = Once.m x
  tree : ∀ x l, O.program 14 x = some l → l = Tree.m x
  swap : ∀ x l, O.program 16 x = some l → l = Swap.m x
  step' : ∀ x, x.length ≤ 1048576 → (Step.m x).length ≤ 2097152 → O.program 0 x ≠ none
  pixels' : ∀ x, x.length ≤ 1048576 → (Pixels.m x).length ≤ 2097152 → O.program 9 x ≠ none
  swap' : ∀ x, x.length ≤ 1048576 → O.program 16 x ≠ none
  fat' : ∀ x, x.length ≤ 1048576 → O.program 8 x ≠ none
  dir' : ∀ x, x.length ≤ 1048576 → O.program 10 x ≠ none
  path' : ∀ x, x.length ≤ 131072 → O.program 11 x ≠ none
  once' : ∀ x, x.length ≤ 1048576 → O.program 13 x ≠ none
  list' : ∀ x, x.length ≤ 1048576 → O.program 12 x ≠ none
  tree' : ∀ x, x.length ≤ 1048576 → (rd x 3 * 65536 + rd x 4 * 256 + rd x 5).toNat ≤ 500000 → O.program 14 x ≠ none
  tool : ∀ (k : UInt8) x, 1 ≤ k → k ≤ TOOLS → x.length ≤ 1048576 → match O.program (Step.place k) x with
    | some l => l = Step.program k x
    | none => ¬((Step.program k x).length - (if k = 2 then 0 else 1) ≤ 900000 ∧ ¬(k = 5 ∧ 100000 < (x.drop 1).count 10))
/-- `list` always answers -/
theorem Ours.lists {O} (R : Ours O) (x : List UInt8) (hx : x.length ≤ 1048576) : O.program 12 x = some (Entries.m x) := by
  cases h : O.program 12 x with | none => exact absurd h (R.list' x hx) | some l => rw [R.list x l h]
/-- `step` has answered `o`, and `drive` sees its beginning. `P`: what else is so of the memory and the cells -/
structure Answered (P : Mem → Cells → Prop) (s : State) (c : Cells) (v o : List UInt8) : Prop where
  phase : c 4 = 4
  good : c 0 = 0
  long : (c 1).toNat = o.length
  room : o.length ≤ 2097152
  out : slice s.mem OUT o.length = o
  view : v = slice s.mem OUT 300
  rest : P s.mem c
/-- what the ways through `drive` may write to, without disturbing `P`: the input, the output, the place of the event, the one of `step`'s state, and these cells -/
def scratch : List Nat := [0, 1, 2, 4, 7, 8, 30, 40, 41, 45]
def Calm (P : Mem → Cells → Prop) : Prop := ∀ w w' c c', P w c → (∀ i < 48, i ∉ scratch → c' i = c i) →
  (∀ b m, 4194304 ≤ b → b + m ≤ CELLS ∨ CELLS + 384 ≤ b → b + m ≤ ST ∨ EV + 1048576 ≤ b → slice w' b m = slice w b m) → P w' c'
theorem slice_get? (w : Mem) (a n i : Nat) (h : i < n) : (slice w a n)[i]? = some (w (a + i)) := by simp [slice, h]
theorem Answered.byte {P s c v o} (A : Answered P s c v o) (i : Nat) (h : i < 300) (h' : i < o.length) : v.getD i 0 = o.getD i 0 := by
  rw [A.view, slice_get _ _ _ _ h, ← slice_get s.mem OUT o.length i h', A.out]
theorem slice_drop (w : Mem) (a n i : Nat) (h : i ≤ n) : (slice w a n).drop i = slice w (a + i) (n - i) := by
  apply List.ext_getElem (by simp [slice])
  intro j h1 h2; simp [slice, Nat.add_assoc]
theorem slice_take (w : Mem) (a n i : Nat) (h : i ≤ n) : (slice w a n).take i = slice w a i := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro j h1 h2; simp [slice]
/- the places of the base's memory: `rfl` on the spot would let the kernel calculate too much -/
theorem oUT_eq (x : List UInt8) : Drive.oUT x = 0x200000 := rfl
theorem cEL_eq (x : List UInt8) : Drive.cEL x = 0x1200000 := rfl
theorem iNF_eq (x : List UInt8) : Drive.iNF x = 0x1300000 := rfl
theorem pTH_eq (x : List UInt8) : Drive.pTH x = 0x1310000 := rfl
theorem nAM_eq (x : List UInt8) : Drive.nAM x = 0x1311000 := rfl
theorem hED_eq (x : List UInt8) : Drive.hED x = 0x1312000 := rfl
theorem mAP_eq (x : List UInt8) : Drive.mAP x = 0x1314000 := rfl
theorem sEC_eq (x : List UInt8) : Drive.sEC x = 0x1320000 := rfl
theorem fNT_eq (x : List UInt8) : Drive.fNT x = 0x1340000 := rfl
theorem oLD_eq (x : List UInt8) : Drive.oLD x = 0x1350000 := rfl
theorem nEW_eq (x : List UInt8) : Drive.nEW x = 0x1360000 := rfl
theorem sTA_eq (x : List UInt8) : Drive.sTA x = 0x1400000 := rfl
theorem eVE_eq (x : List UInt8) : Drive.eVE x = 0x1500000 := rfl
theorem qUE_eq (x : List UInt8) : Drive.qUE x = 0x1600000 := rfl
theorem tXT_eq (x : List UInt8) : Drive.tXT x = 0x1800000 := rfl
theorem tOD_eq (x : List UInt8) : Drive.tOD x = 0x1A00000 := rfl
/-- records, and then on with a phase -/
theorem run_part {O n w c d out} (R : Ours O) (l : List Act) (h : Holds w c) (hf : allFine O (w, c) l) (x : List UInt8) (f a z : UInt64) (ha : a.toNat + z.toNat ≤ size) (hz : z.toNat ≤ 1048576 - 384) (haz : z = 0 ∨ 2097152 ≤ a.toNat)
    (hc : z = 0 ∨ a.toNat + z.toNat ≤ CELLS ∨ CELLS + 384 ≤ a.toNat) (hr : Comes O n ⟨w, d⟩ (bytes l ++ Drive.nxt x f a z []) out) :
    ∃ k < n, ∃ s', Goes O k out s' (set (effect O (w, c) l).2 4 f) (slice (effect O (w, c) l).1 a.toNat z.toNat) ∧ Keep (effect O (w, c) l).1 s'.mem ∧ s'.drawn = drew O (w, c) l ++ d := by
  obtain ⟨h1, k, hk, hr⟩ := run_acts R.short l h hf hr
  obtain ⟨k2, l2, s2, g1, g2, g3⟩ := run_nxt R.drive h1 x f a z ha hz haz hc hr
  exact ⟨k2, by omega, s2, g1, g2, g3⟩
theorem halts {O n s out} (x : List UInt8) (h : Comes O n s (Drive.halt x []) out) : out = none := by
  simp only [Drive.halt, rcd_eq, List.nil_append] at h; rw [← List.append_nil (rcd 7 0 0 0)] at h; exact run_halt h
/-- which part of `drive` runs: the one of the phase in cell 4 -/
syntax "phase" ident : tactic
macro_rules | `(tactic| phase $h) => `(tactic| (unfold Drive.m; simp only [g_seen _ _ 4 (by decide), show UInt64.toNat 4 = 4 from rfl, $h:ident]; repeat (first | rw [if_neg (by decide)] | rw [if_pos (by decide)])))
theorem m_wants (c : Cells) (v : List UInt8) (h : c 4 = 4) : Drive.m (seen c v) = Drive.wants (seen c v) [] := by phase h
theorem set_same (c : Cells) (i : Nat) (v : UInt64) : set c i v i = v := by simp [set]
theorem set_other (c : Cells) (i j : Nat) (v : UInt64) (h : j ≠ i) : set c i v j = c j := by simp [set, h]
theorem Calm.step {P} (hP : Calm P) {w w' c c'} (h : P w c) (h1 : ∀ i < 48, i ∉ scratch → c' i = c i)
    (h2 : ∀ b m, 4194304 ≤ b → b + m ≤ CELLS ∨ CELLS + 384 ≤ b → b + m ≤ ST ∨ EV + 1048576 ≤ b → slice w' b m = slice w b m) : P w' c' := hP w w' c c' h h1 h2
/-- records, and then `step` with what they left as its event and state -/
theorem run_call {O n w c d out P} (R : Ours O) (hP : Calm P) (l : List Act) (h : Holds w c) (hf : allFine O (w, c) l) (x : List UInt8) (e z : UInt64) (he : 4 + e.toNat + z.toNat ≤ 1048576)
    (ho : (Step.m (size4 e.toNat ++ slice (effect O (w, c) l).1 EV e.toNat ++ slice (effect O (w, c) l).1 ST z.toNat)).length ≤ 2097152) (hp : P (effect O (w, c) l).1 (effect O (w, c) l).2) (hr : Comes O n ⟨w, d⟩ (bytes l ++ Drive.step x e z []) out) :
    ∃ k < n, ∃ s' c' v', Goes O k out s' c' v' ∧ Answered P s' c' v' (Step.m (size4 e.toNat ++ slice (effect O (w, c) l).1 EV e.toNat ++ slice (effect O (w, c) l).1 ST z.toNat)) ∧ s'.drawn = drew O (w, c) l ++ d := by
  obtain ⟨h1, k, hk, hr⟩ := run_acts R.short l h hf hr
  generalize effect O (w, c) l = W at *; obtain ⟨w1, c1⟩ := W
  obtain ⟨k2, l2, s2, g1, g2, g3, g4⟩ := run_step R.drive R.short h1 x e z hr he
  dsimp only at g1 g2 g3 g4 ⊢
  cases q : O.program 0 (size4 e.toNat ++ slice w1 EV e.toNat ++ slice w1 ST z.toNat) with
  | none => exact absurd q (R.step' _ (by simp only [List.length_append, slice_len, size4, List.length_cons, List.length_nil]; omega) ho)
  | some o =>
    rw [q] at g1; have hl := R.short _ _ _ q
    refine ⟨k2, by omega, s2, _, _, g1, ?_, g4⟩
    rw [← R.step _ _ q]
    refine ⟨set_same .., ?_, ?_, hl, g2 o q, rfl, hP _ _ _ _ hp ?_ ?_⟩
    · rw [set_other _ 4 0 _ (by decide), ran, set_other _ 1 0 _ (by decide), set_same]
    · rw [set_other _ 4 1 _ (by decide), ran, set_same]; simp; omega
    · intro i hi hs; simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
      rw [set_other _ _ _ _ hs.2.2.2.1, ran, set_other _ _ _ _ hs.2.1, set_other _ _ _ _ hs.1]
    · intro b m b1 b2 _; exact g3 b m b1 b2
/-! ## What `drive` writes stands behind what was there -/
theorem nxt_app (x : List UInt8) (f a n : UInt64) (o : List UInt8) : Drive.nxt x f a n o = o ++ Drive.nxt x f a n [] := by
  simp only [Drive.nxt, Drive.run, ce_eq, cp_eq, rcd_eq, List.nil_append, List.append_assoc]
theorem halt_app (x : List UInt8) (o : List UInt8) : Drive.halt x o = o ++ Drive.halt x [] := by simp only [Drive.halt, rcd_eq, List.nil_append]
theorem run_eq (x : List UInt8) (k n : UInt64) (o : List UInt8) : Drive.run x k n o = o ++ rcd 3 k n 0 := rcd_eq ..
theorem two_acts (x : List UInt8) (a b n i w : UInt64) : bytes [.cp a b n, .ce i w] = ce x i w (cp x a b n []) := by
  rw [ce_eq, cp_eq, bytes, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
/-- `drive` has seen the answer: its parts are where they should be, and it goes on by what is wanted -/
theorem wants_go {O n s c v o out P} (A : Answered P s c v o) (W : 5 + big4 (o.drop 1) ≤ o.length ∧ (state o).length ≤ 1048576) (hr : Goes O n out s c v) :
    ∃ N S : UInt64, N.toNat = big4 (o.drop 1) ∧ 5 + N.toNat ≤ o.length ∧ S.toNat = o.length - 5 - N.toNat ∧ S.toNat ≤ 1048576 ∧ N.toNat < 4294967296 ∧
      ∃ q, q = bytes [.cp (0x200000 + 5 + N) 0x1400000 S, .ce 7 S] ∧ Comes O n s (
        if ((o.getD 0 0).toUInt64 == 0 && N == c 6 * (c 5 + 2) * 2) = true then Drive.draw (seen c v) 0 N (cp (seen c v) (0x200000 + 5) 0x1360000 N q) else
        if ((o.getD 0 0).toUInt64 == 1 && decide (3 < N)) = true then Drive.open' (seen c v) (N - 4) q else
        if ((o.getD 0 0).toUInt64 == 2 && decide (0 < N)) = true then Drive.start (seen c v) (N - 1) q else
        if ((o.getD 0 0).toUInt64 == 4) = true then Drive.step (seen c v) 0 S q else Drive.halt (seen c v) q) out := by
  obtain ⟨_, hr⟩ := hr
  rw [m_wants _ _ A.phase, Drive.wants] at hr
  simp only [g_seen c v 0 (by decide), g_seen c v 1 (by decide), g_seen c v 5 (by decide), g_seen c v 6 (by decide), show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 5 = 5 from rfl, show UInt64.toNat 6 = 6 from rfl, A.good] at hr
  have hN : (Drive.b4 (seen c v) 385).toNat = big4 (v.drop 1) := b4_view c v 385 1 rfl (by decide)
  have hlt : big4 (v.drop 1) < 4294967296 := by
    unfold big4; have h0 := ((v.drop 1).getD 0 0).toNat_lt; have h1 := ((v.drop 1).getD 1 0).toNat_lt; have h2 := ((v.drop 1).getD 2 0).toNat_lt; have h3 := ((v.drop 1).getD 3 0).toNat_lt; omega
  have hk : rd (seen c v) 384 = (v.getD 0 0).toUInt64 := rd_view c v 384 0 rfl
  rw [hk] at hr
  generalize Drive.b4 (seen c v) 385 = N at *
  have l1 := A.long; have l2 := A.room
  have n5 : (5 + N).toNat = 5 + N.toNat := by rw [UInt64.toNat_add]; simp; omega
  have e0 : v.getD 0 0 = o.getD 0 0 := A.byte 0 (by decide) (by omega)
  have e1 : big4 (v.drop 1) = big4 (o.drop 1) := by
    have d : ∀ (l : List UInt8) j, (l.drop 1).getD j 0 = l.getD (1 + j) 0 := fun l j => by simp [List.getD_eq_getElem?_getD, Nat.add_comm]
    unfold big4; rw [d, d, d, d, d, d, d, d, A.byte (1 + 0) (by decide) (by omega), A.byte (1 + 1) (by decide) (by omega), A.byte (1 + 2) (by decide) (by omega), A.byte (1 + 3) (by decide) (by omega)]
  have b1 : 5 + N.toNat ≤ o.length := by rw [hN, e1]; exact W.1
  have hS : (c 1 - 5 - N).toNat = o.length - 5 - N.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [l1]; simp; omega)), l1]; simp; omega)), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [l1]; simp; omega)), l1]; rfl
  have b2 : (c 1 - 5 - N).toNat ≤ 1048576 := by have := W.2; rw [state, List.length_drop, List.length_drop, ← e1, ← hN] at this; omega
  rw [if_neg (by simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, lt64, n5, l1]; exact ⟨⟨by decide, by omega⟩, by simp only [UInt64.reduceToNat]; omega⟩)] at hr
  rw [e0] at hr
  refine ⟨N, c 1 - 5 - N, by rw [hN, e1], b1, hS, b2, by rw [hN]; exact hlt, _, rfl, ?_⟩
  simp only [oUT_eq, sTA_eq, nEW_eq] at hr
  rw [two_acts (seen c v)]; exact hr
end Base
