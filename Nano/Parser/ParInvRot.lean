/- Nano/Parser/ParInvRot: Layer-3 handler for task 45 `mkCallN c d` (v121): the arguments of a call are on the operand stack; a loop's counter argument, read at the
counter's place, becomes the first (`v206` moves its stack entry, `v215` tests that it is a numeral or `len'`). -/
import Nano.Parser.ParInvArg
namespace ParInv
open C BufL ParSpec ParRun

/-- where the entry at stack position `k` was before the entry `b + j` moved to `b` -/
def rotIx (b j k : Nat) : Nat := if k = b then b + j else if b < k ∧ k ≤ b + j then k - 1 else k

/-- **the moving loop** (`v206`): only the stack entries `b … b + j` change -/
theorem v206_spec : ∀ (j n : Nat) (h : Buf) (b : Nat), j < n → b + j < 4096 → 16448 ≤ h.length →
    (∀ i : UInt64, (i.toNat < 12352 + b ∨ 12352 + b + j < i.toNat) → bget (v206 n h b.toUInt64 j.toUInt64) i = bget h i) ∧
    (v206 n h b.toUInt64 j.toUInt64).drop ly%hsh = h.drop ly%hsh ∧
    ∀ k, k < 4096 → opAt (v206 n h b.toUInt64 j.toUInt64) k = opAt h (rotIx b j k)
  | 0, n + 1, h, b, _, _, _ => by
    have e : v206 (n + 1) h b.toUInt64 (0 : Nat).toUInt64 = h := by simp [v206]
    rw [e]
    refine ⟨fun _ _ => rfl, rfl, fun k _ => ?_⟩
    unfold rotIx; congr 1; split
    · omega
    · rw [ite_eq_right (by omega)]
  | j + 1, n + 1, h, b, hn, hb, hl => by
    have ne : ((j + 1).toUInt64 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg UInt64.toNat e; simp at this; omega
    have e1 : d3 + b.toUInt64 + (j + 1).toUInt64 = d3 + (b + j + 1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [d3k _ (by omega), U64.toNat_add _ _ (by rw [d3k _ (by omega)]; simp; omega), d3k _ (by omega)]; simp; omega
    have e2 : d3 + (b + j + 1).toUInt64 - 1 = d3 + (b + j).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [d3k _ (by omega)]; simp; omega)), d3k _ (by omega), d3k _ (by omega)]; (simp <;> omega)
    have e3 : (j + 1).toUInt64 - 1 = j.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    have ev : v206 (n + 1) h b.toUInt64 (j + 1).toUInt64 =
        v206 n (bset (bset h (d3 + (b + j + 1).toUInt64) (opAt h (b + j))) (d3 + (b + j).toUInt64) (opAt h (b + j + 1))) b.toUInt64 j.toUInt64 := by
      rw [v206]; simp only [ne, Bool.false_eq_true, ite_false, e1, e2, e3, opAt]
    rw [ev]
    generalize hH : bset (bset h (d3 + (b + j + 1).toUInt64) (opAt h (b + j))) (d3 + (b + j).toUInt64) (opAt h (b + j + 1)) = H
    have o : ∀ i : UInt64, i.toNat ≠ 12352 + (b + j + 1) → i.toNat ≠ 12352 + (b + j) → bget H i = bget h i := fun i a1 a2 => by
      rw [← hH, bget_bset_other _ _ _ _ (by rw [d3k _ (by omega)]; omega), bget_bset_other _ _ _ _ (by rw [d3k _ (by omega)]; omega)]
    have oy : opAt H (b + j + 1) = opAt h (b + j) := by
      rw [← hH]; show bget _ _ = _
      rw [bget_bset_other _ _ _ _ (by rw [d3k _ (by omega), d3k _ (by omega)]; omega), bget_bset_eq _ _ _ _ rfl (by rw [d3k _ (by omega)]; omega)]
    have ox : opAt H (b + j) = opAt h (b + j + 1) := by
      rw [← hH]; exact bget_bset_eq _ _ _ _ rfl (by rw [d3k _ (by omega), length_bset]; omega)
    have oo : ∀ k, k < 4096 → k ≠ b + j + 1 → k ≠ b + j → opAt H k = opAt h k := fun k h1 h2 h3 =>
      o _ (by rw [d3k _ h1]; omega) (by rw [d3k _ h1]; omega)
    obtain ⟨i1, i2, i3⟩ := v206_spec j n H b (by omega) (by omega) (by rw [← hH]; simp only [length_bset]; exact hl)
    refine ⟨fun i hi => ?_, ?_, fun k hk => ?_⟩
    · rw [i1 i (by omega), o i (by omega) (by omega)]
    · rw [i2, ← hH, drop_bset0 _ _ _ (by rw [d3k _ (by omega)]; omega), drop_bset0 _ _ _ (by rw [d3k _ (by omega)]; omega)]
    · rw [i3 k hk]
      unfold rotIx
      by_cases c1 : k = b
      · rw [ite_eq_left c1, ite_eq_left c1, ox]; rfl
      rw [ite_eq_right c1, ite_eq_right c1]
      by_cases c2 : k = b + j + 1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), c2, oy]; congr 1
      by_cases c3 : b < k ∧ k ≤ b + j
      · rw [ite_eq_left c3, ite_eq_left (by omega), oo _ (by omega) (by omega) (by omega)]
      · rw [ite_eq_right c3, ite_eq_right (by omega), oo _ (by omega) (by omega) (by omega)]

/-- entry `i` of `fr j l` -/
theorem fr_get {α : Type} {j : Nat} {l : List α} (hj : j < l.length) (i : Nat) :
    (ParSpec.fr j l)[i]? = if i = 0 then l[j]? else if i ≤ j then l[i - 1]? else l[i]? := by
  unfold ParSpec.fr
  simp only [show min j (l.length - 1) = j by omega, List.getElem?_eq_getElem hj]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_eraseIdx]
    by_cases h : i < j
    · rw [ite_eq_left h]; simp [show i + 1 ≤ j from h]
    · rw [ite_eq_right h]; simp [show ¬ i + 1 ≤ j by omega]

/-- the operands after task 45, by stack position -/
theorem callVals_get {st : St} {c : Callee} {d : Nat} (hd : d ≤ st.vals.length) (hj : place st c - 1 = 0 ∨ place st c - 1 < st.vals.length - d) (k : Nat) :
    (callVals st c d).reverse[k]? = st.vals.reverse[rotIx d (place st c - 1) k]? := by
  have e0 : (st.vals.take (st.vals.length - d)).reverse = st.vals.reverse.drop d := by
    rw [List.drop_reverse]
  have e1 : (st.vals.drop (st.vals.length - d)).reverse = st.vals.reverse.take d := by
    rw [List.take_reverse]
  unfold callVals
  rw [List.reverse_append, List.reverse_reverse, e0, e1]
  generalize hjj : place st c - 1 = j at hj ⊢
  generalize hS : st.vals.reverse = S
  have hSl : S.length = st.vals.length := by rw [← hS]; simp
  have htl : (S.take d).length = d := by rw [List.length_take]; omega
  have hdl : (S.drop d).length = st.vals.length - d := by rw [List.length_drop]; omega
  unfold rotIx
  by_cases h1 : k < d
  · rw [List.getElem?_append_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), List.getElem?_take, ite_eq_left h1]
  rw [List.getElem?_append_right (by omega), htl]
  rcases hj with rfl | hj
  · rw [ParSpec.fr_zero, List.getElem?_drop, show d + (k - d) = k by omega]
    split
    · congr 1
    · rw [ite_eq_right (by omega)]
  rw [fr_get (by omega)]
  by_cases h2 : k = d
  · rw [ite_eq_left (by omega), ite_eq_left h2, List.getElem?_drop]
  rw [ite_eq_right (by omega), ite_eq_right h2]
  by_cases h3 : k ≤ d + j
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), List.getElem?_drop]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem?_drop]; congr 1; omega

theorem rotIx_lt {b j k n : Nat} (h : b + j < n) (hk : k < n) : rotIx b j k < n := by unfold rotIx; split <;> (try split) <;> omega
theorem rotIx_inj {b j k1 k2 : Nat} (h : rotIx b j k1 = rotIx b j k2) : k1 = k2 := by unfold rotIx at h; (repeat' split at h) <;> omega

/-- the arena under a permutation of the operand stack -/
theorem arena_rot {h h' : Buf} {arena vals vals' : List RN} (r : ArenaRep h arena vals) {b j : Nat} (hbj : b + j < vals.length)
    (el : ∀ i : UInt64, (i.toNat < 12352 + b ∨ 12352 + b + j < i.toNat) → bget h' i = bget h i)
    (eo : ∀ k, k < 4096 → opAt h' k = opAt h (rotIx b j k)) (hl : vals'.length = vals.length)
    (hv : ∀ k, vals'.reverse[k]? = vals.reverse[rotIx b j k]?) : ArenaRep h' arena vals' := by
  obtain ⟨I, rI⟩ := r.exI
  have hI := rI.recs; have hR := rI.ops; have hD := rI.opsInj; have hX := rI.opsSep; have ral := rI.arenaLe; have rvl := rI.valsLe
  have ea : ArenaAgree h h' := fun i a b => el i (by omega)
  have es : ShTabAgree h h' := fun i a b => el i (by omega)
  have lo : ∀ i : UInt64, i.toNat < 12352 → bget h' i = bget h i := fun i a => el i (by omega)
  refine ArenaRepI.rep (I := I) {
    nArena := by rw [lo 9 (by decide)]; exact rI.nArena, arenaLe := ral, nVals := by rw [lo 8 (by decide), hl]; exact rI.nVals, valsLe := by omega,
    recs := fun u hu => ?_, ops := fun k hk => ?_, opsInj := fun k1 k2 h1 h2 e => ?_, opsSep := fun k1 k2 h1 h2 h12 => ?_ }
  · obtain ⟨a, b, c⟩ := hI u hu
    exact ⟨rnRep_frameA a ea es (fun v hv => by have := c v hv; omega), b, c⟩
  · rw [hl] at hk ⊢
    have h1 : vals.length - 1 - k < vals.length := by omega
    have h2 := rotIx_lt hbj h1
    obtain ⟨q1, q2, q3⟩ := hR (vals.length - 1 - rotIx b j (vals.length - 1 - k)) (by omega)
    have e : vals.length - 1 - (vals.length - 1 - rotIx b j (vals.length - 1 - k)) = rotIx b j (vals.length - 1 - k) := by omega
    simp only [e] at q1 q2 q3
    have ek := eo (vals.length - 1 - k) (by omega)
    have hv1 : vals'[k]'(by omega) = vals[vals.length - 1 - rotIx b j (vals.length - 1 - k)]'(by omega) := by
      have := hv (vals.length - 1 - k)
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse h2, hl, show vals.length - 1 - (vals.length - 1 - k) = k by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      simpa using this
    simp only [ek]
    exact ⟨q1, by rw [q2, hv1], q3⟩
  · rw [hl] at h1 h2
    rw [eo k1 (by omega), eo k2 (by omega)] at e
    exact rotIx_inj (hD _ _ (rotIx_lt hbj h1) (rotIx_lt hbj h2) e)
  · rw [hl] at h1 h2
    rw [eo k1 (by omega), eo k2 (by omega)]
    exact hX _ _ (rotIx_lt hbj h1) (rotIx_lt hbj h2) (fun e => h12 (rotIx_inj e))

/-- the callee's counter place as the code reads it -/
theorem place_word {g ts : Buf} {st : St} {fs : List Frame} {c : Callee} (R : Rep g ts st fs) (hD : inDefF fs = true) (hc : calleeOK st c) :
    (if calleeW c < d2 then bget g (d7 + 8 * calleeW c + 4) else 0).toNat = place st c := by
  have rD : DefsRep g st true := hD ▸ R.defs
  cases c with
  | df j =>
    have hjl : j < (rows st).length := hc
    have hd : (rows st)[j]? = some (rows st)[j] := List.getElem?_eq_getElem hjl
    obtain ⟨hj512, rrow⟩ := row_rep rD hd
    have a512 : j.toUInt64 < d2 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    simp only [calleeW, a512, ite_true, place, hd, Option.map_some, Option.getD_some]
    exact rrow.loop
  | pr p =>
    have hp : p < 2 ^ 32 := hc
    have a512 : ¬ (ly%cap + p).toUInt64 < d2 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    simp only [calleeW, a512, ite_false, place]; rfl

/-! ## task 45: `mkCallN c d` (v121) -/
theorem h_mkCallN {h ts : Buf} {st : St} {c : Callee} {d : Nat} {fs : List Frame} (r : Rep h ts st (.mkCallN c d :: fs)) (hD : inDefF fs = true)
    (hd : d ≤ st.vals.length) (hc : calleeOK st c) (hpl : place st c ≤ st.vals.length - d) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF (.mkCallN c d) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ⟨ea, eb⟩, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  simp only [Frame.code] at E
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E eb
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn, hl, har⟩ := rep_bounds R1
  have e8 : (bget g 8).toNat = st.vals.length := R1.arena.nVals
  have vle := R1.arena.valsLe
  have en : (bget g 8 - b).toNat = st.vals.length - d := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  have ek := place_word R1 hD hc
  rw [← ea] at ek
  have hb : b = d.toUInt64 := by apply UInt64.toNat_inj.mp; rw [eb]; simp; omega
  -- the two pushes over the heap with the arguments in their new order
  have fin : ∀ H : Buf, step h = v1 (v1 H 48 a (bget g 8 - b)) 47 a (bget g 8 - b) → Rep H ts { st with vals := callVals st c d } fs →
      ¬(2 ≤ place st c ∧ ((st.vals.take (st.vals.length - d)).reverse[place st c - 1]?.map RN.isCnt).getD false = false) →
      ∃ fr st', stepF (.mkCallN c d) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
    intro H ev RH hno
    rw [ev] at hs ⊢
    have R2 := rep_push (.mkCall c (st.vals.length - d)) a (bget g 8 - b) RH (by simp [inDefF, Frame.isDefs]) ⟨ea, en⟩ (fun z => hs (v1_zero _ _ _ _ z))
    have R3 := rep_push (.argCheck c (st.vals.length - d)) a (bget g 8 - b) R2 rfl ⟨ea, en⟩ hs
    refine ⟨[.argCheck c (st.vals.length - d), .mkCall c (st.vals.length - d)], _, ?_, R3⟩
    rw [mkCallN_eq, ite_eq_right hno]
  have ev0 : step h = v121 g a b := by rw [E]; simp [v96]
  unfold v121 at ev0
  simp only at ev0
  generalize hk : (if a < d2 then bget g (d7 + 8 * a + 4) else 0) = k at ek ev0
  by_cases h2 : k < 2
  · have hp2 : place st c < 2 := by rw [← ek]; exact UInt64.lt_iff_toNat_lt.mp h2
    rw [ite_eq_left h2] at ev0
    refine fin g ev0 ?_ (by omega)
    have : callVals st c d = st.vals := by
      unfold callVals
      rw [show place st c - 1 = 0 by omega, ParSpec.fr_zero, List.reverse_reverse, List.take_append_drop]
    rw [this]; exact R1
  · have hp2 : 2 ≤ place st c := by rw [← ek]; have := fun e => h2 (UInt64.lt_iff_toNat_lt.mpr e); simp at this; omega
    rw [ite_eq_right h2] at ev0
    generalize hj : place st c - 1 = j at *
    have hjl : d + j < st.vals.length := by omega
    have ek1 : k - 1 = j.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), ek]; simp; omega
    -- the counter's argument
    have eK : (st.vals.length - 1 - (d + j) + 1).toUInt64.toNat = (st.vals.length - 1 - (d + j)) + 1 := by simp; omega
    obtain ⟨t, A, B, sh, p, ks, hv, f0, f1, -, ht, hA, hu, hcell⟩ := operand_fld R1.arena (k := st.vals.length - 1 - (d + j)) (by omega) eK
    have ecell : d3 + b + k - 1 = d3 + bget g 8 - (st.vals.length - 1 - (d + j) + 1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [hcell, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [U64.toNat_add _ _ (by rw [U64.toNat_add _ _ (by simp [d3v]; omega)]; simp [d3v]; omega), U64.toNat_add _ _ (by simp [d3v]; omega)]; simp; omega)),
        U64.toNat_add _ _ (by rw [U64.toNat_add _ _ (by simp [d3v]; omega)]; simp [d3v]; omega), U64.toNat_add _ _ (by simp [d3v]; omega)]
      simp [d3v]; omega
    rw [ecell] at ev0
    generalize bget g (d3 + bget g 8 - (st.vals.length - 1 - (d + j) + 1).toUInt64) = q at ev0 f0 f1
    have hS : (st.vals.take (st.vals.length - d)).reverse[j]? = some (RN.mk t A B sh p ks) := by
      rw [List.getElem?_reverse (by rw [List.length_take]; omega), List.getElem?_take, List.length_take, ite_eq_left (by omega), ← hv]
      congr 1; omega
    have hx : v215 g (d5 + 8 * q) = 1 ↔ (RN.mk t A B sh p ks).isCnt = true := by
      have g0 : bget g (d5 + 8 * q) = t.toUInt64 := by have := f0; simpa [fld] using this
      have g1 : bget g (d5 + 8 * q + 1) = A.toUInt64 := f1
      have t1 : (t.toUInt64 = 1) ↔ t = 1 := by rw [← UInt64.toNat_inj]; simp; omega
      have t9 : (t.toUInt64 = 9) ↔ t = 9 := by rw [← UInt64.toNat_inj]; simp; omega
      unfold v215
      rw [g0, g1]
      simp only [beq_iff_eq, t1, t9, RN.isCnt, RN.tag, RN.a, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      by_cases a1 : t = 1
      · simp [a1]
      by_cases a9 : t = 9
      · have A1 : (A.toUInt64 = 1) ↔ A = 1 := by have := hA (by omega) (by omega); rw [← UInt64.toNat_inj]; simp; omega
        simp only [a1, a9, ite_true, ite_false, true_and, A1, show ¬ (9 : Nat) = 1 by omega, false_or]
        by_cases q1 : A = 1 <;> simp [q1]
      · simp [a1, a9]
    by_cases hc1 : (RN.mk t A B sh p ks).isCnt = true
    · rw [ite_eq_left (by simpa using hx.mpr hc1), ek1, hb] at ev0
      obtain ⟨w1, w2, w3⟩ := v206_spec j 16777216 g d (by omega) (by omega) (by omega)
      have hnj : ¬(2 ≤ place st c ∧ ((st.vals.take (st.vals.length - d)).reverse[j]?.map RN.isCnt).getD false = false) := by
        rw [hS]; simp [hc1]
      refine fin (v206 16777216 g d.toUInt64 j.toUInt64) (by rw [hb]; exact ev0) ?_ hnj
      refine R1.frame (K := fun i => i.toNat < 12352 + d ∨ 12352 + d + j < i.toNat) (fun i hi => w1 i hi) w2 (arena := .inr ?_)
        (tasks := .inr ?_)
      · exact arena_rot R1.arena hjl w1 w3 (by simp only [callVals, List.length_append, List.length_reverse, ParSpec.fr_length, List.length_take, List.length_drop]; omega)
          (fun k => by have := callVals_get (c := c) hd (by rw [hj]; omega) k; rw [hj] at this; exact this)
      · have lo : ∀ i : UInt64, i.toNat < 12352 → bget (v206 16777216 g d.toUInt64 j.toUInt64) i = bget g i := fun i a => w1 i (by omega)
        have hi : ∀ i : UInt64, 16448 ≤ i.toNat → bget (v206 16777216 g d.toUInt64 j.toUInt64) i = bget g i := fun i a => w1 i (by omega)
        have rl := R1.tasks.2.1
        exact tasks_frame R1.tasks (lo 5 (by decide)) (fun i a b => lo i (by omega)) ⟨lo 7 (by decide), fun i a => hi i (by omega)⟩ hn (fun i a b => hi i (by omega))
          (fun i a b => hi i (by omega)) har
    · have hc0 : ¬ (v215 g (d5 + 8 * q) == 1) = true := by simpa using fun e => hc1 (hx.mp e)
      rw [ite_eq_right hc0] at ev0
      rw [ev0] at hs
      exact absurd (v1_zero _ _ _ _ (v1_zero _ _ _ _ (bget_bset_zero g))) hs

end ParInv
