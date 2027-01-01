/- Nano/Parser/ParInvArg: Layer-3 handlers for task 47 `argCheck c k` (v122) and task 48 `mkCall c n` (v123, on C's `rep_v5`), box G.
`rep_scratch`: `Rep` does not read the scratch cells 21 / 31.  `v122_eq`: the handler as one expression. -/
import Nano.Parser.ParInvCall
import Nano.Parser.ParInvPrim
import Nano.Parser.ParInvBuild
import Nano.Parser.ParInvNode
namespace ParInv
open C BufL ParSpec ParRun

/-- `Rep` ignores the scratch cells 21 and 31 -/
theorem rep_scratch {h h' ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs)
    (e : ∀ i : UInt64, i.toNat ≠ 21 → i.toNat ≠ 31 → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) : Rep h' ts st fs :=
  r.frame (K := fun i => (i.toNat ≠ 21) ∧ (i.toNat ≠ 31)) (fun i ⟨a, b⟩ => e i a b) ed

theorem bb31 (g : Buf) (hl : 31 < g.length) (v : UInt64) : bget (bset g 31 v) 31 = v := bget_bset_same _ _ _ hl
theorem bb31' (g : Buf) (hl : 31 < g.length) (u v : UInt64) : bget (bset (bset g 31 u) 31 v) 31 = v :=
  bget_bset_same _ _ _ (by rw [length_bset]; exact hl)

/-- the callee's arity word (v15) -/
def arAr (g : Buf) (a : UInt64) : UInt64 := if a < d2 then bget g (d7 + 8 * a + 6) else v91 (a - d2)
/-- the parameter code of the operand `b` below the top (v14 after v15) -/
def arW (g : Buf) (a b : UInt64) : UInt64 :=
  if a < d2 then bget (bset g 31 (arAr g a)) (d6 + (bget (bset g 31 (arAr g a)) (d7 + 8 * a + 5)) + (arAr g a - b))
  else v90 (a - d2) (arAr g a - b)
/-- the heap after the two scratch writes -/
def arG (g : Buf) (a b : UInt64) : Buf := bset (bset g 31 (arAr g a)) 31 (arW g a b)

/-- task 47 as one expression -/
theorem v122_eq (g : Buf) (a b : UInt64) (hb : b ≠ 0) (hl : 31 < g.length) :
    v122 g a b =
      if v216 (bget g ((d5 + 8 * (bget g (d3 + (bget g 8) - b))) + 3)) (arW g a b) == arW g a b + 1 then v1 (arG g a b) 47 a (b - 1) else bset (arG g a b) 0 0 := by
  unfold v122 v15 v14 arG arW arAr
  simp only [beq_iff_eq, hb, ite_false, bb31 g hl, bb31' g hl]

theorem arG_get (g : Buf) (a b i : UInt64) (hi : i.toNat ≠ 31) : bget (arG g a b) i = bget g i := by
  unfold arG; rw [bget_bset_other _ _ _ _ (by simpa using Ne.symm hi), bget_bset_other _ _ _ _ (by simpa using Ne.symm hi)]

theorem arG_len (g : Buf) (a b : UInt64) : (arG g a b).length = g.length := by simp [arG, length_bset]

theorem arG_drop (g : Buf) (a b : UInt64) : (arG g a b).drop ly%hsh = g.drop ly%hsh := by
  unfold arG; rw [drop_bset0 _ _ _ (by decide), drop_bset0 _ _ _ (by decide)]

/-- the row of a callee: a finished def or the current one -/
theorem row_rep {g : Buf} {st : St} {j : Nat} {d : DefR} (rD : DefsRep g st true) (hj : (rows st)[j]? = some d) :
    j < ly%cap ∧ RowRep g j d := by
  have hlen := rD.defsLe; have hrows := rD.row; have hcur := rD.curRow
  simp only [rows] at hj
  by_cases hlt : j < st.defs.length
  · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hj
    cases hj; exact ⟨by omega, (hrows j hlt).1⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    have hq : j - st.defs.length = 0 := by
      cases hq : j - st.defs.length with
      | zero => rfl
      | succ q => rw [hq] at hj; simp at hj
    have : j = st.defs.length := by omega
    subst this
    simp at hj; subst hj
    exact ⟨(ite_eq_left rfl ▸ hcur).2, (ite_eq_left rfl ▸ hcur).1.1⟩

theorem u_sub {x b : UInt64} {n m : Nat} (hx : x.toNat = n) (hb : b.toNat = m) (hm : m ≤ n) : x - b = (n - m).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hx, hb]
  have := x.toNat_lt
  simp; omega

/-- the callee word is a row of the table / a small prim id (from Layer 2's `WF`) -/
def calleeOK (st : St) : Callee → Prop
  | .df j => j < (rows st).length
  | .pr p => p < 2 ^ 32

/-- the parameter code the check reads is the code of Layer 2's `parCode` -/
theorem arW_code {g ts : Buf} {st : St} {fs : List Frame} {c : Callee} {k : Nat} {a b : UInt64} (R : Rep g ts st fs)
    (hD : inDefF fs = true) (ea : a = calleeW c) (eb : b.toNat = k + 1) (hka : k + 1 ≤ arity st c)
    (hc : calleeOK st c) :
    ∃ wS, parCode st c (arity st c - (k + 1)) = some wS ∧ ShapeCode g (arW g a b) wS := by
  have rD : DefsRep g st true := hD ▸ R.defs
  cases c with
  | df j =>
    have hjl : j < (rows st).length := hc
    obtain ⟨d, hd⟩ : ∃ d, (rows st)[j]? = some d := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨hj512, rrow⟩ := row_rep rD hd
    have rcnt := rrow.nparams; have rbnd := rrow.pfit; have rpar := rrow.params
    have har : arity st (.df j) = d.params.length := by simp [arity, hd]
    rw [har] at hka ⊢
    subst ea
    have a512 : j.toUInt64 < d2 := by
      rw [UInt64.lt_iff_toNat_lt]; simp; omega
    have c5 := defCell j hj512 5 (by decide)
    have ei := u_sub rcnt eb hka
    have hi : d.params.length - (k + 1) < d.params.length := by omega
    have cp := parCell (bget g (d7 + 8 * j.toUInt64 + 5)) (d.params.length - (k + 1)) (by omega)
    refine ⟨d.params[d.params.length - (k + 1)], by simp [parCode, hd], ?_⟩
    unfold arW arAr
    simp only [calleeW, a512, ite_true]
    rw [ei, bget_bset_other _ _ (d7 + 8 * j.toUInt64 + 5) _ (by rw [c5]; simp; omega), bget_bset_other _ _ _ _ (by rw [cp]; simp; omega)]
    exact rpar _ hi
  | pr p =>
    have hp : p < 2 ^ 32 := hc
    subst ea
    have a512 : ¬ (ly%cap + p).toUInt64 < d2 := by
      rw [UInt64.lt_iff_toNat_lt]; simp; omega
    have ep : (ly%cap + p).toUInt64 - d2 = p.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp; omega
    have har : arity st (.pr p) = primAr p := rfl
    rw [har] at hka ⊢
    have hA : primAr p ≤ 3 := by unfold primAr; split <;> (try split) <;> (try split) <;> omega
    have ei : v91 p.toUInt64 - b = (primAr p - (k + 1)).toUInt64 :=
      u_sub (by rw [v91_eq (by omega)]; simp; omega) eb hka
    refine ⟨primPar p (primAr p - (k + 1)), rfl, ?_⟩
    unfold arW arAr
    simp only [calleeW, a512, ite_false, ep, ei]
    exact v90_code g (by omega) (by omega)

/-- the record of operand `k` (0 = top), addressed as the machine does (`h[8] − (k+1)`) -/
theorem operand_fld {g : Buf} {arena vals : List RN} (rA : ArenaRep g arena vals) {k : Nat} (hk : k < vals.length) {b : UInt64}
    (eb : b.toNat = k + 1) :
    ∃ t A B sh p ks, vals[k]? = some (RN.mk t A B sh p ks) ∧ fld g (bget g (d3 + bget g 8 - b)) 0 = t.toUInt64 ∧
      fld g (bget g (d3 + bget g 8 - b)) 1 = A.toUInt64 ∧ ShOpt g (fld g (bget g (d3 + bget g 8 - b)) 3) sh ∧ t < 2 ^ 64 ∧ (t ≠ 2 → t ≠ 5 → A < 2 ^ 64) ∧
      (bget g (d3 + bget g 8 - b)).toNat < 16384 ∧ (d3 + bget g 8 - b).toNat = 12352 + (vals.length - 1 - k) := by
  obtain ⟨I, rI⟩ := rA.exI
  have h9 := rI.nArena; have hal := rI.arenaLe; have h8 := rI.nVals; have hvl := rI.valsLe; have hI := rI.recs; have hR := rI.ops
  obtain ⟨hr, earr, _⟩ := hR k hk
  have ecell : d3 + bget g 8 - b = d3 + (vals.length - 1 - k).toUInt64 := by
    apply UInt64.toNat_inj.mp
    have e1 : (d3 + bget g 8).toNat = 12352 + vals.length := by rw [U64.toNat_add _ _ (by simp [d3v]; omega)]; simp [d3v]; omega
    rw [d3k _ (by omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1, eb]; omega
  have eop : bget g (d3 + bget g 8 - b) = opAt g (vals.length - 1 - k) := by rw [ecell]; rfl
  rw [eop, ecell]
  have rn := (hI _ hr).1
  have ex : (opAt g (vals.length - 1 - k)).toNat.toUInt64 = opAt g (vals.length - 1 - k) := by simp
  rw [earr, ex] at rn
  rw [List.getElem?_eq_getElem hk]
  cases hv : vals[k] with
  | mk t A B sh p ks =>
    rw [hv] at rn
    generalize I (opAt g (vals.length - 1 - k)).toNat = ids at rn
    cases rn with
    | mk f0 f1 _ fsh _ _ ht hAB _ =>
      exact ⟨t, A, B, sh, p, ks, rfl, f0, f1, fsh, ht, fun x y => (hAB x y).1, by omega, d3k _ (by omega)⟩

/-- the record of operand `k` -/
theorem operand_rn {g : Buf} {arena vals : List RN} (rA : ArenaRep g arena vals) {k : Nat} (hk : k < vals.length) {b : UInt64}
    (eb : b.toNat = k + 1) : ∃ ids, RNRep g (bget g (d3 + bget g 8 - b)) (vals[k]'hk) ids ∧ ids.length ≤ 16384 := by
  obtain ⟨I, rI⟩ := rA.exI
  have hal := rI.arenaLe; have h8 := rI.nVals; have hvl := rI.valsLe
  obtain ⟨hr, earr, _⟩ := rI.ops k hk
  have ecell : d3 + bget g 8 - b = d3 + (vals.length - 1 - k).toUInt64 := by
    apply UInt64.toNat_inj.mp
    have e1 : (d3 + bget g 8).toNat = 12352 + vals.length := by rw [U64.toNat_add _ _ (by simp [d3v]; omega)]; simp [d3v]; omega
    rw [d3k _ (by omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1, eb]; omega
  have eop : bget g (d3 + bget g 8 - b) = opAt g (vals.length - 1 - k) := by rw [ecell]; rfl
  obtain ⟨rn, nd, lt⟩ := rI.recs _ hr
  have ex : (opAt g (vals.length - 1 - k)).toNat.toUInt64 = opAt g (vals.length - 1 - k) := by simp
  rw [earr, ex] at rn
  rw [eop]
  exact ⟨_, rn, ids_len nd fun x hx => by have := lt x hx; omega⟩

theorem u_one {t : Nat} (ht : t < 2 ^ 64) {c : Nat} (hc : c < 2 ^ 64) (e : t.toUInt64 = c.toUInt64) : t = c := by
  have := congrArg UInt64.toNat e
  simpa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hc] using this

/-! ## task 47: `argCheck c k` (v122) -/
theorem h_argCheck {h ts : Buf} {st : St} {c : Callee} {k : Nat} {fs : List Frame} (r : Rep h ts st (.argCheck c k :: fs))
    (hD : inDefF fs = true) (hk : k ≤ st.vals.length) (hka : k ≤ arity st c)
    (hc : calleeOK st c) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF (.argCheck c k) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ⟨ea, eb⟩, R1⟩ := rep_pop r rfl
  simp only [Frame.code] at E
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E eb
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  match k with
  | 0 =>
    have b0 : b = 0 := UInt64.toNat_inj.mp eb
    subst b0
    have ev : step h = g := by rw [E]; simp [v96, v122]
    rw [ev]
    exact ⟨[], st, argCheck_zero c st, R1⟩
  | k + 1 =>
    have bne : b ≠ 0 := fun z => by subst z; simp at eb
    obtain ⟨hn, hl, har⟩ := rep_bounds R1
    have eb1 : (b - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    obtain ⟨t, A, B, sh, p, ks, hv, -, -, fsh, -, -, -, -⟩ := operand_fld R1.arena (k := k) (by omega) eb
    obtain ⟨wS, hpc, hw⟩ := arW_code R1 hD ea eb hka hc
    have ev : step h = v122 g a b := by rw [E]; simp [v96]
    rw [ev, v122_eq g a b bne (by omega)] at hs ⊢
    simp only [beq_iff_eq] at hs ⊢
    by_cases c1 : v216 (bget g (d5 + 8 * bget g (d3 + bget g 8 - b) + 3)) (arW g a b) = arW g a b + 1
    · rw [ite_eq_left c1] at hs ⊢
      have R2 : Rep (arG g a b) ts st fs := rep_scratch R1 (fun i _ h31 => arG_get g a b i h31) (arG_drop g a b)
      have R3 := rep_push (.argCheck c k) a (b - 1) R2 rfl ⟨ea, eb1⟩ hs
      refine ⟨[.argCheck c k], st, ?_, R3⟩
      simp only [stepF, hv, hpc, RN.sh]
      exact ite_eq_left (v216_fits (sb := some wS) fsh hw c1)
    · rw [ite_eq_right c1] at hs
      exact absurd (stat0 _ (by rw [arG_len]; omega)) hs

/-! ## task 48: `mkCall c n` (v123) -/
theorem v300_eq (g : Buf) (p b : UInt64) :
    v300 g p b = if p - 1 < 3 then (if inpC g (bget g (d3 + bget g 8 - b)) = 1 then 0 else 1) else 0 := by
  unfold v300 inpC
  simp only [beq_iff_eq, show k0 = 0 from rfl, show k1 = 1 from rfl]
  by_cases h1 : p - 1 < 3
  · simp only [h1, ite_true]
    have f0 : bget g (d5 + 8 * bget g (d3 + bget g 8 - b) + 0) = bget g (d5 + 8 * bget g (d3 + bget g 8 - b)) := by simp
    rw [f0]
    by_cases h2 : bget g (d5 + 8 * bget g (d3 + bget g 8 - b)) = 2
    · by_cases h3 : bget g (d5 + 8 * bget g (d3 + bget g 8 - b) + 2) = 0 <;> simp [h2, h3]
    · simp [h2]
  · simp [h1]

/-- `v301` is `bltNode` -/
theorem rep_v301 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat)) {p n : Nat}
    (hp : p < 2 ^ 64) (hn : n ≤ 4096) (hs : bget (v301 h p.toUInt64 n.toUInt64) 0 ≠ 0) :
    ∃ st', bltNode st p n = some st' ∧ Rep (v301 h p.toUInt64 n.toUInt64) ts st' fs := by
  have e2 : (p.toUInt64 = 2) ↔ p = 2 := toU_lit hp (c := 2) (by decide)
  have e1 : (p.toUInt64 = 1) ↔ p = 1 := toU_lit hp (c := 1) (by decide)
  unfold v301 at hs ⊢
  unfold bltNode
  simp only [beq_iff_eq, e1, e2] at hs ⊢
  by_cases h2 : p = 2
  · simp only [h2, ite_true] at hs ⊢
    have s3 := fun z => hs (v5_stat _ _ _ _ _ _ _ z)
    have s2 := fun z => s3 (v5_stat _ _ _ _ _ _ _ z)
    have s1 := fun z => s2 (v5_stat _ _ _ _ _ _ _ z)
    obtain ⟨a1, m1, r1⟩ := rep_v5 r hnf n 9 7 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) hn s1
    obtain ⟨a2, m2, r2⟩ := rep_v5 r1 hnf 0 1 255 0 none false 0 rfl (by decide) (by decide) (by decide) (by decide) s2
    obtain ⟨a3, m3, r3⟩ := rep_v5 r2 hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) s3
    obtain ⟨a4, m4, r4⟩ := rep_v5 r3 hnf 2 3 4 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) hs
    exact ⟨a4, by rw [m1]; simp only [Option.bind_some]; rw [m2]; simp only [Option.bind_some]; rw [m3]; exact m4, r4⟩
  · simp only [h2, ite_false] at hs ⊢
    by_cases h1 : p = 1
    · simp only [h1, ite_true] at hs ⊢
      have s2 := fun z => hs (v5_stat _ _ _ _ _ _ _ z)
      have s1 := fun z => s2 (v5_stat _ _ _ _ _ _ _ z)
      obtain ⟨a1, m1, r1⟩ := rep_v5 r hnf n 9 6 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) hn s1
      obtain ⟨a2, m2, r2⟩ := rep_v5 r1 hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) s2
      obtain ⟨a3, m3, r3⟩ := rep_v5 r2 hnf 1 6 1 0 (some .nt) false 4 ShapeCode.nt (by decide) (by decide) (by decide) (by decide) hs
      exact ⟨a3, by rw [m1]; simp only [Option.bind_some]; rw [m2]; exact m3, r3⟩
    · simp only [h1, ite_false] at hs ⊢
      have s1 := fun z => hs (v5_stat _ _ _ _ _ _ _ z)
      obtain ⟨a1, m1, r1⟩ := rep_v5 r hnf n 9 6 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) hn s1
      obtain ⟨a2, m2, r2⟩ := rep_v5 r1 hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) hs
      exact ⟨a2, by rw [m1]; simp only [Option.bind_some]; rw [m2]; rfl, r2⟩

/-- `v223` is `markNode` -/
theorem rep_v223 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat)) {p n : Nat}
    (hp : p < 2 ^ 64) (hn : n ≤ 4096) (hvn : n ≤ st.vals.length) (hs : bget (v223 h p.toUInt64 n.toUInt64) 0 ≠ 0) :
    ∃ st', markNode st p n = some st' ∧ Rep (v223 h p.toUInt64 n.toUInt64) ts st' fs := by
  have e12 : (p.toUInt64 = 12) ↔ p = 12 := toU_lit hp (c := 12) (by decide)
  have e11 : (p.toUInt64 = 11) ↔ p = 11 := toU_lit hp (c := 11) (by decide)
  have en : (n.toUInt64 = 1) ↔ n = 1 := toU_lit (by omega) (c := 1) (by decide)
  obtain ⟨_, hl, _⟩ := rep_bounds r
  unfold v223 at hs ⊢
  simp only [beq_iff_eq, e11, e12, en] at hs ⊢
  by_cases c : (if n = 1 then bget h (d5 + 8 * bget h (d3 + bget h 8 - 1) + 3) else 0) = (if p = 12 then 16384 else 1 : UInt64)
  · rw [ite_eq_left c] at hs ⊢
    have n1 : n = 1 := by
      by_cases n1 : n = 1; exact n1
      rw [ite_eq_right n1] at c; split at c <;> exact absurd c (by decide)
    rw [ite_eq_left n1] at c
    have rA := r.arena
    have o0 := opCell rA.nVals rA.valsLe 0 (by omega)
    simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl] at o0
    obtain ⟨_, rx⟩ := val_rep rA 0 (by omega)
    have fx : ShOpt h (bget h (d5 + 8 * opAt h (st.vals.length - 1 - 0) + 3)) (st.vals[0]'(by omega)).sh := rx.fields.2.2.2.1
    rw [← o0, c] at fx
    have hsh : (st.vals[0]'(by omega)).sh = some (markIn p) := by
      unfold markIn
      by_cases q : p = 12
      · simp only [q, ite_true] at fx ⊢; exact ShOpt.det' fx (o' := some .b8) .b8
      · simp only [q, ite_false] at fx ⊢; exact ShOpt.det' fx (o' := some .uw) .uw
    have hm : n = 1 ∧ (st.vals.head?.any fun v => v.sh == some (markIn p)) = true := by
      refine ⟨n1, ?_⟩
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.any_some, hsh]; simp
    unfold markNode
    rw [ite_eq_left hm]
    have s2 := v5_ne hs
    obtain ⟨s1, e1, r1⟩ : ∃ s1, (if p = 11 then andNode st 255 else (mkNode st 6 1 0 (some .uw) false 1).bind fun st => mkNode st 6 1 0 (some .uw) false 1) = some s1 ∧
        Rep (if p = 11 then v221 h 255 else v5 (v5 h 6 1 0 1 0 1) 6 1 0 1 0 1) ts s1 fs := by
      by_cases q : p = 11
      · simp only [q, ite_true] at s2 ⊢; exact rep_v221 r hnf (k := 255) (by decide) s2
      · simp only [q, ite_false] at s2 ⊢
        have s3 := v5_ne s2
        obtain ⟨a1, m1, r1⟩ := rep_v5 r hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) s3
        obtain ⟨a2, m2, r2⟩ := rep_v5 r1 hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) s2
        exact ⟨a2, by rw [m1]; exact m2, r2⟩
    rw [e1]
    generalize (if p = 11 then v221 h 255 else v5 (v5 h 6 1 0 1 0 1) 6 1 0 1 0 1) = g at hs r1 ⊢
    by_cases q : p = 12
    · simp only [q, ite_true] at hs ⊢
      exact rep_v5 r1 hnf 1 6 1 0 (some .uw) false 1 ShapeCode.uw (by decide) (by decide) (by decide) (by decide) hs
    · simp only [q, ite_false] at hs ⊢
      exact rep_v5 r1 hnf 1 6 1 0 (some .b8) false 16384 ShapeCode.b8 (by decide) (by decide) (by decide) (by decide) hs
  · rw [ite_eq_right c] at hs; exact absurd (stat0 _ (by omega)) hs

theorem h_mkCall {h ts : Buf} {st : St} {c : Callee} {n : Nat} {fs : List Frame} (r : Rep h ts st (.mkCall c n :: fs))
    (hD : inDefF fs = true) (hnf : fs.all (fun f => !f.isFlat)) (hn : n ≤ 4096) (hc : calleeOK st c)
    (hvn : n ≤ st.vals.length) (hn1 : ∀ p, c = .pr p → p < 4 → 1 ≤ n) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF (.mkCall c n) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ⟨ea, eb⟩, R1⟩ := rep_pop r rfl
  simp only [Frame.code] at E
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E eb
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  have ebn : b = n.toUInt64 := by rw [← eb]; simp
  have rD : DefsRep g st true := hD ▸ R1.defs
  subst ea ebn
  cases c with
  | df j =>
    have hjl : j < (rows st).length := hc
    obtain ⟨d, hd⟩ : ∃ d, (rows st)[j]? = some d := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨hj512, rrow⟩ := row_rep rD hd
    have rres := rrow.res
    have a512 : j.toUInt64 < d2 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    have ev : step h = v5 g (8 : Nat).toUInt64 j.toUInt64 n.toUInt64 (bget g (d7 + 8 * j.toUInt64 + 3)) (b01 false) n.toUInt64 := by
      rw [E]; simp [v96, v123, calleeW, a512, b01]
    rw [ev] at hs ⊢
    obtain ⟨st', hm, R2⟩ := rep_v5 R1 hnf n 8 j n d.res false _ rres (by decide) (by omega) (by omega) hn hs
    exact ⟨[], st', by simp [stepF, hd, hm], R2⟩
  | pr p =>
    have hp : p < 2 ^ 32 := hc
    have a512 : ¬ (ly%cap + p).toUInt64 < d2 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    have ep : (ly%cap + p).toUInt64 - d2 = p.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp; omega
    have ev0 : step h = if v300 g p.toUInt64 n.toUInt64 == 1 then v301 g p.toUInt64 n.toUInt64 else if 9 < p then v223 g p.toUInt64 n.toUInt64 else
        v5 g (9 : Nat).toUInt64 p.toUInt64 (0 : Nat).toUInt64 (v92 p.toUInt64) (b01 false) n.toUInt64 := by
      have e0 : (ly%cap + p).toUInt64 = ly%cap + UInt64.ofNat p := by simp
      have a512' : ¬ (ly%cap + UInt64.ofNat p < (ly%cap : UInt64)) := by rw [e0, d2v] at a512; exact a512
      have ep' : ly%cap + UInt64.ofNat p - ly%cap = UInt64.ofNat p := by rw [e0, d2v] at ep; exact ep
      have h9 : ((2057 : UInt64) < ly%cap + UInt64.ofNat p) = (9 < p) := by
        rw [← e0, UInt64.lt_iff_toNat_lt]; simp; omega
      rw [E]; simp only [v96, v123, calleeW, d2v]; simp [a512', ep', b01, h9]
    have hb : (v300 g p.toUInt64 n.toUInt64 == 1) = true ↔
        ((p = 1 ∨ p = 2 ∨ p = 3) ∧ ((st.vals.take n).reverse.head?.any fun v => !v.isInp) = true) := by
      have h3 : (p.toUInt64 - 1 < 3) ↔ (p = 1 ∨ p = 2 ∨ p = 3) := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]; simp; omega
      rw [v300_eq]
      by_cases hp3 : p = 1 ∨ p = 2 ∨ p = 3
      · have n1 := hn1 p rfl (by omega)
        rw [ite_eq_left (h3.mpr hp3)]
        obtain ⟨ids, rn, _⟩ := operand_rn R1.arena (k := n - 1) (b := n.toUInt64) (by omega) (by simp; omega)
        have hh : (st.vals.take n).reverse.head? = some (st.vals[n - 1]'(by omega)) := by
          rw [List.head?_reverse, List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hvn, List.getElem?_take]
          rw [ite_eq_left (by omega)]; exact List.getElem?_eq_getElem _
        rw [hh, inpC_isInp isInpW rn]
        cases hz : (st.vals[n - 1]'(by omega)).isInp <;> simp [hp3, hz]
      · rw [ite_eq_right (fun e => hp3 (h3.mp e))]; simp [hp3]
    by_cases hbl : (v300 g p.toUInt64 n.toUInt64 == 1) = true
    · rw [ev0, ite_eq_left hbl] at hs ⊢
      obtain ⟨st', hm, R2⟩ := rep_v301 R1 hnf (by omega) hn hs
      exact ⟨[], st', by simp only [stepF, ite_eq_left (hb.mp hbl), hm]; rfl, R2⟩
    have ev := ev0
    rw [ite_eq_right hbl] at ev
    by_cases h9 : 9 < p
    · rw [ite_eq_left h9] at ev; rw [ev] at hs ⊢
      obtain ⟨st', hm, R2⟩ := rep_v223 R1 hnf (by omega) hn hvn hs
      exact ⟨[], st', by simp only [stepF, ite_eq_right (fun e => hbl (hb.mpr e)), ite_eq_left h9, hm]; rfl, R2⟩
    rw [ite_eq_right h9] at ev
    rw [ev] at hs ⊢
    obtain ⟨st', hm, R2⟩ := rep_v5 R1 hnf n 9 p 0 (some (primRes p)) false _ (v92_code g (by omega)) (by decide) (by omega)
      (by decide) hn hs
    exact ⟨[], st', by simp only [stepF, ite_eq_right (fun e => hbl (hb.mpr e)), ite_eq_right h9, hm]; rfl, R2⟩

end ParInv
