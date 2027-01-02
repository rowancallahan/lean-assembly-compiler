/- Nano/Parser/ParInvBuild: Layer-3 node building at the level of `Rep` (box C).
* `v5_guards` : a `v5` that leaves the status nonzero passed its three capacity / depth guards;
* `tasks_arena_ext` / `rep_arena` : Rep after the operand stack and the arena changed (arena extended);
* `rep_v5` : B's `mkNode` is `v5` on `Rep` (no flatten frame pending: flatten frames read sibling chains);
* handlers: `h_mkBin` (task 5, v103), `h_binLoop` (task 2, v101). -/
import Nano.Parser.ParInvCall
namespace ParInv
open C BufL ParSpec ParRun

theorem v5_guards (h : Buf) (c a b w t n : UInt64) (hl : 0 < h.length) (hs : bget (v5 h c a b w t n) 0 ≠ 0) :
    bget h 9 < d13 ∧ n < bget h 8 + 1 ∧ bget h 8 - n < d4 := by
  unfold v5 at hs
  by_cases g1 : bget h 9 < d13
  · by_cases g2 : n < bget h 8 + 1
    · by_cases g3 : bget h 8 - n < d4
      · exact ⟨g1, g2, g3⟩
      · simp only [g1, g2, g3, ite_true, ite_false] at hs; exact absurd (stat0 _ hl) hs
    · simp only [g1, g2, ite_true, ite_false] at hs; exact absurd (stat0 _ hl) hs
  · simp only [g1, ite_false] at hs; exact absurd (stat0 _ hl) hs

/-- the frame arguments survive an arena extension (no flatten frames: those read sibling chains) -/
theorem tasks_arena_ext {h : Buf} {arena arena' : List RN} {fs : List Frame} (r : TasksRep h arena fs)
    (hp : ∃ l, arena' = arena ++ l) : TasksRep h arena' fs := by
  obtain ⟨l, rfl⟩ := hp
  obtain ⟨r5, rl, rk⟩ := r
  refine ⟨r5, rl, fun k hk => ⟨(rk k hk).1, ?_⟩⟩
  have := (rk k hk).2
  generalize fs[k] = f at this ⊢
  cases f <;> simp only [FrameArgs] at this ⊢
  all_goals first
    | exact this
    | (obtain ⟨ids, k1, kb⟩ := this
       exact ⟨ids, k1, fun v hv => by have := kb v hv; simp; omega⟩)
    | (obtain ⟨b1, ids, k1, kb⟩ := this
       exact ⟨b1, ids, k1, fun v hv => by have := kb v hv; simp; omega⟩)

/-- Rep when only h[5], the task records, h[8], h[9], the operand stack and the arena changed -/
theorem rep_arena {h h' ts : Buf} {st : St} {fs fs' : List Frame} {arena' vals' : List RN} (r : Rep h ts st fs)

    (e : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 8 → i.toNat ≠ 9 → (i.toNat < 64 ∨ 147520 ≤ i.toNat) → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) (hA : ArenaRep h' arena' vals') (hT : TasksRep h' arena' fs')
    (hd : inDefF fs' = inDefF fs) : Rep h' ts { st with vals := vals', arena := arena' } fs' :=
  r.frame (K := fun i => (i.toNat ≠ 5) ∧ (i.toNat ≠ 8) ∧ (i.toNat ≠ 9) ∧ ((i.toNat < 64) ∨ (147520 ≤ i.toNat)))
    (fun i ⟨a, b, c, d⟩ => e i a b c d) ed (arena := .inr hA) (tasks := .inr hT)

/-- frame arguments of non-flatten frames do not read the arena records -/
theorem frameArgs_frame_nf {h h' : Buf} {arena : List RN} (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32)
    (es : ShTabAgree h h') : ∀ (f : Frame), f.isFlat = false → ∀ (a b : UInt64), FrameArgs h arena f a b → FrameArgs h' arena f a b := by
  have hn' : (bget h 7).toNat < 2 ^ 40 := by omega
  intro f hf a b r
  cases f <;> simp only [FrameArgs, Frame.isFlat] at r hf ⊢
  all_goals first
    | exact r
    | exact ⟨nameAt_frame et hn' r.1, r.2⟩
    | exact nameAt_frame et hn' r
    | exact ShapeCode.frame r es
    | cases hf

theorem tasks_frame_nf {h h' : Buf} {arena : List RN} {fs : List Frame} (r : TasksRep h arena fs) (hnf : fs.all (fun f => !f.isFlat))
    (e5 : bget h' 5 = bget h 5) (er : ∀ i : UInt64, 64 ≤ i.toNat → i.toNat < 64 + 3 * fs.length → bget h' i = bget h i)
    (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') : TasksRep h' arena fs := by
  obtain ⟨r5, rl, rk⟩ := r
  refine ⟨by rw [e5]; exact r5, rl, fun k hk => ?_⟩
  have tk : taskAt h' (fs.length - 1 - k) = taskAt h (fs.length - 1 - k) :=
    taskAt_frame _ (fun c hc => er _ (by rw [taskCell _ (by omega) c hc]; omega) (by rw [taskCell _ (by omega) c hc]; omega))
  have nf : (fs[k]'hk).isFlat = false := by
    have := List.all_eq_true.mp hnf _ (List.getElem_mem hk); simpa using this
  simp only [tk]
  exact ⟨(rk k hk).1, frameArgs_frame_nf et hn es _ nf _ _ (rk k hk).2⟩

theorem v2_stat : ∀ (N : Nat) (h : Buf) (j z c : UInt64), bget h 0 = 0 → bget (v2 N h j z c) 0 = 0
  | 0, h, j, z, c, h0 => bget_bset_zero h
  | N + 1, h, j, z, c, h0 => by
    rw [v2]
    by_cases c0 : c = 0
    · simp [c0, h0]
    · simp only [c0, beq_iff_eq, ite_false]
      apply v2_stat N _ _ _ _
      rw [bget_bset_other _ _ _ _ ?_, h0]
      generalize bget h (d3 + j) = x
      simp only [d5, UInt64.toNat_add, UInt64.toNat_mul]
      simp; omega

theorem v5_stat (h : Buf) (c a b w t n : UInt64) (h0 : bget h 0 = 0) : bget (v5 h c a b w t n) 0 = 0 := by
  unfold v5
  by_cases g1 : bget h 9 < d13
  · by_cases g2 : n < bget h 8 + 1
    · by_cases g3 : bget h 8 - n < d4
      · simp only [g1, g2, g3, ite_true]
        have z1 := UInt64.lt_iff_toNat_lt.mp g1
        have j1 := UInt64.lt_iff_toNat_lt.mp g3
        simp only [d13, d4, show (16384 : UInt64).toNat = 16384 from rfl, show (4096 : UInt64).toNat = 4096 from rfl] at z1 j1
        have ne : ∀ k : UInt64, k.toNat < 7 → (d5 + 8 * bget h 9 + k).toNat ≠ (0 : UInt64).toNat := by
          intro k hk; simp only [d5, UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
        have nj : (d3 + (bget h 8 - n)).toNat ≠ (0 : UInt64).toNat := by
          simp only [d3, UInt64.toNat_add]; simp; omega
        rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ nj]
        have hb : ∀ g : Buf, bget g 0 = 0 → bget (if n == 0 then g else v2 16777216 g (bget h 8 - n) (bget h 9) (n - 1)) 0 = 0 := by
          intro g g0; split
          · exact g0
          · exact v2_stat _ _ _ _ _ g0
        apply hb
        rw [bget_bset_other _ _ _ _ (ne 6 (by decide)), bget_bset_other _ _ _ _ (ne 5 (by decide)), bget_bset_other _ _ _ _ (ne 4 (by decide)),
          bget_bset_other _ _ _ _ (ne 3 (by decide)), bget_bset_other _ _ _ _ (ne 2 (by decide)), bget_bset_other _ _ _ _ (ne 1 (by decide)),
          bget_bset_other _ _ _ _ (by simpa using ne 0 (by decide)), h0]
      · simp only [g1, g2, g3, ite_true, ite_false]; exact bget_bset_zero h
    · simp only [g1, g2, ite_true, ite_false]; exact bget_bset_zero h
  · simp only [g1, ite_false]; exact bget_bset_zero h

/-- **node builder on Rep**: a `v5` that leaves the status nonzero is B's `mkNode` (no flatten frame on the stack) -/
theorem rep_v5g {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat))
    (n t A B : Nat) (sh : Option Sh) (p : Bool) (w : UInt64) (hw : ShOpt h w sh) (ht : t < 2 ^ 64)
    (hab : t ≠ 2 → t ≠ 5 → A < 2 ^ 64 ∧ B < 2 ^ 64) (hn : n ≤ 4096)
    (hs : bget (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (b01 p) n.toUInt64) 0 ≠ 0) :
    ∃ st', mkNode st t A B sh p n = some st' ∧ Rep (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (b01 p) n.toUInt64) ts st' fs := by
  obtain ⟨hn7, hl, har⟩ := rep_bounds r
  have rA := r.arena
  obtain ⟨g1, g2, g3⟩ := v5_guards _ _ _ _ _ _ _ (by omega) hs
  have en : n.toUInt64.toNat = n := by simp; omega
  have h8 := rA.nVals; have h9 := rA.nArena; have hv4 := rA.valsLe
  have g1' := UInt64.lt_iff_toNat_lt.mp g1
  have g2' := UInt64.lt_iff_toNat_lt.mp g2
  rw [U64.toNat_add _ _ (by simp; omega), en] at g2'
  simp only [show d13.toNat = 16384 from rfl] at g1'
  have hle : n ≤ st.vals.length := by simp at g2'; omega
  have g3' := UInt64.lt_iff_toNat_lt.mp g3
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [en]; omega)), en] at g3'
  simp only [show d4.toNat = 4096 from rfl] at g3'
  obtain ⟨L, ES, AR, LO, HI, DR⟩ := arena_v5g h st.arena st.vals n t A B sh p w rA hle (by omega) (by omega) (by omega) hw ht hab
  simp only [b01] at hs ⊢
  refine ⟨{ st with vals := RN.mk t A B sh p (st.vals.take n).reverse :: st.vals.drop n, arena := st.arena ++ [RN.mk t A B sh p (st.vals.take n).reverse] },
    by simp [mkNode, hle], ?_⟩
  have rT := r.tasks
  have e : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 8 → i.toNat ≠ 9 → (i.toNat < 64 ∨ 147520 ≤ i.toNat) →
      bget (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (if p = true then 1 else 0) n.toUInt64) i = bget h i := by
    intro i a5 a8 a9 hi
    rcases hi with hi | hi
    · exact LO i (by omega) a8 a9
    · exact HI i hi
  have et : TokAgree h (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (if p = true then 1 else 0) n.toUInt64) :=
    ⟨LO 7 (by decide) (by decide) (by decide), fun i hi => HI i (by omega)⟩
  refine rep_arena r e DR AR (tasks_arena_ext (tasks_frame_nf rT hnf (LO 5 (by decide) (by decide) (by decide))
    (fun i a b => LO i (by have := rT.2.1; omega) (by omega) (by omega)) et hn7 ES) ⟨_, rfl⟩) rfl

theorem rep_v5 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat))
    (n t A B : Nat) (sh : Option Sh) (p : Bool) (w : UInt64) (hw : ShOpt h w sh) (ht : t < 2 ^ 64) (hA : A < 2 ^ 64)
    (hB : B < 2 ^ 64) (hn : n ≤ 4096) (hs : bget (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (b01 p) n.toUInt64) 0 ≠ 0) :
    ∃ st', mkNode st t A B sh p n = some st' ∧ Rep (v5 h t.toUInt64 A.toUInt64 B.toUInt64 w (b01 p) n.toUInt64) ts st' fs :=
  rep_v5g r hnf n t A B sh p w hw ht (fun _ _ => ⟨hA, hB⟩) hn hs

/-- **the moving loop** (`v206`): the word at `p + j` goes to `p`, the words `p … p + j - 1` move up by one, nothing else changes -/
theorem v206_spec : ∀ (j n : Nat) (h : Buf) (p : UInt64), j < n → p.toNat + j < ly%hsh → ly%hsh ≤ h.length →
    (∀ i : UInt64, (i.toNat < p.toNat ∨ p.toNat + j < i.toNat) → bget (v206 n h p j.toUInt64) i = bget h i) ∧
    (v206 n h p j.toUInt64).drop ly%hsh = h.drop ly%hsh ∧ (v206 n h p j.toUInt64).length = h.length ∧
    ∀ i : UInt64, p.toNat ≤ i.toNat → i.toNat ≤ p.toNat + j →
      bget (v206 n h p j.toUInt64) i = if i = p then bget h (p + j.toUInt64) else bget h (i - 1)
  | 0, n + 1, h, p, _, _, _ => by
    have e : v206 (n + 1) h p (0 : Nat).toUInt64 = h := by simp [v206]
    rw [e]
    refine ⟨fun _ _ => rfl, rfl, rfl, fun i h1 h2 => ?_⟩
    have : i = p := UInt64.toNat_inj.mp (by omega)
    subst this; simp
  | j + 1, n + 1, h, p, hn, hb, hl => by
    have ne : ((j + 1).toUInt64 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg UInt64.toNat e; simp at this; omega
    have t1 : (p + (j + 1).toUInt64).toNat = p.toNat + j + 1 := by rw [UInt64.toNat_add]; simp; omega
    have t0 : (p + j.toUInt64).toNat = p.toNat + j := by rw [UInt64.toNat_add]; simp; omega
    have e2 : p + (j + 1).toUInt64 - 1 = p + j.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [t1]; simp)), t1, t0]; simp
    have e3 : (j + 1).toUInt64 - 1 = j.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    have ev : v206 (n + 1) h p (j + 1).toUInt64 =
        v206 n (bset (bset h (p + (j + 1).toUInt64) (bget h (p + j.toUInt64))) (p + j.toUInt64) (bget h (p + (j + 1).toUInt64))) p j.toUInt64 := by
      rw [v206]; simp only [ne, Bool.false_eq_true, ite_false, e2, e3]
    rw [ev]
    generalize hH : bset (bset h (p + (j + 1).toUInt64) (bget h (p + j.toUInt64))) (p + j.toUInt64) (bget h (p + (j + 1).toUInt64)) = H
    have lH : H.length = h.length := by rw [← hH]; simp only [length_bset]
    have o : ∀ i : UInt64, i.toNat ≠ p.toNat + j + 1 → i.toNat ≠ p.toNat + j → bget H i = bget h i := fun i a1 a2 => by
      rw [← hH, bget_bset_other _ _ _ _ (by rw [t0]; omega), bget_bset_other _ _ _ _ (by rw [t1]; omega)]
    have oy : bget H (p + (j + 1).toUInt64) = bget h (p + j.toUInt64) := by
      rw [← hH, bget_bset_other _ _ _ _ (by rw [t0, t1]; omega), bget_bset_eq _ _ _ _ rfl (by rw [t1]; omega)]
    have ox : bget H (p + j.toUInt64) = bget h (p + (j + 1).toUInt64) := by
      rw [← hH]; exact bget_bset_eq _ _ _ _ rfl (by rw [t0, length_bset]; omega)
    obtain ⟨i1, i2, i3, i4⟩ := v206_spec j n H p (by omega) (by omega) (by omega)
    refine ⟨fun i hi => ?_, ?_, i3.trans lH, fun i h1 h2 => ?_⟩
    · rw [i1 i (by omega), o i (by omega) (by omega)]
    · rw [i2, ← hH, drop_bset0 _ _ _ (by rw [t0]; omega), drop_bset0 _ _ _ (by rw [t1]; omega)]
    · by_cases c : i.toNat = p.toNat + j + 1
      · have hi : i = p + (j + 1).toUInt64 := UInt64.toNat_inj.mp (by rw [t1, c])
        rw [i1 i (by omega), hi, oy, ite_eq_right (fun e => by have := congrArg UInt64.toNat e; rw [t1] at this; omega), e2]
      · rw [i4 i h1 (by omega)]
        by_cases cp : i = p
        · rw [ite_eq_left cp, ite_eq_left cp, ox]
        · rw [ite_eq_right cp, ite_eq_right cp]
          have : i.toNat ≠ p.toNat := fun e => cp (UInt64.toNat_inj.mp e)
          have t : (i - 1).toNat = i.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
          exact o _ (by omega) (by omega)

/-! ## reading operands -/
theorem shOpt_lt2 {h : Buf} {c : UInt64} {o : Option Sh} (r : ShOpt h c o) (hc : c < 2) : isUS o = true := by
  have hn := UInt64.lt_iff_toNat_lt.mp hc
  simp only [show (2 : UInt64).toNat = 2 from rfl] at hn
  have : c = 0 ∨ c = 1 := by
    rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h | h
    · exact .inl (UInt64.toNat_inj.mp h)
    · exact .inr (UInt64.toNat_inj.mp h)
  rcases this with rfl | rfl
  · rw [ShOpt.det' (o' := none) r rfl]; rfl
  · rw [ShOpt.det' (o' := some .uw) r ShapeCode.uw]; rfl

/-- operand k (TOP = 0) is represented by the record its stack cell names -/
theorem val_rep {h : Buf} {arena vals : List RN} (r : ArenaRep h arena vals) (k : Nat) (hk : k < vals.length) :
    ∃ ids, RNRep h (opAt h (vals.length - 1 - k)) (vals[k]'hk) ids := by
  obtain ⟨I, rI⟩ := r.exI
  have hI := rI.recs; have hR := rI.ops
  obtain ⟨hr, ea, _⟩ := hR k hk
  have := (hI _ hr).1
  simp only [UInt64.ofNat_toNat, ea] at this
  exact ⟨_, this⟩

/-- the machine's operand cell `d3 + h[8] - (k + 1)` is stack position |vals| - 1 - k -/
theorem opCell {h : Buf} {n : Nat} (h8 : (bget h 8).toNat = n) (hn : n ≤ 4096) (k : Nat) (hk : k < n) :
    bget h (d3 + bget h 8 - (k + 1).toUInt64) = opAt h (n - 1 - k) := by
  simp only [opAt]; congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [U64.toNat_add _ _ (by simp [d3v]; omega)]; simp [d3v]; omega)),
    U64.toNat_add _ _ (by simp [d3v]; omega), d3k _ (by omega)]
  simp [d3v]; omega

/-- the fields of a represented node -/
theorem RNRep.fields {h : Buf} {u : UInt64} {n : RN} {ids : List UInt64} (r : RNRep h u n ids) :
    fld h u 0 = n.tag.toUInt64 ∧ fld h u 1 = n.a.toUInt64 ∧ fld h u 2 = n.b.toUInt64 ∧ ShOpt h (fld h u 3) n.sh ∧
    fld h u 4 = b01 n.pend := by
  cases r with
  | mk a0 a1 a2 a3 a4 => exact ⟨a0, a1, a2, a3, by rw [a4]; rfl⟩

/-! ## `&&& k` around the last node, an operator on two bytes -/
theorem v5_ne {h : Buf} {c a b w t n : UInt64} (hs : bget (v5 h c a b w t n) 0 ≠ 0) : bget h 0 ≠ 0 := fun h0 => hs (v5_stat h c a b w t n h0)

theorem v221_ne {h : Buf} {k c : UInt64} (hs : bget (v221 h k c) 0 ≠ 0) : bget h 0 ≠ 0 := v5_ne (v5_ne hs)

/-- the code of a byte or a `UInt32` -/
inductive WC : UInt64 → Sh → Prop
  | b8 : WC 16384 .b8
  | w32 : WC 16386 .w32
  | uw : WC 1 .uw
theorem WC.shape {h : Buf} {c : UInt64} {w : Sh} (x : WC c w) : ShapeCode h c w := by cases x; exact .b8; exact .w32; exact .uw

/-- `v221` is `andNode` -/
theorem rep_v221 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat)) {k : Nat} (hk : k < 2 ^ 64) {c : UInt64} {w : Sh} (x : WC c w)
    (hs : bget (v221 h k.toUInt64 c) 0 ≠ 0) : ∃ st', andNode st k w = some st' ∧ Rep (v221 h k.toUInt64 c) ts st' fs := by
  unfold v221 at hs ⊢
  obtain ⟨s1, e1, r1⟩ := rep_v5 r hnf 0 1 k 0 none false 0 rfl (by decide) hk (by decide) (by decide) (by simpa [b01] using v5_ne hs)
  have e : s1 = leaf st 1 k 0 none := by simp [mkNode] at e1; rw [← e1]; simp [leaf]
  subst e
  obtain ⟨s2, e2, r2⟩ := rep_v5 r1 hnf 2 3 4 0 (some w) false c x.shape (by decide) (by decide) (by decide) (by decide) (by simpa [b01] using hs)
  exact ⟨s2, e2, by simpa [b01] using r2⟩

/-- `v222` is `byteNode` -/
theorem rep_v222 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat)) {op : Nat} (hop : op < 2 ^ 64) {c : UInt64} {w : Sh} (x : WC c w) (hx : w ≠ .uw)
    (hs : bget (v222 h op.toUInt64 c) 0 ≠ 0) : ∃ st', byteNode st op w = some st' ∧ Rep (v222 h op.toUInt64 c) ts st' fs := by
  have t : op.toUInt64.toNat = op := by simp; omega
  have c1 : (op.toUInt64 - 6 < 2) = (op = 6 ∨ op = 7) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, t]; simp; omega
  have c2 : (((if op.toUInt64 - 1 < 3 then 1 else if op.toUInt64 == 6 then 1 else k0) == 1) = true) = (op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6) := by
    have a1 : (op.toUInt64 - 1 < 3) = (op = 1 ∨ op = 2 ∨ op = 3) := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, t]; simp; omega
    have a2 : ((op.toUInt64 == 6) = true) = (op = 6) := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, t]; rfl
    simp only [a1, a2]
    unfold k0
    by_cases x : op = 1 ∨ op = 2 ∨ op = 3
    · rw [ite_eq_left x]; simp; omega
    · rw [ite_eq_right x]; by_cases y : op = 6 <;> simp [y]; omega
  have c3 : (if c == 16384 then 7 else 31) = (shM w).toUInt64 := by cases x <;> first | rfl | exact absurd rfl hx
  have c4 : (if c == 16384 then 255 else 4294967295) = (cutM w).toUInt64 := by cases x <;> first | rfl | exact absurd rfl hx
  have l1 : shM w < 2 ^ 64 := by unfold shM; split <;> decide
  have l2 : cutM w < 2 ^ 64 := by unfold cutM; split <;> decide
  have ev : v222 h op.toUInt64 c = (if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then v221 (v5 (if op = 6 ∨ op = 7 then v221 h (shM w).toUInt64 c else h) 3 op.toUInt64 0 c 0 2) (cutM w).toUInt64 c
      else v5 (if op = 6 ∨ op = 7 then v221 h (shM w).toUInt64 c else h) 3 op.toUInt64 0 c 0 2) := by
    unfold v222; simp only [c1, c3, c4]; exact ite_congr c2 (fun _ => rfl) (fun _ => rfl)
  rw [ev] at hs ⊢
  unfold byteNode
  have s2 : bget (v5 (if op = 6 ∨ op = 7 then v221 h (shM w).toUInt64 c else h) 3 op.toUInt64 0 c 0 2) 0 ≠ 0 := by
    split at hs
    · exact v221_ne hs
    · exact hs
  have s1 := v5_ne s2
  obtain ⟨st1, e1, r1⟩ : ∃ st1, (if op = 6 ∨ op = 7 then andNode st (shM w) w else some st) = some st1 ∧ Rep (if op = 6 ∨ op = 7 then v221 h (shM w).toUInt64 c else h) ts st1 fs := by
    by_cases y : op = 6 ∨ op = 7
    · simp only [y, ite_true] at s1 ⊢; exact rep_v221 r hnf l1 x s1
    · simp only [y, ite_false]; exact ⟨st, rfl, r⟩
  rw [e1]
  generalize (if op = 6 ∨ op = 7 then v221 h (shM w).toUInt64 c else h) = g at hs s2 r1 ⊢
  obtain ⟨st2, e2, r2⟩ := rep_v5 r1 hnf 2 3 op 0 (some w) false c x.shape (by decide) hop (by decide) (by decide) (by simpa [b01] using s2)
  simp only [Option.bind_some, e2]
  replace r2 : Rep (v5 g 3 op.toUInt64 0 c 0 2) ts st2 fs := by simpa [b01] using r2
  by_cases y : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6
  · simp only [y, ite_true] at hs ⊢; exact rep_v221 r2 hnf l2 x hs
  · simp only [y, ite_false]; exact ⟨st2, rfl, r2⟩

/-- `v400` is `natNode` -/
theorem rep_v400 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hnf : fs.all (fun f => !f.isFlat)) (h0 : bget h 0 ≠ 0) {op : Nat} (hop : op < 2 ^ 64)
    (hs : bget (v400 h op.toUInt64) 0 ≠ 0) : ∃ st', natNode st op = some st' ∧ Rep (v400 h op.toUInt64) ts st' fs := by
  have t : op.toUInt64.toNat = op := by simp; omega
  have c1 : (op.toUInt64 - 1 < 3) = (op = 1 ∨ op = 2 ∨ op = 3) := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, t]; simp; omega
  have c2 : (op.toUInt64 < 9) = (op < 9) := by rw [UInt64.lt_iff_toNat_lt, t]; rfl
  unfold v400 at hs ⊢; unfold natNode
  simp only [c1, c2] at hs ⊢
  by_cases c : op = 1 ∨ op = 2 ∨ op = 3
  · simp only [c, ite_true] at hs ⊢
    have e : op.toUInt64 + 10 = (op + 10).toUInt64 := by apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, t]; simp
    rw [e] at hs ⊢
    obtain ⟨s2, e2, r2⟩ := rep_v5 r hnf 2 9 (op + 10) 0 (some .nt) false 4 .nt (by decide) (by omega) (by decide) (by decide) (by simpa [b01] using hs)
    exact ⟨s2, e2, by simpa [b01] using r2⟩
  simp only [c, ite_false] at hs ⊢
  by_cases d : op < 9
  · simp only [d, ite_true] at hs
    exact absurd (stat0 h (by have := (rep_bounds r).2.1; omega)) hs
  simp only [d, ite_false] at hs ⊢
  obtain ⟨s1, e1, r1⟩ := rep_v5 r hnf 2 3 op 0 (some .uw) false 1 .uw (by decide) hop (by decide) (by decide) (by simpa [b01] using v5_ne hs)
  rw [e1]
  obtain ⟨s2, e2, r2⟩ := rep_v5 r1 hnf 1 6 1 0 (some .nt) false 4 .nt (by decide) (by decide) (by decide) (by decide) (by simpa [b01] using hs)
  exact ⟨s2, e2, by simpa [b01] using r2⟩

/-- two numbers with a plain common type are plain, and the other way round -/
theorem joinS_us {a b o : Option Sh} (h : joinS a b = some o) : isUS o = true ↔ isUS a = true ∧ isUS b = true := by
  have up : ∀ {x y : Option Sh}, numJ x y = true → isUS x = true := fun {x y} n => by
    unfold numJ at n
    split at n
    · rename_i e; rw [e]; rfl
    split at n
    · rename_i e; rw [e]; rfl
    split at n
    · rename_i e; rw [e]; rfl
    · cases n
  rcases joinS_some h with ⟨rfl, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simp
  · simp [up n]
  · simp [up n]
theorem joinS_noUS {a b : Option Sh} {w : Sh} (h : joinS a b = some (some w)) (hw : isUS (some w) = false) : ¬(isUS a = true ∧ isUS b = true) := fun e => by
  rw [(joinS_us h).2 e] at hw; cases hw

/-! ## task 5: `mkBin op` (v103) -/
theorem h_mkBin {h ts : Buf} {st : St} {op : Nat} {fs : List Frame} (r : Rep h ts st (.mkBin op :: fs))
    (hnf : fs.all (fun f => !f.isFlat)) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF (.mkBin op) st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  simp only [FrameArgs] at ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E
  generalize hh : bset h 5 fs.length.toUInt64 = h1 at E R1
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have ev : step h = v103 h1 a b := by rw [E]; simp [Frame.code, v96]
  rw [ev] at hs ⊢
  unfold v103 at hs ⊢
  generalize hx : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 2) + 3) = cx at hs ⊢
  generalize hy : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 1) + 3) = cy at hs ⊢
  simp only [beq_iff_eq] at hs ⊢
  generalize hw : v216 cx cy = w at hs ⊢
  have rA := R1.arena
  have h8 := rA.nVals; have hv4 := rA.valsLe
  have no : ∀ g : Buf, g = bset h1 0 0 → bget g 0 ≠ 0 → False := fun g e k => k (by rw [e]; exact stat0 _ (by omega))
  by_cases w0 : w = 0
  · rw [ite_eq_left w0] at hs; exact (no _ rfl hs).elim
  rw [ite_eq_right w0] at hs ⊢
  -- the two operands and their common shape
  have two : 2 ≤ st.vals.length → ∃ y x rest, st.vals = y :: x :: rest ∧ ∃ o, joinS x.sh y.sh = some o ∧ ShOpt h1 (w - 1) o := fun k => by
    obtain ⟨y, x, rest, ev2⟩ : ∃ y x rest, st.vals = y :: x :: rest := by
      match hv : st.vals with
      | y :: x :: rest => exact ⟨y, x, rest, rfl⟩
      | [] => simp [hv] at k
      | [_] => simp [hv] at k
    have o0 := opCell h8 rA.valsLe 0 (by omega)
    have o1 := opCell h8 rA.valsLe 1 (by omega)
    simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl, show ((1 : Nat) + 1).toUInt64 = 2 from rfl] at o0 o1
    obtain ⟨_, ry⟩ := val_rep rA 0 (by omega)
    obtain ⟨_, rx⟩ := val_rep rA 1 (by omega)
    have fy : ShOpt h1 (bget h1 (d5 + 8 * opAt h1 (st.vals.length - 1 - 0) + 3)) (st.vals[0]'(by omega)).sh := ry.fields.2.2.2.1
    have fx : ShOpt h1 (bget h1 (d5 + 8 * opAt h1 (st.vals.length - 1 - 1) + 3)) (st.vals[1]'(by omega)).sh := rx.fields.2.2.2.1
    rw [← o0, hy] at fy; rw [← o1, hx] at fx
    simp only [ev2, List.getElem_cons_zero, List.getElem_cons_succ] at fy fx
    refine ⟨y, x, rest, ev2, ?_⟩
    rw [← hw]; exact v216_join fx fy (by rw [hw]; exact w0)
  have hop : op < 2 ^ 64 := by rw [← ea]; exact a.toNat_lt
  have ea' : a = op.toUInt64 := by rw [← ea]; simp
  subst ea'
  -- both numbers: a UInt64 node
  have us : ∀ {o}, ShOpt h1 (w - 1) o → isUS o = true → bget (v5 h1 3 op.toUInt64 0 1 0 2) 0 ≠ 0 →
      ∃ k st', stepF (.mkBin op) st = some (k, st') ∧ Rep (v5 h1 3 op.toUInt64 0 1 0 2) ts st' (k ++ fs) := fun ho hu k => by
    obtain ⟨st', em, R2⟩ := rep_v5 R1 hnf 2 3 op 0 (some .uw) false 1 .uw (by decide) hop (by decide) (by decide) (by simpa [b01] using k)
    obtain ⟨y, x, rest, ev2, o', hj, ho'⟩ := two (by unfold mkNode at em; split at em; assumption; cases em)
    rw [ShOpt.det' ho' ho] at hj
    obtain ⟨u1, u2⟩ := (joinS_us hj).1 hu
    exact ⟨[], st', by simp only [stepF, ev2, u1, u2, and_self, ite_true]; rw [em]; rfl, by simpa [b01] using R2⟩
  by_cases w2 : w = 2
  · rw [ite_eq_left w2] at hs ⊢; subst w2; exact us (o := some .uw) .uw rfl hs
  rw [ite_eq_right w2] at hs ⊢
  -- two bytes or two `UInt32`: `byteNode`
  have wd : ∀ {c : UInt64} {z : Sh}, WC c z → z ≠ .uw → isUS (some z) = false → w - 1 = c → bget (v222 h1 op.toUInt64 c) 0 ≠ 0 →
      ∃ k st', stepF (.mkBin op) st = some (k, st') ∧ Rep (v222 h1 op.toUInt64 c) ts st' (k ++ fs) := fun {c z} x hz hu hc k => by
    obtain ⟨st', em, R2⟩ := rep_v222 R1 hnf hop x hz k
    obtain ⟨y, x', rest, ev2, o', hj, ho'⟩ := two (by
      unfold byteNode at em
      obtain ⟨s1, e1, e2⟩ := Option.bind_eq_some_iff.mp em
      obtain ⟨s2, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      have l1 : 2 ≤ s1.vals.length := by unfold mkNode at e3; split at e3; assumption; cases e3
      split at e1
      · unfold andNode mkNode at e1; split at e1
        · rename_i c; cases e1; simp [leaf] at c l1 ⊢; omega
        · cases e1
      · cases e1; exact l1)
    rw [ShOpt.det' ho' (o' := some z) (by rw [hc]; exact x.shape)] at hj
    refine ⟨[], st', ?_, R2⟩
    simp only [stepF, ev2]; rw [ite_eq_right (joinS_noUS hj hu), hj]
    cases x
    · rw [ite_eq_left rfl, em]; rfl
    · rw [ite_eq_right (by decide), ite_eq_left rfl, em]; rfl
    · exact absurd rfl hz
  by_cases w3 : w = 16385
  · rw [ite_eq_left w3] at hs ⊢; exact wd .b8 (by decide) rfl (by rw [w3]; rfl) hs
  rw [ite_eq_right w3] at hs ⊢
  by_cases w6 : w = 16387
  · rw [ite_eq_left w6] at hs ⊢; exact wd .w32 (by decide) rfl (by rw [w6]; rfl) hs
  rw [ite_eq_right w6] at hs ⊢
  by_cases w5 : w = 5
  · rw [ite_eq_left w5] at hs ⊢; subst w5
    obtain ⟨st', em, R2⟩ := rep_v400 R1 hnf (by
      intro h0; refine hs ?_
      unfold v400; repeat' split
      · exact v5_stat _ _ _ _ _ _ _ h0
      · exact stat0 _ (by omega)
      · exact v5_stat _ _ _ _ _ _ _ (v5_stat _ _ _ _ _ _ _ h0)) hop hs
    obtain ⟨y, x, rest, ev2, o', hj, ho'⟩ := two (by
      unfold natNode at em
      split at em
      · unfold mkNode at em; split at em; assumption; cases em
      split at em
      · cases em
      · obtain ⟨s1, e1, e2⟩ := Option.bind_eq_some_iff.mp em
        unfold mkNode at e1; split at e1; assumption; cases e1)
    rw [ShOpt.det' ho' (o' := some .nt) .nt] at hj
    exact ⟨[], st', by simp only [stepF, ev2]; rw [ite_eq_right (joinS_noUS hj rfl), hj, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, em]; rfl, R2⟩
  rw [ite_eq_right w5] at hs ⊢
  by_cases w1 : w = 1
  · rw [ite_eq_left (by rw [ite_eq_left w1])] at hs ⊢; subst w1; exact us (o := none) rfl rfl hs
  by_cases w7 : w = 16386
  · rw [ite_eq_left (by rw [ite_eq_right w1, ite_eq_left w7])] at hs ⊢; subst w7; exact us (o := some .big) .big rfl hs
  by_cases w8 : w = 16388
  · rw [ite_eq_left (by rw [ite_eq_right w1, ite_eq_right w7, ite_eq_left w8])] at hs ⊢; subst w8; exact us (o := some .huge) .huge rfl hs
  · rw [ite_eq_right (by rw [ite_eq_right w1, ite_eq_right w7, ite_eq_right w8]; decide)] at hs; exact (no _ rfl hs).elim

/-! ## the cursor -/
/-- the token at the cursor, by its first cell -/
theorem tok_cases {h ts : Buf} {p : UInt64} {toks : List Tok} (r : TokAt h p toks) (hT : TokensAt h ts) :
    (toks = [] ∧ bget h (d11 + p) = 0) ∨ (∃ v rest, toks = .num v :: rest ∧ bget h (d11 + p) = 5) ∨
    (∃ x rest, toks = .id x :: rest ∧ bget h (d11 + p) = 14) ∨
    (∃ t rest, toks = .k t.toNat :: rest ∧ bget h (d11 + p) = t ∧ t ≠ 0 ∧ t ≠ 5 ∧ t ≠ 14 ∧ TokAt h (p + 1) rest) := by
  cases r with
  | nil e => left; exact ⟨rfl, by rw [e, hT.count]; exact hT.sent0⟩
  | kw t _ b c d f x =>
    right; right; right
    refine ⟨t, _, rfl, b, fun e => ?_, c, d, x⟩
    subst e; simp [okTagM, okTag] at f
  | num bs _ b => right; left; exact ⟨_, _, rfl, b⟩
  | id nm a _ => right; right; left; exact ⟨_, _, rfl, a.1⟩

/-- moving the cursor (h[3]) to a position that represents `toks'` -/
theorem rep_set3 {h ts : Buf} {st : St} {fs : List Frame} {q : UInt64} {toks' : List Tok} (r : Rep h ts st fs)
    (hq : TokAt h q toks') : Rep (bset h 3 q) ts { st with toks := toks' } fs := by
  obtain ⟨hn, hl, har⟩ := rep_bounds r
  have u3 : (3 : UInt64).toNat = 3 := rfl
  have c : ∀ i : UInt64, i.toNat ≠ 3 → bget (bset h 3 q) i = bget h i := fun i hi => bget_bset_other _ _ _ _ (by rw [u3]; omega)
  have et : TokAgree h (bset h 3 q) := ⟨c 7 (by decide), fun i hi => c i (by omega)⟩
  refine rep_tok r (fun i _ h3 _ => c i h3) (drop_bset0 _ _ _ (by decide))
    (by rw [bget_bset_eq _ _ _ _ rfl (by rw [u3]; omega)]; exact tokAt_frame et hn hq) ?_ rfl
  exact tasks_frame r.tasks (c 5 (by decide)) (fun i a _ => c i (by omega)) et hn
    (fun i a _ => c i (by omega)) (fun i a _ => c i (by omega)) har

/-! ## operator tables: `y8` / `y10` = `opInfo` -/
theorem op_corr (t : UInt64) :
    (y8 t = 0 ∧ opInfo t.toNat = none) ∨
    ∃ op p, opInfo t.toNat = some (op, p) ∧ y8 t = op.toUInt64 ∧ y10 t = p.toUInt64 ∧ 1 ≤ op ∧ op ≤ 10 ∧ p ≤ 75 ∧
      ((op = 6 ∨ op = 7) ↔ (t = 28 ∨ t = 29)) := by
  by_cases e27 : t = 27; · subst e27; right; exact ⟨5, 55, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e26 : t = 26; · subst e26; right; exact ⟨4, 60, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e10 : t = 10; · subst e10; right; exact ⟨1, 65, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e11 : t = 11; · subst e11; right; exact ⟨2, 65, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e12 : t = 12; · subst e12; right; exact ⟨3, 70, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e28 : t = 28; · subst e28; right; exact ⟨6, 75, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e29 : t = 29; · subst e29; right; exact ⟨7, 75, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e22 : t = 22; · subst e22; right; exact ⟨8, 58, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e24 : t = 24; · subst e24; right; exact ⟨9, 70, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  by_cases e25 : t = 25; · subst e25; right; exact ⟨10, 70, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  left
  have tn : ∀ c : UInt64, ¬ t = c → t.toNat ≠ c.toNat := fun c h e => h (UInt64.toNat_inj.mp e)
  have n27 := tn 27 e27; have n26 := tn 26 e26; have n10 := tn 10 e10; have n11 := tn 11 e11; have n12 := tn 12 e12
  have n28 := tn 28 e28; have n29 := tn 29 e29; have n22 := tn 22 e22; have n24 := tn 24 e24; have n25 := tn 25 e25
  simp only [show (27 : UInt64).toNat = 27 from rfl, show (26 : UInt64).toNat = 26 from rfl, show (10 : UInt64).toNat = 10 from rfl,
    show (11 : UInt64).toNat = 11 from rfl, show (12 : UInt64).toNat = 12 from rfl, show (28 : UInt64).toNat = 28 from rfl,
    show (29 : UInt64).toNat = 29 from rfl, show (22 : UInt64).toNat = 22 from rfl, show (24 : UInt64).toNat = 24 from rfl,
    show (25 : UInt64).toNat = 25 from rfl] at n27 n26 n10 n11 n12 n28 n29 n22 n24 n25
  refine ⟨by simp [y8, e27, e26, e10, e11, e12, e28, e29, e22, e24, e25], ?_⟩
  unfold opInfo
  split <;> first | rfl | omega

/-! ## task 2: `binLoop m` (v101) -/
theorem v101_eq (h : Buf) (a b : UInt64) : v101 h a b =
    (if y8 (bget h (d11 + bget h 3)) == 0 then h else if y10 (bget h (d11 + bget h 3)) < a then h else
      if bget h (d5 + 8 * bget h (d3 + bget h 8 - 1) + 4) == 0 then
        v1 (v1 (v1 (bset h 3 (bget h 3 + 1)) 2 a 0) 5 (y8 (bget h (d11 + bget h 3))) 0) 1 (y10 (bget h (d11 + bget h 3)) + 1) 2
      else bset h 0 0) := by
  simp only [v101, UInt64.add_zero]

/-- the remaining (unfold-free) part of binLoop: no operator / weaker operator ⇒ nothing happens -/
theorem h_binLoop {h ts : Buf} {st : St} {m : Nat} {fs : List Frame} (r : Rep h ts st (.binLoop m :: fs))
    (hv : st.vals ≠ []) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF (.binLoop m) st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  simp only [FrameArgs] at ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E
  generalize hh : bset h 5 fs.length.toUInt64 = h1 at E R1
  have ev : step h = v101 h1 a b := by rw [E]; simp [Frame.code, v96]
  rw [ev, v101_eq] at hs ⊢
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have p3 := R1.toks
  -- the "nothing to do" outcome
  have idle : ∀ (hst : stepF (.binLoop m) st = some ([], st)), ∃ k st', stepF (.binLoop m) st = some (k, st') ∧ Rep h1 ts st' (k ++ fs) :=
    fun hst => ⟨[], st, hst, R1⟩
  rcases tok_cases p3 R1.tokens with ⟨et, hc⟩ | ⟨v, rest, et, hc⟩ | ⟨x, rest, et, hc⟩ | ⟨t, rest, et, hc, t0, t5, t14, tr⟩
  · rw [hc] at hs ⊢; simp only [show y8 0 = 0 from rfl, beq_self_eq_true, ite_true]
    exact idle (by simp [stepF, et])
  · rw [hc] at hs ⊢; simp only [show y8 5 = 0 from rfl, beq_self_eq_true, ite_true]
    exact idle (by simp [stepF, et])
  · rw [hc] at hs ⊢; simp only [show y8 14 = 0 from rfl, beq_self_eq_true, ite_true]
    exact idle (by simp [stepF, et])
  · rw [hc] at hs ⊢
    rcases op_corr t with ⟨y0, oi⟩ | ⟨op, pr, oi, yo, yp, o1, o7, p75, osh⟩
    · simp only [y0, beq_self_eq_true, ite_true]
      exact idle (by simp [stepF, et, oi])
    · have yn : (y8 t == 0) = false := by
        rw [yo]; apply beq_false_of_ne; intro e; have := congrArg UInt64.toNat e
        rw [show (0 : UInt64).toNat = 0 from rfl] at this; simp at this; omega
      simp only [yn] at hs ⊢
      rw [yp] at hs ⊢
      by_cases lt : pr.toUInt64 < a
      · simp only [lt, ite_true]
        have pe : pr.toUInt64.toNat = pr := by simp; omega
        have : pr < m := by have := UInt64.lt_iff_toNat_lt.mp lt; rw [pe] at this; omega
        exact idle (by simp [stepF, et, oi, this])
      · simp only [lt, ite_false] at hs ⊢
        have pe : pr.toUInt64.toNat = pr := by simp; omega
        have nlt : ¬ pr < m := by
          intro c; apply lt; apply UInt64.lt_iff_toNat_lt.mpr; rw [pe]; omega
        obtain ⟨top, vs, evs⟩ : ∃ top vs, st.vals = top :: vs := by
          match hq : st.vals with
          | [] => exact absurd hq hv
          | top :: vs => exact ⟨top, vs, rfl⟩
        have rA := R1.arena
        have l0 : 0 < st.vals.length := by rw [evs]; simp
        have o0 := opCell rA.nVals rA.valsLe 0 l0
        simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl] at o0
        obtain ⟨_, rt⟩ := val_rep rA 0 l0
        have fp : bget h1 (d5 + 8 * opAt h1 (st.vals.length - 1 - 0) + 4) = b01 (st.vals[0]'l0).pend := rt.fields.2.2.2.2
        rw [o0, fp] at hs ⊢
        simp only [evs, List.getElem_cons_zero] at hs ⊢
        cases hp : top.pend with
        | true => simp only [hp, b01] at hs; simp at hs; exact absurd (stat0 _ (by omega)) hs
        | false =>
          simp only [hp, b01, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at hs ⊢
          have R2 := rep_set3 R1 tr
          have p0 : ¬ (pr < m) := nlt
          rw [yo] at hs ⊢
          have R3 : Rep (v1 (bset h1 3 (bget h1 3 + 1)) 2 a 0) ts { st with toks := rest } (.binLoop m :: fs) :=
            rep_push (.binLoop m) a 0 R2 (by simp [inDefF, Frame.isDefs]) ea (fun z => hs (v1_zero _ _ _ _ (v1_zero _ _ _ _ z)))
          have R4 : Rep (v1 (v1 (bset h1 3 (bget h1 3 + 1)) 2 a 0) 5 op.toUInt64 0) ts { st with toks := rest }
              (.mkBin op :: .binLoop m :: fs) :=
            rep_push (.mkBin op) op.toUInt64 0 R3 (by simp [inDefF, Frame.isDefs]) (by simp [FrameArgs]; omega)
              (fun z => hs (v1_zero _ _ _ _ z))
          have R5 : Rep (v1 (v1 (v1 (bset h1 3 (bget h1 3 + 1)) 2 a 0) 5 op.toUInt64 0) 1 (pr.toUInt64 + 1) 2) ts
              { st with toks := rest } (.expr (pr + 1) 2 :: .mkBin op :: .binLoop m :: fs) :=
            rep_push (.expr (pr + 1) 2) (pr.toUInt64 + 1) 2 R4 (by simp [inDefF, Frame.isDefs])
              (by simp only [FrameArgs]; refine ⟨?_, rfl⟩; rw [U64.toNat_add _ _ (by simp; omega)]; simp; omega) hs
          refine ⟨[.expr (pr + 1) 2, .mkBin op, .binLoop m], _, ?_, R5⟩
          simp [stepF, et, oi, p0, evs, hp]

end ParInv
