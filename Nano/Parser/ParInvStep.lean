/- Nano/Parser/ParInvStep: infrastructure for the Layer-3 handler lemmas (box C; shared with box D).
* region frame lemmas for every component of `Rep` (`TokAgree`: cell 7 and the token region ≥ ly%hsh; …);
* `v1_eff` / `tasks_push`: pushing a task record; `step_top`: the machine step pops the top record of `TasksRep`. -/
import Nano.Parser.ParInvState
namespace ParInv
open C BufL ParSpec ParRun

/-! ## the token region -/
/-- cell 7 (token count) and every cell from the token region on agree -/
def TokAgree (h h' : Buf) : Prop := bget h' 7 = bget h 7 ∧ ∀ i : UInt64, ly%hsh ≤ i.toNat → bget h' i = bget h i

/-- the NARROW agreement the frame lemmas need: cell 7 and the token cells, the sentinel and the IRV word
`[ly%tok, ly%(tok + 2) + h[7])` — it survives an output append `H ++ ws` (`TokAgree` is the wide form; it coerces) -/
def TokAgreeN (h h' : Buf) : Prop :=
  bget h' 7 = bget h 7 ∧ ∀ i : UInt64, ly%tok ≤ i.toNat → i.toNat < ly%(tok + 2) + (bget h 7).toNat → bget h' i = bget h i

theorem TokAgree.n {h h' : Buf} (e : TokAgree h h') : TokAgreeN h h' := ⟨e.1, fun i a _ => e.2 i (by omega)⟩


/-- `NameSeq` reads cells `d11 + a .. d11 + a + 2|l|` only -/
theorem nameSeq_frameN {h h' : Buf} (e : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 40) :
    ∀ (l : List UInt64) (a : UInt64), a.toNat + 2 * l.length < (bget h 7).toNat → NameSeq h a l → NameSeq h' a l
  | [], a, ha, x => by
    simp only [NameSeq] at x ⊢
    rw [e.2 _ (by rw [d11a a (by omega)]; omega) (by rw [d11a a (by omega)]; simp at ha; omega)]; exact x
  | c :: t, a, ha, x => by
    simp only [NameSeq] at x ⊢
    obtain ⟨e1, e2, e3⟩ := x
    simp at ha
    have a2 : (a + 2).toNat = a.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
    refine ⟨?_, ?_, nameSeq_frameN e hn t (a + 2) (by rw [a2]; omega) e3⟩
    · rw [e.2 _ (by rw [d11a a (by omega)]; omega) (by rw [d11a a (by omega)]; omega)]; exact e1
    · rw [e.2 _ (by rw [d11a1 a (by omega)]; omega) (by rw [d11a1 a (by omega)]; omega)]; exact e2

theorem nameSeq_frame {h h' : Buf} (e : TokAgree h h') :
    ∀ (l : List UInt64) (a : UInt64), a.toNat + 2 * l.length + 1 < 2 ^ 40 → NameSeq h a l → NameSeq h' a l
  | [], a, ha, x => by
    simp only [NameSeq] at x ⊢
    rw [e.2 _ (by rw [d11a a (by omega)]; omega)]; exact x
  | c :: t, a, ha, x => by
    simp only [NameSeq] at x ⊢
    obtain ⟨e1, e2, e3⟩ := x
    have a2 : (a + 2).toNat = a.toNat + 2 := by rw [UInt64.toNat_add]; simp; simp at ha; omega
    refine ⟨?_, ?_, nameSeq_frame e t (a + 2) (by rw [a2]; simp at ha; omega) e3⟩
    · rw [e.2 _ (by rw [d11a a (by simp at ha; omega)]; omega)]; exact e1
    · rw [e.2 _ (by rw [d11a1 a (by simp at ha; omega)]; omega)]; exact e2

theorem nameOK_frameN {h h' : Buf} (e : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 40) {pos : UInt64} {n : List UInt64}
    (x : NameOK h pos n) : NameOK h' pos n := by
  obtain ⟨e1, e2, e3⟩ := x
  have p1 : (pos + 1).toNat = pos.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  refine ⟨?_, nameSeq_frameN e hn n (pos + 1) (by rw [p1]; omega) e2, by rw [e.1]; exact e3⟩
  rw [e.2 _ (by rw [d11a pos (by omega)]; omega) (by rw [d11a pos (by omega)]; omega)]; exact e1

theorem nameOK_frame {h h' : Buf} (e : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 40) {pos : UInt64} {n : List UInt64}
    (x : NameOK h pos n) : NameOK h' pos n := nameOK_frameN e.n hn x

theorem nameAt_frameN {h h' : Buf} (e : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 40) {pos : UInt64} {x : List Nat}
    (r : NameAt h pos x) : NameAt h' pos x := by
  obtain ⟨nm, a, b⟩ := r; exact ⟨nm, nameOK_frameN e hn a, b⟩

theorem nameAt_frame {h h' : Buf} (e : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 40) {pos : UInt64} {x : List Nat}
    (r : NameAt h pos x) : NameAt h' pos x := nameAt_frameN e.n hn r

theorem defAt_frameN {h h' : Buf} (e : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) {pos : UInt64} {x : List Nat} {u : Bool}
    (r : DefAt h pos x u) : DefAt h' pos x u := by
  obtain ⟨a, b, c⟩ := r
  have hp : pos.toNat < (bget h 7).toNat := by obtain ⟨_, ⟨_, _, q⟩, _⟩ := a; omega
  have hq : (pos - 1).toNat = pos.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using b))]; rfl
  have hc : (d11 + (pos - 1)).toNat = ly%tok + (pos.toNat - 1) := by rw [UInt64.toNat_add, hq, show d11.toNat = ly%tok from rfl]; omega
  exact ⟨nameAt_frameN e (by omega) a, b, by rw [e.2 _ (by omega) (by omega)]; exact c⟩

theorem defAt_frame {h h' : Buf} (e : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) {pos : UInt64} {x : List Nat} {u : Bool}
    (r : DefAt h pos x u) : DefAt h' pos x u := defAt_frameN e.n hn r

theorem TokAt.le {h : Buf} {p : UInt64} {toks : List Tok} (r : TokAt h p toks) : p.toNat ≤ (bget h 7).toNat := by
  cases r with
  | nil e => rw [← e]; exact Nat.le_refl _
  | kw _ a => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp a)
  | num _ a => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp a)
  | id _ a => have := a.2.2; omega

theorem tokAt_frameN {h h' : Buf} (e : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) {p : UInt64} {toks : List Tok}
    (r : TokAt h p toks) : TokAt h' p toks := by
  induction r with
  | nil e0 => exact .nil (by rw [e.1]; exact e0)
  | kw t a b c d f _ ih =>
    have hp := UInt64.lt_iff_toNat_lt.mp a
    exact .kw t (by rw [e.1]; exact a) (by rw [e.2 _ (by rw [d11a _ (by omega)]; omega) (by rw [d11a _ (by omega)]; omega)]; exact b) c d f ih
  | @num p r bs a b c d f tl ih =>
    have hp := UInt64.lt_iff_toNat_lt.mp a
    have h9 := TokAt.le tl
    have hp9 : (p + 9).toNat = p.toNat + 9 := by rw [UInt64.toNat_add]; simp; omega
    rw [hp9] at h9
    refine .num bs (by rw [e.1]; exact a) (by rw [e.2 _ (by rw [d11a _ (by omega)]; omega) (by rw [d11a _ (by omega)]; omega)]; exact b) c
      (fun i hi => ?_) f ih
    have hi' : i < 8 := hi
    have q : (p + 1 + i.toUInt64 : UInt64).toNat = p.toNat + 1 + i := by
      have e1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have e2 : i.toUInt64.toNat = i := by simp; omega
      rw [UInt64.toNat_add, e1, e2]; omega
    rw [e.2 _ (by rw [d11a _ (by rw [q]; omega)]; omega) (by rw [d11a _ (by rw [q]; omega), q]; omega)]; exact d i hi
  | id nm a _ ih => exact .id nm (nameOK_frameN e (by omega) a) ih

theorem tokAt_frame {h h' : Buf} (e : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) {p : UInt64} {toks : List Tok}
    (r : TokAt h p toks) : TokAt h' p toks := tokAt_frameN e.n hn r

/-! ## the arena region -/
/-- the arena records [16448, 147520) agree -/
def ArenaAgree (h h' : Buf) : Prop := ∀ i : UInt64, 16448 ≤ i.toNat → i.toNat < 147520 → bget h' i = bget h i

theorem recAgree_of {h h' : Buf} (e : ArenaAgree h h') {ids : List UInt64} (hb : ∀ v ∈ ids, v.toNat < 16384) : RecAgree h h' ids := by
  intro v hv k hk
  have := hb v hv
  simp only [fld]; exact e _ (by rw [recK v k (by omega) hk]; omega) (by rw [recK v k (by omega) hk]; omega)

/-! ## frames -/
/-- a node whose records all lie in the arena keeps its representation when the arena region agrees -/
theorem rnRep_frameA {h h' : Buf} {u : UInt64} {n : RN} {ids : List UInt64} (r : RNRep h u n ids) (ea : ArenaAgree h h')
    (es : ShTabAgree h h') (hb : ∀ v ∈ ids, v.toNat < 16384) : RNRep h' u n ids :=
  r.frame (fun k hk => recAgree_of ea hb u r.mem k (by omega))
    (fun v hv k hk => recAgree_of ea hb v (List.mem_of_mem_tail hv) k hk) es

theorem frameArgs_frameN {h h' : Buf} {arena : List RN} (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32)
    (es : ShTabAgree h h') (ea : ArenaAgree h h') (har : arena.length ≤ 16384) :
    ∀ (f : Frame) (a b : UInt64), FrameArgs h arena f a b → FrameArgs h' arena f a b := by
  have hn' : (bget h 7).toNat < 2 ^ 40 := by omega
  intro f a b r
  cases f <;> simp only [FrameArgs] at r ⊢
  all_goals first
    | exact r
    | exact ⟨nameAt_frameN et hn' r.1, r.2⟩
    | exact nameAt_frameN et hn' r
    | exact ShapeCode.frame r es
    | (obtain ⟨r1, ids, k, kb⟩ := r
       exact ⟨r1, ids, k.frame (recAgree_of ea (fun v hv => by have := kb v hv; omega)) es, kb⟩)
    | (obtain ⟨ids, k, kb⟩ := r
       exact ⟨ids, rnRep_frameA k ea es (fun v hv => by have := kb v hv; omega), kb⟩)

theorem frameArgs_frame {h h' : Buf} {arena : List RN} (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32)
    (es : ShTabAgree h h') (ea : ArenaAgree h h') (har : arena.length ≤ 16384) :
    ∀ (f : Frame) (a b : UInt64), FrameArgs h arena f a b → FrameArgs h' arena f a b := frameArgs_frameN et.n hn es ea har

/-! ## pushing a task: `v1` -/
theorem taskCell (g : Nat) (hg : g < 4096) (k : UInt64) (hk : k.toNat < 3) : (d1 + 3 * g.toUInt64 + k).toNat = 64 + 3 * g + k.toNat := by
  have e3 : (3 * g.toUInt64).toNat = 3 * g := by rw [UInt64.toNat_mul]; simp; omega
  rw [UInt64.toNat_add, UInt64.toNat_add, e3]; simp [show d1.toNat = 64 from rfl]; omega

theorem v1_eff (h : Buf) (c a b : UInt64) (hg : (bget h 5).toNat < 4096) (hl : 12352 ≤ h.length) :
    let g := (bget h 5).toNat
    let h' := v1 h c a b
    h'.length = h.length ∧ taskAt h' g = ⟨c, a, b⟩ ∧ bget h' 5 = bget h 5 + 1 ∧
    ∀ i : UInt64, i.toNat ≠ 5 → (i.toNat < 64 + 3 * g ∨ 64 + 3 * g + 3 ≤ i.toNat) → bget h' i = bget h i := by
  intro g h'
  have u5 : (5 : UInt64).toNat = 5 := rfl
  have g1 : bget h 5 < d12 := UInt64.lt_iff_toNat_lt.mpr (by simp [show d12.toNat = 4096 from rfl]; omega)
  have eg : bget h 5 = g.toUInt64 := by simp [g]
  have c0 := taskCell g hg 0 (by decide); have c1 := taskCell g hg 1 (by decide); have c2 := taskCell g hg 2 (by decide)
  simp only [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    show (2 : UInt64).toNat = 2 from rfl] at c0 c1 c2
  have hv : h' = bset (bset (bset (bset h (d1 + 3 * g.toUInt64) c) (d1 + 3 * g.toUInt64 + 1) a) (d1 + 3 * g.toUInt64 + 2) b) 5
      (g.toUInt64 + 1) := by
    show v1 h c a b = _
    unfold v1; simp only [g1, ite_true]; rw [eg]
    congr 1
    · rw [bget_bset_other _ _ _ _ (by rw [c2, u5]; omega), bget_bset_other _ _ _ _ (by rw [c1, u5]; omega), bget_bset_other _ _ _ _ (by rw [c0, u5]; omega), eg]
  refine ⟨by rw [hv]; simp [length_bset], ?_, ?_, ?_⟩
  · simp only [taskAt, hv]
    congr 1
    · rw [bget_bset_other _ _ _ _ (by rw [c0, u5]; omega), bget_bset_other _ _ _ _ (by rw [c0, c2]; omega), bget_bset_other _ _ _ _ (by rw [c0, c1]; omega)]
      exact bget_bset_eq _ _ _ _ rfl (by rw [c0]; omega)
    · rw [bget_bset_other _ _ _ _ (by rw [c1, u5]; omega), bget_bset_other _ _ _ _ (by rw [c1, c2]; omega)]
      exact bget_bset_eq _ _ _ _ rfl (by simp only [length_bset]; rw [c1]; omega)
    · rw [bget_bset_other _ _ _ _ (by rw [c2, u5]; omega)]
      exact bget_bset_eq _ _ _ _ rfl (by simp only [length_bset]; rw [c2]; omega)
  · rw [hv, eg]; exact bget_bset_eq _ _ _ _ rfl (by simp only [length_bset]; simp; omega)
  · intro i i5 hi
    rw [hv, bget_bset_other _ _ _ _ (by rw [u5]; omega), bget_bset_other _ _ _ _ (by rw [c2]; omega), bget_bset_other _ _ _ _ (by rw [c1]; omega),
      bget_bset_other _ _ _ _ (by rw [c0]; omega)]

theorem taskAt_frame {h h' : Buf} (i : Nat)
    (e : ∀ k : UInt64, k.toNat < 3 → bget h' (d1 + 3 * i.toUInt64 + k) = bget h (d1 + 3 * i.toUInt64 + k)) : taskAt h' i = taskAt h i := by
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  simp only [UInt64.add_zero] at e0
  simp only [taskAt, e0, e1, e2]

/-- the task records below `n` and the regions the frame arguments read are unchanged -/
theorem tasks_frameN {h h' : Buf} {arena : List RN} {fs : List Frame} (r : TasksRep h arena fs) (e5 : bget h' 5 = bget h 5)
    (er : ∀ i : UInt64, 64 ≤ i.toNat → i.toNat < 64 + 3 * fs.length → bget h' i = bget h i)
    (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') (ea : ArenaAgree h h') (har : arena.length ≤ 16384) :
    TasksRep h' arena fs := by
  obtain ⟨r5, rl, rk⟩ := r
  refine ⟨by rw [e5]; exact r5, rl, fun k hk => ?_⟩
  have tk : taskAt h' (fs.length - 1 - k) = taskAt h (fs.length - 1 - k) :=
    taskAt_frame _ (fun c hc => er _ (by rw [taskCell _ (by omega) c hc]; omega) (by rw [taskCell _ (by omega) c hc]; omega))
  simp only [tk]
  exact ⟨(rk k hk).1, frameArgs_frameN et hn es ea har _ _ _ (rk k hk).2⟩

theorem tasks_frame {h h' : Buf} {arena : List RN} {fs : List Frame} (r : TasksRep h arena fs) (e5 : bget h' 5 = bget h 5)
    (er : ∀ i : UInt64, 64 ≤ i.toNat → i.toNat < 64 + 3 * fs.length → bget h' i = bget h i)
    (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') (ea : ArenaAgree h h') (har : arena.length ≤ 16384) :
    TasksRep h' arena fs := tasks_frameN r e5 er et.n hn es ea har

theorem v1_agree (h : Buf) (c a b : UInt64) (hg : (bget h 5).toNat < 4096) (hl : 12352 ≤ h.length) :
    TokAgree h (v1 h c a b) ∧ ShTabAgree h (v1 h c a b) ∧ ArenaAgree h (v1 h c a b) := by
  obtain ⟨_, _, _, U⟩ := v1_eff h c a b hg hl
  refine ⟨⟨U 7 (by decide) (Or.inl (by simp; omega)), fun i hi => U i (by omega) (Or.inr (by omega))⟩,
    fun i hi _ => U i (by omega) (Or.inr (by omega)), fun i hi _ => U i (by omega) (Or.inr (by omega))⟩

/-- **push**: `v1` with a frame's code and arguments extends the task-stack representation -/
theorem tasks_push {h : Buf} {arena : List RN} {fs : List Frame} (f : Frame) (a b : UInt64) (r : TasksRep h arena fs)
    (hfs : fs.length < 4096) (hl : 12352 ≤ h.length) (hn : (bget h 7).toNat < 2 ^ 32) (har : arena.length ≤ 16384)
    (hf : FrameArgs h arena f a b) : TasksRep (v1 h f.code.toUInt64 a b) arena (f :: fs) := by
  have hg : (bget h 5).toNat < 4096 := by rw [r.1]; exact hfs
  obtain ⟨L, T, E5, U⟩ := v1_eff h f.code.toUInt64 a b hg hl
  obtain ⟨et, es, ea⟩ := v1_agree h f.code.toUInt64 a b hg hl
  obtain ⟨r5, rl, rk⟩ := r
  refine ⟨by rw [E5, U64.toNat_add _ _ (by simp; omega)]; simp; omega, by simp; omega, fun k hk => ?_⟩
  cases k with
  | zero =>
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
    rw [← r5, T]
    exact ⟨rfl, frameArgs_frame et hn es ea har _ _ _ hf⟩
  | succ k =>
    simp only [List.length_cons, List.getElem_cons_succ] at hk ⊢
    rw [show fs.length + 1 - 1 - (k + 1) = fs.length - 1 - k by omega]
    have tk : taskAt (v1 h f.code.toUInt64 a b) (fs.length - 1 - k) = taskAt h (fs.length - 1 - k) :=
      taskAt_frame _ (fun c hc => U _ (by rw [taskCell _ (by omega) c hc]; omega)
        (Or.inl (by rw [taskCell _ (by omega) c hc, r5]; omega)))
    rw [tk]
    exact ⟨(rk k (by omega)).1, frameArgs_frame et hn es ea har _ _ _ (rk k (by omega)).2⟩

/-- **pop**: a running machine with `Rep` on `f :: fs` steps into the handler of `f` with the decoded arguments -/
theorem step_top {h : Buf} {st : St} {f : Frame} {fs : List Frame} (r : TasksRep h st.arena (f :: fs)) (hl : 12352 ≤ h.length)
    (hn : (bget h 7).toNat < 2 ^ 32) (har : st.arena.length ≤ 16384) :
    let t := taskAt h fs.length
    step h = v96 (bset h 5 fs.length.toUInt64) f.code.toUInt64 t.a t.b ∧ FrameArgs h st.arena f t.a t.b ∧
      TasksRep (bset h 5 fs.length.toUInt64) st.arena fs := by
  intro t
  obtain ⟨r5, rl, rk⟩ := r
  simp only [List.length_cons] at r5 rl
  have g1 : bget h 5 - 1 = fs.length.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), r5]; simp; omega
  have t0 := rk 0 (by simp)
  simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero] at t0
  refine ⟨?_, t0.2, ?_⟩
  · simp only [step, g1, t, taskAt] at t0 ⊢
    rw [show (d1 + 3 * fs.length.toUInt64 : UInt64) = d1 + 3 * fs.length.toUInt64 + 0 by simp] at t0
    rw [← t0.1]
    simp
  · have u5 : (5 : UInt64).toNat = 5 := rfl
    refine ⟨by rw [bget_bset_eq _ _ _ _ rfl (by rw [u5]; omega)]; simp; omega, by omega, fun k hk => ?_⟩
    have tk : taskAt (bset h 5 fs.length.toUInt64) (fs.length - 1 - k) = taskAt h (fs.length - 1 - k) :=
      taskAt_frame _ (fun c hc => bget_bset_other _ _ _ _ (by rw [taskCell _ (by omega) c hc, u5]; omega))
    have := rk (k + 1) (by simp; omega)
    simp only [List.length_cons, List.getElem_cons_succ, show fs.length + 1 - 1 - (k + 1) = fs.length - 1 - k by omega] at this
    rw [tk]
    refine ⟨this.1, frameArgs_frame ⟨bget_bset_other _ _ _ _ (by rw [u5]; decide), fun i hi => bget_bset_other _ _ _ _ (by rw [u5]; omega)⟩ hn
      (fun i hi _ => bget_bset_other _ _ _ _ (by rw [u5]; omega)) (fun i hi _ => bget_bset_other _ _ _ _ (by rw [u5]; omega)) har _ _ _ this.2⟩

/-! ## component frames: each part of `Rep` reads a fixed set of cells -/
/-- cells in `[lo, hi)` agree -/
def RegAgree (h h' : Buf) (lo hi : Nat) : Prop := ∀ i : UInt64, lo ≤ i.toNat → i.toNat < hi → bget h' i = bget h i

theorem rowCell (i : Nat) (hi : i < 1024) (k : UInt64) (hk : k.toNat < 4) : (d9 + 4 * i.toUInt64 + k).toNat = ly%bnd + 4 * i + k.toNat := by
  have e4 : (4 * i.toUInt64).toNat = 4 * i := by rw [UInt64.toNat_mul]; simp; omega
  rw [UInt64.toNat_add, UInt64.toNat_add, e4]; simp [show d9.toNat = ly%bnd from rfl]; omega

theorem binds_frameN {h h' : Buf} {bs : List Bd} (r : BindsRep h bs) (e4 : bget h' 4 = bget h 4) (er : RegAgree h h' ly%bnd ly%hsh)
    (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') : BindsRep h' bs := by
  obtain ⟨r4, rl, rk⟩ := r
  refine ⟨by rw [e4]; exact r4, rl, fun i hi => ?_⟩
  have c : ∀ k : UInt64, k.toNat < 4 → bget h' (d9 + 4 * i.toUInt64 + k) = bget h (d9 + 4 * i.toUInt64 + k) :=
    fun k hk => er _ (by rw [rowCell i (by omega) k hk]; omega) (by rw [rowCell i (by omega) k hk]; omega)
  have c0 := c 0 (by decide); simp only [UInt64.add_zero] at c0
  obtain ⟨a0, a1, a2, a3⟩ := rk i hi
  exact ⟨by rw [c0]; exact nameAt_frameN et (by omega) a0, by rw [c 1 (by decide)]; exact a1, by rw [c 2 (by decide)]; exact a2.frame es,
    by rw [c 3 (by decide)]; exact a3⟩

theorem binds_frame {h h' : Buf} {bs : List Bd} (r : BindsRep h bs) (e4 : bget h' 4 = bget h 4) (er : RegAgree h h' ly%bnd ly%hsh)
    (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') : BindsRep h' bs := binds_frameN r e4 er et.n hn es

theorem defCell (j : Nat) (hj : j < ly%cap) (k : UInt64) (hk : k.toNat < 8) : (d7 + 8 * j.toUInt64 + k).toNat = 147520 + 8 * j + k.toNat := by
  have e8 : (8 * j.toUInt64).toNat = 8 * j := by rw [UInt64.toNat_mul]; simp; omega
  rw [UInt64.toNat_add, UInt64.toNat_add, e8]; simp [show d7.toNat = 147520 from rfl]; omega

theorem parCell (s : UInt64) (i : Nat) (hs : s.toNat + i < ly%npar) : (d6 + s + i.toUInt64).toNat = ly%par + s.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_add, show (d6 : UInt64).toNat = ly%par from rfl]; simp; omega

theorem parCell0 (i : Nat) (hi : i < ly%npar) : (d6 + i.toUInt64).toNat = ly%par + i := by
  rw [UInt64.toNat_add, show (d6 : UInt64).toNat = ly%par from rfl]; simp; omega

theorem shRow0 (k : Nat) (hk : k < 8192) : (d6 + d8 + 3 * k.toUInt64).toNat = ly%shp + 3 * k := by
  have e3 : (3 * k.toUInt64).toNat = 3 * k := by rw [UInt64.toNat_mul]; simp; omega
  rw [UInt64.toNat_add, e3, show (d6 + d8 : UInt64).toNat = ly%shp from rfl]; omega

theorem row_frameN {h h' : Buf} {j : Nat} {d : DefR} (hj : j < ly%cap) (r : RowRep h j d) (er : RegAgree h h' 147520 ly%bnd)
    (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') : RowRep h' j d := by
  have c : ∀ k : UInt64, k.toNat < 8 → bget h' (d7 + 8 * j.toUInt64 + k) = bget h (d7 + 8 * j.toUInt64 + k) :=
    fun k hk => er _ (by rw [defCell j hj k hk]; omega) (by rw [defCell j hj k hk]; omega)
  have c0 := c 0 (by decide); simp only [UInt64.add_zero] at c0
  have a5 := r.pfit
  refine {
    name := by rw [c0]; exact defAt_frameN et (by omega) r.name, npw := by rw [c 1 (by decide)]; exact r.npw,
    nni := by rw [c 2 (by decide)]; exact r.nni, res := by rw [c 3 (by decide)]; exact r.res.frame es,
    loop := by rw [c 4 (by decide)]; exact r.loop, nparams := by rw [c 6 (by decide)]; exact r.nparams,
    pfit := by rw [c 5 (by decide)]; exact a5, params := fun i hi => ?_ }
  rw [c 5 (by decide), er _ (by rw [parCell _ _ (by omega)]; omega) (by rw [parCell _ _ (by omega)]; omega)]
  exact (r.params i hi).frame es

theorem rowZero_frame {h h' : Buf} {j : Nat} (hj : j < ly%cap) (r : RowZero h j) (er : RegAgree h h' 147520 ly%bnd) : RowZero h' j :=
  fun k hk => by rw [er _ (by rw [defCell j hj k hk]; omega) (by rw [defCell j hj k hk]; omega)]; exact r k hk

theorem shRowK (i : Nat) (hi : i < 8192) (k : UInt64) (hk : k.toNat < 3) :
    (d6 + d8 + 3 * i.toUInt64 + k).toNat = ly%shp + 3 * i + k.toNat := by
  have e3 : (3 * i.toUInt64).toNat = 3 * i := by rw [UInt64.toNat_mul]; simp; omega
  rw [UInt64.toNat_add, UInt64.toNat_add, e3, show (d6 + d8 : UInt64).toNat = ly%shp from rfl]; omega

theorem defs_frameN {h h' : Buf} {st : St} {b : Bool} (r : DefsRep h st b) (e12 : bget h' 12 = bget h 12) (e27 : bget h' 27 = bget h 27)
    (e26 : bget h' 26 = bget h 26)
    (er : RegAgree h h' 147520 ly%bnd) (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h')
    (eb : RegAgree h h' ly%hsh ly%tok) : DefsRep h' st b := by
  have hlen := r.len
  have r27 := r.pfreeLe; have rd := r.row; have rc := r.curRow; have rH := r.hashRows
  obtain ⟨rs26, rs, rsd⟩ := r.shRows
  have c5 : ∀ j, j < ly%cap → bget h' (d7 + 8 * j.toUInt64 + 5) = bget h (d7 + 8 * j.toUInt64 + 5) :=
    fun j hj => er _ (by rw [defCell j hj 5 (by decide), show (5 : UInt64).toNat = 5 from rfl]; omega)
      (by rw [defCell j hj 5 (by decide), show (5 : UInt64).toNat = 5 from rfl]; omega)
  have hH' := hashRep_frame hlen rH eb
      (fun i hi => er _ (by rw [slot7Cell i hi]; omega) (by rw [slot7Cell i hi]; omega))
  refine {
    nDefs := by rw [e12]; exact r.nDefs, defsLe := r.defsLe, pfreeLe := by rw [e27]; exact r27,
    row := fun j hj => ⟨row_frameN (by have := r.defsLe; omega) (rd j hj).1 er et hn es, by rw [c5 j (by have := r.defsLe; omega), e27]; exact (rd j hj).2⟩,
    curRow := ?_, below := fun e j hj => ?_, zeroAbove := fun j h1 h2 => rowZero_frame h2 (r.zeroAbove j h1 h2) er,
    pfreeZero := fun i h1 h2 => by
      rw [er _ (by rw [parCell0 i h2]; omega) (by rw [parCell0 i h2]; omega)]; exact r.pfreeZero i (by rw [← e27]; exact h1) h2,
    hashRows := hH',
    shRows := ⟨by rw [e26]; exact rs26, fun k h1 h2 => by rw [es _ (by rw [shRow0 k h2]; omega) (by rw [shRow0 k h2]; omega)]; exact rs k (by rw [← e26]; exact h1) h2,
    (fun k hk => by
      rw [e26] at hk
      obtain ⟨l, r, a, b, w⟩ := rsd k hk
      have c : ∀ q : UInt64, q.toNat < 3 → bget h' (d6 + d8 + 3 * k.toUInt64 + q) = bget h (d6 + d8 + 3 * k.toUInt64 + q) :=
        fun q hq => es _ (by rw [shRowK k (by omega) q hq]; omega) (by rw [shRowK k (by omega) q hq]; omega)
      have c0 := c 0 (by decide); simp only [UInt64.add_zero] at c0
      exact ⟨l, r, by rw [c0]; exact a.frame es, by rw [c 1 (by decide)]; exact b.frame es, by rw [c 2 (by decide)]; exact w⟩)⟩ }
  rotate_left
  · subst e; simp only [ite_true] at rc; rw [c5 j (by have := r.defsLe; omega), c5 _ rc.2]; exact r.below rfl j hj
  cases b with
  | true =>
    simp only [ite_true] at rc ⊢
    have hl := rc.2
    exact ⟨⟨row_frameN hl rc.1.1 er et hn es, by rw [c5 _ hl, e27]; exact rc.1.2⟩, hl⟩
  | false => simp only [Bool.false_eq_true, ite_false] at rc ⊢; exact fun hl => rowZero_frame hl (rc hl) er

theorem defs_frame {h h' : Buf} {st : St} {b : Bool} (r : DefsRep h st b) (e12 : bget h' 12 = bget h 12) (e27 : bget h' 27 = bget h 27)
    (e26 : bget h' 26 = bget h 26)
    (er : RegAgree h h' 147520 ly%bnd) (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') :
    DefsRep h' st b := defs_frameN r e12 e27 e26 er et.n hn es (fun i a _ => et.2 i a)

theorem arena_frame {h h' : Buf} {arena vals : List RN} (r : ArenaRep h arena vals) (e8 : bget h' 8 = bget h 8)
    (e9 : bget h' 9 = bget h 9) (er : RegAgree h h' 12352 147520) (es : ShTabAgree h h') : ArenaRep h' arena vals := by
  obtain ⟨I, rI⟩ := r.exI
  have hI := rI.recs; have hR := rI.ops; have hD := rI.opsInj; have hX := rI.opsSep; have ral := rI.arenaLe; have rvl := rI.valsLe
  have ea : ArenaAgree h h' := fun i a b => er i (by omega) b
  have op : ∀ k, k < 4096 → opAt h' k = opAt h k := fun k hk => er _ (by rw [d3k k hk]; omega) (by rw [d3k k hk]; omega)
  refine ArenaRepI.rep (I := I) {
    nArena := by rw [e9]; exact rI.nArena, arenaLe := ral, nVals := by rw [e8]; exact rI.nVals, valsLe := rvl,
    recs := fun u hu => ?_, ops := fun k hk => ?_, opsInj := fun k1 k2 h1 h2 e => ?_, opsSep := fun k1 k2 h1 h2 h12 => ?_ }
  · obtain ⟨a, b, c⟩ := hI u hu
    obtain ⟨t, et⟩ := a.head
    refine ⟨a.frame (fun k hk => ?_) (recAgree_of ea (fun v hv => ?_)) es, b, c⟩
    · have hu' : (u.toUInt64).toNat = u := by simp; omega
      show bget h' _ = bget h _
      exact ea _ (by rw [recK _ k (by omega) (by omega)]; omega) (by rw [recK _ k (by omega) (by omega)]; omega)
    · have := c v (List.mem_of_mem_tail hv); omega
  · simp only [op (vals.length - 1 - k) (by omega)]; exact hR k hk
  · rw [op _ (by omega), op _ (by omega)] at e; exact hD k1 k2 h1 h2 e
  · rw [op _ (by omega), op _ (by omega)]; exact hX k1 k2 h1 h2 h12

theorem out_frame {h h' ts : Buf} {out : List UInt64} (r : OutRep h ts out) (e : h'.drop ly%hsh = h.drop ly%hsh) :
    OutRep h' ts out := by
  obtain ⟨rl, rk⟩ := r
  have l1 : h'.length = h.length := by
    have := congrArg List.length e; simp at this; omega
  refine ⟨by rw [l1]; exact rl, ?_⟩
  have d1 : ∀ l : Buf, l.drop (ly%tok + ts.length + 1) = (l.drop ly%hsh).drop (1024 + ts.length + 1) := by
    intro l; rw [List.drop_drop]; congr 1; omega
  rw [d1, e, ← d1]; exact rk

theorem drop_up {a b : Buf} (e : a.drop ly%hsh = b.drop ly%hsh) : a.drop ly%tok = b.drop ly%tok := by
  have := congrArg (List.drop 1024) e
  simpa [List.drop_drop] using this

theorem out_frameT {h h' ts : Buf} {out : List UInt64} (r : OutRep h ts out) (e : h'.drop ly%tok = h.drop ly%tok) :
    OutRep h' ts out := by
  obtain ⟨rl, rk⟩ := r
  have l1 : h'.length = h.length := by
    have := congrArg List.length e; simp at this; omega
  refine ⟨by rw [l1]; exact rl, ?_⟩
  have d1 : ∀ l : Buf, l.drop (ly%tok + ts.length + 1) = (l.drop ly%tok).drop (ts.length + 1) := by
    intro l; rw [List.drop_drop, Nat.add_assoc]
  rw [d1, e, ← d1]; exact rk

theorem tokensAt_frameN {h h' ts : Buf} (r : TokensAt h ts) (et : TokAgreeN h h') (hts : ts.length < 2 ^ 24) : TokensAt h' ts := by
  have a := r.word; have b := r.sent0; have c := r.sent2; have d := r.count
  have d' : (bget h 7).toNat = ts.length := by rw [d]; simp; omega
  refine { word := fun i hi => ?_, sent0 := ?_, sent2 := ?_, count := by rw [et.1]; exact d }
  · rw [et.2 _ (by rw [d11a _ (by simp; omega)]; omega) (by rw [d11a _ (by simp; omega)]; simp; omega)]; exact a i hi
  · rw [et.2 _ (by rw [d11a _ (by simp; omega)]; omega) (by rw [d11a _ (by simp; omega)]; simp; omega)]; exact b
  · rw [et.2 _ (by rw [d11a1 _ (by simp; omega)]; omega) (by rw [d11a1 _ (by simp; omega)]; simp; omega)]; exact c

theorem tokensAt_frame {h h' ts : Buf} (r : TokensAt h ts) (et : TokAgree h h') (hts : ts.length < 2 ^ 24) : TokensAt h' ts :=
  tokensAt_frameN r et.n hts

/-! ## the frame lemma for `Rep` -/
/-- every cell in `[lo, hi)` satisfies `K` ("is kept") -/
abbrev Keeps (K : UInt64 → Prop) (lo hi : Nat) : Prop := ∀ (i : UInt64), lo ≤ i.toNat → i.toNat < hi → K i

/-- the default proof of a `Rep.frame` side condition "this component is kept": its cells are outside the change (`omega` on
`K`) and the state fields it reads are the same (`rfl`, or a hypothesis in scope) -/
macro "frame_keep" : tactic =>
  `(tactic| ((try refine Or.inl ?_); (repeat' apply And.intro)) <;> first | rfl | assumption | (intro i a b; (try dsimp only); omega))

/-- **the frame lemma**: `h'` agrees with `h` on the cells `K` (`e`) and from the token region on (`ed`). Every `Rep` component
whose cells are in `K` and whose state fields are unchanged is kept (the default, proved by `frame_keep`); a component that
changed is given by name: `r.frame e ed (arm := .inr proof)`. A new `Rep` field is one more argument here, with its default,
and no change at the sites that do not touch it. Cells per component: status 0, cursor 3, binds 4 + [ly%bnd, ly%hsh),
tasks 5 + [64, 12352) (+ the arena records), tokens 7 + [ly%hsh, ..), arena 8, 9 + [12352, 147520), nx 11,
defs 12, 26, 27 + [147520, ly%bnd), ty 25, stash 29, arm 30, sslot 32; all read the shape table [ly%shp, ly%bnd). -/
theorem Rep.frame {h h' ts : Buf} {st st' : St} {fs fs' : List Frame} (r : Rep h ts st fs) {K : UInt64 → Prop}
    (e : ∀ (i : UInt64), K i → bget h' i = bget h i) (ed : h'.drop ly%hsh = h.drop ly%hsh)
    (tokens : (Keeps K 7 8) ∧ (Keeps K ly%hsh (2 ^ 64)) := by frame_keep)
    (shapes : Keeps K ly%shp ly%bnd := by frame_keep)
    (status : ((Keeps K 0 1) ∧ (st'.acc = st.acc)) ∨ (bget h' 0 = (if st'.acc then 2 else 1)) := by frame_keep)
    (toks : ((Keeps K 3 4) ∧ (st'.toks = st.toks)) ∨ (TokAt h' (bget h' 3) st'.toks) := by frame_keep)
    (nx : ((Keeps K 11 12) ∧ (st'.nx = st.nx)) ∨ (bget h' 11 = st'.nx.toUInt64) := by frame_keep)
    (binds : ((Keeps K 4 5) ∧ (Keeps K ly%bnd ly%hsh) ∧ (st'.binds = st.binds)) ∨ (BindsRep h' st'.binds) := by frame_keep)
    (defs : ((Keeps K 12 13) ∧ (Keeps K 26 28) ∧ (Keeps K 147520 ly%bnd) ∧ (st'.defs = st.defs) ∧ (st'.cur = st.cur) ∧
      (inDefF fs' = inDefF fs)) ∨ (DefsRep h' st' (inDefF fs')) := by frame_keep)
    (arena : ((Keeps K 8 10) ∧ (Keeps K 12352 147520) ∧ (st'.arena = st.arena) ∧ (st'.vals = st.vals)) ∨
      (ArenaRep h' st'.arena st'.vals) := by frame_keep)
    (ty : ((Keeps K 25 26) ∧ (st'.ty = st.ty)) ∨ (∀ (s : Sh), st'.ty = some s → ShapeCode h' (bget h' 25) s) := by frame_keep)
    (stash : ((Keeps K 29 30) ∧ (st'.stash = st.stash)) ∨ (∀ (x : List Nat), st'.stash = some x → NameAt h' (bget h' 29) x) := by
      frame_keep)
    (arm : ((Keeps K 30 31) ∧ (st'.arm = st.arm)) ∨ (bget h' 30 = b01 st'.arm) := by frame_keep)
    (sslot : ((Keeps K 32 33) ∧ (st'.sslot = st.sslot)) ∨ (bget h' 32 = st'.sslot.toUInt64) := by frame_keep)
    (out : st'.out = st.out := by rfl)
    (tasks : ((Keeps K 5 6) ∧ (Keeps K 64 12352) ∧ (Keeps K 16448 147520) ∧ (st'.arena = st.arena) ∧ (fs' = fs)) ∨
      (TasksRep h' st'.arena fs') := by frame_keep) : Rep h' ts st' fs' := by
  have hn : (bget h 7).toNat < 2 ^ 32 := by have := r.tsLen; rw [r.tokens.count]; simp; omega
  have c : ∀ (i : UInt64), Keeps K i.toNat (i.toNat + 1) → bget h' i = bget h i := fun i k =>
    e i (k i (Nat.le_refl _) (Nat.lt_succ_self _))
  have et : TokAgree h h' := ⟨c 7 tokens.1, fun i hi => e i (tokens.2 i hi i.toNat_lt)⟩
  have es : ShTabAgree h h' := fun i a b => e i (shapes i a (by omega))
  exact {
    tokens := tokensAt_frame r.tokens et r.tsLen, tsLen := r.tsLen,
    status := status.elim (fun k => by rw [c 0 k.1, k.2]; exact r.status) id,
    toks := toks.elim (fun k => by rw [c 3 k.1, k.2]; exact tokAt_frame et hn r.toks) id,
    nx := nx.elim (fun k => by rw [c 11 k.1, k.2]; exact r.nx) id,
    binds := binds.elim (fun k => by
      obtain ⟨k4, kr, q⟩ := k
      rw [q]; exact binds_frame r.binds (c 4 k4) (fun i a b => e i (kr i a b)) et hn es) id,
    defs := defs.elim (fun k => by
      obtain ⟨k12, k26, kr, q1, q2, q3⟩ := k
      show DefTab h' st'.defs st'.cur (inDefF fs')
      rw [q1, q2, q3]
      exact defs_frame r.defs (c 12 k12) (e 27 (k26 27 (by decide) (by decide))) (e 26 (k26 26 (by decide) (by decide)))
        (fun i a b => e i (kr i a b)) et hn es) id,
    arena := arena.elim (fun k => by
      obtain ⟨k8, kr, q1, q2⟩ := k
      rw [q1, q2]
      exact arena_frame r.arena (e 8 (k8 8 (by decide) (by decide))) (e 9 (k8 9 (by decide) (by decide))) (fun i a b => e i (kr i a b)) es) id,
    ty := ty.elim (fun k s hs => by rw [c 25 k.1]; exact (r.ty s (k.2 ▸ hs)).frame es) id,
    stash := stash.elim (fun k x hx => by rw [c 29 k.1]; exact nameAt_frame et (by omega) (r.stash x (k.2 ▸ hx))) id,
    arm := arm.elim (fun k => by rw [c 30 k.1, k.2]; exact r.arm) id,
    sslot := sslot.elim (fun k => by rw [c 32 k.1, k.2]; exact r.sslot) id,
    out := by rw [out]; exact out_frame r.out ed,
    tasks := tasks.elim (fun k => by
      obtain ⟨k5, kr, ka, q1, q2⟩ := k
      rw [q1, q2]
      exact tasks_frame r.tasks (c 5 k5) (fun i a b => e i (kr i a (by have := r.tasks.2.1; omega))) et hn es
        (fun i a b => e i (ka i a b)) r.arena.arenaLe) id }

/-! ## Rep when only the task stack changed -/
theorem rep_tasks {h h' ts : Buf} {st : St} {fs fs' : List Frame} (r : Rep h ts st fs)
    (e : ∀ i : UInt64, i.toNat ≠ 5 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) (hT : TasksRep h' st.arena fs') (hd : inDefF fs' = inDefF fs) : Rep h' ts st fs' :=
  r.frame (K := fun i => (i.toNat ≠ 5) ∧ ((i.toNat < 64) ∨ (12352 ≤ i.toNat))) (fun i ⟨a, b⟩ => e i a b) ed (tasks := .inr hT)

/-- the status stays 0 through a push -/
theorem v1_zero (h : Buf) (c a b : UInt64) (h0 : bget h 0 = 0) : bget (v1 h c a b) 0 = 0 := by
  unfold v1
  split
  · rename_i hg
    have hgN := UInt64.lt_iff_toNat_lt.mp hg
    simp only [show d12.toNat = 4096 from rfl] at hgN
    have c0 := taskCell (bget h 5).toNat hgN 0 (by decide); have c1 := taskCell (bget h 5).toNat hgN 1 (by decide)
    have c2 := taskCell (bget h 5).toNat hgN 2 (by decide)
    simp only [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      show (2 : UInt64).toNat = 2 from rfl, UInt64.ofNat_toNat] at c0 c1 c2
    rw [bget_bset_other _ _ _ _ (by simp), bget_bset_other _ _ _ _ (by rw [c2]; simp), bget_bset_other _ _ _ _ (by rw [c1]; simp),
      bget_bset_other _ _ _ _ (by rw [c0]; simp)]; exact h0
  · rw [bget_bset]; split <;> simp_all

/-- a push that leaves the status nonzero succeeded (h[5] was below the capacity) -/
theorem v1_ok (h : Buf) (c a b : UInt64) (hs : bget (v1 h c a b) 0 ≠ 0) : (bget h 5).toNat < 4096 := by
  by_cases hc0 : (bget h 5).toNat < 4096
  · exact hc0
  exfalso
  have hc := hc0
  have : ¬ bget h 5 < d12 := fun x => hc (by have := UInt64.lt_iff_toNat_lt.mp x; exact this)
  apply hs; unfold v1; simp only [this, ite_false]; rw [bget_bset]; split <;> simp_all [bget, List.getD]

/-! ## tokens at the cursor -/
/-- a keyword cell (not 0 / 5 / 14) at the cursor is the spec token `.k t` -/
theorem tok_kw {h ts : Buf} {p t : UInt64} {toks : List Tok} (r : TokAt h p toks) (hT : TokensAt h ts) (hts : ts.length < 2 ^ 24)
    (hc : bget h (d11 + p) = t) (t0 : t ≠ 0) (t5 : t ≠ 5) (t14 : t ≠ 14) : ∃ rest, toks = .k t.toNat :: rest ∧ TokAt h (p + 1) rest := by
  cases r with
  | nil e =>
    exfalso; apply t0; rw [← hc, e, hT.count]; exact hT.sent0
  | kw t' _ b _ _ _ x => rw [b] at hc; subst hc; exact ⟨_, rfl, x⟩
  | num _ _ b => rw [b] at hc; exact absurd hc.symm t5
  | id _ a _ => rw [a.1] at hc; exact absurd hc.symm t14

/-- Rep when only the cursor h[3], h[5] and task records changed (the cursor now represents `toks'`) -/
theorem rep_tok {h h' ts : Buf} {st : St} {fs fs' : List Frame} {toks' : List Tok} (r : Rep h ts st fs)
    (e : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 3 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) (hK : TokAt h' (bget h' 3) toks') (hT : TasksRep h' st.arena fs')
    (hd : inDefF fs' = inDefF fs) : Rep h' ts { st with toks := toks' } fs' :=
  r.frame (K := fun i => (i.toNat ≠ 5) ∧ (i.toNat ≠ 3) ∧ ((i.toNat < 64) ∨ (12352 ≤ i.toNat))) (fun i ⟨a, b, c⟩ => e i a b c) ed
    (toks := .inr hK) (tasks := .inr hT)

end ParInv
