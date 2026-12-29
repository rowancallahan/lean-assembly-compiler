/- Nano/Run/AllocEV: the allocator's routines as the contracts that the proof about Gen's code composes.  `takeX` / `takeRoom`: a `jal ra` to `bnew` pushes a
block as `takeF` says, or leaves through the out-of-memory stub when there is no room.  Not used by Gen yet. -/
import Nano.Run.AllocRun
import Nano.Run.RoomRun
namespace Templates
open CallProbe SimW SafeRun

/-- `takeS` with its two kinds of failure: no room, or (never on a well-formed heap) a broken list; that one first, for the routine writes to the free
block before it looks for room on the stack -/
def takeF (hb κ sp : Nat) (H : Hp) : Except Fail (UInt64 × Hp) :=
  (ofO .stuck (hread hb H (H.top - 8))).bind fun d =>
    if d = 0 then ofO .room (takeS hb κ sp H) else (ofO .stuck (hread hb H (H.top - d.toNat))).bind fun _ => ofO .room (takeS hb κ sp H)

theorem takeF_ok (hb κ sp : Nat) (H : Hp) : toO (takeF hb κ sp H) = takeS hb κ sp H := by
  cases h : hread hb H (H.top - 8) with
  | none => simp [takeF, takeS, h, ofO, toO, Except.bind]
  | some d =>
    simp only [takeF, h, ofO, Except.bind]
    split
    · cases takeS hb κ sp H <;> rfl
    · rename_i h1
      cases h2 : hread hb H (H.top - d.toNat) with
      | none => simp [takeS, h, h1, h2, toO]
      | some n => cases takeS hb κ sp H <;> rfl

theorem link_x (s : St) (pc : Nat) {r : Nat} (hr : r ≠ 1) : (link s pc).x r = s.x r := by unfold link CallProbe.wr; simp [upd_ne _ _ hr]
theorem link_m (s : St) (pc : Nat) : (link s pc).m = s.m := by unfold link CallProbe.wr; simp

section
variable {KL : LayW} {C : List J} {pc L κ p nl hb E0 : Nat} {Inv G : St → Prop} {R W : Nat → Prop}

/-- the heap's cells up to the stack pointer are the target's work cells -/
theorem cells_of {s : St} {H : Hp} (L0 : Lay KL hb E0 p s) (O0 : FrameOK p nl s) (_ : HRel hb s H) : Cells KL hb (s.x 31).toNat := by
  obtain ⟨o1, o2, o3⟩ := O0; have := L0.top
  exact fun a h1 h2 h3 => L0.wok h1 (by omega) h3

/-- **`jal ra, bnew`** -/
theorem takeX (hI : InvOKH hb p Inv) (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hC : At C L (takeT 1 L κ)) (hL : L < C.length)
    (hC18 : C.length < 2 ^ 18) (hcb : ∀ s, Inv s → s.b + s.lo (pc + 1) < 2 ^ 64) :
    EVHwS KL C pc 1 p nl Inv hb E0 R W 1 (one fun _ => takeS hb κ) where
  stable := fun _ _ _ _ _ => rfl
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [one, Option.map_eq_some_iff, Prod.mk.injEq] at hS
    obtain ⟨⟨a, H1⟩, ht, rfl, rfl⟩ := hS
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R0
    have R0 : HRel hb s H := ⟨r1, r2, r3, r4, r5, r6⟩
    obtain ⟨o1, o2, o3⟩ := O0
    have h8 : hb + 8 ≤ H.top := by
      have h := ht; unfold takeS at h; obtain ⟨d, h1, -⟩ := Option.bind_eq_some_iff.1 h; have := hread_lt h1; omega
    have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
    have lm : (link s pc).m = s.m := link_m s pc
    obtain ⟨t1, t2, t3, t4⟩ := takeS_top ht r4 A0 (by omega)
    obtain ⟨k, s', r, T⟩ := take_HI (KL := KL) (s := link s pc) hC (by rw [lx 0 (by decide)]; exact z0)
      ⟨by rw [lx 30 (by decide)]; exact r5, fun a v h1 h2 h3 => by rw [lm]; exact r6 a v h1 h2 h3⟩ ⟨by omega, h8⟩ (by rw [lx 31 (by decide)]; omega)
      (by rw [lx 31 (by decide)]; exact ht) (by rw [lx 31 (by decide)]; exact cells_of L0 ⟨o1, o2, o3⟩ R0) hC18 r4 (by rw [lx 31 (by decide)]; exact L0.a31) A0
    obtain ⟨c1, c2⟩ := call_run hj (hcb s I0) L0.base.symm hL hC18 r
    have sr := sstar_of_run c1 c2
    obtain ⟨Hi, sp, top, t0, regs, mem⟩ := T
    rw [lx 31 (by decide)] at sp top mem
    rw [lm] at mem
    have x8 : s'.x 8 = s.x 8 := (regs 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 8 (by decide))
    have sl : ∀ k, k < nl → (s.x 31).toNat ≤ slotAddr p (s.x 8).toNat k := fun k hk => slotAddr_ge o1 o2 hk
    refine ⟨s', env, sr, hI s s' I0 x8 ((regs 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 28 (by decide)))
      ((regs 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 29 (by decide))) sr.star.b sr.star.w (fun y hy => ?_),
      ((regs 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 0 (by decide))).trans z0, by omega, rfl, ?_, x8, ?_, fun _ _ => rfl,
      ⟨r1, (by show hb ≤ H1.top; omega), (by show H1.top ≤ _; omega), t3, Hi⟩, t4, fun _ => by rw [t0, sp, top], fun y hy _ => mem y (.inr (by omega)) (by omega)⟩
    · refine mem y ?_ fun e => hy ⟨by omega, by omega⟩
      rcases Nat.lt_or_ge y hb with h | h
      · exact .inl h
      · exact .inr (by have : ¬ y < (s.x 8).toNat + 8 * p + 16 := fun h' => hy ⟨h, h'⟩; omega)
    · intro i hi; have : i = 0 := by omega
      subst this; exact top
    · intro k hk; show s'.m (slotAddr p (s'.x 8).toNat k) = env k
      have := sl k hk
      rw [x8, mem _ (.inr (by omega)) (by omega)]; exact F0 k hk

/-- the block does not fit: the check in front of new memory leaves to the stub `tgt`; nothing was written -/
theorem take_full {s : St} {H : Hp} {tgt : Nat} (hC : At C L (takeT tgt L κ)) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h8 : 8 ≤ H.top)
    (h0 : hread hb H (H.top - 8) = some 0) (hsp : (s.x 31).toNat < 2 ^ 62) (hκ : κ < 2 ^ 40) (hf : (s.x 31).toNat < H.top + 8 * (κ + 2))
    (ht : H.top ≤ (s.x 31).toNat) (wt : wok KL (H.top - 8)) (h1C : tgt < C.length) (hC18 : C.length < 2 ^ 18) :
    ∃ s', SStarX KL C (L, s) (tgt, s') ∧ s'.m = s.m ∧ ∀ r, r ≠ 5 → r ≠ 6 → s'.x r = s.x r := by
  obtain ⟨h1, h2⟩ := hI
  generalize hW : UInt64.ofNat ((κ + 2) * 8) = V at hC
  simp only [takeT, hW] at hC
  have p1 := hC.left
  have p2 := hC.right
  simp only [List.length_cons, List.length_nil] at p2
  have i0 := p1.at 0 (by simp); have i1 := p1.at 1 (by simp)
  simp at i0 i1
  have e8 : ea (s.x 30) (-8) = H.top - 8 := by unfold ea; omega
  have q1 := p2.right
  have q2 := q1.right
  simp only [List.length_cons, List.length_nil] at q1 q2
  have hdl := hread_lt h0
  have hdm : s.m (H.top - 8) = 0 := h2 _ _ hdl.1 hdl.2 (by simpa only [hread, hdl, and_self, ite_true] using h0)
  have hWn : V.toNat = (κ + 2) * 8 := by rw [← hW, UInt64.toNat_ofNat']; omega
  have j7 := p2.at 0 (by simp); simp at j7
  let s1 : St := ⟨upd (upd s.x 6 0) 5 (UInt64.ofNat (H.top - 8)), s.m, s.b, s.ly⟩
  have jj : ((L : Int) + 1 + 7).toNat = L + 8 := by omega
  have r1 : run C 3 (L, s) = some (L + 9, s1) := by
    simp [run, step, i0, i1, CallProbe.wr, e8, hdm, upd_ne, upd_same, hx0, jj, j7, s1]
  have g1 : SR KL C 3 (L, s) := by
    intro j hj c hc
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp [run] at hc; subst hc; simp only [SafeX, i0, e8]; exact ⟨by decide, by decide, by decide, by decide, by omega, wt⟩
    · simp [run, step, i0, CallProbe.wr] at hc; subst hc; simp [SafeX, i1]
    · simp [run, step, i0, i1, CallProbe.wr, e8, hdm, upd_ne, upd_same, hx0, jj] at hc; subst hc
      simp only [SafeX, j7, upd_ne _ _ (show (30 : Nat) ≠ 6 by decide)]; exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
  have z1 : s1.x 0 = 0 := by simp [s1, upd_ne, hx0]
  obtain ⟨s2, r2, x2, m2, b2⟩ := li_run (d := 6) s1 (by decide) z1 (by simpa using q1.left)
  have g2 := li_sr (K := KL) (d := 6) s1 (by decide) (by decide) z1 (by simpa using q1.left)
  have a30 : s2.x 30 = s.x 30 := by rw [x2]; simp [s1, upd_ne]
  have a31 : s2.x 31 = s.x 31 := by rw [x2]; simp [s1, upd_ne]
  have a6 : s2.x 6 = V := by rw [x2]; simp [upd_same]
  have hsum : (V + s.x 30).toNat = H.top + 8 * (κ + 2) := by rw [UInt64.toNat_add, hWn, h1]; omega
  have j0 := q2.at 0 (by simp); have j1 := q2.at 1 (by simp); have j2 := q2.at 2 (by simp); simp at j0 j1 j2
  let s3 : St := ⟨upd s2.x 6 (V + s.x 30), s2.m, s2.b, s2.ly⟩
  have c1 : ¬ (V + s.x 30).toNat ≤ (s.x 31).toNat := by omega
  have al : aluf 1 V (s.x 30) = V + s.x 30 := by simp [aluf, OpTab.row]
  have t1 : step C (L + 8 + 1 + (liT 6 V).length, s2) = some (L + 8 + 1 + (liT 6 V).length + 1, s3) := by
    simp [step, j0, CallProbe.wr, a6, a30, al, s3]
  have t2 : step C (L + 8 + 1 + (liT 6 V).length + 1, s3) = some (L + 8 + 1 + (liT 6 V).length + 2, s3) := by
    rw [s_bgeu_f j1 (by simp only [s3, upd_same, upd_ne _ _ (show (31 : Nat) ≠ 6 by decide), a31]; exact c1)]
  have t3 : step C (L + 8 + 1 + (liT 6 V).length + 2, s3) = some (tgt, s3) := by rw [s_jal j2]; simp [CallProbe.wr]; omega
  have hl := (List.getElem?_eq_some_iff.1 j2).1
  refine ⟨s3, (sstar_of_run (run_add' r1 (by simpa using r2)) (g1.add r1 (by simpa using g2))).trans ?_, by simp only [s3]; rw [m2], fun r r5 r6 => ?_⟩
  · rw [show L + 9 + (liT 6 V).length = L + 8 + 1 + (liT 6 V).length by omega]
    exact .head (by simp [SafeX, j0]) t1 (.head (by simp [SafeX, j1]) t2 (.head (by simp only [SafeX, j2]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega) t3 (.refl _)))
  · simp only [s3, upd_ne _ _ r6]; rw [x2]; simp only [upd_ne _ _ r6, s1, upd_ne _ _ r5]

/-- **`jal ra, bnew` without room**: to the out-of-memory stub, word 1 -/
theorem takeRoom (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hC : At C L (takeT 1 L κ))
    (hL : L < C.length) (hκ : κ < 2 ^ 40) (hC18 : C.length < 2 ^ 18) :
    CapW .room 1 KL C pc p nl Inv G hb E0 R (oneF fun _ => takeF hb κ) where
  stable := fun _ _ _ _ _ => rfl
  cap := fun s env H I0 z0 F0 O0 R0 L0 A0 hS => by
    replace hS := map_cap hS
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R0
    have R0 : HRel hb s H := ⟨r1, r2, r3, r4, r5, r6⟩
    have cl := cells_of L0 O0 R0
    obtain ⟨o1, o2, o3⟩ := O0
    have a31 := L0.a31
    have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
    have lm : (link s pc).m = s.m := link_m s pc
    have pcl := (List.getElem?_eq_some_iff.1 hj).1
    have h1C : 1 < C.length := by
      have := (List.getElem?_eq_some_iff.1 ((hC 1 (by simp [takeT])).trans (by simp [takeT]; rfl))).1; omega
    have j1 : SStarX KL C (pc, s) (L, link s pc) := .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
      (by rw [s_jal hj]; simp only [link]; congr 2; omega) (.refl _)
    have hHI : HI hb H (link s pc) := ⟨by rw [lx 30 (by decide)]; exact r5, fun a v h1 h2 h3 => by rw [lm]; exact r6 a v h1 h2 h3⟩
    have l31 : ((link s pc).x 31).toNat = (s.x 31).toNat := by rw [lx 31 (by decide)]
    have lz : (link s pc).x 0 = 0 := by rw [lx 0 (by decide)]; exact z0
    simp only [takeF] at hS
    cases h : hread hb H (H.top - 8) with
    | none => rw [h] at hS; cases hS
    | some d =>
    have hdl := hread_lt h
    rw [h] at hS; simp only [ofO, Except.bind] at hS
    -- the end that both cases share: the invariant holds in a state that differs from `s` only between the heap's start and the frame
    have fin : ∀ s', SStarX KL C (L, link s pc) (1, s') → s'.x 0 = 0 → s'.x 8 = s.x 8 → s'.x 28 = s.x 28 → s'.x 29 = s.x 29 →
        (∀ y, ¬ (hb ≤ y ∧ y < (s.x 8).toNat + 8 * p + 16) → s'.m y = s.m y) → ∃ s', SStarX KL C (pc, s) (1, s') ∧ G s' ∧ s'.x 0 = 0 := fun s' r z e8 e28 e29 hm =>
      ⟨s', j1.trans r, hG _ (hI s s' I0 e8 e28 e29 (j1.trans r).star.b (j1.trans r).star.w hm), z⟩
    -- the block is taken, its address finds no room
    have push : ∀ a H1, takeS hb κ ((s.x 31).toNat + 8) H = some (a, H1) → (s.x 31).toNat < H1.top + 8 → ∃ s', SStarX KL C (pc, s) (1, s') ∧ G s' ∧ s'.x 0 = 0 := by
      intro a H1 ht hf
      obtain ⟨k, s1, e1, g1, hp, hi1, -, h31, regs, mem⟩ := take_pre (KL := KL) (s := link s pc) hC lz hHI ⟨by omega, by omega⟩ (by rw [l31]; omega) (by rw [l31]; exact ht)
        (by rw [l31]; exact cl) hC18 r4 (by rw [l31]; exact a31) A0
      have hl := (List.getElem?_eq_some_iff.1 (hp.right.at 0 (by simp))).1
      simp only [pushA_len] at hl
      have s31 : (s1.x 31).toNat = (s.x 31).toNat := by rw [h31, l31]
      have r9 := push_oom_srun (K := KL) (s := s1) (tgt := 1) (by simpa [pushA] using hp.left) (by rw [s31]; exact hrel_sp R0) (by rw [s31, hi1.1]; exact hf)
        h1C hC18 (by omega)
      obtain ⟨t1, t2, -, -⟩ := takeS_top ht r4 A0 (by omega)
      have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s1.x r = s.x r := fun r q1 q5 q6 q7 q30 q31 => (regs r q5 q6 q7 q30 q31).trans (lx r q1)
      refine fin _ ((sstar_of_run e1 g1).trans r9) ?_ ?_ ?_ ?_ fun y hy => ?_
      · simp only [upd_ne _ _ (show (0 : Nat) ≠ 31 by decide)]; rw [rg 0] <;> first | exact z0 | decide
      · simp only [upd_ne _ _ (show (8 : Nat) ≠ 31 by decide)]; exact rg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [upd_ne _ _ (show (28 : Nat) ≠ 31 by decide)]; exact rg 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [upd_ne _ _ (show (29 : Nat) ≠ 31 by decide)]; exact rg 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · show s1.m y = s.m y
        rw [mem y ?_, lm]
        rcases Nat.lt_or_ge y hb with h | h
        · exact .inl h
        · exact .inr (by have : ¬ y < (s.x 8).toNat + 8 * p + 16 := fun h' => hy ⟨h, h'⟩; omega)
    split at hS
    · rename_i hd0; subst hd0
      cases e : takeS hb κ (s.x 31).toNat H with
      | some _ => rw [e] at hS; cases hS
      | none =>
        have hno : ¬ (H.top + 8 * (κ + 2) + 8 ≤ (s.x 31).toNat) := fun hc => by
          simp only [takeS, h, Option.bind_some, ite_true] at e; rw [ite_eq_left ⟨hc, by omega, hκ⟩] at e; cases e
        by_cases hfit : H.top + 8 * (κ + 2) ≤ (s.x 31).toNat
        · obtain ⟨a, H1, ht, hT⟩ : ∃ a H1, takeS hb κ ((s.x 31).toNat + 8) H = some (a, H1) ∧ H1.top = H.top + 8 * (κ + 2) := by
            refine ⟨_, _, by simp only [takeS, h, Option.bind_some, ite_true]; rw [ite_eq_left ⟨by omega, by omega, hκ⟩], rfl⟩
          exact push a H1 ht (by omega)
        · obtain ⟨s', r, hm, hx⟩ := take_full (KL := KL) (s := link s pc) hC lz hHI (by omega) h (by rw [l31]; omega) hκ (by rw [l31]; omega) (by rw [l31]; exact r3)
            (cl _ hdl.1 (by omega) (by omega)) h1C hC18
          exact fin s' r ((hx 0 (by decide) (by decide)).trans lz) ((hx 8 (by decide) (by decide)).trans (lx 8 (by decide)))
            ((hx 28 (by decide) (by decide)).trans (lx 28 (by decide))) ((hx 29 (by decide) (by decide)).trans (lx 29 (by decide))) fun y _ => by rw [hm, lm]
    · rename_i hd0
      cases hn : hread hb H (H.top - d.toNat) with
      | none => rw [hn] at hS; cases hS
      | some n =>
        rw [hn] at hS; simp only at hS
        have hf : ¬ H.top + 8 ≤ (s.x 31).toNat := fun hc => by
          simp only [takeS, h, Option.bind_some, hd0, hc, hn, ite_false, ite_true, Option.map_some] at hS; cases hS
        obtain ⟨H1, ht, hT⟩ := takeS_reuse (hb := hb) (κ := κ) (sp := (s.x 31).toNat + 8) h hd0 (by omega) hn
        exact push _ H1 ht (by omega)

/-! ## `let s := free j`: three words, `ld t0, slot j; jal ra, free; sd x0, slot s` -/

/-- the block in slot `j` is given back; the value is 0.  `none`: no block there -/
def freeS (hb j : Nat) : SemW := fun env _ H => (bufInfo hb H (env j)).bind fun _ => (giveS hb (env j) H).map fun H' => ([0], H')

/-- the state behind the three words: slot `k0` holds 0, the rest of the frame and t6 are as before -/
theorem freeMid {j k0 : Nat} (hI : InvOKH hb p Inv) (h0 : C[pc]? = some (.ld 5 8 (slotOff p j))) (hj : C[pc + 1]? = some (.jal 1 ((L : Int) - ((pc + 1 : Nat) : Int))))
    (h2 : C[pc + 2]? = some (.sd 0 8 (slotOff p k0))) (hC : At C L giveT) (hL : L < C.length) (hC18 : C.length < 2 ^ 18)
    (hcb : ∀ s, Inv s → s.b + s.lo (pc + 1 + 1) < 2 ^ 64) (jn : j < nl) (kn : k0 < nl) (hnl : nl < 251)
    {s : St} {env : Env} {H H' : Hp} {u : List UInt64} (I0 : Inv s) (z0 : s.x 0 = 0) (F0 : Frame p nl s env) (O0 : FrameOK p nl s) (R0 : HRel hb s H)
    (L0 : Lay KL hb E0 p s) (A0 : HAl H) (hS : freeS hb j env (s.x 31).toNat H = some (u, H')) :
    ∃ s', SStarX KL C (pc, s) (pc + 3, s') ∧ Inv s' ∧ s'.x 0 = 0 ∧ s'.x 31 = s.x 31 ∧ s'.x 8 = s.x 8 ∧ u = [0] ∧ Frame p nl s' (setW env k0 1 u) ∧
      HRel hb s' H' ∧ HAl H' ∧ ∀ a, (s.x 31).toNat ≤ a → a ≠ slotAddr p (s.x 8).toNat k0 → s'.m a = s.m a := by
  obtain ⟨o1, o2, o3⟩ := O0
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R0
  simp only [freeS, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hS
  obtain ⟨⟨len, cap⟩, hb', H1, hg, rfl, rfl⟩ := hS
  have al5 : hb ≤ (env j).toNat ∧ (env j).toNat % 8 = 0 := by
    unfold bufInfo at hb'; split at hb'
    · assumption
    · cases hb'
  obtain ⟨b1, -, -, b4, b5⟩ := bufInfo_spec hb'
  have g := hg
  simp only [giveS, Option.map_eq_some_iff] at g
  obtain ⟨d, hd, hH⟩ := g
  have hdl := hread_lt hd
  have eo : ∀ (k : Nat) (x : UInt64), x = s.x 8 → k < nl → ea x (slotOff p k) = slotAddr p (s.x 8).toNat k := fun k x e hk => by
    subst e; unfold ea slotAddr; rfl
  have w1 := slotT_wok (k := j) L0 ⟨o1, o2, o3⟩ (by omega) jn hnl
  have w2 := slotT_wok (k := k0) L0 ⟨o1, o2, o3⟩ (by omega) kn hnl
  -- ld
  let s1 : St := ⟨upd s.x 5 (env j), s.m, s.b, s.ly⟩
  have t0 : step C (pc, s) = some (pc + 1, s1) := by simp only [step, h0, Option.bind_some, eo j _ rfl jn, CallProbe.wr]; rw [F0 j jn]; rfl
  have a0 : SafeX KL C (pc, s) := by simp only [SafeX, h0, eo j _ rfl jn]; exact ⟨by decide, by decide, w1.2.1, w1.2.2.1, w1.2.2.2, w1.1⟩
  have I1 : Inv s1 := hI s s1 I0 (by simp [s1, upd_ne]) (by simp [s1, upd_ne]) (by simp [s1, upd_ne]) rfl rfl fun _ _ => rfl
  -- the routine
  have lx : ∀ r, r ≠ 1 → r ≠ 5 → (link s1 (pc + 1)).x r = s.x r := fun r h1 h5 => by rw [link_x _ _ h1]; simp [s1, upd_ne _ _ h5]
  have l5 : (link s1 (pc + 1)).x 5 = env j := by rw [link_x _ _ (by decide)]; simp [s1, upd_same]
  have cl := cells_of L0 ⟨o1, o2, o3⟩ (H := H) ⟨r1, r2, r3, r4, r5, r6⟩
  obtain ⟨s2, r, Hi, hx, hm⟩ := give_HI (K := KL) (s := link s1 (pc + 1)) hC ⟨by rw [lx 30 (by decide) (by decide)]; exact r5, fun a v h1 h2 h3 => by
      rw [link_m]; exact r6 a v h1 h2 h3⟩ (by omega) (fun a h1 h2 h3 => cl a h1 (by omega) h3) r4 (by rw [l5]; exact al5) (by rw [l5]; omega) (by rw [l5]; exact hg)
  obtain ⟨c1, c2⟩ := call_run hj (hcb s1 I1) L0.base.symm hL hC18 r
  have sr := (SStarX.head a0 t0 (.refl _)).trans (sstar_of_run c1 c2)
  have x2 : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → s2.x r = s.x r := fun r h1 h5 h6 => (hx r h6).trans (lx r h1 h5)
  rw [link_m] at hm
  have T1 : H1.top = H.top := by rw [← hH]
  -- sd
  let s3 : St := ⟨s2.x, upd s2.m (slotAddr p (s.x 8).toNat k0) 0, s2.b, s2.ly⟩
  have z2 : s2.x 0 = 0 := (x2 0 (by decide) (by decide) (by decide)).trans z0
  have e2 := eo k0 (s2.x 8) (x2 8 (by decide) (by decide) (by decide)) kn
  have t2 : step C (pc + 2, s2) = some (pc + 3, s3) := by simp only [step, h2, Option.bind_some, e2, z2]; rfl
  have a2 : SafeX KL C (pc + 2, s2) := by
    simp only [SafeX, h2, e2]; rw [x2 8 (by decide) (by decide) (by decide)]; exact ⟨by decide, by decide, w2.2.1, w2.2.2.1, w2.2.2.2, w2.1⟩
  have sl : ∀ k, k < nl → (s.x 31).toNat ≤ slotAddr p (s.x 8).toNat k := fun k hk => slotAddr_ge o1 o2 hk
  have m3 : ∀ a, (s.x 31).toNat ≤ a → a ≠ slotAddr p (s.x 8).toNat k0 → s3.m a = s.m a := fun a h1 h2 => by
    simp only [s3]; rw [upd_other _ _ h2, hm a (.inr (by omega))]
  have st := sr.trans (.head a2 t2 (.refl _))
  refine ⟨s3, st, hI s s3 I0 (x2 8 (by decide) (by decide) (by decide)) (x2 28 (by decide) (by decide) (by decide)) (x2 29 (by decide) (by decide) (by decide))
    st.star.b st.star.w (fun y hy => ?_), z2, x2 31 (by decide) (by decide) (by decide), x2 8 (by decide) (by decide) (by decide), rfl, fun k hk => ?_,
    ⟨r1, by omega, ?_, by omega, ?_, fun a v h1 h2 h3 => ?_⟩, fun a v hv => ?_, m3⟩
  · have hs : slotAddr p (s.x 8).toNat k0 < (s.x 8).toNat + 8 * p + 16 := by unfold slotAddr slotOff; split <;> omega
    have := sl k0 kn
    have hy' : y < hb ∨ (s.x 8).toNat + 8 * p + 16 ≤ y := by
      rcases Nat.lt_or_ge y hb with h | h
      · exact .inl h
      · exact .inr (Nat.le_of_not_lt fun h' => hy ⟨h, h'⟩)
    simp only [s3]; rw [upd_other _ _ (by omega), hm y (by omega)]
  · show s3.m (slotAddr p (s2.x 8).toNat k) = _
    rw [x2 8 (by decide) (by decide) (by decide)]
    by_cases e : k = k0
    · subst e; simp [s3, upd_same, setW]
    · have ne : slotAddr p (s.x 8).toNat k ≠ slotAddr p (s.x 8).toNat k0 := fun h => e (slotAddr_inj (nl := nl) (by omega) hk kn h)
      rw [m3 _ (sl k hk) ne, F0 k hk]; simp only [setW]; rw [ite_eq_right (by omega)]
  · show H1.top ≤ (s2.x 31).toNat; rw [x2 31 (by decide) (by decide) (by decide)]; omega
  · exact Hi.1
  · have := sl k0 kn; simp only [s3]; rw [upd_other _ _ (by omega)]; exact Hi.2 a v h1 h2 h3
  · rw [← hH] at hv; simp only at hv
    split at hv
    · omega
    · split at hv
      · rename_i e; rw [e]; exact al5.2
      · exact A0 a v hv
end

/-! ## the assumptions can be met: a program that makes a list and frees one, for blocks of two words -/
def evC : List J := [.jal 1 5, .ld 5 8 (slotOff 0 0), .jal 1 26, .sd 0 8 (slotOff 0 1), .jal 0 0] ++ (takeT 1 5 2 ++ giveT)
/-- one block, at 16, in use and in slot 0; the list of free blocks (its head at 48) is empty; the stack pointer at `sp` -/
def evS (sp : Nat) : St := ⟨fun r => if r = 30 then 56 else if r = 31 then UInt64.ofNat sp else if r = 8 then UInt64.ofNat (sp + 16) else 0,
  fun a => if a = 24 then 2 else if a = sp + 8 then 16 else 0, 0, LinkLay.lin 0⟩
def evH : Hp := ⟨56, fun a => if a = 16 then some 0 else if a = 24 then some 2 else if a = 48 then some 0 else none⟩
def evI (s : St) : Prop := s.b = 0 ∧ s.ly = LinkLay.lin 0
def evE : Env := fun k => if k = 0 then 16 else 0

theorem ev_take : At evC 5 (takeT 1 5 2) := by
  intro i hi; simp only [evC]; rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]; congr 1; simp
theorem ev_give : At evC 28 giveT := by
  intro i hi; have : i < 5 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
theorem ev_inv : InvOKH 16 0 evI := fun _ _ h _ _ _ hb hl _ => ⟨hb.trans h.1, hl.trans h.2⟩
theorem ev_link {pc : Nat} (h : pc < 33) : ∀ s, evI s → s.b + s.lo (pc + 1) < 2 ^ 64 := fun s hs => by rw [hs.1, St.lo_lin hs.2]; omega

/-- what the contracts ask of the start state -/
theorem ev_start {sp : Nat} (h1 : 56 ≤ sp) (h2 : sp < 2 ^ 20) (h3 : sp % 8 = 0) : evI (evS sp) ∧ (evS sp).x 0 = 0 ∧ Frame 0 2 (evS sp) evE ∧
    FrameOK 0 2 (evS sp) ∧ HRel 16 (evS sp) evH ∧ Lay exK 16 (sp + 32) 0 (evS sp) ∧ HAl evH ∧ ((evS sp).x 31).toNat = sp := by
  have e1 : (UInt64.ofNat sp).toNat = sp := by rw [UInt64.toNat_ofNat']; omega
  have e8 : (UInt64.ofNat (sp + 16)).toNat = sp + 16 := by rw [UInt64.toNat_ofNat']; omega
  have x31 : ((evS sp).x 31).toNat = sp := e1
  have x8 : ((evS sp).x 8).toNat = sp + 16 := e8
  have mm : ∀ a, (evS sp).m a = if a = 24 then 2 else if a = sp + 8 then 16 else 0 := fun _ => rfl
  refine ⟨⟨rfl, rfl⟩, rfl, fun k hk => ?_, ⟨by omega, by omega, by omega⟩, ⟨by omega, by simp [evH], by rw [x31]; exact h1, rfl, rfl, fun a v a1 a2 hv => ?_⟩,
    ⟨by simp [exK], by simp only [exK]; omega, rfl, by omega, by omega, by omega⟩, fun a v hv => ?_, x31⟩
  · show (evS sp).m (slotAddr 0 ((evS sp).x 8).toNat k) = evE k
    rw [x8, mm]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show slotAddr 0 (sp + 16) 0 = sp + 8 by simp [slotAddr, slotOff]; omega, ite_eq_right (by omega), ite_eq_left rfl]; rfl
    · rw [show slotAddr 0 (sp + 16) 1 = sp by simp [slotAddr, slotOff]; omega, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [mm]; simp only [evH] at hv a2
    split at hv
    · subst a; cases hv; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · split at hv
      · subst a; cases hv; rw [ite_eq_left rfl]
      · split at hv
        · subst a; cases hv; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · cases hv
  · simp only [evH] at hv
    split at hv
    · omega
    · split at hv
      · omega
      · split at hv
        · omega
        · cases hv

/-- **a second list is made**, behind the first one -/
theorem ex_takeX : ∃ s', SStarX exK evC (0, evS 4096) (1, s') ∧ (s'.x 31).toNat = 4088 ∧ s'.m 4088 = 48 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := 4096) (by decide) (by decide) (by decide)
  obtain ⟨H', ht⟩ : ∃ H', takeS 16 2 4096 evH = some (48, H') := ⟨_, rfl⟩
  obtain ⟨s', -, r, -, -, p, -, v, -⟩ := (takeX (KL := exK) (pc := 0) (L := 5) (κ := 2) (nl := 2) (R := fun _ => False) (W := fun _ => False) (E0 := 4096 + 32)
    ev_inv rfl ev_take (by decide) (by decide) (ev_link (by decide))).run (evS 4096) evE evH [48] H' a b c d e f g (by rw [h]; simp only [one, ht]; rfl)
  rw [h] at p v
  exact ⟨s', r, p, v 0 (by decide)⟩

/-- **no room**, for the block (`sp` = 64) or only for its address (`sp` = 88): the stub at word 1 is reached -/
theorem ex_takeRoom {sp : Nat} (hs : sp = 64 ∨ sp = 88) : ∃ s', SStarX exK evC (0, evS sp) (1, s') := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := sp) (by omega) (by omega) (by omega)
  have hr : takeF 16 2 sp evH = .error .room := by rcases hs with rfl | rfl <;> rfl
  obtain ⟨s', r, -⟩ := (takeRoom (KL := exK) (pc := 0) (L := 5) (κ := 2) (nl := 2) (R := fun _ => False) (G := evI) (E0 := sp + 32)
    ev_inv (fun _ h => h) rfl ev_take (by decide) (by decide) (by decide)).cap (evS sp) evE evH a b c d e f g (by rw [h]; simp only [oneF, hr]; rfl)
  exact ⟨s', r⟩

/-- **the list in slot 0 is freed**: the head of the list of free blocks leads to it, slot 1 holds 0 -/
theorem ex_freeMid : ∃ s', SStarX exK evC (1, evS 4096) (4, s') ∧ s'.m 48 = 40 ∧ s'.m 4096 = 0 ∧ s'.m 4104 = 16 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := 4096) (by decide) (by decide) (by decide)
  obtain ⟨H', hf, h48, ht⟩ : ∃ H', freeS 16 0 evE 4096 evH = some ([0], H') ∧ H'.m 48 = some 40 ∧ H'.top = 56 := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨s', r, -, -, -, x8, -, F, R, -, m⟩ := freeMid (KL := exK) (pc := 1) (L := 28) (j := 0) (k0 := 1) (nl := 2) (E0 := 4096 + 32) ev_inv rfl rfl rfl ev_give
    (by decide) (by decide) (ev_link (by decide)) (by decide) (by decide) (by decide) a b c d e f g (by rw [h]; exact hf)
  have x8' : (s'.x 8).toNat = 4112 := by rw [x8]; rfl
  refine ⟨s', r, R.2.2.2.2.2 48 40 (by decide) (by rw [ht]; decide) h48, ?_, ?_⟩
  · have := F 1 (by decide); rw [x8'] at this; exact this
  · have := F 0 (by decide); rw [x8'] at this; exact this
end Templates
