/- Nano/Run/AllocEV: the allocator's routines as the contracts that the proof about Gen's code composes.  `takeX` / `takeRoom`: a `jal ra` to `bnew` pushes a
block as `takeF` says, or leaves through the out-of-memory stub when there is no room. -/
import Nano.Run.AllocRun
import Nano.Run.RoomRun
namespace Templates
open CallProbe SimW SafeRun

theorem link_x (s : St) (pc : Nat) {r : Nat} (hr : r ≠ 1) : (link s pc).x r = s.x r := by unfold link; simp [hr]
theorem link_m (s : St) (pc : Nat) : (link s pc).m = s.m := rfl

/-- giving back moves no top and writes no odd address -/
theorem giveS_top {hb : Nat} {b : UInt64} {H H' : Hp} (h : giveS hb b H = some H') (A : HAl H) (hb8 : b.toNat % 8 = 0) : H'.top = H.top ∧ HAl H' := by
  unfold giveS at h; split at h
  case isFalse => cases h
  case isTrue hD =>
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, -, i, -, d, hd, rfl⟩ := h
  have l := hread_lt hd
  have e : H.m (hb + 8 * i) = some d := by simpa only [hread, l, and_self, ite_true] using hd
  refine ⟨rfl, fun a v hv => ?_⟩
  simp only at hv; split at hv
  · rename_i q; rw [q]; exact A _ _ e
  · split at hv
    · rename_i q; rw [q]; exact hb8
    · exact A a v hv

section
variable {KL : LayW} {C : List J} {pc L i p nl hb E0 : Nat} {Inv G : St → Prop} {R W : Nat → Prop}

/-- the heap's cells up to the stack pointer are the target's work cells -/
theorem cells_of {s : St} {H : Hp} (L0 : Lay KL hb E0 p s) (O0 : FrameOK p nl s) (_ : HRel hb s H) : Cells KL hb (s.x 31).toNat := by
  obtain ⟨o1, o2, o3⟩ := O0; have := L0.top
  exact fun a h1 h2 h3 => L0.wok h1 (by omega) h3

/-- the code of `bnew`: the size of a new list, then a block is taken -/
def NewAt (C : List J) (L : Nat) : Prop := At C L headT ∧ At C (L + 4) (takeT 1 (L + 4))

theorem _root_.CallProbe.Routines.new {C : List J} (h : Routines C) : NewAt C 25 := ⟨h.head, h.take⟩

theorem NewAt.lt {C : List J} {L : Nat} (h : NewAt C L) : L + 27 < C.length := by
  have := (List.getElem?_eq_some_iff.1 (h.2.right.right.at 0 (by simp))).1; simp only [List.length_cons, List.length_nil, pushA_len] at this; omega

theorem new_HI {s : St} {H H' : Hp} {a : UInt64} (hC : NewAt C L) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h0 : 0 < hb) (hsp : (s.x 31).toNat + 8 < 2 ^ 62)
    (ht : takeS hb 0 (s.x 31).toNat H = some (a, H')) (hw : Cells KL hb (s.x 31).toNat) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0)
    (als : (s.x 31).toNat % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) : ∃ s', Routine KL C L s s' ∧ Took hb a H' s s' := by
  have hD : DownOk hb H := by unfold takeS at ht; split at ht; assumption; cases ht
  have t := takeS_top ht al hA
  obtain ⟨s1, r1, a1, m1, x1⟩ := head_run (K := KL) (hb := hb) hC.1 hx0 hI (by omega) al (fun y q1 q2 q3 => hw y q1 (by omega) q3) hA hD
  have x31 : s1.x 31 = s.x 31 := x1 31 (by decide) (by decide) (by decide)
  obtain ⟨s2, ⟨e, r2, g, e1⟩, T⟩ := take_HI (KL := KL) (s := s1) hC.2 (by decide) a1 ((x1 0 (by decide) (by decide) (by decide)).trans hx0)
    ⟨by rw [x1 30 (by decide) (by decide) (by decide)]; exact hI.1, by rw [m1]; exact hI.2⟩ h0 (by rw [x31]; exact hsp) (by rw [x31]; exact ht) (by rw [x31]; exact hw) hC18 al (by rw [x31]; exact als) hA
  refine ⟨s2, ⟨e, r1.trans r2, g, e1.trans (x1 1 (by decide) (by decide) (by decide))⟩, ⟨T.hi, by rw [← x31]; exact T.sp, by rw [← x31]; exact T.top, T.t0,
    fun q q5 q6 q7 q14 q15 q30 q31 => (T.regs q q5 q6 q7 q14 q15 q30 q31).trans (x1 q q7 q14 q15), fun y q1 q2 => by rw [T.mem y q1 (by rw [x31]; exact q2), m1]⟩⟩

/-- **`jal ra, bnew`** -/
theorem takeX (hI : InvOKH hb p Inv) (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hC : NewAt C L) (hL : L < C.length)
    (hC18 : C.length < 2 ^ 18) (hcb : ∀ s, Inv s → s.b + s.lo (pc + 1) < 2 ^ 64) :
    EVHwS KL C pc 1 p nl Inv hb E0 R W 1 (one fun _ => takeS hb 0) where
  stable := fun _ _ _ _ _ => rfl
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [one, Option.map_eq_some_iff, Prod.mk.injEq] at hS
    obtain ⟨⟨a, H1⟩, ht, rfl, rfl⟩ := hS
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R0
    have R0 : HRel hb s H := ⟨r1, r2, r3, r4, r5, r6⟩
    obtain ⟨o1, o2, o3⟩ := O0
    have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
    have lm : (link s pc).m = s.m := link_m s pc
    obtain ⟨t1, t2, t3, t4, h8⟩ := takeS_top ht r4 A0
    obtain ⟨s', r, T⟩ := new_HI (KL := KL) (s := link s pc) hC (by rw [lx 0 (by decide)]; exact z0)
      ⟨by rw [lx 30 (by decide)]; exact r5, fun a v h1 h2 h3 => by rw [lm]; exact r6 a v h1 h2 h3⟩ (by omega) (by rw [lx 31 (by decide)]; omega)
      (by rw [lx 31 (by decide)]; exact ht) (by rw [lx 31 (by decide)]; exact cells_of L0 ⟨o1, o2, o3⟩ R0) hC18 r4 (by rw [lx 31 (by decide)]; exact L0.a31) A0
    have sr := call_run hj (hcb s I0) L0.base.symm hL hC18 r
    obtain ⟨Hi, sp, top, t0, regs, mem⟩ := T
    rw [lx 31 (by decide)] at sp top mem
    rw [lm] at mem
    have x8 : s'.x 8 = s.x 8 := (regs 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 8 (by decide))
    have sl : ∀ k, k < nl → (s.x 31).toNat ≤ slotAddr p (s.x 8).toNat k := fun k hk => slotAddr_ge o1 o2 hk
    refine ⟨s', env, sr, hI s s' I0 x8 ((regs 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 28 (by decide)))
      ((regs 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 29 (by decide))) sr.star.b sr.star.w (fun y hy => ?_),
      ((regs 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (lx 0 (by decide))).trans z0, by omega, rfl, ?_, x8, ?_, fun _ _ => rfl,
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

/-- **a block is taken without room**: to the out-of-memory stub, word 1.  Written is only below the stack pointer; the registers that the allocator uses are lost -/
theorem take_room {s : St} {H : Hp} (hC : At C L (takeT 1 L)) (hi : i < nSizes) (hS : AtSize hb i s) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h0 : 0 < hb)
    (hsp : H.top ≤ (s.x 31).toNat ∧ (s.x 31).toNat + 8 < 2 ^ 62) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0) (cl : Cells KL hb (s.x 31).toNat)
    (A0 : HAl H) (hF : takeF hb i (s.x 31).toNat H = .error .room) :
    ∃ s', SStarX KL C (L, s) (1, s') ∧ (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r) ∧
      ∀ y, y < hb ∨ (s.x 31).toNat ≤ y → s'.m y = s.m y := by
  have l0 : L + 23 < C.length := by
    have := (List.getElem?_eq_some_iff.1 (hC.right.right.at 0 (by simp))).1; simp only [List.length_cons, List.length_nil, pushA_len] at this; omega
  -- the block is taken, its address finds no room
  have push : ∀ a H1, takeS hb i ((s.x 31).toNat + 8) H = some (a, H1) → (s.x 31).toNat < H1.top + 8 →
      ∃ s', SStarX KL C (L, s) (1, s') ∧ (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r) ∧
        ∀ y, y < hb ∨ (s.x 31).toNat ≤ y → s'.m y = s.m y := by
    intro a H1 ht hf
    obtain ⟨s1, e1, hp, hi1, -, h31, regs, mem⟩ := take_pre (KL := KL) hC hi hS hx0 hI h0 hsp.2 ht cl hC18 al A0
    have t1 := takeS_top ht al A0
    have r9 := push_oom_srun (K := KL) (s := s1) (tgt := 1) (by have := hp.left; unfold pushA at this; exact this) (by rw [h31]; omega) (by rw [h31, hi1.1]; exact hf) (by omega) hC18 (by omega)
    exact ⟨_, e1.trans r9, fun r q5 q6 q7 q14 q15 q30 q31 => (upd_ne _ _ q31).trans (regs r q5 q6 q7 q14 q15 q30 q31), fun y hy => mem y (by omega)⟩
  unfold takeF at hF; split at hF
  case isFalse => cases hF
  case isTrue hD =>
  cases h : hread hb H (hb + 8 * i) with
  | none => rw [h] at hF; cases hF
  | some d =>
  rw [h] at hF; simp only [ofO, Except.bind] at hF
  split at hF
  · rename_i hd0; subst hd0
    cases e : takeS hb i (s.x 31).toNat H with
    | some _ => rw [e] at hF; cases hF
    | none =>
      have hno : ¬ (H.top + 8 * (capOf i + 2) + 8 ≤ (s.x 31).toNat) := fun hc => by
        simp only [takeS, hD, h, Option.bind_some, ite_true, newS] at e; rw [ite_eq_left ⟨hc, by omega⟩] at e; cases e
      by_cases hfit : H.top + 8 * (capOf i + 2) ≤ (s.x 31).toNat
      · obtain ⟨a, H1, ht, hT⟩ : ∃ a H1, takeS hb i ((s.x 31).toNat + 8) H = some (a, H1) ∧ H1.top = H.top + 8 * (capOf i + 2) := by
          refine ⟨_, _, by simp only [takeS, hD, h, Option.bind_some, ite_true, newS]; rw [ite_eq_left ⟨by omega, by omega⟩], rfl⟩
        exact push a H1 ht (by omega)
      · obtain ⟨s', r, hm, hx⟩ := take_full (KL := KL) hC hi hS hx0 hI (by omega) al (fun a h1 h2 h3 => cl a h1 (by omega) h3) A0 h (by omega) (by omega) hC18
        exact ⟨s', r, fun r q5 q6 _ _ _ _ _ => hx r q5 q6, fun y _ => by rw [hm]⟩
  · rename_i hd0
    cases hn : hread hb H (hb + d.toNat) with
    | none => rw [hn] at hF; cases hF
    | some n =>
      rw [hn] at hF; simp only at hF
      have hf : ¬ H.top + 8 ≤ (s.x 31).toNat := fun hc => by
        simp only [takeS, hD, h, Option.bind_some, hd0, hc, hn, ite_false, ite_true, Option.map_some] at hF; cases hF
      have ht : takeS hb i ((s.x 31).toNat + 8) H = some (UInt64.ofNat (hb + d.toNat), ⟨H.top, fun a => if a = hb + d.toNat then some 0 else if a = hb + 8 * i then some n else H.m a⟩) := by
        simp only [takeS, hD, h, Option.bind_some, ite_true, hd0, ite_false, show H.top + 8 ≤ (s.x 31).toNat + 8 by omega, hn, Option.map_some]
      exact push _ _ ht (by simp only; omega)

theorem takeF_down {i sp : Nat} {H : Hp} (h : takeF hb i sp H = .error .room) : DownOk hb H := by unfold takeF at h; split at h; assumption; cases h

/-- **`jal ra, bnew` without room**: to the out-of-memory stub, word 1; x0, x8, x28, x29 and all memory outside of the heap and the free stack stay -/
theorem room_run {s : St} {H : Hp} (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hC : NewAt C L) (hC18 : C.length < 2 ^ 18) (R0 : HRel hb s H) (z0 : s.x 0 = 0)
    (cl : Cells KL hb (s.x 31).toNat) (h62 : (s.x 31).toNat + 8 < 2 ^ 62) (A0 : HAl H) (hS : takeF hb 0 (s.x 31).toNat H = .error .room) :
    ∃ s', SStarX KL C (pc, s) (1, s') ∧ s'.x 0 = 0 ∧ s'.x 8 = s.x 8 ∧ s'.x 28 = s.x 28 ∧ s'.x 29 = s.x 29 ∧
      ∀ y, y < hb ∨ (s.x 31).toNat ≤ y → s'.m y = s.m y := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := id R0
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have pcl := (List.getElem?_eq_some_iff.1 hj).1
  have l := hC.lt
  have j1 : SStarX KL C (pc, s) (L, link s pc) := .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
    (by rw [s_jal hj, wr_put (by decide)]; simp only [link]; congr 2; omega) (.refl _)
  obtain ⟨s1, e1, a1, m1, x1⟩ := head_run (K := KL) (hb := hb) (s := link s pc) hC.1 (by rw [lx 0 (by decide)]; exact z0) ⟨by rw [lx 30 (by decide)]; exact r5, r6⟩ (by omega) r4
    (fun y q1 q2 q3 => cl y q1 (by omega) q3) A0 (takeF_down hS)
  have x2 : ∀ r, r ≠ 1 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s1.x r = s.x r := fun r q1 q7 q14 q15 => (x1 r q7 q14 q15).trans (lx r q1)
  have x31 : s1.x 31 = s.x 31 := x2 31 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2, e2, x3, m3⟩ := take_room (KL := KL) (s := s1) hC.2 (by decide) a1 ((x2 0 (by decide) (by decide) (by decide) (by decide)).trans z0)
    ⟨by rw [x2 30 (by decide) (by decide) (by decide) (by decide)]; exact r5, by rw [m1]; exact r6⟩ (by omega) (by rw [x31]; exact ⟨r3, h62⟩) hC18 r4 (by rw [x31]; exact cl) A0 (by rw [x31]; exact hS)
  have x : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s2.x r = s.x r := fun r q1 q5 q6 q7 q14 q15 q30 q31 => (x3 r q5 q6 q7 q14 q15 q30 q31).trans (x2 r q1 q7 q14 q15)
  exact ⟨s2, j1.trans (e1.trans e2), (x 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans z0,
    x 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    x 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fun y hy => by rw [m3 y (by rw [x31]; exact hy), m1]; rfl⟩

/-- the same as a contract -/
theorem takeRoom (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hC : NewAt C L)
    (hC18 : C.length < 2 ^ 18) :
    CapW .room 1 KL C pc p nl Inv G hb E0 R (oneF fun _ => takeF hb 0) where
  stable := fun _ _ _ _ _ => rfl
  cap := fun s env H I0 z0 F0 O0 R0 L0 A0 hS => by
    have cl := cells_of L0 O0 R0
    obtain ⟨o1, o2, o3⟩ := O0
    obtain ⟨s', r, z, e8, e28, e29, hm⟩ := room_run (KL := KL) hj hC hC18 R0 z0 cl (by omega) A0 (map_cap hS)
    exact ⟨s', r, hG _ (hI s s' I0 e8 e28 e29 r.star.b r.star.w fun y hy => hm y (by
      rcases Nat.lt_or_ge y hb with h | h
      · exact .inl h
      · exact .inr (by have : ¬ y < (s.x 8).toNat + 8 * p + 16 := fun h' => hy ⟨h, h'⟩; omega))), z, nofun⟩

/-! ## `let s := free j`: three words, `ld t0, slot j; jal ra, free; sd x0, slot s` -/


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
  have TA : H1.top = H.top ∧ HAl H1 := giveS_top hg A0 al5.2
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
  obtain ⟨s2, r, Hi, hx, hm⟩ := give_HI (K := KL) (s := link s1 (pc + 1)) hC hC18 (by rw [lx 0 (by decide) (by decide)]; exact z0) ⟨by rw [lx 30 (by decide) (by decide)]; exact r5, fun a v h1 h2 h3 => by
      rw [link_m]; exact r6 a v h1 h2 h3⟩ (by omega) r4 (fun a h1 h2 h3 => cl a h1 (by omega) h3) A0 (by rw [l5]; exact al5) (by rw [l5]; exact hg)
  have sr := (SStarX.head a0 t0 (.refl _)).trans (call_run hj (hcb s1 I1) L0.base.symm hL hC18 r)
  have x2 : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s2.x r = s.x r := fun r h1 h5 h6 h7 h14 h15 => (hx r h6 h7 h14 h15).trans (lx r h1 h5)
  rw [link_m] at hm
  have T1 := TA.1
  -- sd
  let s3 : St := ⟨s2.x, upd s2.m (slotAddr p (s.x 8).toNat k0) 0, s2.b, s2.ly⟩
  have z2 : s2.x 0 = 0 := (x2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans z0
  have e2 := eo k0 (s2.x 8) (x2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) kn
  have t2 : step C (pc + 2, s2) = some (pc + 3, s3) := by simp only [step, h2, Option.bind_some, e2, z2]; rfl
  have a2 : SafeX KL C (pc + 2, s2) := by
    simp only [SafeX, h2, e2]; rw [x2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ⟨by decide, by decide, w2.2.1, w2.2.2.1, w2.2.2.2, w2.1⟩
  have sl : ∀ k, k < nl → (s.x 31).toNat ≤ slotAddr p (s.x 8).toNat k := fun k hk => slotAddr_ge o1 o2 hk
  have m3 : ∀ a, (s.x 31).toNat ≤ a → a ≠ slotAddr p (s.x 8).toNat k0 → s3.m a = s.m a := fun a h1 h2 => by
    simp only [s3]; rw [upd_other _ _ h2, hm a (.inr (by omega))]
  have st := sr.trans (.head a2 t2 (.refl _))
  refine ⟨s3, st, hI s s3 I0 (x2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (x2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (x2 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    st.star.b st.star.w (fun y hy => ?_), z2, x2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rfl, fun k hk => ?_,
    ⟨r1, by omega, ?_, by omega, ?_, fun a v h1 h2 h3 => ?_⟩, fun a v hv => ?_, m3⟩
  · have hs : slotAddr p (s.x 8).toNat k0 < (s.x 8).toNat + 8 * p + 16 := by unfold slotAddr slotOff; split <;> omega
    have := sl k0 kn
    have hy' : y < hb ∨ (s.x 8).toNat + 8 * p + 16 ≤ y := by
      rcases Nat.lt_or_ge y hb with h | h
      · exact .inl h
      · exact .inr (Nat.le_of_not_lt fun h' => hy ⟨h, h'⟩)
    simp only [s3]; rw [upd_other _ _ (by omega), hm y (by omega)]
  · show s3.m (slotAddr p (s2.x 8).toNat k) = _
    rw [x2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    by_cases e : k = k0
    · subst e; simp [s3, upd_same, setW]
    · have ne : slotAddr p (s.x 8).toNat k ≠ slotAddr p (s.x 8).toNat k0 := fun h => e (slotAddr_inj (nl := nl) (by omega) hk kn h)
      rw [m3 _ (sl k hk) ne, F0 k hk]; simp only [setW]; rw [ite_eq_right (by omega)]
  · show H1.top ≤ (s2.x 31).toNat; rw [x2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega
  · exact Hi.1
  · have := sl k0 kn; simp only [s3]; rw [upd_other _ _ (by omega)]; exact Hi.2 a v h1 h2 h3
  · exact TA.2 a v hv
end

/-! ## the assumptions can be met: a program that makes a list and frees one, for blocks of size 0 (four numbers), the heap from byte 16 on -/
/-- a target whose words are all of memory -/
def exK : LayW := ⟨0, 0, 2 ^ 64, 0, 0, 0, 0, fun _ => none⟩
def evC : List J := [.jal 1 5, .ld 5 8 (slotOff 0 0), .jal 1 31, .sd 0 8 (slotOff 0 1), .jal 0 0] ++ ((headT ++ takeT 1 9) ++ giveT)
/-- one block, at 232, in use and in slot 0; no block is free (the heads are at 16, 24, ..); the word below the top, at 280, says that the start is 272 below the top; the
stack pointer at `sp` -/
def evS (sp : Nat) : St := ⟨fun r => if r = 30 then 288 else if r = 31 then UInt64.ofNat sp else if r = 8 then UInt64.ofNat (sp + 16) else 0,
  fun a => if a = 240 then 4 else if a = 280 then 272 else if a = sp + 8 then 232 else 0, 0, LinkLay.lin 0⟩
def evH : Hp := ⟨288, fun a => if a = 240 then some 4 else if a = 280 then some 272 else if a < 240 ∧ a % 8 = 0 then some 0 else none⟩
def evI (s : St) : Prop := s.b = 0 ∧ s.ly = LinkLay.lin 0
def evE : Env := fun k => if k = 0 then 232 else 0

theorem ev_new : At evC 5 (headT ++ takeT 1 9) := by
  intro i hi; simp only [evC]; rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]; congr 1; simp
theorem ev_take : NewAt evC 5 := ⟨ev_new.left, ev_new.right⟩
theorem ev_give : At evC 33 giveT := by
  intro i hi
  have e : evC = ([.jal 1 5, .ld 5 8 (slotOff 0 0), .jal 1 31, .sd 0 8 (slotOff 0 1), .jal 0 0] ++ (headT ++ takeT 1 9)) ++ giveT := by simp [evC]
  have l : ([.jal 1 5, .ld 5 8 (slotOff 0 0), .jal 1 31, .sd 0 8 (slotOff 0 1), .jal 0 0] ++ (headT ++ takeT 1 9) : List J).length = 33 := by decide +kernel
  rw [e, List.getElem?_append_right (by omega), l]; congr 1; omega
theorem ev_inv : InvOKH 16 0 evI := fun _ _ h _ _ _ hb hl _ => ⟨hb.trans h.1, hl.trans h.2⟩
theorem ev_link {pc : Nat} (h : pc < 33) : ∀ s, evI s → s.b + s.lo (pc + 1) < 2 ^ 64 := fun s hs => by rw [hs.1, St.lo_lin hs.2]; omega

/-- what the contracts ask of the start state -/
theorem ev_start {sp : Nat} (h1 : 288 ≤ sp) (h2 : sp < 2 ^ 20) (h3 : sp % 8 = 0) : evI (evS sp) ∧ (evS sp).x 0 = 0 ∧ Frame 0 2 (evS sp) evE ∧
    FrameOK 0 2 (evS sp) ∧ HRel 16 (evS sp) evH ∧ Lay exK 16 (sp + 32) 0 (evS sp) ∧ HAl evH ∧ ((evS sp).x 31).toNat = sp := by
  have e1 : (UInt64.ofNat sp).toNat = sp := by rw [UInt64.toNat_ofNat']; omega
  have e8 : (UInt64.ofNat (sp + 16)).toNat = sp + 16 := by rw [UInt64.toNat_ofNat']; omega
  have x31 : ((evS sp).x 31).toNat = sp := e1
  have x8 : ((evS sp).x 8).toNat = sp + 16 := e8
  have mm : ∀ a, (evS sp).m a = if a = 240 then 4 else if a = 280 then 272 else if a = sp + 8 then 232 else 0 := fun _ => rfl
  refine ⟨⟨rfl, rfl⟩, rfl, fun k hk => ?_, ⟨by omega, by omega, by omega⟩, ⟨by omega, by simp [evH], by rw [x31]; exact h1, rfl, rfl, fun a v a1 a2 hv => ?_⟩,
    ⟨by simp [exK], by simp only [exK]; omega, rfl, by omega, by omega, by omega⟩, fun a v hv => ?_, x31⟩
  · show (evS sp).m (slotAddr 0 ((evS sp).x 8).toNat k) = evE k
    rw [x8, mm]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show slotAddr 0 (sp + 16) 0 = sp + 8 by simp [slotAddr, slotOff]; omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
    · rw [show slotAddr 0 (sp + 16) 1 = sp by simp [slotAddr, slotOff]; omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [mm]; simp only [evH] at hv a2
    split at hv
    · cases hv; rename_i q; rw [ite_eq_left q]
    · rename_i q; rw [ite_eq_right q]; split at hv
      · cases hv; rename_i q; rw [ite_eq_left q]
      · rename_i q; rw [ite_eq_right q, ite_eq_right (by omega)]; split at hv
        · cases hv; rfl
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
theorem ex_takeX : ∃ s', SStarX exK evC (0, evS 4096) (1, s') ∧ (s'.x 31).toNat = 4088 ∧ s'.m 4088 = 280 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := 4096) (by decide) (by decide) (by decide)
  have h0 : ((takeS 16 0 4096 evH).map fun r => r.1) = some 280 := by decide +kernel
  obtain ⟨⟨_, H'⟩, ht, rfl⟩ := Option.map_eq_some_iff.1 h0
  obtain ⟨s', -, r, -, -, p, -, v, -⟩ := (takeX (KL := exK) (pc := 0) (L := 5) (nl := 2) (R := fun _ => False) (W := fun _ => False) (E0 := 4096 + 32)
    ev_inv rfl ev_take (by decide) (by decide) (ev_link (by decide))).run (evS 4096) evE evH [280] H' a b c d e f g (by rw [h]; simp only [one, ht]; rfl)
  rw [h] at p v
  exact ⟨s', r, p, v 0 (by decide)⟩

/-- **no room**, for the block (`sp` = 296) or only for its address (`sp` = 336): the stub at word 1 is reached -/
theorem ex_takeRoom {sp : Nat} (hs : sp = 296 ∨ sp = 336) : ∃ s', SStarX exK evC (0, evS sp) (1, s') := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := sp) (by omega) (by omega) (by omega)
  have hr : takeF 16 0 sp evH = .error .room := by
    have hD : DownOk 16 evH := by decide +kernel
    have h0 : hread 16 evH (16 + 8 * 0) = some 0 := by decide +kernel
    simp only [takeF, takeS, hD, h0, ofO, Except.bind, Option.bind_some, ite_true, newS]
    rw [ite_eq_right (by simp only [evH, capOf]; omega)]
  obtain ⟨s', r, -⟩ := (takeRoom (KL := exK) (pc := 0) (L := 5) (nl := 2) (R := fun _ => False) (G := evI) (E0 := sp + 32)
    ev_inv (fun _ h => h) rfl ev_take (by decide)).cap (evS sp) evE evH a b c d e f g (by rw [h]; simp only [oneF, hr]; rfl)
  exact ⟨s', r⟩

/-- **the list in slot 0 is freed**: the head for size 0 leads to it (it is 216 behind the start), slot 1 holds 0 -/
theorem ex_freeMid : ∃ s', SStarX exK evC (1, evS 4096) (4, s') ∧ s'.m 16 = 216 ∧ s'.m 4096 = 0 ∧ s'.m 4104 = 232 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ev_start (sp := 4096) (by decide) (by decide) (by decide)
  have h0 : ((freeS 16 0 evE 4096 evH).map fun r => (r.1, r.2.m 16, r.2.top)) = some ([0], some 216, 288) := by decide +kernel
  obtain ⟨⟨_, H'⟩, hf, h0⟩ := Option.map_eq_some_iff.1 h0
  simp only [Prod.mk.injEq] at h0
  obtain ⟨rfl, h16, ht⟩ := h0
  obtain ⟨s', r, -, -, -, x8, -, F, R, -, m⟩ := freeMid (KL := exK) (pc := 1) (L := 33) (j := 0) (k0 := 1) (nl := 2) (E0 := 4096 + 32) ev_inv rfl rfl rfl ev_give
    (by decide +kernel) (by decide +kernel) (ev_link (by decide)) (by decide) (by decide) (by decide) a b c d e f g (by rw [h]; exact hf)
  have x8' : (s'.x 8).toNat = 4112 := by rw [x8]; rfl
  refine ⟨s', r, R.2.2.2.2.2 16 216 (by decide) (by rw [ht]; decide) h16, ?_, ?_⟩
  · have := F 1 (by decide); rw [x8'] at this; exact this
  · have := F 0 (by decide); rw [x8'] at this; exact this
end Templates
