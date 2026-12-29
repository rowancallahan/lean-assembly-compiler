/- Conversions, empty fragment, sequencing, LOCAL w as safe runs (the semantics combinators are in EVX.lean);
`Lay` at intermediate states by `Lay.post`. -/
import Nano.Run.EVSLeaf
namespace Templates
open CallProbe SimW SafeRun

theorem ofEVH {KL : LayW} {C : List J} {pc len p nl hb E0 : Nat} {Inv : St → Prop} {R W : Nat → Prop}
    {S : Env → Nat → Hp → Option (UInt64 × Hp)} (h : EVHS KL C pc len p nl Inv hb E0 R W S) :
    EVHwS KL C pc len p nl Inv hb E0 R W 1 (one S) where
  stable := fun env env' sp H hk => by simp only [one]; rw [h.stable env env' sp H hk]
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [one, Option.map_eq_some_iff] at hS
    obtain ⟨⟨v, H1⟩, hS, e⟩ := hS
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s', env', r, I, z, p31, vm, e8, F, ag, hR, hA, u, mm⟩ := h.run s env H v H1 I0 z0 F0 O0 R0 L0 A0 hS
    refine ⟨s', env', r, I, z, by rw [p31], rfl, fun i hi => ?_, e8, F, ag, hR, hA, u, mm⟩
    have : i = 0 := by omega
    subst this; simpa using vm

theorem EVHwS.mono {KL : LayW} {C : List J} {pc len p nl hb E0 w : Nat} {Inv : St → Prop} {R W R' W' : Nat → Prop}
    {S : SemW} (h : EVHwS KL C pc len p nl Inv hb E0 R W w S) (hR : ∀ k, R k → R' k) (hW : ∀ k, W k → W' k) :
    EVHwS KL C pc len p nl Inv hb E0 R' W' w S where
  stable := fun env env' sp H hk => h.stable env env' sp H (fun k q => hk k (hR k q))
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    obtain ⟨s', env', r, I, z, p31, l, v, e8, F, ag, hRl, hA, u, mm⟩ := h.run s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS
    exact ⟨s', env', r, I, z, p31, l, v, e8, F, fun k hk => ag k (fun q => hk (hW k q)), hRl, hA, u,
      fun a ha hw => mm a ha (fun k hk q => hw k hk (hW k q))⟩

theorem EVHwS.len {KL : LayW} {C : List J} {pc len len' p nl hb E0 w : Nat} {Inv : St → Prop} {R W : Nat → Prop}
    {S : SemW} (h : EVHwS KL C pc len p nl Inv hb E0 R W w S) (e : len = len') :
    EVHwS KL C pc len' p nl Inv hb E0 R W w S := e ▸ h

theorem EVHwS.wid {KL : LayW} {C : List J} {pc len p nl hb E0 w w' : Nat} {Inv : St → Prop} {R W : Nat → Prop}
    {S : SemW} (h : EVHwS KL C pc len p nl Inv hb E0 R W w S) (e : w = w') :
    EVHwS KL C pc len p nl Inv hb E0 R W w' S := e ▸ h

theorem nilX {KL : LayW} {C : List J} {pc p nl hb E0 : Nat} {Inv : St → Prop} :
    EVHwS KL C pc 0 p nl Inv hb E0 (fun _ => False) (fun _ => False) 0 nilS where
  stable := fun _ _ _ _ _ => rfl
  run := fun s env H vs H' I0 z0 F0 _ R0 _ A0 hS => by
    simp only [nilS, Option.some.injEq, Prod.mk.injEq] at hS; obtain ⟨rfl, rfl⟩ := hS
    exact ⟨s, env, by simpa using SStarX.refl (K := KL) (C := C) (pc, s), I0, z0, by omega, rfl,
      fun i hi => absurd hi (by omega), rfl, F0, fun _ _ => rfl, R0, A0, fun h => absurd h (by decide), fun _ _ _ => rfl⟩

theorem pairX {KL : LayW} {C : List J} {pc la lb p nl hb E0 wa wb : Nat} {Inv : St → Prop}
    {RA WA RB WB : Nat → Prop} {SA SB : SemW}
    (hA : EVHwS KL C pc la p nl Inv hb E0 RA WA wa SA) (hB : EVHwS KL C (pc + la) lb p nl Inv hb E0 RB WB wb SB)
    (sB : ∀ k, RB k → ¬ WA k) (hwb : 0 < wb ∨ (lb = 0 ∧ wb = 0 ∧ SB = nilS)) :
    EVHwS KL C pc (la + lb) p nl Inv hb E0 (fun k => RA k ∨ RB k) (fun k => WA k ∨ WB k) (wa + wb)
      (pairS wa SA SB) where
  stable := fun env env' sp H h => by
    simp only [pairS]
    rw [hA.stable env env' sp H (fun k hk => h k (Or.inl hk))]
    cases SA env' sp H with
    | none => rfl
    | some r1 => simp only [Option.bind_some]; rw [hB.stable env env' _ r1.2 (fun k hk => h k (Or.inr hk))]
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    obtain ⟨o1, o2, o3⟩ := O0
    simp only [pairS, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hS
    obtain ⟨⟨a, H1⟩, hSA, ⟨b, H2⟩, hSB, rfl, rfl⟩ := hS
    rcases hwb with hwb | ⟨rfl, rfl, rfl⟩
    rotate_left
    · simp only [nilS, Option.some.injEq, Prod.mk.injEq] at hSB; obtain ⟨rfl, rfl⟩ := hSB
      obtain ⟨s1, env1, r1, I1, z1, p1, la1, v1, e81, F1, ag1, R1, A1, u1, m1⟩ := hA.run s env H a H1 I0 z0 F0 ⟨o1, o2, o3⟩ R0 L0 A0 hSA
      exact ⟨s1, env1, r1, I1, z1, p1, by simpa using la1, fun i hi => by simpa using v1 i hi, e81, F1, fun k hk => ag1 k (fun q => hk (.inl q)), R1, A1, u1,
        fun x hx hw => m1 x hx (fun k hk q => hw k hk (.inl q))⟩
    obtain ⟨s1, env1, r1, I1, z1, p1, la1, v1, e81, F1, ag1, R1, A1, u1, m1⟩ :=
      hA.run s env H a H1 I0 z0 F0 ⟨o1, o2, o3⟩ R0 L0 A0 hSA
    have hs1 := hrel_sp R1
    have hSB1 : SB env1 (s1.x 31).toNat H1 = some (b, H2) := by
      rw [p1, hB.stable env1 env _ _ (fun k hk => ag1 k (sB k hk))]; exact hSB
    have L1 : Lay KL hb E0 p s1 := L0.post e81 r1.star.b p1 (by have := R1.2.2.1; omega)
    obtain ⟨s2, env2, r2, I2, z2, p2, lb2, v2, e82, F2, ag2, R2, A2, u2, m2⟩ :=
      hB.run s1 env1 H1 b H2 I1 z1 F1 ⟨by rw [p1, e81]; omega, o2, by rw [e81]; omega⟩ R1 L1 A1 hSB1
    rw [p1] at p2 v2 m2; rw [e81] at m2
    refine ⟨s2, env2, by rw [← Nat.add_assoc]; exact r1.trans r2, I2, z2, by rw [p2]; omega, by simp [la1, lb2],
      ?_, by rw [e82, e81], F2, ?_, R2, A2, fun _ => u2 hwb, ?_⟩
    · intro i hi
      by_cases hi' : i < wa
      · rw [m2 _ (by omega) (fun k hk _ => by
          have := slotAddr_ge (T := (s.x 31).toNat) (by omega) o2 hk; omega), v1 i hi']
        rw [getD_app_l _ _ _ (by rw [la1]; exact hi')]
      · have := v2 (i - wa) (by omega)
        rw [show (s.x 31).toNat - 8 * wa - 8 * (i - wa + 1) = (s.x 31).toNat - 8 * (i + 1) by omega] at this
        rw [this, getD_app_r _ _ _ (by rw [la1]; omega), la1]
    · intro k hk; simp only [not_or] at hk; rw [ag2 k hk.2, ag1 k hk.1]
    · intro a ha hw
      rw [m2 a (by omega) (fun k hk wk => hw k hk (Or.inr wk)), m1 a ha (fun k hk wk => hw k hk (Or.inl wk))]

theorem localX {KL : LayW} {C : List J} {p nl hb E0 : Nat} {Inv : St → Prop}
    (hI : InvOKH hb p Inv) (hp : p < 2 ^ 20) (hnl : nl < 251) :
    ∀ w k pc, k + w ≤ nl → At C pc (localT 1 p k pc w) →
      EVHwS KL C pc (5 * w) p nl Inv hb E0 (fun j => k ≤ j ∧ j < k + w) (fun _ => False) w (localS k w)
  | 0, k, pc, _, _ => (nilX (KL := KL) (C := C) (pc := pc) (p := p) (nl := nl) (hb := hb) (E0 := E0)
      (Inv := Inv)).mono (fun _ h => h.elim) (fun _ h => h)
  | w + 1, k, pc, hk, hC => by
    rw [localT_succ] at hC
    have h1 := local1X (KL := KL) (nl := nl) (k := k) (W := fun _ => False) (E0 := E0) hI hp hnl (by omega) hC.left
    have h2 := localX (KL := KL) (nl := nl) (E0 := E0) hI hp hnl w (k + 1) (pc + 5) (by omega)
      (by have hr := hC.right; rwa [show (localT 1 p k pc 1).length = 5 from rfl] at hr)
    exact ((pairX h1 h2 (fun _ _ h => h) (by rcases w with _ | w; exact .inr ⟨rfl, rfl, by simp [localS]⟩; exact .inl (by omega))).mono (R' := fun j => k ≤ j ∧ j < k + (w + 1)) (W' := fun _ => False)
      (fun j q => by rcases q with e | ⟨e1, e2⟩ <;> constructor <;> omega)
      (fun j q => by rcases q with e | e <;> exact e)).len (len' := 5 * (w + 1)) (by omega) |>.wid (by omega)

/-- a frame slot (Templates' address form) is a work cell, with its offset in range -/
theorem slotT_wok {KL : LayW} {hb E0 p nl k : Nat} {s : St} (L : Lay KL hb E0 p s) (O : FrameOK p nl s)
    (h31 : hb ≤ (s.x 31).toNat) (hk : k < nl) (hnl : nl < 251) :
    wok KL (slotAddr p (s.x 8).toNat k) ∧ -2048 ≤ slotOff p k ∧ slotOff p k < 2048 ∧
      0 ≤ ((s.x 8).toNat : Int) + slotOff p k := by
  have := L.top; have := L.a8; obtain ⟨o1, o2, o3⟩ := O
  unfold slotAddr slotOff
  split
  · refine ⟨L.wok (by omega) (by omega) (by omega), by omega, by omega, by omega⟩
  · refine ⟨L.wok (by omega) (by omega) (by omega), by omega, by omega, by omega⟩

/-! ## the operands of a BIN or a compare in t0, t1 -/

/-- **both operands in registers**: the code at [pc, pc+len) runs a two-word semantics `S`, leaves its words in t0, t1,
and t6 at old t6 − 8·d (d = 1 for BIN: the cell that takes the result; d = 0 for IF); the rest as in `EVHwS` -/
structure EVR (KL : LayW) (C : List J) (pc len p nl : Nat) (Inv : St → Prop) (hb E0 : Nat) (R W : Nat → Prop)
    (d : Nat) (S : SemW) : Prop where
  run : ∀ (s : St) (env : Env) (H : Hp) (vs : List UInt64) (H' : Hp), Inv s → s.x 0 = 0 → Frame p nl s env →
    FrameOK p nl s → HRel hb s H → Lay KL hb E0 p s → HAl H → S env (s.x 31).toNat H = some (vs, H') →
    ∃ s' env' a b, vs = [a, b] ∧ SStarX KL C (pc, s) (pc + len, s') ∧ Inv s' ∧ s'.x 0 = 0 ∧
      (s'.x 31).toNat = (s.x 31).toNat - 8 * d ∧ s'.x 5 = a ∧ s'.x 6 = b ∧ s'.x 8 = s.x 8 ∧
      Frame p nl s' env' ∧ (∀ k, ¬ W k → env' k = env k) ∧ HRel hb s' H' ∧ HAl H' ∧
      ∀ a, (s.x 31).toNat ≤ a → (∀ k, k < nl → W k → a ≠ slotAddr p (s.x 8).toNat k) → s'.m a = s.m a
  stable : ∀ env env' sp H, (∀ k, R k → env k = env' k) → S env sp H = S env' sp H

/-- both operands pushed, then popped to t0, t1 (Gen's g30) -/
theorem evr_push {KL : LayW} {C : List J} {pc lp z d p nl hb E0 : Nat} {Inv : St → Prop} {R W : Nat → Prop} {S : SemW}
    (hI : InvOKH hb p Inv) (hz : z + 8 * d = 16) (hP : EVHwS KL C pc lp p nl Inv hb E0 R W 2 S)
    (hC : At C (pc + lp) (popT z)) : EVR KL C pc (lp + 3) p nl Inv hb E0 R W d S where
  stable := hP.stable
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    obtain ⟨s1, env1, r1, I1, z1, p1, l1, v1, e81, F1, ag1, R1, A1, u1, m1⟩ := hP.run s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS
    obtain ⟨o1, o2, o3⟩ := O0
    have lt64 := (s.x 31).toNat_lt
    have L1 : Lay KL hb E0 p s1 := L0.post e81 r1.star.b p1 (by have := R1.1; have := R1.2.1; have := R1.2.2.1; omega)
    match vs, l1, v1 with
    | [a, b], _, v1 =>
    have va : s1.m ((s.x 31).toNat - 8) = a := by simpa using v1 0 (by omega)
    have vb : s1.m ((s.x 31).toNat - 8 - 8) = b := by
      have := v1 1 (by omega); rw [show (s.x 31).toNat - 8 * (1 + 1) = (s.x 31).toNat - 8 - 8 by omega] at this
      simpa using this
    have c0 := hC.at 0 (by simp [popT]); have c1 := hC.at 1 (by simp [popT]); have c2 := hC.at 2 (by simp [popT])
    simp only [popT, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2
    have sp1 := hrel_sp R1
    have ea0 : ea (s1.x 31) 0 = (s.x 31).toNat - 8 - 8 := by simp [ea, p1]; omega
    have ea8 : ea (s1.x 31) 8 = (s.x 31).toNat - 8 := by simp [ea, p1]; omega
    have eaz : ea (s1.x 31) z = (s.x 31).toNat - 8 * d := by simp [ea, p1]; omega
    let s2 : St := ⟨upd (upd (upd s1.x 6 b) 5 a) 31 (UInt64.ofNat ((s.x 31).toNat - 8 * d)), s1.m, s1.b, s1.ly⟩
    have r2 : run C 3 (pc + lp, s1) = some (pc + lp + 3, s2) := by
      simp [run, step, c0, c1, c2, wr, ea0, ea8, va, vb, upd_other _ _ (show (31:Nat) ≠ 6 by decide),
        upd_other _ _ (show (31:Nat) ≠ 5 by decide), eaz, s2]
    have x31 : (s2.x 31).toNat = (s.x 31).toNat - 8 * d := by
      simp only [s2, upd_same, UInt64.toNat_ofNat']; omega
    have x8 : s2.x 8 = s.x 8 := by simp [s2, upd, e81]
    have w1a : wok KL ((s.x 31).toNat - 8 - 8) := L1.wok (by have := R1.2.1; have := R1.2.2.1; omega)
      (by have := L0.top; omega) (by have := L1.a31; omega)
    have w1b : wok KL ((s.x 31).toNat - 8) := L1.wok (by have := R1.2.1; have := R1.2.2.1; omega)
      (by have := L0.top; omega) (by have := L1.a31; omega)
    refine ⟨s2, env1, a, b, rfl, ?_, hI s1 s2 I1 (by simp [s2, upd]) (by simp [s2, upd]) (by simp [s2, upd]) rfl rfl (fun _ _ => rfl),
      by simp [s2, upd, z1], x31, by simp [s2, upd], by simp [s2, upd], x8,
      fun k hk => by show s1.m (slotAddr p (s2.x 8).toNat k) = env1 k; rw [x8, ← e81]; exact F1 k hk, ag1,
      HRel_stack R1 (by simp [s2, upd]) (by rw [x31]; have := R1.2.2.1; omega) (fun _ _ _ => rfl), A1, m1⟩
    rw [← Nat.add_assoc]
    refine r1.trans (sstar_of_run r2 (fun j hj c hc => ?_))
    rcases j with _ | _ | _ | j
    · simp [run] at hc; subst hc; simp only [SafeX, c0]; rw [ea0]
      exact ⟨by decide, by decide, by decide, by decide, by omega, w1a⟩
    · simp [run, step, c0, wr, ea0] at hc; subst hc; simp only [SafeX, c1]
      refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
      · simp [upd]; omega
      · have : ea (upd s1.x 6 (s1.m ((s.x 31).toNat - 8 - 8)) 31) 8 = (s.x 31).toNat - 8 := by simpa [upd] using ea8
        simpa [this] using w1b
    · simp [run, step, c0, c1, wr, ea0, ea8, upd] at hc; subst hc; simp only [SafeX, c2]; simp [upd]; omega
    · omega

/-- **a leaf's load**: t1 := V env, nothing else changes -/
def LoadX (KL : LayW) (C : List J) (q n p nl hb E0 : Nat) (V : Env → UInt64) : Prop :=
  ∀ (s : St) (env : Env), s.x 0 = 0 → Frame p nl s env → FrameOK p nl s → Lay KL hb E0 p s → hb ≤ (s.x 31).toNat →
    ∃ s', SStarX KL C (q, s) (q + n, s') ∧ s'.x = upd s.x 6 (V env) ∧ s'.m = s.m

theorem load_const {KL : LayW} {C : List J} {q p nl hb E0 : Nat} {v : UInt64} (hC : At C q (liT 6 v)) :
    LoadX KL C q (liT 6 v).length p nl hb E0 (fun _ => v) := fun s _ z0 _ _ _ _ => by
  obtain ⟨s', r, hx, hm, _⟩ := li_srun (K := KL) (d := 6) s (by decide) (by decide) z0 hC
  exact ⟨s', r, hx, hm⟩

theorem load_loc {KL : LayW} {C : List J} {q p nl hb E0 k : Nat} (hk : k < nl) (hnl : nl < 251)
    (hC : At C q [.ld 6 8 (offOf p k)]) : LoadX KL C q 1 p nl hb E0 (fun env => env k) := fun s env _ F0 O0 L0 h31 => by
  obtain ⟨g1, g2, g3, g4⟩ := slotT_wok (k := k) L0 O0 h31 hk hnl
  have eo : offOf p k = slotOff p k := by unfold offOf slotOff; split <;> rfl
  have c0 := hC.at 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at c0
  rw [eo] at c0
  have e : ea (s.x 8) (slotOff p k) = slotAddr p (s.x 8).toNat k := by
    have := O0.fit; have := g1.2.1; have := L0.top; unfold ea slotAddr; unfold slotAddr at g1; omega
  refine ⟨_, .head (by simp only [SafeX, c0]; rw [e]; exact ⟨by decide, by decide, g2, g3, g4, g1⟩)
    (by simp only [step, c0]; rfl) (.refl _), ?_, by simp [wr]⟩
  simp only [wr, e]; rw [F0 k hk]; rfl

/-- **a leaf right operand** (Gen's g72): the left operand's code, the leaf's load to t1 (t0 has the left one); no room
check for the leaf -/
theorem evr_leaf {KL : LayW} {C : List J} {pc la n z d p nl hb E0 : Nat} {Inv : St → Prop} {RA WA RB WB : Nat → Prop}
    {SA : SemW} {V : Env → UInt64} (hI : InvOKH hb p Inv) (hz : (z = 8 ∧ d = 1) ∨ (z = 16 ∧ d = 0))
    (hA : EVHwS KL C pc la p nl Inv hb E0 RA WA 1 SA) (hB : LoadX KL C (pc + la) n p nl hb E0 V)
    (hV : ∀ env env', (∀ k, RB k → env k = env' k) → V env = V env') (sB : ∀ k, RB k → ¬ WA k)
    (hC : At C (pc + la + n) (if z = 16 then [.addi 31 31 8] else [])) :
    EVR KL C pc (la + (n + (if z = 16 then 1 else 0))) p nl Inv hb E0 (fun k => RA k ∨ RB k) (fun k => WA k ∨ WB k) d
      (pairS 1 SA (fun env _ H => some ([V env], H))) where
  stable := fun env env' sp H h => by
    simp only [pairS]
    rw [hA.stable env env' sp H (fun k hk => h k (Or.inl hk)), hV env env' (fun k hk => h k (Or.inr hk))]
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [pairS, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hS
    obtain ⟨⟨u, H1⟩, hSA, ⟨w, H2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := hS
    obtain ⟨s1, env1, r1, I1, z1, p1, l1, v1, e81, F1, ag1, R1, A1, u1, m1⟩ := hA.run s env H u H1 I0 z0 F0 O0 R0 L0 A0 hSA
    match u, l1, v1 with
    | [a], _, v1 =>
    have sp1 := hrel_sp R1
    have lt64 := (s.x 31).toNat_lt
    have top1 := R1.topSp
    have hbt := R1.hbTop
    have va : s1.m (s1.x 31).toNat = a := by rw [p1]; simpa using v1 0 (by omega)
    have L1 : Lay KL hb E0 p s1 := L0.post e81 r1.star.b p1 (by omega)
    have O1 : FrameOK p nl s1 := ⟨by rw [p1, e81]; have := O0.below; omega, O0.pnl, by rw [e81]; exact O0.fit⟩
    obtain ⟨s2, r2, x2, m2⟩ := hB s1 env1 z1 F1 O1 L1 (by omega)
    have eV : V env1 = V env := hV _ _ (fun k hk => ag1 k (sB k hk))
    rw [eV] at x2
    have st3 := r1.trans r2
    have x3 : ∀ r, r ≠ 5 → r ≠ 6 → s2.x r = s1.x r := fun r _ h6 => by rw [x2, upd_other _ _ h6]
    have x35 : s2.x 5 = a := by rw [x2, upd_other _ _ (by decide), u1 (by decide), va]
    have x36 : s2.x 6 = V env := by rw [x2, upd_same]
    have b3 : s2.b = s1.b := r2.star.b
    have y3 : s2.ly = s1.ly := r2.star.w
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨s2, env1, a, V env, rfl, by simpa [Nat.add_assoc] using st3, hI s1 s2 I1 (x3 8 (by decide) (by decide))
        (x3 28 (by decide) (by decide)) (x3 29 (by decide) (by decide)) b3 y3 (fun _ _ => by show s2.m _ = _; rw [m2]),
        by rw [x3 0 (by decide) (by decide), z1], by rw [x3 31 (by decide) (by decide), p1], x35, x36,
        by rw [x3 8 (by decide) (by decide), e81], ?_, fun k hk => ag1 k (fun q => hk (.inl q)),
        HRel_stack R1 (x3 30 (by decide) (by decide)) (by rw [x3 31 (by decide) (by decide)]; exact top1)
          (fun _ _ _ => by show s2.m _ = _; rw [m2]), A1, ?_⟩
      · intro k hk; show s2.m (slotAddr p (s2.x 8).toNat k) = env1 k
        rw [x3 8 (by decide) (by decide), m2]; exact F1 k hk
      · intro a' h1 h2; show s2.m a' = _; rw [m2]; exact m1 a' h1 (fun k hk q => h2 k hk (.inl q))
    · have c1 := hC.at 0 (by simp)
      simp only [ite_true, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add, List.getElem?_cons_zero] at c1
      have e8 : ea (s2.x 31) 8 = (s.x 31).toNat := by
        rw [x3 31 (by decide) (by decide)]; simp only [ea, p1]; omega
      let s4 : St := ⟨upd s2.x 31 (UInt64.ofNat (s.x 31).toNat), s2.m, s2.b, s2.ly⟩
      have r4 : SStarX KL C (pc + la + n, s2) (pc + la + n + 1, s4) :=
        .head (by
          simp only [SafeX, c1]; rw [x3 31 (by decide) (by decide), p1]
          exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩)
          (by simp only [step, c1, e8]; rfl) (.refl _)
      have x4 : ∀ r, r ≠ 31 → s4.x r = s2.x r := fun r h => upd_other _ _ h
      have x431 : (s4.x 31).toNat = (s.x 31).toNat := by simp [s4, upd]
      have x48 : s4.x 8 = s1.x 8 := by rw [x4 8 (by decide), x3 8 (by decide) (by decide)]
      refine ⟨s4, env1, a, V env, rfl, by simpa [Nat.add_assoc] using st3.trans r4, hI s1 s4 I1 x48
        (by rw [x4 28 (by decide), x3 28 (by decide) (by decide)]) (by rw [x4 29 (by decide), x3 29 (by decide) (by decide)])
        b3 y3 (fun _ _ => by show s2.m _ = _; rw [m2]),
        by rw [x4 0 (by decide), x3 0 (by decide) (by decide), z1], by rw [x431]; rfl, by rw [x4 5 (by decide), x35],
        by rw [x4 6 (by decide), x36], by rw [x48, e81], ?_, fun k hk => ag1 k (fun q => hk (.inl q)),
        HRel_stack R1 (by rw [x4 30 (by decide), x3 30 (by decide) (by decide)]) (by rw [x431]; show H1.top ≤ _; omega)
          (fun _ _ _ => by show s2.m _ = _; rw [m2]), A1, ?_⟩
      · intro k hk; show s2.m (slotAddr p (s4.x 8).toNat k) = env1 k
        rw [x48, m2]; exact F1 k hk
      · intro a' h1 h2; show s2.m a' = _; rw [m2]; exact m1 a' h1 (fun k hk q => h2 k hk (.inl q))

/-! ## IF -/

/-- the operands in t0, t1, then the branch: the run up to the first word of the chosen arm -/
theorem ifPre {KL : LayW} {C : List J} {pc lp lt p nl hb E0 cmp : Nat} {Inv : St → Prop} {RP WP : Nat → Prop} {SP : SemW}
    (hP : EVR KL C pc lp p nl Inv hb E0 RP WP 0 SP) (hH : At C (pc + lp) (brHd cmp lt))
    (s : St) (env : Env) (H : Hp) (vs : List UInt64) (H1 : Hp) (I0 : Inv s) (z0 : s.x 0 = 0) (F0 : Frame p nl s env)
    (O0 : FrameOK p nl s) (R0 : HRel hb s H) (L0 : Lay KL hb E0 p s) (A0 : HAl H)
    (hSP : SP env (s.x 31).toNat H = some (vs, H1)) (hCl : pc + lp + 3 + lt < C.length) (hC18 : C.length < 2 ^ 18) :
    ∃ s2 env1 a b, vs = [a, b] ∧ SStarX KL C (pc, s) (if cmpF cmp a b then pc + lp + 2 else pc + lp + 3 + lt, s2) ∧
      Inv s2 ∧ s2.x 0 = 0 ∧
      (s2.x 31).toNat = (s.x 31).toNat ∧ s2.x 8 = s.x 8 ∧ Frame p nl s2 env1 ∧ FrameOK p nl s2 ∧
      HRel hb s2 H1 ∧ Lay KL hb E0 p s2 ∧ HAl H1 ∧ (∀ k, ¬ WP k → env1 k = env k) ∧
      ∀ a', (s.x 31).toNat ≤ a' → (∀ k, k < nl → WP k → a' ≠ slotAddr p (s.x 8).toNat k) → s2.m a' = s.m a' := by
  obtain ⟨s2, env1, a, b, rfl, r1, I2, z2, x31, x5, x6, x8, F2, ag1, R2, A1, mm⟩ := hP.run s env H vs H1 I0 z0 F0 O0 R0 L0 A0 hSP
  obtain ⟨o1, o2, o3⟩ := O0
  have O2 : FrameOK p nl s2 := ⟨by rw [x31, x8]; omega, o2, by rw [x8]; omega⟩
  have L2 : Lay KL hb E0 p s2 := L0.post' x8 r1.star.b (by rw [x31]; omega)
  have c3 := hH.at 0 (by simp [brHd]); have c4 := hH.at 1 (by simp [brHd])
  simp only [brHd, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c3 c4
  have safe3 : SafeX KL C (pc + lp, s2) := safe_cmp KL s2 c3
  have sc := step_cmp (s := s2) c3
  rw [x5, x6] at sc
  refine ⟨s2, env1, a, b, rfl, ?_, I2, z2, by rw [x31]; omega, x8, F2, O2, R2, L2, A1, ag1, mm⟩
  by_cases hc : cmpF cmp a b
  · rw [ite_eq_left hc] at sc ⊢
    exact r1.trans (.head safe3 sc (.refl _))
  · rw [ite_eq_right hc] at sc ⊢
    have sj0 : step C (pc + lp + 1, s2) =
        some (pc + lp + 3 + lt, wr s2 0 (UInt64.ofNat (s2.b + s2.lo (pc + lp + 1 + 1)))) := by
      simp [step, c4]; omega
    have w2 : wr s2 0 (UInt64.ofNat (s2.b + s2.lo (pc + lp + 1 + 1))) = s2 := by simp [wr]
    rw [w2] at sj0
    have sj2 : SafeX KL C (pc + lp + 1, s2) := by simp only [SafeX, c4]; simp; omega
    exact r1.trans (.head safe3 sc (.head sj2 sj0 (.refl _)))

theorem ifX {KL : LayW} {C : List J} {pc lp lt le p nl hb E0 w cmp : Nat} {Inv : St → Prop} {RP WP RT WT RE WE : Nat → Prop}
    {SP ST SE : SemW}
    (hP : EVR KL C pc lp p nl Inv hb E0 RP WP 0 SP) (hH : At C (pc + lp) (brHd cmp lt))
    (hT : EVHwS KL C (pc + lp + 2) lt p nl Inv hb E0 RT WT w ST)
    (hJ : C[pc + lp + 2 + lt]? = some (.jal 0 ((le : Int) + 1)))
    (hE : EVHwS KL C (pc + lp + 3 + lt) le p nl Inv hb E0 RE WE w SE)
    (sT : ∀ k, RT k → ¬ WP k) (sE : ∀ k, RE k → ¬ WP k) (hCl : pc + (lp + 3 + lt + le) < C.length)
    (hC18 : C.length < 2 ^ 18) :
    EVHwS KL C pc (lp + 3 + lt + le) p nl Inv hb E0 (fun k => RP k ∨ RT k ∨ RE k) (fun k => WP k ∨ WT k ∨ WE k) w
      (ifS cmp SP ST SE) where
  stable := fun env env' sp H h => by
    simp only [ifS]
    rw [hP.stable env env' sp H (fun k hk => h k (Or.inl hk))]
    cases SP env' sp H with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      rw [hT.stable env env' sp r.2 (fun k hk => h k (Or.inr (Or.inl hk))),
        hE.stable env env' sp r.2 (fun k hk => h k (Or.inr (Or.inr hk)))]
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [ifS, Option.bind_eq_some_iff] at hS
    obtain ⟨⟨ab, H1⟩, hSP, hS⟩ := hS
    obtain ⟨s2, env1, a, b, rfl, st2, I2, z2, x31, x8, F2, O2, R2, L2, A1, ag1, mm⟩ :=
      ifPre hP hH s env H ab H1 I0 z0 F0 O0 R0 L0 A0 hSP (by omega) hC18
    dsimp only at hS
    by_cases hc : cmpF cmp a b
    · rw [ite_eq_left hc] at hS st2
      have hST : ST env1 (s2.x 31).toNat H1 = some (vs, H') := by
        rw [x31, hT.stable env1 env _ _ (fun k hk => ag1 k (sT k hk))]; exact hS
      obtain ⟨s4, env4, r4, I4, z4, p4, l4, v4, e84, F4, ag4, R4, A4, u4, m4⟩ := hT.run s2 env1 H1 vs H' I2 z2 F2 O2 R2 L2 A1 hST
      have sj : step C (pc + lp + 2 + lt, s4) =
          some (pc + (lp + 3 + lt + le), wr s4 0 (UInt64.ofNat (s4.b + s4.lo (pc + lp + 2 + lt + 1)))) := by
        simp [step, hJ]; omega
      have w4 : wr s4 0 (UInt64.ofNat (s4.b + s4.lo (pc + lp + 2 + lt + 1))) = s4 := by simp [wr]
      rw [w4] at sj
      have sj4 : SafeX KL C (pc + lp + 2 + lt, s4) := by simp only [SafeX, hJ]; simp; omega
      refine ⟨s4, env4, st2.trans (r4.trans (.head sj4 sj (.refl _))), I4, z4, by rw [p4, x31], l4, ?_,
        by rw [e84, x8], F4, ?_, R4, A4, u4, ?_⟩
      · intro i hi; rw [x31] at v4; exact v4 i hi
      · intro k hk; simp only [not_or] at hk; rw [ag4 k hk.2.1, ag1 k hk.1]
      · intro a' ha hW
        rw [m4 a' (by rw [x31]; exact ha) (fun k hk wk => by rw [x8]; exact hW k hk (Or.inr (Or.inl wk))),
          mm a' ha (fun k hk wk => hW k hk (Or.inl wk))]
    · rw [ite_eq_right hc] at hS st2
      have hSE : SE env1 (s2.x 31).toNat H1 = some (vs, H') := by
        rw [x31, hE.stable env1 env _ _ (fun k hk => ag1 k (sE k hk))]; exact hS
      obtain ⟨s5, env5, r5, I5, z5, p5, l5, v5, e85, F5, ag5, R5, A5, u5, m5⟩ := hE.run s2 env1 H1 vs H' I2 z2 F2 O2 R2 L2 A1 hSE
      refine ⟨s5, env5, ?_, I5, z5, by rw [p5, x31], l5, ?_, by rw [e85, x8], F5, ?_, R5, A5, u5, ?_⟩
      · have : pc + lp + 3 + lt + le = pc + (lp + 3 + lt + le) := by omega
        rw [← this]; exact st2.trans r5
      · intro i hi; rw [x31] at v5; exact v5 i hi
      · intro k hk; simp only [not_or] at hk; rw [ag5 k hk.2.2, ag1 k hk.1]
      · intro a' ha hW
        rw [m5 a' (by rw [x31]; exact ha) (fun k hk wk => by rw [x8]; exact hW k hk (Or.inr (Or.inr wk))),
          mm a' ha (fun k hk wk => hW k hk (Or.inl wk))]

/-- **the head of a LET**: the code at [pc, pc+n) works out what `SV` says and has the w words in the slots k0, k0+1, … -/
structure LetHd (KL : LayW) (C : List J) (pc n p nl : Nat) (Inv : St → Prop) (hb E0 : Nat) (Rv Wv : Nat → Prop) (k0 w : Nat) (SV : SemW) : Prop where
  run : ∀ (s : St) (env : Env) (H : Hp) (u : List UInt64) (H1 : Hp), Inv s → s.x 0 = 0 → Frame p nl s env →
    FrameOK p nl s → HRel hb s H → Lay KL hb E0 p s → HAl H → SV env (s.x 31).toNat H = some (u, H1) →
    ∃ s2 env1, SStarX KL C (pc, s) (pc + n, s2) ∧ Inv s2 ∧ s2.x 0 = 0 ∧
      (s2.x 31).toNat = (s.x 31).toNat ∧ s2.x 8 = s.x 8 ∧ Frame p nl s2 (setW env1 k0 w u) ∧ FrameOK p nl s2 ∧
      HRel hb s2 H1 ∧ Lay KL hb E0 p s2 ∧ HAl H1 ∧ (∀ k, ¬ Wv k → env1 k = env k) ∧
      ∀ a, (s.x 31).toNat ≤ a → (∀ k, k < nl → (Wv k ∨ (k0 ≤ k ∧ k < k0 + w)) → a ≠ slotAddr p (s.x 8).toNat k) →
        s2.m a = s.m a
  stable : ∀ env env' sp H, (∀ k, Rv k → env k = env' k) → SV env sp H = SV env' sp H

/-- the ordinary head: the value on the stack, then its words into the slots -/
theorem letHd_val {KL : LayW} {C : List J} {pc lv p nl hb E0 k0 w : Nat} {Inv : St → Prop} {Rv Wv : Nat → Prop} {SV : SemW}
    (hI : InvOKH hb p Inv) (hv : EVHwS KL C pc lv p nl Inv hb E0 Rv Wv w SV) (hS : At C (pc + lv) (popN p k0 w))
    (hk0 : k0 + w ≤ nl) (hnl : nl < 251) : LetHd KL C pc (lv + popL w) p nl Inv hb E0 Rv Wv k0 w SV := by
  refine ⟨fun s env H u H1 I0 z0 F0 O0 R0 L0 A0 hSV => ?_, hv.stable⟩
  rw [← Nat.add_assoc]
  obtain ⟨s1, env1, r1, I1, z1, p1, lu, v1, e81, F1, ag1, R1, A1, u1, m1⟩ := hv.run s env H u H1 I0 z0 F0 O0 R0 L0 A0 hSV
  obtain ⟨o1, o2, o3⟩ := O0
  have lt64 := (s.x 31).toNat_lt
  have sp1 := hrel_sp R1
  have T1 : (s1.x 31).toNat + 8 * w = (s.x 31).toNat := by rw [p1]; have := R1.2.2.1; omega
  obtain ⟨s2, r2, p2, e82, ex2, eb2, ms2, mo2⟩ := popN_run (p := p) (k0 := k0) w (pc + lv) s1 hS (by omega) u1
    (fun j j' hj hj' e => by have := slotAddr_inj (nl := nl) (by rw [e81]; omega) (by omega) (by omega) e; omega)
    (fun j i hj hi => by
      rw [e81]; have := slotAddr_ge (T := (s.x 31).toNat) (k := k0 + j) (by omega) o2 (by omega); omega)
  have L1 : Lay KL hb E0 p s1 := L0.post e81 r1.star.b p1 (by have := R1.1; have := R1.2.1; have := R1.2.2.1; omega)
  have ss2 : SStarX KL C (pc + lv, s1) (pc + lv + popL w, s2) := (popN_srun w (pc + lv) s1 hS (by omega) (by omega)
    (fun j hj => by
      have hk : k0 + j < nl := by omega
      obtain ⟨g1, g2, g3, g4⟩ := slotT_wok (k := k0 + j) L1 ⟨by rw [p1, e81]; omega, o2, by rw [e81]; omega⟩
        (by have := R1.2.1; have := R1.2.2.1; omega) hk hnl
      refine ⟨L1.wok (by have := R1.2.1; have := R1.2.2.1; omega) (by have := L0.top; omega)
        (by have := L1.a31; omega), g1, g2, g3, g4⟩)
    _ r2)
  rw [e81] at ms2 mo2
  have x31 : (s2.x 31).toNat = (s.x 31).toNat := by rw [p2, T1]
  have x8 : s2.x 8 = s.x 8 := by rw [e82, e81]
  have x30 : s2.x 30 = s1.x 30 := ex2 30 (by decide) (by decide)
  have F2 : Frame p nl s2 (setW env1 k0 w u) := by
    intro k hk
    show s2.m (slotAddr p (s2.x 8).toNat k) = setW env1 k0 w u k
    rw [x8]
    by_cases e : k0 ≤ k ∧ k < k0 + w
    · have := ms2 (k - k0) (by omega)
      rw [show k0 + (k - k0) = k by omega] at this
      rw [this, show (s1.x 31).toNat + 8 * (w - 1 - (k - k0)) = (s.x 31).toNat - 8 * (k - k0 + 1) by omega,
        v1 (k - k0) (by omega)]
      simp [setW, e]
    · rw [mo2 _ (fun j hj h => e (by have := slotAddr_inj (nl := nl) (by omega) hk (by omega) h; omega))]
      simp only [setW, e, ite_false]; rw [← e81]; exact F1 k hk
  have slot_hi : ∀ j, j < w → (s.x 31).toNat ≤ slotAddr p (s.x 8).toNat (k0 + j) ∧
      slotAddr p (s.x 8).toNat (k0 + j) < (s.x 8).toNat + 8 * p + 16 := fun j hj =>
    ⟨slotAddr_ge (T := (s.x 31).toNat) (k := k0 + j) (by omega) o2 (by omega), slotAddr_lt (nl := nl) (by omega)⟩
  have I2 : Inv s2 := by
    apply hI s1 s2 I1 (by rw [e82]) (ex2 28 (by decide) (by decide)) (ex2 29 (by decide) (by decide)) eb2 (run_star r2).w
    intro a ha
    apply mo2 a; intro j hj e; apply ha; rw [e81, e]
    have hh := slot_hi j hj; have := R1.1; have := R1.2.1; have := R1.2.2.1
    exact ⟨by omega, hh.2⟩
  have z2 : s2.x 0 = 0 := by rw [ex2 0 (by decide) (by decide), z1]
  have R2 : HRel hb s2 H1 := HRel_stack R1 x30 (by rw [x31]; have := R1.2.2.1; omega) (fun a h1 h2 => by
    apply mo2 a; intro j hj e; have := slot_hi j hj; have := R1.2.2.1; omega)
  refine ⟨s2, env1, r1.trans ss2, I2, z2, x31, x8, F2, ⟨by rw [x31, x8]; omega, o2, by rw [x8]; omega⟩, R2,
    L0.post' x8 (by rw [eb2, r1.star.b]) x31, A1, ag1, ?_⟩
  intro a ha hW
  rw [mo2 a (fun j hj e => hW (k0 + j) (by omega) (Or.inr ⟨by omega, by omega⟩) e)]
  exact m1 a ha (fun k hk wk => hW k hk (Or.inl wk))


theorem letX {KL : LayW} {C : List J} {pc n lb p nl hb E0 k0 w wb : Nat} {Inv : St → Prop} {Rv Wv Rb Wb : Nat → Prop}
    {SV SB : SemW} (hv : LetHd KL C pc n p nl Inv hb E0 Rv Wv k0 w SV)
    (hb' : EVHwS KL C (pc + n) lb p nl Inv hb E0 Rb Wb wb SB)
    (hsc : ∀ k, Rb k → ¬ (k0 ≤ k ∧ k < k0 + w) → ¬ Wv k) :
    EVHwS KL C pc (n + lb) p nl Inv hb E0 (fun k => Rv k ∨ (Rb k ∧ ¬ (k0 ≤ k ∧ k < k0 + w)))
      (fun k => Wv k ∨ (k0 ≤ k ∧ k < k0 + w) ∨ Wb k) wb (letS k0 w SV SB) where
  stable := fun env env' sp H h => by
    simp only [letS]
    rw [hv.stable env env' sp H (fun k hk => h k (Or.inl hk))]
    cases SV env' sp H with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      apply hb'.stable; intro k hk
      unfold setW
      split
      · rfl
      · rename_i hk'; exact h k (Or.inr ⟨hk, hk'⟩)
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS' => by
    simp only [letS, Option.bind_eq_some_iff] at hS'
    obtain ⟨⟨u, H1⟩, hSV, hSB⟩ := hS'
    obtain ⟨s2, env1, r2, I2, z2, x31, x8, F2, O2, R2, L2, A2, ag1, mm⟩ := hv.run s env H u H1 I0 z0 F0 O0 R0 L0 A0 hSV
    have h2 : SB (setW env1 k0 w u) (s2.x 31).toNat H1 = some (vs, H') := by
      rw [x31, ← hSB]; exact hb'.stable _ _ _ _ (setW_agree ag1 hsc)
    obtain ⟨s3, env3, r3, I3, z3, p3, l3, v3, e83, F3, ag3, R3, A3, u3, m3⟩ := hb'.run s2 _ H1 vs H' I2 z2 F2 O2 R2 L2 A2 h2
    refine ⟨s3, env3, by rw [← Nat.add_assoc]; exact r2.trans r3, I3, z3, by rw [p3, x31], l3, ?_, by rw [e83, x8], F3, ?_, R3, A3, u3, ?_⟩
    · intro i hi; rw [x31] at v3; exact v3 i hi
    · intro k hk; simp only [not_or] at hk
      rw [ag3 k hk.2.2]; simp only [setW, hk.2.1, ite_false]; exact ag1 k hk.1
    · intro a ha hW
      rw [m3 a (by rw [x31]; exact ha) (fun k hk wk => by rw [x8]; exact hW k hk (Or.inr (Or.inr wk)))]
      exact mm a ha (fun k hk wk => hW k hk (wk.elim Or.inl (fun h => Or.inr (Or.inl h))))

end Templates
