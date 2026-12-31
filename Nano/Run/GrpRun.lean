/- The run of a group (Grp.lean) as a safe run: `grpX` (there is room: every word is stored) and `grpRoom` (no room: word 1, the
out-of-memory stub), for the semantics `wsF`: all words at once.  `svLF_ld`: that is the operand-by-operand semantics of the
leading leaves, so `svF` and memoryNeeded do not change. -/
import Nano.Run.RoomRun
namespace Templates
open CallProbe SimW SafeRun ParSpec PushW

/-- the slots that a group reads -/
def rdW (ws : List PW) (k : Nat) : Prop := PW.s k ∈ ws

/-- pushing all words of ws at once -/
def wsF (ws : List PW) : SemWX := fun env sp H =>
  if ws = [] ∨ H.top + 8 * ws.length ≤ sp then .ok (ws.map (pwV env), H) else .error .room

/-! ## the same semantics as one push per word -/

theorem wsF_pair (a b : List PW) (S : SemWX) :
    pairF a.length (wsF a) (pairF b.length (wsF b) S) = pairF (a ++ b).length (wsF (a ++ b)) S := by
  funext env sp H
  rcases a with _ | ⟨x, a⟩
  · simp only [pairF, wsF, Except.bind, List.length_nil, List.nil_append, List.map_nil, Nat.mul_zero, Nat.sub_zero, true_or, ite_true]
    split <;> simp_all
  rcases b with _ | ⟨y, b⟩
  · simp only [pairF, wsF, List.append_nil]
    split
    · simp only [Except.bind, List.length_nil, Nat.mul_zero, Nat.sub_zero, true_or, ite_true, List.map_nil, List.nil_append]
      cases S env (sp - 8 * (x :: a).length) H <;> rfl
    · rfl
  simp only [pairF, wsF, List.length_append, List.length_cons, List.cons_append]
  by_cases h1 : H.top + 8 * (a.length + 1) ≤ sp
  · by_cases h2 : H.top + 8 * (b.length + 1) ≤ sp - 8 * (a.length + 1)
    · have h3 : H.top + 8 * (a.length + (b.length + 1) + 1) ≤ sp := by omega
      simp only [h1, h2, h3, or_true, ite_true, Except.bind]
      rw [show sp - 8 * (a.length + 1) - 8 * (b.length + 1) = sp - 8 * (a.length + (b.length + 1) + 1) by omega]
      cases S env (sp - 8 * (a.length + (b.length + 1) + 1)) H <;> simp
    · have h3 : ¬ H.top + 8 * (a.length + (b.length + 1) + 1) ≤ sp := by omega
      simp [h1, h2, h3, Except.bind]
  · have h3 : ¬ H.top + 8 * (a.length + (b.length + 1) + 1) ≤ sp := by omega
    simp [h1, h3, Except.bind]

theorem wsF_app (a b : List PW) : pairF a.length (wsF a) (wsF b) = wsF (a ++ b) := by
  have h (l : List PW) : pairF l.length (wsF l) nilF = wsF l := by
    funext env sp H; simp only [pairF, wsF, nilF]; split <;> simp [Except.bind]
  rw [← h b, wsF_pair, h]

theorem wsF_one (w : PW) : wsF [w] = leafF (fun env => pwV env w) := by
  funext env sp H; simp [wsF, leafF]

theorem wsF_slots : ∀ (w k : Nat), wsF (slotsW k w) = localF k w
  | 0, k => by funext env sp H; simp [wsF, slotsW, localF, nilF]
  | w + 1, k => by
    rw [slotsW, localF, ← wsF_slots w (k + 1), show (fun env : Env => env k) = fun env => pwV env (.s k) from rfl, ← wsF_one]
    exact (wsF_app [.s k] _).symm

/-- a leaf operand: its words, its width -/
theorem leafN_sem (K : SC) (fsX : Nat → SemDX) {c : Nd} (h : leafN c ≠ []) :
    svF K fsX c = wsF (leafN c) ∧ wd K c = (leafN c).length := by
  cases c <;> simp [leafN] at h ⊢ <;> simp only [svF, wd]
  · rw [wsF_one]; simp [pwV]
  · rw [wsF_slots]; simp

/-- **the operands = the group's words at once, then the other operands** -/
theorem svLF_ld (K : SC) (fsX : Nat → SemDX) : ∀ (cs : List Nd) (b : Nat),
    svLF K fsX cs = pairF (ldW b cs).length (wsF (ldW b cs)) (svLF K fsX (cs.drop (ldN b cs))) ∧
    wdL K cs = (ldW b cs).length + wdL K (cs.drop (ldN b cs))
  | [], b => by constructor <;> simp [ldW, ldN, svLF]; funext env sp H; simp [pairF, wsF, nilF, Except.bind]
  | c :: cs, b => by
    unfold ldW ldN
    by_cases h : leafN c ≠ [] ∧ (leafN c).length ≤ b
    · obtain ⟨i1, i2⟩ := svLF_ld K fsX cs (b - (leafN c).length)
      obtain ⟨s1, s2⟩ := leafN_sem K fsX h.1
      simp only [h, ne_eq, not_false_eq_true, and_self, ite_true, List.drop_succ_cons]
      constructor
      · rw [svLF, s1, s2, i1, wsF_pair]
      · rw [wdL, s2, i2, List.length_append, Nat.add_assoc]
    · rw [ite_eq_right h, ite_eq_right h]
      constructor
      · funext env sp H; simp only [pairF, wsF, List.drop_zero, true_or, ite_true, Except.bind, List.length_nil, List.map_nil, Nat.mul_zero, Nat.sub_zero]
        cases svLF K fsX (c :: cs) env sp H <;> simp
      · simp

/-- what the group reads and what the other operands read, write, need are the list's -/
theorem ld_side (K : SC) : ∀ (cs : List Nd) (b : Nat), OkL K cs → OpL cs →
    (ldW b cs).length ≤ b ∧ (∀ w ∈ ldW b cs, pwOk K.nl w) ∧ (∀ k, rdW (ldW b cs) k → rdL cs k) ∧
    (∀ k, rdL (cs.drop (ldN b cs)) k → rdL cs k) ∧ (∀ k, wrL K.p (cs.drop (ldN b cs)) k → wrL K.p cs k) ∧
    OkL K (cs.drop (ldN b cs)) ∧ OpL (cs.drop (ldN b cs))
  | [], b, h1, h2 => by simp [ldW, ldN, rdW, h1, h2]
  | c :: cs, b, h1, h2 => by
    unfold ldW ldN
    by_cases h : leafN c ≠ [] ∧ (leafN c).length ≤ b
    · simp only [OkL, OpL] at h1 h2
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ld_side K cs (b - (leafN c).length) h1.2.1 h2.2
      have hs : ∀ (w k : Nat) (x : PW), x ∈ slotsW k w → ∃ j, x = .s j ∧ k ≤ j ∧ j < k + w := by
        intro w; induction w with
        | zero => intro k x hx; simp [slotsW] at hx
        | succ w ih =>
          intro k x hx; simp only [slotsW, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨k, rfl, by omega, by omega⟩
          · obtain ⟨j, e, q1, q2⟩ := ih (k + 1) x hx; exact ⟨j, e, by omega, by omega⟩
      have hc : (∀ w ∈ leafN c, pwOk K.nl w) ∧ ∀ k, rdW (leafN c) k → rd c k := by
        have o1 := h1.1; have o3 := h.1
        cases c <;> simp only [leafN, ne_eq, not_true_eq_false, OkV] at o3 o1 ⊢
        · exact ⟨fun w hw => by simp at hw; subst hw; trivial, fun k hk => by simp [rdW] at hk⟩
        · refine ⟨fun w hw => ?_, fun k hk => ?_⟩
          · obtain ⟨j, rfl, q1, q2⟩ := hs _ _ _ hw; simp only [pwOk]; omega
          · obtain ⟨j, e, q1, q2⟩ := hs _ _ _ hk
            obtain rfl := PW.s.inj e; simp only [rd]; exact ⟨q1, q2⟩
      simp only [h, ne_eq, not_false_eq_true, and_self, ite_true, List.drop_succ_cons, List.length_append, rdL, wrL]
      refine ⟨by omega, fun w hw => ?_, fun k hk => ?_, fun k hk => .inr (a4 k hk), fun k hk => .inr (a5 k hk), a6, a7⟩
      · exact (List.mem_append.1 hw).elim (hc.1 w) (a2 w)
      · exact (List.mem_append.1 hk).elim (fun q => .inl (hc.2 k q)) (fun q => .inr (a3 k q))
    · rw [ite_eq_right h, ite_eq_right h]
      exact ⟨by simp, by simp, by simp [rdW], fun _ q => q, fun _ q => q, h1, h2⟩

/-! ## the runs -/

/-- one word to t0 -/
theorem pw_srun {KL : LayW} {C : List J} {pc p nl : Nat} {s : St} {env : Env} (w : PW) (hC : At C pc (pwJ p w))
    (hx0 : s.x 0 = 0) (ok : pwOk nl w) (F : Frame p nl s env) (hp : p ≤ nl) (hnl : nl < 251) (h8 : (s.x 8).toNat < 2 ^ 62)
    (h8' : 8 * (nl - p) ≤ (s.x 8).toNat) (hw : ∀ k, k < nl → wok KL (CallProbe.slotAddr p k (s.x 8).toNat)) :
    ∃ s', SStarX KL C (pc, s) (pc + (pwJ p w).length, s') ∧ s'.x = upd s.x 5 (pwV env w) ∧ s'.m = s.m ∧ s'.b = s.b := by
  cases w with
  | c v => exact li_srun s (by decide) (by decide) hx0 hC
  | s k =>
    simp only [pwOk] at ok
    have l0 := hC.at 0 (by simp [pwJ]); simp [pwJ] at l0
    have ea0 : ea (s.x 8) (offOf p k) = CallProbe.slotAddr p k (s.x 8).toNat := ea_slot p k _ h8 _ rfl
    have hv : CallProbe.slotAddr p k (s.x 8).toNat = slotAddr p (s.x 8).toNat k := slotAddr_eq (nl := nl) (by omega)
    refine ⟨⟨upd s.x 5 (s.m (CallProbe.slotAddr p k (s.x 8).toNat)), s.m, s.b, s.ly⟩, .one ?_ ?_, ?_, rfl, rfl⟩
    · simp only [SafeX, l0]; refine ⟨by decide, by decide, ?_, ?_, ?_, by rw [ea0]; exact hw k ok⟩ <;> unfold offOf <;>
        split <;> omega
    · simp [CallProbe.step, l0, CallProbe.wr, ea0, pwJ]
    · simp only [pwV]; rw [hv, F k ok]

/-- the stores: words ws from t6 up, the last one at t6 -/
theorem grpJ_srun {KL : LayW} {C : List J} {p nl : Nat} {env : Env} (hp : p ≤ nl) (hnl : nl < 251) : ∀ (ws : List PW) (pc : Nat) (s : St),
    At C pc (grpJ p ws) → s.x 0 = 0 → (∀ w ∈ ws, pwOk nl w) → ws.length ≤ 250 → Frame p nl s env → (s.x 8).toNat < 2 ^ 62 →
    (s.x 31).toNat + 8 * ws.length + 8 * (nl - p) ≤ (s.x 8).toNat → (∀ k, k < nl → wok KL (CallProbe.slotAddr p k (s.x 8).toNat)) →
    (∀ j, j < ws.length → wok KL ((s.x 31).toNat + 8 * j)) →
    ∃ s', SStarX KL C (pc, s) (pc + (grpJ p ws).length, s') ∧ (∀ i, i ≠ 5 → s'.x i = s.x i) ∧ ((ws = [] → s.x 5 = s.m (s.x 31).toNat) → s'.x 5 = s'.m (s.x 31).toNat) ∧ s'.b = s.b ∧
      (∀ i, i < ws.length → s'.m ((s.x 31).toNat + 8 * (ws.length - 1 - i)) = (ws.map (pwV env)).getD i 0) ∧
      (∀ a, (a < (s.x 31).toNat ∨ (s.x 31).toNat + 8 * ws.length ≤ a) → s'.m a = s.m a)
  | [], pc, s, _, _, _, _, _, _, _, _, _ => ⟨s, .refl _, fun _ _ => rfl, fun h => h rfl, rfl, fun i hi => absurd hi (by simp), fun _ _ => rfl⟩
  | w :: ws, pc, s, hC, hx0, ok, hl, F, h8, hh, hw, hs => by
    simp only [List.length_cons] at hl hh hs ⊢
    obtain ⟨c1, c2, c3⟩ := At.mid (l1 := pwJ p w) hC
    obtain ⟨s1, r1, x1, m1, b1⟩ := pw_srun (KL := KL) w c1 hx0 (ok w (by simp)) F hp hnl h8 (by omega) hw
    have l0 := At.one c2
    have e31 : s1.x 31 = s.x 31 := by rw [x1]; exact upd_other _ _ (by decide)
    have e8 : s1.x 8 = s.x 8 := by rw [x1]; exact upd_other _ _ (by decide)
    have e5 : s1.x 5 = pwV env w := by rw [x1]; exact upd_same _ _ _
    have ea0 : ea (s1.x 31) (8 * (ws.length : Int)) = (s.x 31).toNat + 8 * ws.length := by rw [e31]; unfold ea; omega
    let s2 : St := ⟨s1.x, upd s1.m ((s.x 31).toNat + 8 * ws.length) (pwV env w), s1.b, s1.ly⟩
    have r2 : SStarX KL C (pc + (pwJ p w).length, s1) (pc + (pwJ p w).length + 1, s2) := by
      refine .one ?_ ?_
      · simp only [SafeX, l0, ea0, e31]
        exact ⟨by decide, by decide, by omega, by omega, by omega, hs ws.length (by omega)⟩
      · simp only [CallProbe.step, l0, ea0, e5, s2]
    have hge : ∀ k, k < nl → (s.x 31).toNat + 8 * (ws.length + 1) ≤ slotAddr p (s.x 8).toNat k := fun k hk =>
      slotAddr_ge hh hp hk
    have F2 : Frame p nl s2 env := fun k hk => by
      show upd s1.m _ _ (slotAddr p (s1.x 8).toNat k) = env k
      rw [e8, m1, upd_other _ _ (by have := hge k hk; omega)]; exact F k hk
    obtain ⟨s3, r3, x3, t3, b3, v3, o3⟩ := grpJ_srun (KL := KL) (env := env) hp hnl ws _ s2 c3 (by show s1.x 0 = 0; rw [x1]; simpa [upd] using hx0)
      (fun x hx => ok x (by simp [hx])) (by omega) F2 (by show (s1.x 8).toNat < _; rw [e8]; exact h8)
      (by show (s1.x 31).toNat + _ + _ ≤ (s1.x 8).toNat; rw [e31, e8]; omega) (by show ∀ k, k < nl → wok KL (CallProbe.slotAddr p k (s1.x 8).toNat); rw [e8]; exact hw)
      (by show ∀ j, j < ws.length → wok KL ((s1.x 31).toNat + 8 * j); rw [e31]; exact fun j hj => hs j (by omega))
    have e31' : s2.x 31 = s.x 31 := e31
    rw [e31'] at v3 o3
    refine ⟨s3, ?_, fun i hi => by rw [x3 i hi]; show s1.x i = _; rw [x1]; exact upd_other _ _ hi, fun _ => ?_, by rw [b3]; exact b1, fun i hi => ?_, fun a ha => ?_⟩
    · have := (r1.trans r2).trans r3
      rw [show pc + (grpJ p (w :: ws)).length = pc + (pwJ p w).length + [J.sd 5 31 (8 * (ws.length : Int))].length + (grpJ p ws).length by
        simp [grpJ]; omega]
      exact this
    · rw [e31'] at t3
      exact t3 fun hn => by subst hn; show s1.x 5 = upd s1.m _ _ _; rw [e5]; simp [upd_same]
    · rcases i with _ | i
      · rw [o3 _ (by omega)]
        show upd s1.m _ _ _ = _
        rw [show ws.length + 1 - 1 - 0 = ws.length by omega, upd_same]; rfl
      · rw [show ws.length + 1 - 1 - (i + 1) = ws.length - 1 - i by omega, v3 i (by omega)]; simp
    · rw [o3 a (by omega)]; show upd s1.m _ _ a = _
      rw [upd_other _ _ (by omega), m1]

/-- the head of a group: t6 down -/
def grpS (s : St) (n : Nat) : St := ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 8 * n)), s.m, s.b, s.ly⟩
theorem grpS_31 (s : St) (n : Nat) : ((grpS s n).x 31).toNat = (s.x 31).toNat - 8 * n := by
  have := (s.x 31).toNat_lt; simp [grpS, upd_same]; omega
theorem grpS_x (s : St) (n : Nat) {i : Nat} (h : i ≠ 31) : (grpS s n).x i = s.x i := by simp [grpS, upd, h]

theorem grp_at {C : List J} {pc p : Nat} {ws : List PW} (hne : ws ≠ []) (hC : At C pc (grpT p ws pc)) :
    C[pc]? = some (.addi 31 31 (-(8 * (ws.length : Int)))) ∧ C[pc + 1]? = some (.bgeu 31 30 2) ∧
    C[pc + 2]? = some (.jal 0 ((1 : Int) - ((pc : Int) + 2))) ∧ At C (pc + 3) (grpJ p ws) := by
  unfold grpT at hC; rw [ite_eq_right hne] at hC
  exact ⟨hC.left 0 (by simp), hC.left 1 (by simp), hC.left 2 (by simp), hC.right⟩

theorem grp_s0 {KL : LayW} {C : List J} {pc p : Nat} {ws : List PW} {s : St} (hne : ws ≠ []) (hC : At C pc (grpT p ws pc))
    (hl : ws.length ≤ 250) (h : 8 * ws.length ≤ (s.x 31).toNat) : SStarX KL C (pc, s) (pc + 1, grpS s ws.length) := by
  have h0 := (grp_at hne hC).1
  have lt := (s.x 31).toNat_lt
  have e : ea (s.x 31) (-(8 * (ws.length : Int))) = (s.x 31).toNat - 8 * ws.length := by unfold ea; omega
  refine .one ?_ ?_
  · simp only [SafeX, h0]; omega
  · simp [CallProbe.step, h0, CallProbe.wr, e, grpS]

/-- **a group with room** -/
theorem grpX {KL : LayW} {C : List J} {pc p nl hb E0 : Nat} {Inv : St → Prop} {ws : List PW} (hI : InvOKH hb p Inv)
    (hnl : nl < 251) (hl : ws.length ≤ 250) (ok : ∀ w ∈ ws, pwOk nl w) (hC : At C pc (grpT p ws pc)) :
    EVHwS KL C pc (grpL ws) p nl Inv hb E0 (rdW ws) (fun _ => False) ws.length (oW (wsF ws)) where
  stable := fun env env' sp H h => by
    have : ws.map (pwV env) = ws.map (pwV env') := List.map_congr_left fun w hw => by
      cases w with
      | c v => rfl
      | s k => exact h k hw
    simp only [oW, wsF, this]
  run := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    by_cases hne : ws = []
    · subst hne; exact nilX.run s env H vs H' I0 z0 F0 O0 R0 L0 A0 (by simpa [oW, wsF, nilS] using hS)
    have hpos := List.length_pos_iff.mpr hne
    simp only [oW, wsF, hne, false_or] at hS
    split at hS
    rotate_left; · simp at hS
    rename_i hc
    simp only [toO_ok, Option.some.injEq, Prod.mk.injEq] at hS; obtain ⟨rfl, rfl⟩ := hS
    have top0 : (s.x 30).toNat = H.top := R0.2.2.2.2.1
    have hbt := R0.2.1
    obtain ⟨-, h1, -, h3⟩ := grp_at hne hC
    have hO := O0
    obtain ⟨o1, o2, o3⟩ := O0
    have e31 := grpS_31 s ws.length
    have e8 : (grpS s ws.length).x 8 = s.x 8 := grpS_x _ _ (by decide)
    have e30 : (grpS s ws.length).x 30 = s.x 30 := grpS_x _ _ (by decide)
    have q1 : SStarX KL C (pc + 1, grpS s ws.length) (pc + 3, grpS s ws.length) := by
      refine .one (by simp only [SafeX, h1]; decide) ?_
      simp only [CallProbe.step, h1, e30, e31]
      rw [ite_eq_left (by omega)]; congr 2
    have a31 := L0.a31; have a8 := L0.top
    obtain ⟨s', r, hx, ht, hb', hv, ho⟩ := grpJ_srun (KL := KL) (env := env) (p := p) (nl := nl) o2 hnl ws (pc + 3) (grpS s ws.length) h3
      (by rw [grpS_x _ _ (by decide)]; exact z0) ok hl (fun k hk => by show s.m (slotAddr p ((grpS s ws.length).x 8).toNat k) = _; rw [e8]; exact F0 k hk)
      (by rw [e8]; omega) (by rw [e31, e8]; omega) (by rw [e8]; exact fun k hk => slot_wok L0 hO (by omega) (by omega) hk)
      (fun j hj => by rw [e31]; exact L0.wok (by omega) (by omega) (by omega))
    rw [e31] at hv ho
    have R := ((grp_s0 (KL := KL) hne hC hl (by omega)).trans q1).trans r
    have x' : ∀ i, i ≠ 5 → i ≠ 31 → s'.x i = s.x i := fun i h1 h2 => by rw [hx i h1, grpS_x _ _ h2]
    have m' : ∀ a, (a < (s.x 31).toNat - 8 * ws.length ∨ (s.x 31).toNat ≤ a) → s'.m a = s.m a := fun a ha => ho a (by omega)
    refine ⟨s', env, ?_, ?_, by rw [x' 0 (by decide) (by decide), z0], by rw [hx 31 (by decide), e31], by simp, ?_,
      x' 8 (by decide) (by decide), ?_, fun _ _ => rfl, ?_, A0, fun _ => by rw [ht (fun q => absurd q hne), hx 31 (by decide)], ?_⟩
    · have e : grpL ws = 3 + (grpJ p ws).length := by
        rw [← grpT_len p ws pc]; simp [grpT, hne]; omega
      rw [e, ← Nat.add_assoc]; exact R
    · apply hI s s' I0 (x' 8 (by decide) (by decide)) (x' 28 (by decide) (by decide)) (x' 29 (by decide) (by decide)) R.star.b R.star.w
      intro a ha; apply m'; omega
    · intro i hi; rw [← hv i hi]; congr 1; omega
    · intro k hk; show s'.m (slotAddr p (s'.x 8).toNat k) = env k
      rw [x' 8 (by decide) (by decide), m' _ (by have := slotAddr_ge (T := (s.x 31).toNat) o1 o2 hk; omega)]; exact F0 k hk
    · exact HRel_stack R0 (x' 30 (by decide) (by decide)) (by rw [hx 31 (by decide), e31]; omega) (fun a _ h2 => m' a (by omega))
    · intro a ha _; exact m' a (by omega)

/-- **a group, every failure kind**: only `room`, at the group's one check -/
theorem grpCap {KL : LayW} {fk : Fail} {C : List J} {pc p nl hb E0 : Nat} {Inv G : St → Prop} {ws : List PW}
    (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (hl : ws.length ≤ 250) (hC : At C pc (grpT p ws pc)) (hb2k : 2048 ≤ hb)
    (h1 : 1 < C.length) (hC18 : C.length < 2 ^ 18) (hfl : pc + grpL ws ≤ C.length) :
    CapW fk (stubW fk) KL C pc p nl Inv G hb E0 (rdW ws) (wsF ws) where
  stable := fun env env' sp H h => by
    have : ws.map (pwV env) = ws.map (pwV env') := List.map_congr_left fun w hw => by
      cases w with
      | c v => rfl
      | s k => exact h k hw
    simp only [wsF, this]
  cap := fun s env H I0 z0 F0 O0 R0 L0 A0 hS => by
    simp only [wsF] at hS
    split at hS
    · simp at hS
    rename_i hc
    obtain rfl : Fail.room = fk := by simpa using hS
    obtain ⟨hne, hc⟩ := not_or.1 hc
    have top0 : (s.x 30).toNat = H.top := R0.2.2.2.2.1
    have hbt := R0.2.1; have hts := R0.2.2.1
    obtain ⟨-, a1, a2, -⟩ := grp_at hne hC
    have e : grpL ws = 3 + (grpJ p ws).length := by
      rw [← grpT_len p ws pc]; simp [grpT, hne]; omega
    have e31 := grpS_31 s ws.length
    have q1 : SStarX KL C (pc + 1, grpS s ws.length) (pc + 2, grpS s ws.length) := by
      refine .one (by simp only [SafeX, a1]; decide) ?_
      simp only [CallProbe.step, a1, e31, grpS_x s ws.length (show 30 ≠ 31 by decide)]
      rw [ite_eq_right (by omega)]
    have q2 : SStarX KL C (pc + 2, grpS s ws.length) (1, grpS s ws.length) := by
      refine .one (by simp only [SafeX, a2]; omega) ?_
      simp [CallProbe.step, a2, CallProbe.wr]; omega
    have R := ((grp_s0 (KL := KL) hne hC hl (by omega)).trans q1).trans q2
    refine ⟨grpS s ws.length, R, hG _ (hI s _ I0 (grpS_x _ _ (by decide)) (grpS_x _ _ (by decide)) (grpS_x _ _ (by decide)) rfl rfl (fun _ _ => rfl)), ?_⟩
    exact ⟨by rw [grpS_x _ _ (by decide), z0], nofun⟩

end Templates
