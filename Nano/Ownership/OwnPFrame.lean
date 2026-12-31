/- Nano/Ownership/OwnPFrame: runs of the walk (`Reach`), frame steps, argument-list frames and their finish, frame pushes.
(parts [OwnP8] … [OwnP13]; each part has its own header comment, marked [OwnPn].) -/
import Nano.Ownership.OwnPLoops
import Nano.Parser.NdSerLen

/- [OwnP8] runs of the walk (`Reach`: finitely many `o30` steps, never stopped before, then P or the
error flag) and the phase-0 steps (start a node). -/
namespace OwnP
open C OwnSpec ParSpec

abbrev SB := Buf × Buf × Buf

def stp (W : WCx) (σ : SB) : SB := let r := o30 W.x σ.1 σ.2.1 σ.2.2 W.t; (r.1, r.2.1, r.2.2)

def stopped (σ : SB) : Prop := bget σ.1 1 = 1 ∨ bget σ.1 5 = 1

/-- k steps -/
def it (W : WCx) : Nat → SB → SB
  | 0, σ => σ
  | k + 1, σ => it W k (stp W σ)

theorem it_add (W : WCx) : ∀ (a b : Nat) (σ : SB), it W (a + b) σ = it W b (it W a σ)
  | 0, b, σ => by simp [it]
  | a + 1, b, σ => by rw [show a + 1 + b = (a + b) + 1 by omega, it, it, it_add W a b]

def Reach (W : WCx) (σ : SB) (P : SB → Prop) : Prop :=
  ∃ k, (∀ j < k, ¬ stopped (it W j σ) ∧ 2 ≤ (it W j σ).1.length) ∧ (P (it W k σ) ∨ bget (it W k σ).1 1 = 1)

theorem reach_now {W : WCx} {σ : SB} {P : SB → Prop} (h : P σ) : Reach W σ P := ⟨0, fun _ h => absurd h (by omega), .inl h⟩

theorem reach_err {W : WCx} {σ : SB} {P : SB → Prop} (h : bget σ.1 1 = 1) : Reach W σ P :=
  ⟨0, fun _ h => absurd h (by omega), .inr h⟩

theorem reach_step {W : WCx} {σ : SB} {P : SB → Prop} (hn : ¬ stopped σ) (hl : 2 ≤ σ.1.length)
    (h : Reach W (stp W σ) P) : Reach W σ P := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k + 1, fun j hj => ?_, by rw [it]; exact h2⟩
  rcases j with _ | j
  · exact ⟨hn, hl⟩
  · rw [it]; exact h1 j (by omega)

theorem reach_trans {W : WCx} {σ : SB} {P Q : SB → Prop} (h : Reach W σ P) (hq : ∀ σ', P σ' → Reach W σ' Q) :
    Reach W σ Q := by
  obtain ⟨k, h1, h2⟩ := h
  rcases h2 with hp | he
  · obtain ⟨k', h1', h2'⟩ := hq _ hp
    refine ⟨k + k', fun j hj => ?_, by rw [it_add]; exact h2'⟩
    by_cases hjk : j < k
    · exact h1 j hjk
    · have := h1' (j - k) (by omega)
      rwa [← it_add, show k + (j - k) = j by omega] at this
  · exact ⟨k, h1, .inr he⟩

theorem reach_mono {W : WCx} {σ : SB} {P Q : SB → Prop} (h : Reach W σ P) (hq : ∀ σ', P σ' → Q σ') : Reach W σ Q :=
  reach_trans h (fun σ' hp => reach_now (hq σ' hp))

/-- a represented state is running -/
theorem st_run {W : WCx} {s f v : Buf} {A : AS} (h : RS W s A) : ¬ stopped (s, f, v) := by
  have r := regs h
  unfold stopped; simp only [r.2.1, r.2.2.2.2.1]; decide

/-- one step whose result is P or an error -/
theorem reach_one {W : WCx} {s f v : Buf} {A : AS} {P : SB → Prop} (h : RS W s A)
    (hs : P (stp W (s, f, v)) ∨ bget (stp W (s, f, v)).1 1 = 1) : Reach W (s, f, v) P := by
  apply reach_step (st_run h) (by have := h.1; simp only; omega)
  rcases hs with h1 | h1
  · exact reach_now h1
  · exact reach_err h1

/-! ## reading the AST -/
theorem xw {x : Buf} {i : Nat} {l rest : List UInt64} (h : x.drop i = l ++ rest) {k : Nat} (hk : k < l.length)
    (hi : i + k < 2 ^ 64) : bget x (u (i + k)) = l.getD k 0 := by
  rw [bget_u x hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have : x[i + k]? = (x.drop i)[k]? := by simp
  rw [this, h, List.getElem?_append_left hk]

/-- the result of walking node `n` from state `A` (phase 0 at its first word): phase 1 after it, its entries pushed -/
def Done (W : WCx) (A : AS) (n : Nd) (σ : SB) : Prop :=
  ∃ F' en, chk W.oc n A.F = some (F', en) ∧
    St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + n.ser.length, F := F', es := A.es ++ en, ph := 1 }

theorem stp_eq (W : WCx) (s f v : Buf) : stp W (s, f, v) =
    ((o30 W.x s f v W.t).1, (o30 W.x s f v W.t).2.1, (o30 W.x s f v W.t).2.2) := rfl

theorem o30_ph0 {W : WCx} {s f v : Buf} {A : AS} (h : RS W s A) (hp : A.ph = 0) : o30 W.x s f v W.t = o31 W.x s f v W.t := by
  have r := (regs h).2.2.2.2.2.2.2.2.2.1
  unfold o30; simp only [lit] at r ⊢; simp only [r, hp, beq_self_eq_true, ite_true]

theorem o30_ph1 {W : WCx} {s f v : Buf} {A : AS} (h : RS W s A) (hp : A.ph = 1) : o30 W.x s f v W.t = o32 W.x s f v W.t := by
  have r := (regs h).2.2.2.2.2.2.2.2.2.1
  unfold o30; simp only [lit] at r ⊢; simp only [r, hp]; rw [ite_eq_right (by decide), ite_eq_left (by decide)]

theorem o30_ph2 {W : WCx} {s f v : Buf} {A : AS} (h : RS W s A) (hp : A.ph = 2) : o30 W.x s f v W.t = o33 W.x s f v W.t := by
  have r := (regs h).2.2.2.2.2.2.2.2.2.1
  unfold o30; simp only [lit] at r ⊢; simp only [r, hp]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- set the cursor and the phase -/
theorem rs_ip {W : WCx} {s : Buf} {A : AS} (h : RS W s A) (i ph : Nat) :
    RS W (bset (bset s (u 0) (u i)) (u 11) (u ph)) { A with i := i, ph := ph } := by
  have h1 : RS W (bset s (u 0) (u i)) { A with i := i } := rs_set h (r := 0) (by omega) _ (by simp [regL]) rfl
  exact rs_set h1 (r := 11) (by omega) _ (by simp [regL]) rfl

theorem bnd_ip {W : WCx} {A : AS} (hB : Bnd W A) {i ph : Nat} (hi : i < 2 ^ 40) (hp : ph < 3) :
    Bnd W { A with i := i, ph := ph } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  exact ⟨b1, b2, b3, b4, hi, b6, b7, b8, b9, b10, hp⟩

theorem drop_len {x : Buf} {i : Nat} {l rest : List UInt64} (h : x.drop i = l ++ rest) (hl : 0 < l.length) :
    i + l.length ≤ x.length := by
  have := congrArg List.length h; simp at this; omega

/-- CONST -/
theorem sim_const {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 0) (c : UInt64) {rest : List UInt64}
    (hx : W.x.drop A.i = (Nd.const c).ser ++ rest) : Reach W (s, f, v) (Done W A (.const c)) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  have hxl := drop_len hx (by simp [Nd.ser]); simp [Nd.ser] at hxl
  have hx40 := hB.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph0 hS hp]
  unfold o31
  have r0 := (regs hS).1
  simp only [lit] at r0 ⊢
  rw [r0, show A.i = A.i + 0 from rfl, xw hx (k := 0) (by simp [Nd.ser]) (by omega)]
  simp only [Nd.ser, List.getD_cons_zero, show ((1 : UInt64) == u 1) = true from rfl, ite_true]
  rw [show u (A.i + 0) + u 2 = u (A.i + 2) from u_add _ _]
  have hS1 := rs_ip hS (A.i + 2) 1
  have hB1 := bnd_ip hB (i := A.i + 2) (ph := 1) (by omega) (by omega)
  rcases o6_ok hS1 hV hB1 (e := 0) (by omega) with ⟨-, ho6, hS2, hV2, hB2⟩ | herr
  · rw [ho6]; left
    refine ⟨A.F, [0], by simp [chk], hS2, hF, hV2, hT, hB2⟩
  · right; exact herr

/-- LOCAL -/
theorem sim_loc {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 0) {s0 w0 : Nat}
    (hs0 : s0 < 2 ^ 64) (hw0 : w0 < 2 ^ 64) {rest : List UInt64}
    (hx : W.x.drop A.i = (Nd.loc s0 w0).ser ++ rest) : Reach W (s, f, v) (Done W A (.loc s0 w0)) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  have hxl := drop_len hx (by simp [Nd.ser]); simp [Nd.ser] at hxl
  have hx40 := hB.2.2.2.1
  have hns := hB.1
  have hnsK : W.ns = W.K.length := rfl
  apply reach_one hS
  rw [stp_eq, o30_ph0 hS hp]
  unfold o31
  have r0 := (regs hS).1
  have r6 := (regs hS).2.2.2.2.2.1
  simp only [lit] at r0 r6 ⊢
  rw [r0, show A.i = A.i + 0 from rfl, xw hx (k := 0) (by simp [Nd.ser]) (by omega),
    show u (A.i + 0) + u 1 = u (A.i + 1) from u_add _ _, xw hx (k := 1) (by simp [Nd.ser]) (by omega),
    show u (A.i + 0) + u 2 = u (A.i + 2) from u_add _ _, xw hx (k := 2) (by simp [Nd.ser]) (by omega)]
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ, show ((2 : UInt64) == u 1) = false from rfl,
    show ((2 : UInt64) == u 2) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  simp only [show s0.toUInt64 = u s0 from rfl, show w0.toUInt64 = u w0 from rfl, r6]
  simp only [u_lt' (show 1048575 < 2 ^ 64 by omega) hs0, u_lt' (show 1048575 < 2 ^ 64 by omega) hw0]
  by_cases b1 : 1048575 < s0
  · simp only [b1, ite_true]; right; exact err_o5 (by have := hS.1; omega)
  simp only [b1, ite_false]
  by_cases b2 : 1048575 < w0
  · simp only [b2, ite_true]; right; exact err_o5 (by have := hS.1; omega)
  simp only [b2, ite_false, u_add, u_lt' (show W.ns < 2 ^ 64 by omega) (show s0 + w0 < 2 ^ 64 by omega)]
  by_cases b3 : W.ns < s0 + w0
  · simp only [b3, ite_true]; right; exact err_o5 (by have := hS.1; omega)
  simp only [b3, ite_false, show A.i + 0 + 3 = A.i + 3 from rfl]
  have hS1 := rs_ip hS (A.i + 3) 1
  have hB1 := bnd_ip hB (i := A.i + 3) (ph := 1) (by omega) (by omega)
  rcases o27_ok (W := W) (f := f) (x := s0) (w := w0) (by omega) 16777216 { A with i := A.i + 3, ph := 1 } _ v 0 hS1 hF hV
    hB1 (by omega) with ⟨s', v', h1, h2, h3, h4⟩ | herr
  · rw [h1]; left
    refine ⟨A.F, locE W.K s0 w0, ?_, h2, hF, h3, hT, h4⟩
    simp [chk, WCx.oc, show s0 + w0 ≤ W.K.length by omega]
  · right; exact herr

/-- push a frame (or the frame cap error) -/
theorem o3_ok {W : WCx} {s : Buf} {A : AS} (h : RS W s A) (hΦ : A.Φ.length ≤ 2 ^ 30) (g n d a b : Nat) :
    (A.Φ.length < 2 ^ 30 ∧ RS W (o3 s (u g) (u n) (u d) (u a) (u b))
      { A with Φ := A.Φ ++ [⟨g, n, 0, d, A.es.length, A.es.length, a, b⟩] }) ∨
    bget (o3 s (u g) (u n) (u d) (u a) (u b)) 1 = 1 := by
  by_cases hq : A.Φ.length < 2 ^ 30
  · left; exact ⟨hq, o3_eq h hq g n d a b⟩
  · right
    have h4 := (regs h).2.2.2.1
    unfold o3; simp only [h4]
    rw [ite_eq_right (by rw [show (1073741824 : UInt64) = u 1073741824 from rfl, u_lt' (by omega) (by omega)]; omega)]
    exact err_o5 (by have := h.1; omega)

/- [OwnP9] frame steps — phase 2 "start the next child" and phase 1 "an argument completed". -/
theorem frame_facts {W : WCx} {s : Buf} {A : AS} (h : RS W s A) (hB : Bnd W A) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) :
    o1 s (u 0) = u r.g ∧ o1 s (u 1) = u r.n ∧ o1 s (u 2) = u r.c ∧ o1 s (u 3) = u r.d ∧ o1 s (u 4) = u r.vb ∧
    o1 s (u 5) = u r.vc ∧ o1 s (u 6) = u r.a ∧ o1 s (u 7) = u r.b ∧ r.small := by
  have hb := hB.2.2.2.2.2.1
  exact ⟨o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega),
    o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega), o1_eq h hΦ hb (by omega),
    hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)⟩

theorem bnd_frame {W : WCx} {A : AS} (hB : Bnd W A) {Φ0 : List Fr} {r r' : Fr} (hΦ : A.Φ = Φ0 ++ [r]) (hr : r'.small)
    {ph : Nat} (hp : ph < 3) : Bnd W { A with Φ := Φ0 ++ [r'], ph := ph } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  refine ⟨b1, b2, b3, b4, b5, by simpa [hΦ] using b6, b7, b8, b9, fun x hx => ?_, hp⟩
  rcases List.mem_append.mp hx with h | h
  · exact b10 x (by rw [hΦ]; simp [h])
  · simp at h; subst h; exact hr

theorem small_set {r : Fr} (hr : r.small) {k x : Nat} (hk : k < 8) (hx : x < 2 ^ 60) : (r.set k x).small := by
  intro j hj; rw [Fr.fld_set _ hk]; split
  · exact hx
  · exact hr j hj

/-- phase 2, the next child of a frame other than IF-at-its-branches and LOOP: phase 0, current base := top -/
theorem ph2_next {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hc : r.c < r.n) (hg : r.g ≠ 10) (hg4 : r.g = 4 → r.c ≠ 2) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2 { A with Φ := Φ0 ++ [r.set 5 A.es.length], ph := 0 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, f1, f2, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  simp only [lit] at r7 ⊢
  have g0 := hsm 0 (by omega); have g1 := hsm 1 (by omega); have g2 := hsm 2 (by omega)
  simp only [Fr.fld] at g0 g1 g2
  simp only [f0, f1, f2, r7, u_lt' (show r.c < 2 ^ 64 by omega) (show r.n < 2 ^ 64 by omega), hc, ite_true]
  have e : ∀ k : Nat, k < 20 → (u r.g == u k) = decide (r.g = k) := fun k hk => u_beq (by omega) (by omega)
  have ec : (u r.c == u 2) = decide (r.c = 2) := u_beq (by omega) (by omega)
  simp only [e 4 (by omega), e 10 (by omega), ec, hg, decide_false, Bool.false_eq_true, ite_false]
  have hS1 := rs_set hS (A' := { A with ph := 0 }) (r := 11) (by omega) (u 0) (by simp [regL]) rfl
  have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 5) (by omega) A.es.length
  have fin : St W (o2 (bset s (u 11) (u 0)) (u 5) (u A.es.length)) f v { A with Φ := Φ0 ++ [r.set 5 A.es.length], ph := 0 } :=
    ⟨hS2, hF, hV, hT, bnd_frame hB hΦ (small_set hsm (by omega) (by omega)) (by omega)⟩
  by_cases h4 : r.g = 4
  · simp only [h4, decide_true, ite_true, hg4 h4]; left; exact fin
  · simp only [h4, decide_false, Bool.false_eq_true, ite_false]; left; exact fin

theorem nfr_ne {W : WCx} {s : Buf} {A : AS} (h : RS W s A) (hB : Bnd W A) {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) :
    (bget s (u 4) == u 0) = false := by
  have r4 := (regs h).2.2.2.1; simp only [lit] at r4; rw [r4]
  have hb := hB.2.2.2.2.2.1
  rw [u_beq (by omega) (by omega)]; simp [hΦ]

theorem idx_ne1 (y : UInt64) (k : Nat) (hk : k < 8) (hk1 : k ≠ 1) : (16 : UInt64) + 8 * y + u k ≠ 1 := by
  intro h
  have := congrArg (fun z : UInt64 => z.toNat % 8) h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, u_toNat (show k < 2 ^ 64 by omega)] at this
  simp at this
  omega

theorem o2_err {s : Buf} (h : bget s 1 = 1) {k : Nat} (hk : k < 8) (hk1 : k ≠ 1) (x : UInt64) : bget (o2 s (u k) x) 1 = 1 :=
  err_bset (idx_ne1 _ k hk hk1) h

/-- phase 1 after an argument (list frames, and IF operands): `okAll`, done := c + 1, phase 2 -/
theorem ph1_arg {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg5 : r.g ≠ 5) (hg10 : r.g ≠ 10) (hg4 : r.g = 4 → r.c < 2)
    (hvb : r.vb ≤ r.vc) (hvc : r.vc ≤ A.es.length) (hcn : r.c + 1 < 2 ^ 60) :
    Reach W (s, f, v) (fun σ => okAll (dsOf W r) A.F (r.vc - r.vb) (A.es.drop r.vc) = true ∧
      St W σ.1 σ.2.1 σ.2.2 { A with Φ := Φ0 ++ [r.set 2 (r.c + 1)], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, f1, f2, -, -, f5, -, -, hsm⟩ := frame_facts hS hB hΦ
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  simp only [lit] at r7 ⊢
  have g0 := hsm 0 (by omega); have g2 := hsm 2 (by omega)
  simp only [Fr.fld] at g0 g2
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7]
  have e : ∀ k : Nat, k < 20 → (u r.g == u k) = decide (r.g = k) := fun k hk => u_beq (by omega) (by omega)
  simp only [e 4 (by omega), e 5 (by omega), e 10 (by omega), hg5, hg10, decide_false, Bool.false_eq_true, ite_false]
  have key : (∃ z, o14 N s f v W.t (u r.vc) (u A.es.length) = z ∧
      ((z = (s, f) ∧ okAll (dsOf W r) A.F (r.vc - r.vb) (A.es.drop r.vc) = true) ∨ bget z.1 1 = 1)) :=
    ⟨_, rfl, o14_ok ⟨hS, hF, hV, hT, hB⟩ hΦ hr N r.vc hvb hvc⟩
  obtain ⟨z, hz, hz2⟩ := key
  have hbr : ∀ X Y : Buf × (Buf × Buf), (if decide (r.g = 4) = true then (if u r.c < u 2 then X else Y) else X) = X := by
    intro X Y
    by_cases h4 : r.g = 4
    · simp only [h4, decide_true, ite_true, u_lt' (show r.c < 2 ^ 64 by omega) (show 2 < 2 ^ 64 by omega), hg4 h4]
    · simp only [h4, decide_false, Bool.false_eq_true, ite_false]
  rw [hbr]
  rw [hz]
  rcases hz2 with ⟨rfl, hok⟩ | he
  · left; refine ⟨hok, ?_⟩
    have hS1 := rs_set hS (A' := { A with ph := 2 }) (r := 11) (by omega) (u 2) (by simp [regL]) rfl
    have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 2) (by omega) (r.c + 1)
    rw [u_add]
    exact ⟨hS2, hF, hV, hT, bnd_frame hB hΦ (small_set hsm (by omega) hcn) (by omega)⟩
  · right; obtain ⟨s1, f1⟩ := z
    exact o2_err (err_bset (by decide) he) (by omega) (by omega) _

/- [OwnP10] the children of an argument-list frame = `OwnSpec.lstA`. -/
/-- G5: the self-call invariant of the frames `Φ` and entries `es`.  Outside a loop's step arm (`sR = none`) frame 0 is not a
LOOP in its step arm (`g = 10`, `c = 1`), so `o31` rejects a self-call; in the step arm (`sR = some kz`) frame 0 is that LOOP
frame and the zero arm's entries `es[vb, a)` are `kz`. -/
def SI (sR : Option (List Nat)) (Φ : List Fr) (es : List Nat) : Prop :=
  match sR with
  | none => ∀ r, Φ.head? = some r → ¬ (r.g = 10 ∧ r.c = 1)
  | some kz => ∃ r, Φ.head? = some r ∧ r.g = 10 ∧ r.c = 1 ∧ r.vb ≤ r.a ∧ r.a ≤ es.length ∧ (es.take r.a).drop r.vb = kz

/-- frames pushed on the right (not LOOPs) and entries appended keep `SI` -/
theorem SI_snoc {sR : Option (List Nat)} {Φ Φ' : List Fr} {es es' : List Nat} (h : SI sR Φ es)
    (hΦ : ∃ fr : Fr, Φ' = Φ ++ [fr] ∧ fr.g ≠ 10) (hes : ∃ e1, es' = es ++ e1) : SI sR Φ' es' := by
  obtain ⟨fr, rfl, hg⟩ := hΦ
  obtain ⟨e1, rfl⟩ := hes
  cases sR with
  | none =>
    intro r hr
    rcases Φ with _ | ⟨r0, Φ1⟩
    · simp at hr; subst hr; exact fun h => hg h.1
    · simp at hr; subst hr; exact h _ (by simp)
  | some kz =>
    obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := h
    rcases Φ with _ | ⟨r0, Φ1⟩
    · simp at hr
    · simp at hr; subst hr
      refine ⟨r0, by simp, h1, h2, h3, by simp; omega, ?_⟩
      rw [List.take_append_of_le_length h4]; exact h5

/-- a pair, or a call of an identity def, below frames where it is a node of its own: not in an argument list, and a pair not as the value of a `let` -/
def PairOK (ids : List Bool) (n : Nd) (Φ : List Fr) : Prop := ∀ Φ0 r, Φ = Φ0 ++ [r] →
  (∀ cs, n = .pair cs → r.g < 6 ∧ (r.g = 5 → r.c ≠ 0) ∨ r.g = 10) ∧ (idc ids n = true → r.g < 6 ∨ r.g = 10)

theorem pairOK_snoc {ids : List Bool} (n : Nd) {Φ : List Fr} {r : Fr} (h : r.g < 6 ∧ (r.g = 5 → r.c ≠ 0) ∨ r.g = 10) :
    PairOK ids n (Φ ++ [r]) := by
  intro Φ0 r' e; obtain ⟨-, e⟩ := List.append_inj' e rfl; simp at e; subst e; exact ⟨fun _ _ => h, fun _ => h.imp_left And.left⟩

theorem pairOK_np {ids : List Bool} {n : Nd} (h : ∀ cs, n ≠ .pair cs) (hi : idc ids n = false) (Φ : List Fr) : PairOK ids n Φ :=
  fun _ _ _ => ⟨fun cs e => absurd e (h cs), fun e => by rw [hi] at e; cases e⟩

/-- the walk of node `n` from any running state below a frame reaches `Done` (or an error) -/
def SimOK (W : WCx) (n : Nd) : Prop :=
  ∀ (A : AS) (s f v : Buf) (rest : List UInt64), St W s f v A → A.ph = 0 → A.Φ ≠ [] → PairOK W.ids n A.Φ → SI W.sR A.Φ A.es →
    W.x.drop A.i = n.ser ++ rest → Reach W (s, f, v) (Done W A n)

/-- the frame after its children: same but `n`, `c`, `vc` -/
def Fr.after (r r' : Fr) : Prop := r'.g = r.g ∧ r'.d = r.d ∧ r'.vb = r.vb ∧ r'.a = r.a ∧ r'.b = r.b

theorem serL_cons (n : Nd) (cs : List Nd) : serL (n :: cs) = n.ser ++ serL cs := rfl

theorem dsOf_set (W : WCx) (r : Fr) {k : Nat} (hk : k = 2 ∨ k = 5) (x : Nat) : dsOf W (r.set k x) = dsOf W r := by
  rcases hk with rfl | rfl <;> rfl

theorem ok_set {W : WCx} {r : Fr} (hr : r.ok W) {k : Nat} (hk : k = 2 ∨ k = 5) (x : Nat) : (r.set k x).ok W := by
  rcases hk with rfl | rfl <;> exact hr

/-- the two operands of a BIN or an IF: `lstF`, a pair is a value -/
theorem lst_sim (W : WCx) : ∀ (cs : List Nd), (∀ n ∈ cs, SimOK W n) →
    ∀ (A : AS) (s f v : Buf) (rest : List UInt64) (Φ0 : List Fr) (r : Fr) (pre acc : List Nat),
    St W s f v A → A.ph = 2 → A.Φ = Φ0 ++ [r] → SI W.sR Φ0 pre → r.ok W → r.g < 5 → (r.g = 4 → r.c + cs.length ≤ 2) →
    r.c + cs.length ≤ r.n → A.es = pre ++ acc → pre.length = r.vb → W.x.drop A.i = serL cs ++ rest →
    Reach W (s, f, v) (fun σ => ∃ F' acc' r', lstF W.oc cs (dsOf W r) A.F acc = some (F', acc') ∧ r.after r' ∧ r'.n = r.n ∧
      r'.c = r.c + cs.length ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + (serL cs).length, F := F', es := pre ++ acc', Φ := Φ0 ++ [r'], ph := 2 })
  | [], _, A, s, f, v, rest, Φ0, r, pre, acc, hSt, hp, hΦ, hSI, hr, h5, h4, hn, hes, hpre, hx => by
    apply reach_now
    refine ⟨A.F, acc, r, by simp [lstF], ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, by simp, ?_⟩
    have : { A with i := A.i + (serL []).length, F := A.F, es := pre ++ acc, Φ := Φ0 ++ [r], ph := 2 } = A := by
      cases A; simp_all [serL]
    rw [this]; exact hSt
  | n :: cs, hsim, A, s, f, v, rest, Φ0, r, pre, acc, hSt, hp, hΦ, hSI, hr, h5, h4, hn, hes, hpre, hx => by
    have hsm := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
    have hcn := hsm 1 (by omega); simp only [Fr.fld] at hcn
    have hl : 1 ≤ (n :: cs).length := by simp
    apply reach_trans (ph2_next hSt hp hΦ (by omega) (by omega) (fun h => by have := h4 h; simp at this; omega))
    intro σ1 hσ1
    have hx1 : W.x.drop A.i = n.ser ++ (serL cs ++ rest) := by rw [hx, serL_cons, List.append_assoc]
    apply reach_trans (hsim n (by simp) _ σ1.1 σ1.2.1 σ1.2.2 _ hσ1 rfl (by simp)
      (pairOK_snoc n (.inl ⟨by simp [Fr.set]; omega, fun h => by simp [Fr.set] at h; omega⟩))
      (SI_snoc hSI ⟨_, rfl, by simp [Fr.set]; omega⟩ ⟨acc, by simp [hes]⟩) hx1)
    intro σ2 ⟨F1, en, hchk, hσ2⟩
    have hr1 : (r.set 5 A.es.length).ok W := ok_set hr (by omega) _
    have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
    apply reach_trans (ph1_arg hσ2 rfl (Φ0 := Φ0) (r := r.set 5 A.es.length) rfl hr1 (by simp [Fr.set]; omega) (by simp [Fr.set]; omega)
      (fun h => by have := h4 h; simp [Fr.set] at this ⊢; omega) (by simp [Fr.set]; omega) (by simp [Fr.set]) (by simp [Fr.set]; omega))
    intro σ3 ⟨hok, hσ3⟩
    have ih := lst_sim W cs (fun m hm => hsim m (by simp [hm])) _ σ3.1 σ3.2.1 σ3.2.2 rest Φ0
      ((r.set 5 A.es.length).set 2 ((r.set 5 A.es.length).c + 1)) pre (acc ++ en) hσ3 rfl rfl hSI (ok_set hr1 (by omega) _)
      (by simp [Fr.set]; exact h5) (fun h => by have := h4 (by simpa [Fr.set] using h); simp [Fr.set] at this ⊢; omega)
      (by simp [Fr.set] at hn ⊢; omega) (by simp [hes]) (by simp [Fr.set, hpre])
      (by simp only; rw [show A.i + n.ser.length = A.i + n.ser.length from rfl, ← List.drop_drop, hx1, List.drop_left])
    apply reach_mono ih
    intro σ ⟨F', acc', r', hl', hafter, hn', hc', hσ⟩
    refine ⟨F', acc', r', ?_, ?_, by simpa [Fr.set] using hn', ?_, ?_⟩
    · simp only [lstF, hchk, Option.bind_some]
      rw [dsOf_set W (r.set 5 A.es.length) (k := 2) (Or.inl rfl), dsOf_set W r (k := 5) (Or.inr rfl)] at hl'
      have hok' : okAll (dsOf W r) F1 acc.length en = true := by
        rw [dsOf_set W r (k := 5) (Or.inr rfl)] at hok
        simpa [Fr.set, hesl, hpre] using hok
      simp only [hok', ite_true]; exact hl'
    · obtain ⟨a1, a4, a5, a6, a7⟩ := hafter
      simp [Fr.set] at a1 a4 a5 a6 a7
      exact ⟨a1, a4, a5, a6, a7⟩
    · rw [hc']; simp [Fr.set]; omega
    · have e1 : A.i + n.ser.length + (serL cs).length = A.i + (serL (n :: cs)).length := by simp [serL_cons]; omega
      simp only [e1] at hσ
      exact hσ

/- [OwnP11] frame pop and the finish of an argument-list frame (BIN 3, PAIR 6, CALL 8, PRIM 9,
CONTINUE 11): `fin`, then the node's result entries, pop, phase 1. -/
theorem rs_pop {W : WCx} {s : Buf} {A : AS} (h : RS W s A) (hB : Bnd W A) {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) :
    RS W (bset (bset s (u 4) (u A.Φ.length - u 1)) (u 11) (u 1)) { A with Φ := Φ0, ph := 1 } := by
  have hb := hB.2.2.2.2.2.1
  have hl : A.Φ.length = Φ0.length + 1 := by rw [hΦ]; simp
  rw [hl, OwnP.u_sub (by omega) (by omega), show Φ0.length + 1 - 1 = Φ0.length by omega]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS1 : RS W (bset s (u 4) (u Φ0.length)) { A with Φ := Φ0 } := by
    rw [bset_u s (by omega)]
    refine ⟨by simp; omega, by simp; omega, fun k x hk => ?_, fun j hj k hk => ?_⟩
    · rw [BufL.getD_set]
      have hk16 : k < 16 := by have := (List.getElem?_eq_some_iff.mp hk).1; simpa [regL_len] using this
      by_cases k4 : k = 4
      · subst k4; simp [regL] at hk; simp [show 4 < s.length by omega, hk]
      · rw [ite_eq_right (by omega)]; apply h3 k x
        have : regL W { A with Φ := Φ0 } = (regL W A).set 4 (some (u Φ0.length)) := by simp [regL, hl]
        rw [this, List.getElem?_set, ite_eq_right (Ne.symm k4)] at hk; exact hk
    · simp only at hj; rw [BufL.getD_set, ite_eq_right (by omega), h4 j (by omega) k hk, hΦ]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  exact rs_set hS1 (r := 11) (by omega) _ (by simp [regL]) rfl

theorem rv_prefix {v : Buf} {A : AS} (hV : RV v A) {pre acc : List Nat} (hes : A.es = pre ++ acc) :
    RV v { A with es := pre } := by
  obtain ⟨h1, h2, h3⟩ := hV
  have hl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  refine ⟨by simp; omega, h2, fun j hj => ?_⟩
  simp only at hj
  rw [h3 j (by omega), hes]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem bnd_prefix {W : WCx} {A : AS} (hB : Bnd W A) {pre acc : List Nat} (hes : A.es = pre ++ acc) :
    Bnd W { A with es := pre } := by
  apply bnd_es hB pre (by have := hB.2.2.2.2.2.2.2.1; rw [hes] at this; simp at this; omega)
  intro e he; exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])

/-- the end of a frame: the values `pre` below, F2, entries `pre ++ res`, popped, phase 1 -/
def Fin (W : WCx) (A : AS) (Φ0 : List Fr) (pre : List Nat) (F2 : List Bool) (res : List Nat) (σ : SB) : Prop :=
  St W σ.1 σ.2.1 σ.2.2 { A with F := F2, es := pre ++ res, Φ := Φ0, ph := 1 }

theorem o18_len (f v t : Buf) : ∀ (n : Nat) (s : Buf) (q b : UInt64), (o18 n s f v t q b).length = s.length := by
  intro n; induction n with
  | zero => intro s q b; simp [o18, o5, bset]
  | succ n ih =>
    intro s q b; rw [o18]; split
    · dsimp only; split
      · exact ih _ _ _
      · split
        · split
          · split
            · exact ih _ _ _
            · simp [bset]
          · exact ih _ _ _
        · exact ih _ _ _
    · rfl

theorem o29_len (s f v t : Buf) : (o29 s f v t).1.length = s.length := by
  unfold o29; generalize hN : 16777216 = N; revert N; apply id; intro N hN; dsimp only
  repeat' split
  all_goals simp [o18_len, o17_len, bset]

/-- phase 2 with all children done: o33 = its finish branch (common facts) -/
theorem ph2_done_pre {W : WCx} {s : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hc : r.c = r.n) : (o1 s (u 2) < o1 s (u 1)) = False := by
  obtain ⟨-, f1, f2, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have g1 := hsm 1 (by omega); have g2 := hsm 2 (by omega); simp only [Fr.fld] at g1 g2
  rw [f1, f2, u_lt' (by omega) (by omega)]; simp [hc]

theorem bnd_pop {W : WCx} {A : AS} (hB : Bnd W A) {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) :
    Bnd W { A with Φ := Φ0, ph := 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  refine ⟨b1, b2, b3, b4, b5, ?_, b7, b8, b9, fun x hx => b10 x (by rw [hΦ]; simp [hx]), ?_⟩
  · show Φ0.length ≤ _; rw [hΦ] at b6; simp at b6; omega
  · show 1 < 3; omega

theorem fin_bin {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 3) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧ Fin W A Φ0 pre F2 [0] σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4]
  rw [show (u 3 == u 3) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]; simp only
    rw [f4]
    have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
      have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
    have hV1 := rv_prefix (A := { A with F := F2 }) hV hes
    have hB1 := bnd_prefix (A := { A with F := F2 }) hB hes
    rw [← hpre]
    rcases o6_ok hS1 hV1 hB1 (e := 0) (by omega) with ⟨-, ho6, hS2, hV2, hB2⟩ | herr
    · rw [ho6]; left
      refine ⟨F2, by rw [hdrop] at hfin; exact hfin, ?_⟩
      have hS3 := rs_pop hS2 hB2 (Φ0 := Φ0) (r := r) hΦ
      exact ⟨hS3, hF2, hV2, hT, bnd_pop hB2 hΦ⟩
    · right; exact err_bset (by decide) (err_bset (by decide) herr)
  · right
    have hl6 : 6 ≤ (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))).length := by
      rw [BufL.length_bset, o29_len]; have := hS.1; omega
    have he1 : bget (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))) 1 = 1 := err_bset (by decide) herr
    exact err_bset (by decide) (err_bset (by decide) (o6_err (v := v) (e := u 0) hl6 he1).1)

/- [OwnP12] finish of PAIR (strip), CALL (callee result kinds), PRIM (`rk`), CONTINUE (nothing). -/
theorem err_pop {s : Buf} (h : bget s 1 = 1) (a b : UInt64) : bget (bset (bset s (u 4) a) (u 11) b) 1 = 1 :=
  err_bset (by decide) (err_bset (by decide) h)

theorem fin_pair {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 6) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧ Fin W A Φ0 pre F2 (low acc) σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r8 := (regs hS).2.2.2.2.2.2.2.1
  simp only [lit] at r4 r7 r8 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4, r7]
  rw [show (u 6 == u 3) = false from rfl, ite_eq_right (by decide), show (u 6 == u 6) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]; simp only [r8, f4, show (u 0 == u 0) = true from rfl, ite_true]
    left
    refine ⟨F2, by rw [hdrop] at hfin; exact hfin, ?_⟩
    have hst := o19_ok (W := W) N A v r.vb hV hB (by omega) (by omega)
    have htk : A.es.take r.vb ++ low (A.es.drop r.vb) = pre ++ low acc := by rw [hdrop, hes, ← hpre]; simp
    rw [htk] at hst
    have hlen : (pre ++ low acc).length = A.es.length := by simp [low, hesl]
    have hS1 : RS W s { A with F := F2, es := pre ++ low acc } := rs_congr hS rfl rfl hlen rfl rfl
    have hB1 : Bnd W { A with F := F2, es := pre ++ low acc } := by
      apply bnd_es hB _ (by omega)
      intro e he; rcases List.mem_append.mp he with h | h
      · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [h])
      · simp [low] at h; obtain ⟨a, -, rfl⟩ := h; omega
    exact ⟨rs_pop hS1 hB1 (r := r) hΦ, hF2, hst, hT, bnd_pop hB1 hΦ⟩
  · right; exact err_pop herr _ _

theorem fin_cont {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 11) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧ Fin W A Φ0 pre F2 [] σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4]
  rw [show (u 11 == u 3) = false from rfl, ite_eq_right (by decide), show (u 11 == u 6) = false from rfl, ite_eq_right (by decide),
    show (u 11 == u 8) = false from rfl, ite_eq_right (by decide), show (u 11 == u 9) = false from rfl, ite_eq_right (by decide),
    show (u 11 == u 11) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]; simp only [f4]
    left
    refine ⟨F2, by rw [hdrop] at hfin; exact hfin, ?_⟩
    have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
      have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
    have hV1 := rv_prefix (A := { A with F := F2 }) hV hes
    have hB1 := bnd_prefix (A := { A with F := F2 }) hB hes
    rw [← hpre]
    have hS2 := rs_pop hS1 hB1 (r := r) hΦ
    unfold Fin; simp only [List.append_nil]
    exact ⟨hS2, hF2, hV1, hT, bnd_pop hB1 hΦ⟩
  · right; exact err_pop (err_bset (by decide) herr) _ _

theorem rk_eq {p : Nat} (hp : p < 14) : (if (u p == u 4) = true then u 1 else if (u p == u 5) = true then u 1
    else if (u p == u 8) = true then u 1 else if (u p == u 9) = true then u 1 else u 0) = u (rk p) := by
  simp only [u_beq (show p < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), u_beq (show p < 2 ^ 64 by omega) (show 5 < 2 ^ 64 by omega),
    u_beq (show p < 2 ^ 64 by omega) (show 8 < 2 ^ 64 by omega), u_beq (show p < 2 ^ 64 by omega) (show 9 < 2 ^ 64 by omega), rk]
  by_cases h4 : p = 4 <;> by_cases h5 : p = 5 <;> by_cases h8 : p = 8 <;> by_cases h9 : p = 9 <;> simp [h4, h5, h8, h9] <;> omega

theorem fin_prim {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 9) (hd : r.d = 2) (ha : r.a < 14) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧ ¬ (r.a = 10 ∧ strip acc = [0]) ∧ Fin W A Φ0 pre F2 [rk r.a] σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, f6, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4]
  rw [show (u 9 == u 3) = false from rfl, ite_eq_right (by decide), show (u 9 == u 6) = false from rfl, ite_eq_right (by decide),
    show (u 9 == u 8) = false from rfl, ite_eq_right (by decide), show (u 9 == u 9) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]; simp only [f4, f6, show C.k0 = u 0 from rfl, rk_eq ha]
    have r8 := (regs hS).2.2.2.2.2.2.2.1
    simp only [lit] at r8
    -- a `free` of a word is refused
    by_cases hw : r.a = 10 ∧ strip acc = [0]
    · right
      have he : ∃ e, acc = [e] ∧ e % 4 = 0 := by
        obtain ⟨-, h⟩ := hw
        match acc, h with
        | [], h => simp [strip] at h
        | [e], h =>
          refine ⟨e, rfl, ?_⟩
          simp only [strip, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h; split at h <;> omega
        | _ :: _ :: _, h => simp [strip] at h
      obtain ⟨e, rfl, he⟩ := he
      have g : bget v (u r.vb) = u e := by
        rw [es_get hV (by rw [hesl, hpre]; simp) (by omega), hes, ← hpre]; simp [List.getD_eq_getElem?_getD]
      have hel : e < 2 ^ 30 := by
        have := es_lt hB (q := r.vb); rw [hes, ← hpre] at this; simpa [List.getD_eq_getElem?_getD] using this
      rw [hw.1, r8, g, u_and3 (by omega), he]
      simp only [show (u 10 == u 10) = true from rfl, show (u 0 == u 0) = true from rfl, ite_true]
      exact err_o5 (by have := hS.1; omega)
    have hgo : ((if (u r.a == u 10) = true then (if (bget s (u 8) == u 0) = true then bget v (u r.vb) &&& u 3 else u 1) else u 1) == u 0) = false := by
      by_cases h10 : r.a = 10
      · have hl : acc.length = 1 := by
          have h1 := hfin; rw [hdrop, show dsOf W r = some [1] by simp [dsOf, hd, h10, dsP]] at h1
          refine Decidable.byContradiction fun hc => ?_
          have : (acc.length == [1].length) = false := by simpa using hc
          simp [fin, this] at h1; exact hc h1.1
        match acc, hl with
        | [e], _ =>
          have g : bget v (u r.vb) = u e := by
            rw [es_get hV (by rw [hesl, hpre]; simp) (by omega), hes, ← hpre]; simp [List.getD_eq_getElem?_getD]
          have hel : e < 2 ^ 30 := by
            have := es_lt hB (q := r.vb); rw [hes, ← hpre] at this; simpa [List.getD_eq_getElem?_getD] using this
          have he : ¬ e % 4 = 0 := fun he => hw ⟨h10, by simp only [strip, List.map_cons, List.map_nil, List.cons.injEq, and_true]; split <;> omega⟩
          rw [h10, r8, g, u_and3 (by omega)]
          simp only [show (u 10 == u 10) = true from rfl, show (u 0 == u 0) = true from rfl, ite_true]
          rw [u_beq (by omega) (by omega)]; simpa using he
      · rw [u_beq (by omega) (by omega)]; simp only [h10, decide_false, Bool.false_eq_true, ite_false]; rfl
    simp only [hgo, Bool.false_eq_true, ite_false]
    have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
      have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
    have hV1 := rv_prefix (A := { A with F := F2 }) hV hes
    have hB1 := bnd_prefix (A := { A with F := F2 }) hB hes
    rw [← hpre]
    rcases o6_ok hS1 hV1 hB1 (e := rk r.a) (by unfold rk; split <;> omega) with ⟨-, ho6, hS2, hV2, hB2⟩ | herr
    · rw [ho6]; left
      exact ⟨F2, by rw [hdrop] at hfin; exact hfin, hw, rs_pop hS2 hB2 hΦ, hF2, hV2, hT, bnd_pop hB2 hΦ⟩
    · right; exact err_pop herr _ _
  · right
    have hl6 : 6 ≤ (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))).length := by
      rw [BufL.length_bset, o29_len]; have := hS.1; omega
    have he1 : bget (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))) 1 = 1 := err_bset (by decide) herr
    have both : ∀ (c : Bool) (a b : Buf × (Buf × Buf)), bget a.1 1 = 1 → bget b.1 1 = 1 → bget (if c = true then a else b).1 1 = 1 := fun c a b h1 h2 => by
      cases c <;> assumption
    exact both _ _ _ (err_o5 (by rw [o29_len]; have := hS.1; omega)) (err_pop (o6_err (v := v) (e := _) hl6 he1).1 _ _)

theorem fin_call {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 8) (hd : r.d = 3) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧
      Fin W A Φ0 pre F2 (W.rs.getD r.a []) σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, f6, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  have hc' := hr.2.2.1 hd
  obtain ⟨off, hoff, hlen, hp20, hr20, hnp, hnr, -, hR, -, hRv⟩ := hT.2.2.2 r.a hc'
  have ht := hT.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4]
  rw [show (u 8 == u 3) = false from rfl, ite_eq_right (by decide), show (u 8 == u 6) = false from rfl, ite_eq_right (by decide),
    show (u 8 == u 8) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]
    have h3 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 3) (by omega)
    simp only [Fr.fld, hd] at h3
    simp only [h3, show (u 3 == u 5) = false from rfl, Bool.false_eq_true, ite_false]
    simp only [f4, f6]
    have hra : r.a < 4096 := by have := hT.2.1; omega
    rw [bget_u _ (show r.a < 2 ^ 64 by omega), hoff]
    simp only [u_add]
    rw [bget_u _ (show off < 2 ^ 64 by omega), hnp, bget_u _ (show off + 1 < 2 ^ 64 by omega), hnr]
    simp only [u_add, u_mul]
    have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
      have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
    have hV1 := rv_prefix (A := { A with F := F2 }) hV hes
    have hB1 := bnd_prefix (A := { A with F := F2 }) hB hes
    rw [← hpre]
    rcases o20_ok (W := W) (a := off + 2 + 2 * (W.ps.getD r.a []).length) (L := W.rs.getD r.a []) hR hRv.1 (by omega)
      N { A with F := F2, es := pre } _ v 0 hS1 hV1 hB1 (by omega) with ⟨s', v', h1, h2, h3, h4⟩ | herr
    · rw [h1]; left
      refine ⟨F2, by rw [hdrop] at hfin; exact hfin, ?_⟩
      unfold Fin; simp only [List.drop_zero] at h2 h3 h4
      exact ⟨rs_pop h2 h4 hΦ, hF2, h3, hT, bnd_pop h4 hΦ⟩
    · right; exact err_pop herr _ _
  · right
    have hl6 : 6 ≤ (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))).length := by
      rw [BufL.length_bset, o29_len]; have := hS.1; omega
    have he1 : bget (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))) 1 = 1 := err_bset (by decide) herr
    rcases Bool.eq_false_or_eq_true (o1 (o29 s f v W.t).1 (u 3) == u 5) with hc | hc <;>
      simp only [hc, ite_true, Bool.false_eq_true, ite_false]
    · exact err_pop (o43_err _ _ _ _ _ hl6 he1) _ _
    · exact err_pop (o20_err _ _ _ N _ _ _ hl6 he1) _ _

/-- a self-call (destination source 5): the result kinds are the zero arm's `kz` = `es[vb, a)` of frame 0 -/
theorem fin_call5 {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 8) (hd : r.d = 5) (hc : r.c = r.n) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) {kz : List Nat} (hSI : SI (some kz) Φ0 pre) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r) A.F acc = some (F2, strip acc) ∧
      Fin W A Φ0 pre F2 kz σ) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, f4, -, f6, -, hsm⟩ := frame_facts hS hB hΦ
  obtain ⟨r0, hr0, hg0, hc0, hva, hap, hkz⟩ := hSI
  obtain ⟨Φ1, rfl⟩ : ∃ Φ1, Φ0 = r0 :: Φ1 := by
    cases Φ0 with
    | nil => simp at hr0
    | cons x xs => simp at hr0; subst hr0; exact ⟨xs, rfl⟩
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  have hsm0 := hB.2.2.2.2.2.2.2.2.2.1 r0 (by rw [hΦ]; simp)
  have hv4 := hsm0 4 (by omega); have hv6 := hsm0 6 (by omega); simp only [Fr.fld] at hv4 hv6
  have s20 : bget s (u 20) = u r0.vb := by
    have := hS.2.2.2 0 (by rw [hΦ]; simp) 4 (by omega)
    rw [bget_u s (by omega)]; simpa [hΦ, Fr.fld] using this
  have s22 : bget s (u 22) = u r0.a := by
    have := hS.2.2.2 0 (by rw [hΦ]; simp) 6 (by omega)
    rw [bget_u s (by omega)]; simpa [hΦ, Fr.fld] using this
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 s20 s22 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, hg, r4]
  rw [show (u 8 == u 3) = false from rfl, ite_eq_right (by decide), show (u 8 == u 6) = false from rfl, ite_eq_right (by decide),
    show (u 8 == u 8) = true from rfl, ite_eq_left rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]
    have h3 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 3) (by omega)
    simp only [Fr.fld, hd] at h3
    simp only [h3, show (u 5 == u 5) = true from rfl, ite_true]
    simp only [f4, s20, s22]
    have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
      have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
    have hV1 := rv_prefix (A := { A with F := F2 }) hV hes
    have hB1 := bnd_prefix (A := { A with F := F2 }) hB hes
    rw [← hpre]
    rcases o43_ok (W := W) (m0 := r0.a) N { A with F := F2, es := pre } _ v r0.vb hS1 hV1 hB1 hva hap with
      ⟨s', v', h1, h2, h3', h4⟩ | herr
    · rw [h1]; left
      refine ⟨F2, by rw [hdrop] at hfin; exact hfin, ?_⟩
      unfold Fin; simp only [] at h2 h3' h4
      rw [hkz] at h2 h3' h4
      exact ⟨rs_pop h2 h4 hΦ, hF2, h3', hT, bnd_pop h4 hΦ⟩
    · right; exact err_pop herr _ _
  · right
    have hl6 : 6 ≤ (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))).length := by
      rw [BufL.length_bset, o29_len]; have := hS.1; omega
    have he1 : bget (bset (o29 s f v W.t).1 (u 7) (o1 (o29 s f v W.t).1 (u 4))) 1 = 1 := err_bset (by decide) herr
    rcases Bool.eq_false_or_eq_true (o1 (o29 s f v W.t).1 (u 3) == u 5) with hc | hc <;>
      simp only [hc, ite_true, Bool.false_eq_true, ite_false]
    · exact err_pop (o43_err _ _ _ _ _ hl6 he1) _ _
    · exact err_pop (o20_err _ _ _ N _ _ _ hl6 he1) _ _

/- [OwnP13] phase-0 frame pushes (one per tag: `o31` = push) and the list-node simulations. -/

/-- a push step, given what `o31` does -/
theorem push_step {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 0) {i' g n d a b : Nat}
    (h31 : o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u i')) (u 11) (u 2)) (u g) (u n) (u d) (u a) (u b), (f, v)))
    (hi : i' < 2 ^ 40) (hg : g < 2 ^ 40) (hn : n < 2 ^ 40) (hd : d < 2 ^ 40) (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2
      { A with i := i', Φ := A.Φ ++ [⟨g, n, 0, d, A.es.length, A.es.length, a, b⟩], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  apply reach_one hS
  rw [stp_eq, o30_ph0 hS hp, h31]
  have hS1 := rs_ip hS i' 2
  have hb30 := hB.2.2.2.2.2.1
  rcases o3_ok hS1 hb30 g n d a b with ⟨hq, hS2⟩ | herr
  · left
    simp only at hq
    refine ⟨hS2, hF, hV, hT, ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
    have hesl := b8
    refine ⟨b1, b2, b3, b4, hi, by simp; omega, b7, b8, b9, fun x hx => ?_, show 2 < 3 by omega⟩
    rcases List.mem_append.mp hx with h | h
    · exact b10 x h
    · simp at h; subst h; intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with h | h | h | h | h | h | h | h <;>
        subst h <;> simp [Fr.fld] <;> omega
  · right; exact herr

theorem hdr0 {W : WCx} {A : AS} (hB : Bnd W A) {l rest : List UInt64} (hx : W.x.drop A.i = l ++ rest) {k : Nat}
    (hk : k < l.length) : bget W.x (u A.i + u k) = l.getD k 0 := by
  have hxl := drop_len hx (by omega); have hx40 := hB.2.2.2.1
  rw [u_add]; exact xw hx hk (by omega)

/-- the first word of the top frame: its node (no frame: register 8, the mode, 0) -/
theorem o1_top {W : WCx} {s : Buf} {A : AS} {n : Nd} (hS : RS W s A) (hB : Bnd W A) (h : PairOK W.ids n A.Φ) {cs : List Nd}
    (hn : n = .pair cs) : ∃ g, o1 s (u 0) = u g ∧ g < 2 ^ 60 ∧
      (g < 6 ∧ (g = 5 → ∃ c, (∀ i ph, i < 2 ^ 40 → ph < 3 → o1 (bset (bset s (u 0) (u i)) (u 11) (u ph)) (u 2) = u c) ∧
        c < 2 ^ 60 ∧ c ≠ 0) ∨ g = 10) := by
  rcases List.eq_nil_or_concat A.Φ with h0 | ⟨Φ0, r, h1⟩
  · refine ⟨0, ?_, by omega, .inl ⟨by omega, fun h => by omega⟩⟩
    have r4 := (regs hS).2.2.2.1; have r8 := (regs hS).2.2.2.2.2.2.2.1
    simp only [h0, List.length_nil] at r4
    unfold o1; rw [r4]; exact r8
  · rw [List.concat_eq_append] at h1
    obtain ⟨f0, -, -, -, -, -, -, -, hsm⟩ := frame_facts hS hB h1
    exact ⟨r.g, f0, hsm 0 (by omega), ((h Φ0 r h1).1 cs hn).imp_left fun ⟨a, b⟩ => ⟨a, fun e => ⟨r.c, fun i ph hi hp =>
      (frame_facts (rs_ip hS i ph) (bnd_ip hB hi hp) h1).2.2.1, hsm 2 (by omega), b e⟩⟩⟩

theorem o31_pair {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {cs : List Nd} {rest : List UInt64}
    (hΦ : PairOK W.ids (.pair cs) A.Φ)
    (hx : W.x.drop A.i = (Nd.pair cs).ser ++ rest) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)) (u 6) (u cs.length) (u 0) (u 0) (u 0), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  obtain ⟨g, hg, hg60, hg6⟩ := o1_top hS hB hΦ rfl
  have hxl := drop_len hx (by simp [Nd.ser]); have hx40 := hB.2.2.2.1
  simp only [Nd.ser, List.length_cons] at hxl
  simp only [lit] at r0 h0 h1 ⊢
  rw [u_add, show cs.length.toUInt64 = u cs.length from rfl] at h1
  simp only [r0, h0, u_add, h1, hg]
  simp only [show (u 6 == u 1) = false from rfl, show (u 6 == u 2) = false from rfl, show (u 6 == u 3) = false from rfl,
    show (u 6 == u 4) = false from rfl, show (u 6 == u 5) = false from rfl, show (u 6 == u 6) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, u_lt' (show g < 2 ^ 64 by omega) (show 6 < 2 ^ 64 by omega),
    u_beq (show g < 2 ^ 64 by omega) (show 10 < 2 ^ 64 by omega), u_beq (show g < 2 ^ 64 by omega) (show 5 < 2 ^ 64 by omega)]
  rcases hg6 with ⟨h, h5⟩ | h
  · by_cases e : g = 5
    · obtain ⟨c, hc, hc60, hc0⟩ := h5 e
      simp only [e, hc (A.i + 2) 2 (by omega) (by omega), u_beq (show c < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by omega), hc0]; simp
    · simp [h, e]
  · simp [h]

/-- a pair as the value of a `let`: a pair frame whose destinations are the slots of the `let` (or an error) -/
theorem o31_vpair {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {cs : List Nd} {rest : List UInt64}
    {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 5) (hc : r.c = 0) (ha : r.a < 2 ^ 20) (hb : r.b < 2 ^ 20)
    (hx : W.x.drop A.i = (Nd.pair cs).ser ++ rest) :
    o31 W.x s f v W.t = if W.K.length < r.a + r.b then (o5 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)), (f, v)) else
      (o3 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)) (u 6) (u cs.length) (u 6) (u r.a) (u r.b), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  obtain ⟨f0, -⟩ := frame_facts hS hB hΦ
  have hxl := drop_len hx (by simp [Nd.ser]); have hx40 := hB.2.2.2.1
  simp only [Nd.ser, List.length_cons] at hxl
  have hS2 := rs_ip hS (A.i + 2) 2
  obtain ⟨-, -, f2, -, -, -, f6, f7, -⟩ := frame_facts hS2 (bnd_ip hB (i := A.i + 2) (ph := 2) (by omega) (by omega)) hΦ
  have hns := hB.1; have hnsK : W.ns = W.K.length := rfl
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1; have r2 := (regs hS2).2.2.2.2.2.1
  simp only [lit] at r0 r2 h0 h1 ⊢
  rw [u_add, show cs.length.toUInt64 = u cs.length from rfl] at h1
  simp only [r0, r2, h0, u_add, h1, f0, f2, f6, f7, hg, hc]
  simp only [show (u 6 == u 1) = false from rfl, show (u 6 == u 2) = false from rfl, show (u 6 == u 3) = false from rfl,
    show (u 6 == u 4) = false from rfl, show (u 6 == u 5) = false from rfl, show (u 6 == u 6) = true from rfl,
    show (u 5 == u 5) = true from rfl, show (u 0 == u 0) = true from rfl, show (u 5 < u 6) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    Bool.false_eq_true, ite_false, ite_true, u_lt' (show W.ns < 2 ^ 64 by omega) (show r.a + r.b < 2 ^ 64 by omega), hnsK]

theorem after_ok {W : WCx} {r r' : Fr} (h : r.after r') (hr : r.ok W) : r'.ok W := by
  obtain ⟨-, hd, -, ha, hb⟩ := h
  unfold Fr.ok; rw [hd, ha, hb]; exact hr

theorem after_ds {W : WCx} {r r' : Fr} (h : r.after r') : dsOf W r' = dsOf W r := by
  obtain ⟨-, hd, -, ha, hb⟩ := h; unfold dsOf; rw [hd, ha, hb]

theorem drop_hdr {x : Buf} {i k : Nat} {hdr l rest : List UInt64} (hx : x.drop i = hdr ++ l ++ rest) (hk : hdr.length = k) :
    x.drop (i + k) = l ++ rest := by
  rw [← List.drop_drop, hx, ← hk, List.append_assoc, List.drop_left]

/-- a pair in the frame of an argument list: no frame; the list gets the pair's fields in the place of the pair -/
theorem pair_in {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 0) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (h6 : 6 ≤ r.g) (h10 : r.g ≠ 10) {cs : List Nd} {rest : List UInt64}
    (hx : W.x.drop A.i = (Nd.pair cs).ser ++ rest) (h1n : 1 ≤ r.n) (hn : r.n + cs.length < 2 ^ 60) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2
      { A with i := A.i + 2, Φ := Φ0 ++ [r.set 1 (r.n + cs.length - 1)], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, f1, -, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have g0 := hsm 0 (by omega); simp only [Fr.fld] at g0
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hx40 := hB.2.2.2.1
  have hb := hB.2.2.2.2.2.1
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  apply reach_one hS
  rw [stp_eq, o30_ph0 hS hp]
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 h1 ⊢
  rw [u_add, show cs.length.toUInt64 = u cs.length from rfl] at h1
  simp only [r0, h0, u_add, h1, f0, f1]
  simp only [show (u 6 == u 1) = false from rfl, show (u 6 == u 2) = false from rfl, show (u 6 == u 3) = false from rfl,
    show (u 6 == u 4) = false from rfl, show (u 6 == u 5) = false from rfl, show (u 6 == u 6) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, u_lt' (show r.g < 2 ^ 64 by omega) (show 6 < 2 ^ 64 by omega),
    u_beq (show r.g < 2 ^ 64 by omega) (show 10 < 2 ^ 64 by omega), h10, decide_false, show ¬ r.g < 6 by omega]
  left
  rw [OwnP.u_sub (by omega) (by omega)]
  have hS1 := rs_ip hS (A.i + 2) 2
  exact ⟨o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hb (k := 1) (by omega) _, hF, hV, hT,
    bnd_frame (bnd_ip hB (i := A.i + 2) (ph := 2) (by omega) (by omega)) hΦ (small_set hsm (by omega) (by omega)) (by omega)⟩

theorem or0 (a b : UInt64) : ((a ||| b) == 0) = ((a == 0) && (b == 0)) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.and_eq_true, ← UInt64.toBitVec_inj]
  exact BitVec.or_eq_zero_iff

theorem xor1 {w : Nat} (hw : w < 2 ^ 64) : ((u w ^^^ 1) == 0) = (w == 1) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toBitVec_inj]
  refine Iff.trans BitVec.xor_eq_zero_iff ?_
  rw [show (1 : UInt64) = u 1 from rfl, UInt64.toBitVec_inj, u_inj hw (by omega)]

/-- the test of `o31` for a call of an identity def -/
theorem id_test {W : WCx} (hT : RT W) {i0 : Nat} {as : List Nd} (hc : i0 < W.ps.length) (hl : as.length < 2 ^ 64) :
    (((u as.length ^^^ 1) ||| (bget W.t (u 4096 + u i0) ^^^ 1)) == 0) = idc W.ids (.call i0 as) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hid⟩ := hT.2.2.2 i0 hc
  have := hT.2.1
  rw [or0, xor1 hl, u_add, bget_u _ (by omega), hid, xor1 (by unfold b2n; split <;> omega)]
  simp only [idc]; congr 1; generalize W.ids.getD i0 false = b; cases b <;> rfl

/-- the call of an identity def in an argument list: no frame; its argument is walked in its place -/
theorem call_in {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 0) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (h6 : 6 ≤ r.g) (h10 : r.g ≠ 10) {i0 : Nat} {as : List Nd} {rest : List UInt64}
    (hx : W.x.drop A.i = (Nd.call i0 as).ser ++ rest) (hid : idc W.ids (.call i0 as) = true) (hc : i0 < W.ps.length) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + 3 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have g0 := hsm 0 (by omega); simp only [Fr.fld] at g0
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hx40 := hB.2.2.2.1
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  have h2 := hdr0 hB hx (k := 2) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  have hw : as.length = 1 := by simp only [idc, Bool.and_eq_true, beq_iff_eq] at hid; exact hid.1
  have ht := id_test hT (as := as) hc (by omega)
  rw [hid] at ht
  have hnd := hT.2.1; have hi0 : i0 < 2 ^ 64 := by omega
  apply reach_one hS
  rw [stp_eq, o30_ph0 hS hp]
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  have r13 := (regs hS).2.2.2.2.2.2.2.2.2.2
  simp only [lit] at r0 r13 h0 h1 h2 ht ⊢
  rw [u_add, show i0.toUInt64 = u i0 from rfl] at h1
  rw [u_add, show as.length.toUInt64 = u as.length from rfl] at h2
  simp only [r0, h0, u_add, h1, h2, r13, f0]
  simp only [u_add] at ht
  simp only [show (u 8 == u 1) = false from rfl, show (u 8 == u 2) = false from rfl, show (u 8 == u 3) = false from rfl,
    show (u 8 == u 4) = false from rfl, show (u 8 == u 5) = false from rfl, show (u 8 == u 6) = false from rfl,
    show (u 8 == u 8) = true from rfl, Bool.false_eq_true, ite_false, ite_true, u_lt' hi0 (show W.ps.length < 2 ^ 64 by omega), hc,
    ht, u_lt' (show r.g < 2 ^ 64 by omega) (show 6 < 2 ^ 64 by omega), show ¬ r.g < 6 by omega,
    u_beq (show r.g < 2 ^ 64 by omega) (show 10 < 2 ^ 64 by omega), h10, decide_false, show (u 1 == u 1) = true from rfl]
  left
  refine ⟨rs_set hS (A' := { A with i := A.i + 3 }) (r := 0) (by omega) _ (by simp [regL]) rfl, hF, hV, hT, ?_⟩
  have := bnd_ip hB (i := A.i + 3) (ph := A.ph) (by omega) hB.2.2.2.2.2.2.2.2.2.2
  exact this

mutual
/-- one item of an argument-list frame (PAIR, CALL, PRIM, CONTINUE), started: `lstA`; `k` arguments follow it -/
theorem item_simA (W : WCx) : ∀ (n : Nd), (∀ m ∈ flat W.ids [n], SimOK W m) →
    ∀ (A : AS) (s f v : Buf) (rest : List UInt64) (Φ0 : List Fr) (r : Fr) (pre acc : List Nat) (k : Nat),
    St W s f v A → A.ph = 0 → A.Φ = Φ0 ++ [r] → r.vc = A.es.length → SI W.sR Φ0 pre → r.ok W → 6 ≤ r.g → r.g ≠ 10 →
    r.n = r.c + 1 + k → r.c + n.ser.length + k ≤ 2 ^ 50 → A.es = pre ++ acc → pre.length = r.vb →
    W.x.drop A.i = n.ser ++ rest →
    Reach W (s, f, v) (fun σ => ∃ F' acc' r', lstA W.oc [n] (dsOf W r) A.F acc = some (F', acc') ∧ r.after r' ∧
      r'.n = r'.c + k ∧ r'.c ≤ r.c + n.ser.length ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + n.ser.length, F := F', es := pre ++ acc', Φ := Φ0 ++ [r'], ph := 2 })
  | n, hsim, A, s, f, v, rest, Φ0, r, pre, acc, k, hSt, hp, hΦ, hvc, hSI, hr, h6, h10, hn, hM, hes, hpre, hx => by
    by_cases hnp : ∃ ds, n = .pair ds
    · obtain ⟨ds, rfl⟩ := hnp
      have hds := len_le_serL ds
      have hl : (Nd.pair ds).ser.length = 2 + (serL ds).length := by simp [Nd.ser]; omega
      rw [hl] at hM
      apply reach_trans (pair_in hSt hp hΦ h6 h10 hx (by omega) (by omega))
      intro σ2 h2
      have hx2 : W.x.drop (A.i + 2) = serL ds ++ rest :=
        drop_hdr (hdr := [6, ds.length.toUInt64]) (by simpa [Nd.ser] using hx) rfl
      apply reach_mono (lst_simA W ds (fun m hm => hsim m (by simpa [flat] using hm)) _ σ2.1 σ2.2.1 σ2.2.2
        rest Φ0 (r.set 1 (r.n + ds.length - 1)) pre acc k h2 rfl rfl hSI hr (by simpa [Fr.set] using h6) (by simpa [Fr.set] using h10)
        (by simp [Fr.set]; omega) (by simp [Fr.set]; omega) hes (by simpa [Fr.set] using hpre) hx2)
      intro σ3 ⟨F1, acc1, r1, hl1, haf, hn1, hc1, h3⟩
      obtain ⟨a1, a4, a5, a6, a7⟩ := haf
      simp [Fr.set] at a1 a4 a5 a6 a7 hc1
      refine ⟨F1, acc1, r1, ?_, ⟨a1, a4, a5, a6, a7⟩, hn1, by omega, ?_⟩
      · have hl1' : lstA W.oc ds (dsOf W r) A.F acc = some (F1, acc1) := hl1
        rw [lstA_pair, hl1']; simp [lstA]
      · have e1 : A.i + 2 + (serL ds).length = A.i + (Nd.pair ds).ser.length := by omega
        simp only [e1] at h3; exact h3
    have hnp : ∀ cs, n ≠ .pair cs := fun cs h => hnp ⟨cs, h⟩
    by_cases hcl : ∃ i0 e, n = .call i0 [e] ∧ idc W.ids (.call i0 [e]) = true
    · obtain ⟨i0, e, rfl, hid⟩ := hcl
      have hi0 : i0 < W.ps.length := by
        simp only [idc, Bool.and_eq_true] at hid
        rcases Nat.lt_or_ge i0 W.ids.length with h | h
        · have := W.hids; omega
        · have := hid.2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at this
      have hl : (Nd.call i0 [e]).ser.length = 3 + e.ser.length := by simp [Nd.ser, serL]; omega
      rw [hl] at hM
      apply reach_trans (call_in hSt hp hΦ h6 h10 hx hid hi0)
      intro σ2 h2
      have hx2 : W.x.drop (A.i + 3) = e.ser ++ rest :=
        drop_hdr (hdr := [8, i0.toUInt64, 1]) (by simpa [Nd.ser, serL] using hx) rfl
      apply reach_mono (item_simA W e (fun m hm => hsim m (by rw [flat_id hid]; simpa [flat] using hm)) _ σ2.1 σ2.2.1 σ2.2.2
        rest Φ0 r pre acc k h2 hp hΦ hvc hSI hr h6 h10 hn (by omega) hes hpre hx2)
      intro σ3 ⟨F1, acc1, r1, hl1, haf, hn1, hc1, h3⟩
      refine ⟨F1, acc1, r1, ?_, haf, hn1, by omega, ?_⟩
      · have hl1' : lstA W.oc [e] (dsOf W r) A.F acc = some (F1, acc1) := hl1
        rw [lstA_id W.oc hid, hl1']; simp [lstA]
      · have e1 : A.i + 3 + e.ser.length = A.i + (Nd.call i0 [e]).ser.length := by omega
        simp only [e1] at h3; exact h3
    have hnl : idc W.ids n = false := by
      refine Bool.eq_false_iff.2 fun h => hcl ?_
      cases n with
      | call i0 as =>
        have h1 := h; simp only [idc, Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 h1.1; exact ⟨i0, e, rfl, h⟩
      | _ => simp [idc] at h
    have hsp := ser_pos n
    have hsm := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
    have hcn := hsm 1 (by omega); simp only [Fr.fld] at hcn
    apply reach_trans (hsim n (by rw [flat_cons hnp hnl]; simp) A s f v _ hSt hp (by rw [hΦ]; simp) (pairOK_np hnp hnl _)
      (by rw [hΦ]; exact SI_snoc hSI ⟨_, rfl, h10⟩ ⟨acc, hes⟩) hx)
    intro σ2 ⟨F1, en, hchk, hσ2⟩
    have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
    apply reach_mono (ph1_arg hσ2 rfl (Φ0 := Φ0) (r := r) hΦ hr (by omega) h10 (fun h => by omega) (by omega) (by simp; omega) (by omega))
    intro σ3 ⟨hok, hσ3⟩
    refine ⟨F1, acc ++ en, r.set 2 (r.c + 1), ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [Fr.set]; omega, by simp [Fr.set]; omega, ?_⟩
    · rw [lstA_cons W.oc hnp hnl]
      have hchk' : chk W.oc n A.F = some (F1, en) := hchk
      have hok' : okAll (dsOf W r) F1 acc.length en = true := by
        rw [hvc, hesl] at hok; simpa [hesl, ← hpre] using hok
      rw [hchk']; simp only [Option.bind_some, hok', ite_true]; simp [lstA]
    · simpa [hes] using hσ3
termination_by n => sizeOf n
decreasing_by all_goals (subst_vars; simp_wf; try omega)
/-- the items of an argument-list frame: `lstA`; `k` arguments follow the list -/
theorem lst_simA (W : WCx) : ∀ (cs : List Nd), (∀ n ∈ flat W.ids cs, SimOK W n) →
    ∀ (A : AS) (s f v : Buf) (rest : List UInt64) (Φ0 : List Fr) (r : Fr) (pre acc : List Nat) (k : Nat),
    St W s f v A → A.ph = 2 → A.Φ = Φ0 ++ [r] → SI W.sR Φ0 pre → r.ok W → 6 ≤ r.g → r.g ≠ 10 →
    r.n = r.c + cs.length + k → r.c + (serL cs).length + k ≤ 2 ^ 50 → A.es = pre ++ acc → pre.length = r.vb →
    W.x.drop A.i = serL cs ++ rest →
    Reach W (s, f, v) (fun σ => ∃ F' acc' r', lstA W.oc cs (dsOf W r) A.F acc = some (F', acc') ∧ r.after r' ∧
      r'.n = r'.c + k ∧ r'.c ≤ r.c + (serL cs).length ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + (serL cs).length, F := F', es := pre ++ acc', Φ := Φ0 ++ [r'], ph := 2 })
  | [], _, A, s, f, v, rest, Φ0, r, pre, acc, k, hSt, hp, hΦ, hSI, hr, h6, h10, hn, hM, hes, hpre, hx => by
    apply reach_now
    refine ⟨A.F, acc, r, by simp [lstA], ⟨rfl, rfl, rfl, rfl, rfl⟩, by simpa using hn, by simp, ?_⟩
    have : { A with i := A.i + (serL []).length, F := A.F, es := pre ++ acc, Φ := Φ0 ++ [r], ph := 2 } = A := by
      cases A; simp_all [serL]
    rw [this]; exact hSt
  | n :: cs, hsim, A, s, f, v, rest, Φ0, r, pre, acc, k, hSt, hp, hΦ, hSI, hr, h6, h10, hn, hM, hes, hpre, hx => by
    rw [flat_split] at hsim
    have hcs := len_le_serL cs
    have hl : (serL (n :: cs)).length = n.ser.length + (serL cs).length := by simp [serL_cons]
    rw [hl] at hM; simp only [List.length_cons] at hn
    apply reach_trans (ph2_next hSt hp hΦ (by omega) h10 (fun h => by omega))
    intro σ1 h1
    have hx1 : W.x.drop A.i = n.ser ++ (serL cs ++ rest) := by rw [hx, serL_cons, List.append_assoc]
    apply reach_trans (item_simA W n (fun m hm => hsim m (List.mem_append_left _ hm)) _ σ1.1 σ1.2.1 σ1.2.2
      (serL cs ++ rest) Φ0 (r.set 5 A.es.length) pre acc (cs.length + k) h1 rfl rfl rfl hSI (ok_set hr (by omega) _)
      (by simpa [Fr.set] using h6) (by simpa [Fr.set] using h10) (by simp [Fr.set]; omega) (by simp [Fr.set]; omega) hes
      (by simpa [Fr.set] using hpre) hx1)
    intro σ3 ⟨F1, acc1, r1, hl1, haf, hn1, hc1, h3⟩
    have hr1 := after_ok haf (ok_set hr (k := 5) (by omega) A.es.length)
    have hd1 := after_ds (W := W) haf
    rw [dsOf_set W r (.inr rfl)] at hl1 hd1
    obtain ⟨a1, a4, a5, a6, a7⟩ := haf
    simp [Fr.set] at a1 a4 a5 a6 a7 hc1
    have hx3 : W.x.drop (A.i + n.ser.length) = serL cs ++ rest := by rw [← List.drop_drop, hx1, List.drop_left]
    apply reach_mono (lst_simA W cs (fun m hm => hsim m (List.mem_append_right _ hm)) _ σ3.1 σ3.2.1 σ3.2.2 rest Φ0 r1 pre acc1 k
      h3 rfl rfl hSI hr1 (by omega) (by omega) (by omega) (by omega) rfl (by omega) hx3)
    intro σ4 ⟨F2, acc2, r2, hl2, ⟨b1, b4, b5, b6, b7⟩, hn2, hc2, h4⟩
    refine ⟨F2, acc2, r2, ?_, ⟨by omega, by omega, by omega, by omega, by omega⟩, hn2, by omega, ?_⟩
    · have hl1' : lstA W.oc [n] (dsOf W r) A.F acc = some (F1, acc1) := hl1
      rw [lstA_split, hl1']; simp only [Option.bind_some]
      rw [hd1] at hl2; exact hl2
    · have e1 : A.i + n.ser.length + (serL cs).length = A.i + (serL (n :: cs)).length := by omega
      simp only [e1] at h4; exact h4
termination_by cs => sizeOf cs
decreasing_by all_goals (simp_wf; try omega)
end

theorem okAll_get {ds : Option (List Nat)} {F : List Bool} : ∀ {l : List Nat} {o : Nat}, okAll ds F o l = true →
    ∀ i e, l[i]? = some e → ok1 F e (dest ds (o + i)) = true
  | [], _, _, i, e, h => by simp at h
  | x :: l, o, h, i, e, hi => by
    simp only [okAll, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hi; subst hi; exact h.1.1
    | succ i => rw [show o + (i + 1) = o + 1 + i by omega]; exact okAll_get h.2 i e (by simpa using hi)

mutual
/-- every entry of a checked argument list has what the check asks of an entry at its place -/
theorem lstA_all {oc : OwnSpec.Cx} {ds : Option (List Nat)} {Q : Nat → Nat → Prop} (hQ : ∀ F l o, okAll ds F o l = true → ∀ i e, l[i]? = some e → Q (o + i) e) : ∀ {cs : List Nd} {F : List Bool} {acc : List Nat} {F' : List Bool}
    {acc' : List Nat}, lstA oc cs ds F acc = some (F', acc') → (∀ i e, acc[i]? = some e → Q i e) →
    ∀ i e, acc'[i]? = some e → Q i e
  | [], _, _, _, _, h, h0 => by simp only [lstA, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact h0
  | n :: cs, F, acc, F', acc', h, h0 => by
    rw [lstA_split] at h
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact lstA_all hQ (cs := cs) h2 (item_all hQ (n := n) h1 h0)
theorem item_all {oc : OwnSpec.Cx} {ds : Option (List Nat)} {Q : Nat → Nat → Prop} (hQ : ∀ F l o, okAll ds F o l = true → ∀ i e, l[i]? = some e → Q (o + i) e) : ∀ {n : Nd} {F : List Bool} {acc : List Nat} {x : List Bool × List Nat},
    lstA oc [n] ds F acc = some x → (∀ i e, acc[i]? = some e → Q i e) →
    ∀ i e, x.2[i]? = some e → Q i e
  | n, F, acc, x, h, h0 => by
    by_cases hp : ∃ cs, n = .pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [lstA_pair] at h; obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      simp only [lstA, Option.some.injEq] at h2; subst h2
      exact lstA_all hQ (cs := cs) h1 h0
    have hp : ∀ cs, n ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
    cases hi : idc oc.ids n with
    | true =>
      cases n with
      | call i as =>
        rw [lstA_id oc hi] at h; obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        simp only [lstA, Option.some.injEq] at h2; subst h2
        exact lstA_all hQ (cs := as) h1 h0
      | _ => simp [idc] at hi
    | false =>
      rw [lstA_cons oc hp hi] at h
      obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i hk
        simp only [lstA, Option.some.injEq] at h; subst h
        intro i e hi
        rcases Nat.lt_or_ge i acc.length with hl | hl
        · exact h0 i e (by rwa [List.getElem?_append_left hl] at hi)
        · rw [List.getElem?_append_right hl] at hi
          have := hQ _ _ _ hk _ e hi
          rwa [show acc.length + (i - acc.length) = i by omega] at this
      · cases h
end

theorem okAll_w {ds : Option (List Nat)} : ∀ {F : List Bool} {l : List Nat} {o : Nat}, okAll ds F o l = true → ∀ i e, l[i]? = some e → wOk ds e (o + i) = true
  | _, [], _, _, i, e, h => by simp at h
  | _, x :: l, o, h, i, e, hi => by
    simp only [okAll, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hi; subst hi; exact h.1.2
    | succ i => rw [show o + (i + 1) = o + 1 + i by omega]; exact okAll_w h.2 i e (by simpa using hi)
/-- every entry of a checked argument list was accepted at its destination -/
theorem lstA_ok1 {oc : OwnSpec.Cx} {ds : Option (List Nat)} {cs : List Nd} {F : List Bool} {acc : List Nat} {F' : List Bool} {acc' : List Nat}
    (h : lstA oc cs ds F acc = some (F', acc')) (h0 : ∀ i e, acc[i]? = some e → ∃ G, ok1 G e (dest ds i) = true) :
    ∀ i e, acc'[i]? = some e → ∃ G, ok1 G e (dest ds i) = true :=
  lstA_all (Q := fun i e => ∃ G, ok1 G e (dest ds i) = true) (fun F _ _ h i e hi => ⟨F, okAll_get h i e hi⟩) h h0
theorem lstA_wOk {oc : OwnSpec.Cx} {ds : Option (List Nat)} {cs : List Nd} {F : List Bool} {F' : List Bool} {acc' : List Nat}
    (h : lstA oc cs ds F [] = some (F', acc')) : ∀ i e, acc'[i]? = some e → wOk ds e i = true :=
  lstA_all (Q := fun i e => wOk ds e i = true) (fun _ _ _ h => okAll_w h) h (fun _ _ h => by simp at h)

/-- the destinations of a `let`'s slots: what is accepted there is a word, an owned word to give away or a read-only word -/
theorem ro3_ok {K : List Nat} {G : List Bool} {e i : Nat} (h : ok1 G e (dest (some (ro3 K)) i) = true) :
    (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≠ 3) ∧ (own e = true → dest (some (ro3 K)) i = 1) := by
  have h2 : dest (some (ro3 K)) i ≠ 2 := by
    simp only [dest, ro3, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases K[i]? with
    | none => simp
    | some k => simp; split <;> omega
  generalize dest (some (ro3 K)) i = d at *
  unfold ok1 at h
  refine ⟨fun h4 => ?_, fun h4 h3 => ?_, fun ho => ?_⟩
  · rw [ite_eq_left h4] at h; simp at h; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h; cases h
  · simp only [own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ho.2] at h; simp at h; omega

/-- consuming the owned pins and taking the plain kinds = the transfer of a `let` value -/
theorem trR_low {ds : Option (List Nat)} : ∀ {es : List Nat} {F F2 : List Bool} {o : Nat}, finC ds F o es = some F2 →
    (∀ i e, es[i]? = some e → (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≠ 3) ∧ (own e = true → dest ds (o + i) = 1)) →
    trK 2 F es = some (F2, low es)
  | [], F, F2, o, h, _ => by simp only [finC, Option.some.injEq] at h; subst h; rfl
  | e :: es, F, F2, o, h, hk => by
    obtain ⟨k1, k3, ko⟩ := hk 0 e rfl
    have hk' : ∀ i e, es[i]? = some e → (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≠ 3) ∧ (own e = true → dest ds (o + 1 + i) = 1) :=
      fun i e hi => by have := hk (i + 1) e (by simpa using hi); rwa [show o + (i + 1) = o + 1 + i by omega] at this
    have hc : low (e :: es) = e % 4 :: low es := rfl
    simp only [finC] at h
    by_cases ho : own e = true
    · rw [ite_eq_left (by simp [ho, show dest ds o = 1 from ko ho])] at h
      obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
      rw [trK, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ho.2, h1, hc, ho.2]
      simp only [Option.bind_some]; rw [trR_low h hk']; rfl
    · rw [ite_eq_right (by simp [ho])] at h
      simp only [own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
      rw [trK, hc, trR_low h hk']
      by_cases h4 : e < 4
      · rw [ite_eq_left h4, ite_eq_left (.inl (k1 h4)), Nat.mod_eq_of_lt h4]; rfl
      · rw [ite_eq_right h4]
        by_cases e0 : e % 4 = 0
        · rw [ite_eq_left e0, e0]; rfl
        · rw [ite_eq_right e0, ite_eq_right (by omega), ite_eq_left (by omega), show e % 4 = 2 by omega]; rfl

/-- a value without LOCAL entries is its own transfer -/
theorem trR_plain : ∀ {es : List Nat} {F F2 : List Bool} {kv : List Nat}, (∀ e ∈ es, e < 4) → trK 2 F es = some (F2, kv) →
    F2 = F ∧ kv = es
  | [], _, _, _, _, h => by simp only [trK, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  | e :: es, F, F2, kv, h4, h => by
    rw [trK, ite_eq_left (h4 e (by simp))] at h
    split at h
    · obtain ⟨⟨F3, k3⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ := trR_plain (fun x hx => h4 x (by simp [hx])) h1; exact ⟨rfl, rfl⟩
    · cases h

/-- a pair as the value of a `let`: its transfer is that of `OwnSpec.chkV` -/
theorem sim_vpair {W : WCx} {cs : List Nd} (hsim : ∀ c ∈ flat W.ids cs, SimOK W c) {A : AS} {s f v : Buf} {rest : List UInt64}
    (hSt : St W s f v A) (hp : A.ph = 0) {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 5) (hc : r.c = 0)
    (ha : r.a < 2 ^ 20) (hb : r.b < 2 ^ 20) (hSI : SI W.sR A.Φ A.es) (hx : W.x.drop A.i = (Nd.pair cs).ser ++ rest) :
    Reach W (s, f, v) (fun σ => ∃ F' acc F1 ev, lstA W.oc cs (some (ro3 ((W.K.drop r.a).take r.b))) A.F [] = some (F', acc) ∧
      (∀ F2 kv, trR F1 ev = some (F2, kv) → trR F' acc = some (F2, kv)) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + (Nd.pair cs).ser.length, F := F1, es := A.es ++ ev, ph := 1 }) := by
  have hB := hSt.2.2.2.2
  have h31 := o31_vpair (f := f) (v := v) hSt.1 hB hΦ hg hc ha hb hx
  by_cases hab : W.K.length < r.a + r.b
  · apply reach_one hSt.1; right
    rw [stp_eq, o30_ph0 hSt.1 hp, h31, ite_eq_left hab]; exact err_o5 (by have := hSt.1.1; simp [bset]; omega)
  rw [ite_eq_right hab] at h31
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hcs := len_le_serL cs
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp h31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  intro σ1 h1
  have hx1 : W.x.drop (A.i + 2) = serL cs ++ rest := drop_hdr (hdr := [6, cs.length.toUInt64]) (by simpa [Nd.ser] using hx) rfl
  have hok0 : (⟨6, cs.length, 0, 6, A.es.length, A.es.length, r.a, r.b⟩ : Fr).ok W := ⟨by simp, by simp, by simp, fun _ => by simp; omega⟩
  apply reach_trans (lst_simA W cs hsim _ σ1.1 σ1.2.1 σ1.2.2 rest A.Φ ⟨6, cs.length, 0, 6, A.es.length, A.es.length, r.a, r.b⟩
    A.es [] 0 h1 rfl rfl hSI hok0 (by simp) (by simp) (by simp) (by simp; omega) (by simp) rfl hx1)
  intro σ2 ⟨F', acc, r', hl, haf, hn3, hc3, h2⟩
  have hok := after_ok (W := W) haf hok0
  have hds := after_ds (W := W) haf
  obtain ⟨a1, a4, a5, a6, a7⟩ := haf
  apply reach_mono (fin_pair h2 rfl (Φ0 := A.Φ) (r := r') rfl hok (by rw [a1]) (by omega) (pre := A.es) (acc := acc) rfl (by rw [a5]))
  intro σ3 ⟨F1, hfin, h3⟩
  have hd0 : dsOf W ⟨6, cs.length, 0, 6, A.es.length, A.es.length, r.a, r.b⟩ = some (ro3 ((W.K.drop r.a).take r.b)) := by simp [dsOf]
  rw [hds, hd0] at hfin; rw [hd0] at hl
  refine ⟨F', acc, F1, low acc, hl, fun F2 kv h => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := trR_plain (fun e he => by simp [low] at he; omega) h
    have hC : finC (some (ro3 ((W.K.drop r.a).take r.b))) F' 0 acc = some F2 := by
      simp only [fin, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hfin
      obtain ⟨-, F3, hC, -, rfl, -⟩ := hfin; exact hC
    exact trR_low hC fun i e hi => by
      obtain ⟨G, hG⟩ := lstA_ok1 hl (fun i e h => by simp at h) i e hi
      rw [Nat.zero_add]; exact ro3_ok hG
  · unfold Fin at h3
    have e : A.i + (Nd.pair cs).ser.length = A.i + 2 + (serL cs).length := by simp [Nd.ser]; omega
    rw [e]; exact h3

theorem sim_pair {W : WCx} {cs : List Nd} (hsim : ∀ c ∈ flat W.ids cs, SimOK W c) {A : AS} {s f v : Buf} {rest : List UInt64}
    (hSt : St W s f v A) (hp : A.ph = 0) (hΦ : PairOK W.ids (.pair cs) A.Φ) (hSI : SI W.sR A.Φ A.es) (hx : W.x.drop A.i = (Nd.pair cs).ser ++ rest) :
    Reach W (s, f, v) (Done W A (.pair cs)) := by
  have hB := hSt.2.2.2.2
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hcs := len_le_serL cs
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp (o31_pair hSt.1 hB hΦ hx) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  intro σ1 h1
  have hx1 : W.x.drop (A.i + 2) = serL cs ++ rest := drop_hdr (hdr := [6, cs.length.toUInt64]) (by simpa [Nd.ser] using hx) rfl
  apply reach_trans (lst_simA W cs hsim _ σ1.1 σ1.2.1 σ1.2.2 rest A.Φ ⟨6, cs.length, 0, 0, A.es.length, A.es.length, 0, 0⟩
    A.es [] 0 h1 rfl rfl hSI ⟨by simp, by simp, by simp, by simp⟩ (by simp) (by simp) (by simp) (by simp; omega) (by simp) rfl hx1)
  intro σ2 ⟨F', acc', r', hl, haf, hn3, hc3, h2⟩
  have hok := after_ok (W := W) haf ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨a1, a4, a5, a6, a7⟩ := haf
  apply reach_mono (fin_pair h2 rfl (Φ0 := A.Φ) (r := r') rfl hok (by rw [a1]) (by omega) (pre := A.es) (acc := acc')
    rfl (by rw [a5]))
  intro σ3 ⟨F2, hfin, h3⟩
  have hds : dsOf W ⟨6, cs.length, 0, 0, A.es.length, A.es.length, 0, 0⟩ = none := by simp [dsOf]
  have hst : low acc' = strip acc' := by
    refine List.map_congr_left fun e he => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    rw [hds] at hl
    obtain ⟨G, hG⟩ := lstA_ok1 hl (fun i e h => by simp at h) i e hi
    have : e < 4 ∨ e % 4 ≤ 1 := by
      refine Classical.byContradiction fun hn => ?_
      unfold ok1 dest at hG
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hG
      split at hG <;> simp at hG
    split <;> omega
  rw [hst] at h3
  refine ⟨F2, strip acc', ?_, ?_⟩
  · simp only [hds] at hl
    simp only [chk]; rw [hl]; simp only [Option.bind_some]
    have : dsOf W r' = none := by unfold dsOf; rw [a4]; simp
    rw [this] at hfin; exact hfin
  · unfold Fin at h3
    have e : A.i + (Nd.pair cs).ser.length = A.i + 2 + (serL cs).length := by simp [Nd.ser]; omega
    rw [e]; exact h3

/-- any argument-list node: push (by `o31` as given), children, finish (as given); `Q` = what the finish says of the arguments -/
theorem sim_listQ (Q : List Nat → Prop) {W : WCx} {cs : List Nd} (hsim : ∀ c ∈ flat W.ids cs, SimOK W c) {A : AS} {s f v : Buf} {rest : List UInt64}
    (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es) {δ g d a : Nat} (hg6 : 6 ≤ g) (hg10 : g ≠ 10)
    (hok : (⟨g, cs.length, 0, d, A.es.length, A.es.length, a, 0⟩ : Fr).ok W)
    (h31 : o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + δ))) (u 11) (u 2)) (u g) (u cs.length) (u d) (u a) (u 0), (f, v)))
    (hx : W.x.drop (A.i + δ) = serL cs ++ rest) (hiδ : A.i + δ + (serL cs).length ≤ W.x.length) (hg : g < 2 ^ 40) (hd : d < 2 ^ 40) (ha : a < 2 ^ 40)
    (res : List Nat → List Nat)
    (hfin : ∀ (A' : AS) (s f v : Buf) (r' : Fr) (acc : List Nat), St W s f v A' → A'.ph = 2 → A'.Φ = A.Φ ++ [r'] →
      r'.ok W → r'.g = g → r'.d = d → r'.a = a → r'.c = r'.n → A'.es = A.es ++ acc → A.es.length = r'.vb →
      Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r') A'.F acc = some (F2, strip acc) ∧ Q acc ∧ Fin W A' A.Φ A.es F2 (res acc) σ)) :
    Reach W (s, f, v) (fun σ => ∃ F' acc F2, lstA W.oc cs (dsOf W ⟨g, cs.length, 0, d, 0, 0, a, 0⟩) A.F [] = some (F', acc) ∧
      fin (dsOf W ⟨g, cs.length, 0, d, 0, 0, a, 0⟩) F' acc = some (F2, strip acc) ∧ Q acc ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + δ + (serL cs).length, F := F2, es := A.es ++ res acc, ph := 1 }) := by
  have hB := hSt.2.2.2.2
  have hcs := len_le_serL cs
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp h31 (by omega) hg (by omega) hd ha (by omega))
  intro σ1 h1
  apply reach_trans (lst_simA W cs hsim _ σ1.1 σ1.2.1 σ1.2.2 rest A.Φ ⟨g, cs.length, 0, d, A.es.length, A.es.length, a, 0⟩
    A.es [] 0 h1 rfl rfl hSI hok (by simpa using hg6) (by simpa using hg10) (by simp) (by simp; omega)
    (by simp) (by simp) hx)
  intro σ2 ⟨F', acc', r', hl, haf, hn3, hc3, h2⟩
  have hok' := after_ok haf hok
  have hds := after_ds (W := W) haf
  obtain ⟨a1, a4, a5, a6, a7⟩ := haf
  apply reach_mono (hfin _ σ2.1 σ2.2.1 σ2.2.2 r' acc' h2 rfl rfl hok' (by rw [a1]) (by rw [a4]) (by rw [a6])
    (by omega) (by simp) (by rw [a5]))
  intro σ3 ⟨F2, hfin2, hq, h3⟩
  refine ⟨F', acc', F2, by exact hl, by rw [hds] at hfin2; exact hfin2, hq, ?_⟩
  unfold Fin at h3
  exact h3
theorem sim_list {W : WCx} {cs : List Nd} (hsim : ∀ c ∈ flat W.ids cs, SimOK W c) {A : AS} {s f v : Buf} {rest : List UInt64}
    (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es) {δ g d a : Nat} (hg6 : 6 ≤ g) (hg10 : g ≠ 10)
    (hok : (⟨g, cs.length, 0, d, A.es.length, A.es.length, a, 0⟩ : Fr).ok W)
    (h31 : o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + δ))) (u 11) (u 2)) (u g) (u cs.length) (u d) (u a) (u 0), (f, v)))
    (hx : W.x.drop (A.i + δ) = serL cs ++ rest) (hiδ : A.i + δ + (serL cs).length ≤ W.x.length) (hg : g < 2 ^ 40) (hd : d < 2 ^ 40) (ha : a < 2 ^ 40)
    (res : List Nat → List Nat)
    (hfin : ∀ (A' : AS) (s f v : Buf) (r' : Fr) (acc : List Nat), St W s f v A' → A'.ph = 2 → A'.Φ = A.Φ ++ [r'] →
      r'.ok W → r'.g = g → r'.d = d → r'.a = a → r'.c = r'.n → A'.es = A.es ++ acc → A.es.length = r'.vb →
      Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r') A'.F acc = some (F2, strip acc) ∧ Fin W A' A.Φ A.es F2 (res acc) σ)) :
    Reach W (s, f, v) (fun σ => ∃ F' acc F2, lstA W.oc cs (dsOf W ⟨g, cs.length, 0, d, 0, 0, a, 0⟩) A.F [] = some (F', acc) ∧
      fin (dsOf W ⟨g, cs.length, 0, d, 0, 0, a, 0⟩) F' acc = some (F2, strip acc) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + δ + (serL cs).length, F := F2, es := A.es ++ res acc, ph := 1 }) :=
  reach_mono (sim_listQ (fun _ => True) hsim hSt hp hSI hg6 hg10 hok h31 hx hiδ hg hd ha res fun A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    reach_mono (hfin A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) fun _ ⟨F2, a, b⟩ => ⟨F2, a, trivial, b⟩)
    fun _ ⟨F', acc, F2, a, b, _, d⟩ => ⟨F', acc, F2, a, b, d⟩
end OwnP
