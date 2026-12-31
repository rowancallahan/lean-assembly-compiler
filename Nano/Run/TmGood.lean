/- Machine bridge (Opus box E): every template instruction is `GoodX` (registers < 32, immediates in range), so
Gen's words for the defs are the RISC-V encoder's words (`encG_encJX`).  Needs the slot bounds (ScV, nl < 251, p ≤ nl)
and the BIN op range (Gen checks it in CG; here a hypothesis `OpV`). -/
import Nano.Run.SimXB
import Nano.Run.NoW
import Nano.Run.NdWidth
namespace Templates
open CallProbe ParSpec

def GL (l : List J) : Prop := ∀ i ∈ l, GoodX i

theorem GL.app {a b : List J} (ha : GL a) (hb : GL b) : GL (a ++ b) := by
  intro i hi; rcases List.mem_append.mp hi with h | h; exact ha i h; exact hb i h

theorem GL.nil : GL [] := fun _ h => absurd h (by simp)

theorem slotOff_rng {p nl k : Nat} (hk : k < nl) (hnl : nl < 251) (hp : p ≤ nl) :
    -2048 ≤ slotOff p k ∧ slotOff p k < 2048 := by
  unfold slotOff; split <;> omega

theorem offOf_rng {p nl k : Nat} (hk : k < nl) (hnl : nl < 251) (hp : p ≤ nl) :
    -2048 ≤ offOf p k ∧ offOf p k < 2048 := by
  unfold offOf; split <;> omega

theorem liQ_good (d v : Nat) (hd : d < 32) : ∀ k, GL (liQ d v k)
  | 0 => GL.nil
  | k + 1 => by
    intro i hi; simp only [liQ, List.mem_cons] at hi
    have : v / 2 ^ (11 * k) % 2048 < 2048 := Nat.mod_lt _ (by decide)
    generalize v / 2 ^ (11 * k) % 2048 = A at hi this
    rcases hi with rfl | rfl | hi
    · simp [GoodX, GoodW, hd]
    · simp [GoodX, GoodW, hd]; omega
    · exact liQ_good d v hd k i hi

theorem liT_good (d : Nat) (v : UInt64) (hd : d < 32) : GL (liT d v) := by
  intro i hi; simp only [liT, List.mem_cons] at hi
  have := liN_top v.toNat v.toNat_lt
  generalize v.toNat / 2 ^ (11 * liN v.toNat) = A at hi this
  rcases hi with rfl | hi
  · simp [GoodX, GoodW, hd]; omega
  · exact liQ_good d v.toNat hd _ i hi

theorem push_good (r : Nat) (o : Int) (hr : r < 32) : GL (push r o) := by
  intro i hi; simp [push] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [GoodX, GoodW, hr]

theorem popG_good (p nl k0 : Nat) (hnl : nl < 251) (hp : p ≤ nl) : ∀ w d, k0 + w ≤ nl → d + w < 251 → GL (popG p k0 d w)
  | 0, _, _, _ => GL.nil
  | w + 1, d, h, hd => by
    refine GL.app ?_ (popG_good p nl k0 hnl hp w (d + 1) (by omega) (by omega))
    have := slotOff_rng (p := p) (k := k0 + w) (by omega) hnl hp
    intro i hi; simp [popSlot] at hi; rcases hi with rfl | rfl <;> simp [GoodX, GoodW] <;> omega
theorem popN_good (p nl k0 : Nat) (hnl : nl < 251) (hp : p ≤ nl) (w : Nat) (h : k0 + w ≤ nl) : GL (popN p k0 w) := by
  rcases w with _ | w
  · exact GL.nil
  have r := slotOff_rng (p := p) (k := k0 + w) (by omega) hnl hp
  refine GL.app (a := [_]) ?_ (GL.app (popG_good p nl k0 hnl hp w 1 (by omega) (by omega)) ?_)
  · intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega
  · intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega

theorem localT_good (tgt p nl : Nat) (hnl : nl < 251) (hp : p ≤ nl) : ∀ k q w, k + w ≤ nl → GL (localT tgt p k q w)
  | _, _, 0, _ => GL.nil
  | k, q, w + 1, h => by
    refine GL.app (GL.app ?_ (push_good 5 _ (by omega))) (localT_good tgt p nl hnl hp (k + 1) (q + 5) w (by omega))
    have := offOf_rng (p := p) (k := k) (by omega) hnl hp
    intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega

theorem copy_good (p q : Nat) (hp : p < 251) (hq : q < 251) : ∀ k, k ≤ q → GL (copy p q k)
  | 0, _ => GL.nil
  | k + 1, h => by
    refine GL.app (copy_good p q hp hq k (by omega)) ?_
    intro i hi; simp [copyJ] at hi; rcases hi with rfl | rfl <;> simp [GoodX, GoodW] <;> omega

theorem copyS_good (p q : Nat) (hp : p < 251) (hq : q < 251) : GL (copyS p q) := by
  rcases q with _ | q
  · exact GL.nil
  refine GL.app (copy_good p (q + 1) hp hq q (by omega)) ?_
  intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega

theorem natT_good (pn q : Nat) : GL (natT pn q) := by
  unfold natT; repeat' split
  all_goals
    intro i hi
    simp only [popT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    repeat' first | (rcases hi with rfl | hi) | subst hi
    all_goals simp [GoodX, GoodW]
theorem primT_good (K : SC) (pn q : Nat) : GL (primT K pn q) := by
  unfold primT
  repeat' split
  all_goals try exact natT_good _ _
  all_goals first
    | exact GL.app (a := [_]) (by intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]) (push_good _ _ (by omega))
    | (intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp [GoodX, GoodW]; done)
    | (intro i hi; simp [rdT, bsizeT, bgetT, bsetT, bpushT] at hi
       rcases hi with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [GoodX, GoodW])
    | (intro i hi; simp [rdT, bsizeT, bgetT, bsetT] at hi
       rcases hi with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [GoodX, GoodW])
    | (intro i hi; simp [rdT, bsizeT, bsetT] at hi
       rcases hi with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [GoodX, GoodW])
    | (intro i hi; simp [rdT, bsizeT] at hi
       rcases hi with h | h | h | h | h | h <;> subst h <;> simp [GoodX, GoodW])
    | (intro i hi; simp [bsizeT] at hi
       rcases hi with h | h <;> subst h <;> simp [GoodX, GoodW])


theorem brHd_good (c lt : Nat) : GL (brHd c lt) := by
  intro i hi; simp [brHd] at hi
  rcases hi with rfl | rfl <;> first | (simp [GoodX, GoodW]; done) | (unfold cmpJ cmpR; cases (CmpTab.row c).br <;> cases (CmpTab.row c).swap <;> simp [brJ, GoodX, GoodW])

theorem rightT_good (K : SC) (hnl : K.nl < 251) (hp : K.p ≤ K.nl) (b : Nd) (z : Nat) (hz : z = 8 ∨ z = 16) (l : List J)
    (sc : ScV K b) (hl : GL l) : GL (rightT K.p b z l) := by
  have ht : GL (if z = 16 then [J.addi 31 31 8] else []) := by
    intro i hi; rcases hz with rfl | rfl <;> simp at hi
    subst hi; simp [GoodX, GoodW]
  unfold rightT
  cases h : leafJ K.p b with
  | none =>
    refine GL.app hl ?_
    intro i hi; simp [popT] at hi
    rcases hi with rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega
  | some lf =>
    refine GL.app ?_ ht
    unfold leafJ at h
    split at h
    · obtain rfl := Option.some.inj h; exact liT_good 6 _ (by omega)
    · rename_i s
      simp only [ScV] at sc
      have := offOf_rng (p := K.p) (k := s) (by omega) hnl hp
      obtain rfl := Option.some.inj h
      intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega
    · simp at h

/-- the words of a group read frame slots -/
theorem ldW_ok (K : SC) : ∀ (cs : List Nd) (b : Nat), ScL K cs → (ldW b cs).length ≤ b ∧ ∀ w ∈ ldW b cs, pwOk K.nl w
  | [], b, _ => by simp [ldW]
  | c :: cs, b, sc => by
    simp only [ScL] at sc
    obtain ⟨i1, i2⟩ := ldW_ok K cs (b - (leafN c).length) sc.2.1
    unfold ldW; split
    · rename_i h
      refine ⟨by simp only [List.length_append]; omega, fun w hw => (List.mem_append.1 hw).elim (fun q => ?_) (i2 w)⟩
      have s1 := sc.1
      cases c <;> simp only [leafN, List.not_mem_nil, ScV] at q s1
      · simp at q; subst q; trivial
      · exact slotsW_ok _ _ s1 w q
    · simp

theorem grpT_good {p nl : Nat} (hnl : nl < 251) (hp : p ≤ nl) (ws : List PushW.PW) (h : Nat) (ok : ∀ w ∈ ws, pwOk nl w)
    (hl : ws.length ≤ 250) : GL (grpT p ws h) := by
  have hj : ∀ ws : List PushW.PW, (∀ w ∈ ws, pwOk nl w) → ws.length ≤ 250 → GL (grpJ p ws) := by
    intro ws; induction ws with
    | nil => exact fun _ _ => GL.nil
    | cons w ws ih =>
      intro ok hl; simp only [List.length_cons] at hl
      refine GL.app (GL.app ?_ ?_) (ih (fun x hx => ok x (by simp [hx])) (by omega))
      · have o := ok w (by simp)
        cases w with
        | c v => exact liT_good 5 v (by omega)
        | s k =>
          have := offOf_rng (p := p) (k := k) o hnl hp
          intro i hi; simp [pwJ] at hi; subst hi; simp [GoodX, GoodW]; omega
      · intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]; omega
  unfold grpT; split
  · exact GL.nil
  · refine GL.app ?_ (hj ws ok hl)
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega

theorem jal0_good (o : Int) : GL [.jal 0 o] := by intro i hi; simp at hi; subst hi; simp [GoodX, GoodW]

/-- the head of a LET: `free`'s three words or the given ones -/
theorem letC_good (K : SC) (hnl : K.nl < 251) (hp : K.p ≤ K.nl) {s w : Nat} {v : Nd} (hs : s + w ≤ K.nl) (sc : ScV K v) (h : Nat) {l : List J} (hl : frV w v = none → GL l) :
    GL (letC K.p s h (frV w v) l) := by
  cases hf : frV w v with
  | none => exact hl hf
  | some j =>
    obtain ⟨rfl, rfl⟩ := frV_some hf
    simp only [ScV, ScL] at sc
    have r1 := slotOff_rng (p := K.p) (k := j) (by omega) hnl hp
    have r2 := slotOff_rng (p := K.p) (k := s) (by omega) hnl hp
    intro i hi; simp [letC] at hi; rcases hi with rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega

mutual
theorem tm_good (K : SC) (hnl : K.nl < 251) (hp : K.p ≤ K.nl) :
    ∀ (e : Nd) (h : Nat), ScV K e → OpV e → GL (tm K e h)
  | .const v, h, _, _ => by
    simp only [tm, constT, pushA]; exact GL.app (liT_good 5 v (by omega)) (push_good 5 _ (by omega))
  | .loc s w, h, sc, _ => by
    simp only [tm]; simp only [ScV] at sc; exact localT_good 1 K.p K.nl hnl hp s h w sc
  | .bin op a b, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    obtain ⟨⟨o1, o2⟩, oa, ob⟩ := op'
    simp only [tm]
    refine GL.app (GL.app (tm_good K hnl hp a _ sc.1 oa)
      (rightT_good K hnl hp b 8 (.inl rfl) _ sc.2.1 (tm_good K hnl hp b _ sc.2.1 ob))) ?_
    intro i hi; simp only [binO, binG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | hg | rfl
    all_goals try (simp [GoodX, GoodW] <;> omega)
    split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [GoodX, GoodW]
    · simp at hg
  | .ite c a b t e, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    simp only [tm]
    split
    next s s' hs =>
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hs
      have sa := sc.1; have sb := sc.2.1; simp only [ScV] at sa sb
      exact GL.app (GL.app (GL.app (GL.app (GL.app (localT_good 1 K.p K.nl hnl hp s h 1 sa.1)
        (rightT_good K hnl hp (.loc s' 1) 16 (.inr rfl) _ (by simp only [ScV]; exact sb.1) (localT_good 1 K.p K.nl hnl hp s' _ 1 sb.1))) (brHd_good _ _)) (tm_good K hnl hp t _ sc.2.2.1 op'.2.2.1))
        (jal0_good _)) (tm_good K hnl hp e _ sc.2.2.2.1 op'.2.2.2)
    next hs =>
    exact GL.app (GL.app (GL.app (GL.app (GL.app (tm_good K hnl hp a _ sc.1 op'.1) (rightT_good K hnl hp b 16 (.inr rfl) _ sc.2.1 (tm_good K hnl hp b _ sc.2.1 op'.2.1)))
      (brHd_good _ _)) (tm_good K hnl hp t _ sc.2.2.1 op'.2.2.1)) (jal0_good _)) (tm_good K hnl hp e _ sc.2.2.2.1 op'.2.2.2)
  | .letE s w v b, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    simp only [tm]
    exact GL.app (letC_good K hnl hp sc.2.2.1 sc.1 h fun q => GL.app (tm_good K hnl hp v _ sc.1 (op'.1 q)) (popN_good K.p K.nl s hnl hp w sc.2.2.1))
      (tm_good K hnl hp b _ sc.2.1 op'.2)
  | .pair cs, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    have lw := ldW_ok K cs PushW.cap sc
    simp only [tm]; exact GL.app (grpT_good hnl hp _ _ lw.2 (by have := lw.1; unfold PushW.cap at *; omega)) (tmR_good K hnl hp cs _ _ sc op')
  | .call id as, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    have lw := ldW_ok K as PushW.cap sc.1
    simp only [tm]; exact GL.app (GL.app (grpT_good hnl hp _ _ lw.2 (by have := lw.1; unfold PushW.cap at *; omega)) (tmR_good K hnl hp as _ _ sc.1 op')) (by intro i hi; simp at hi; subst hi; simp [GoodX, GoodW])
  | .prim pn as, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    simp only [tm]
    have lw := ldW_ok K as PushW.cap sc
    exact GL.app (GL.app (grpT_good hnl hp _ h lw.2 (by have := lw.1; unfold PushW.cap at *; omega))
      (tmR_good K hnl hp as (ldN PushW.cap as) (h + grpL (ldW PushW.cap as)) sc op'.2)) (primT_good K pn (h + lnL K as))
  | .loop z s, h, sc, op' => by
    simp only [ScV] at sc; simp only [OpV] at op'
    have r0 := slotOff_rng (p := K.p) (k := 0) (by omega) hnl hp
    simp only [tm]
    refine GL.app (GL.app (GL.app ?_ (tmT_good K hnl hp z _ _ _ sc.1 op'.1)) ?_) (tmT_good K hnl hp s _ _ _ sc.2.1 op'.2)
    · intro i hi; simp [loopHead] at hi; rcases hi with rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega
    · intro i hi; simp [loopDec] at hi; rcases hi with rfl | rfl <;> simp [GoodX, GoodW] <;> omega
  | .cont _, h, sc, _ => by simp only [ScV] at sc
theorem tmT_good (K : SC) (hnl : K.nl < 251) (hp : K.p ≤ K.nl) :
    ∀ (e : Nd) (h X Hd : Nat), ScT K e → OpV e → GL (tmT K e h X Hd)
  | .ite c a b t e, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [OpV] at op'
    simp only [tmT]
    split
    next s s' hs =>
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hs
      have sa := sc.1; have sb := sc.2.1; simp only [ScV] at sa sb
      exact GL.app (GL.app (GL.app (GL.app (GL.app (localT_good 1 K.p K.nl hnl hp s h 1 sa.1)
        (rightT_good K hnl hp (.loc s' 1) 16 (.inr rfl) _ (by simp only [ScV]; exact sb.1) (localT_good 1 K.p K.nl hnl hp s' _ 1 sb.1))) (brHd_good _ _)) (tmT_good K hnl hp t _ _ _ sc.2.2.1 op'.2.2.1))
        (jal0_good _)) (tmT_good K hnl hp e _ _ _ sc.2.2.2.1 op'.2.2.2)
    next hs =>
    exact GL.app (GL.app (GL.app (GL.app (GL.app (tm_good K hnl hp a _ sc.1 op'.1) (rightT_good K hnl hp b 16 (.inr rfl) _ sc.2.1 (tm_good K hnl hp b _ sc.2.1 op'.2.1)))
      (brHd_good _ _)) (tmT_good K hnl hp t _ _ _ sc.2.2.1 op'.2.2.1)) (jal0_good _))
      (tmT_good K hnl hp e _ _ _ sc.2.2.2.1 op'.2.2.2)
  | .letE s w v b, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [OpV] at op'
    simp only [tmT]
    exact GL.app (letC_good K hnl hp sc.2.2.1 sc.1 h fun q => GL.app (tm_good K hnl hp v _ sc.1 (op'.1 q)) (popN_good K.p K.nl s hnl hp w sc.2.2.1))
      (tmT_good K hnl hp b _ _ _ sc.2.1 op'.2)
  | .cont e, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [OpV] at op'
    simp only [tmT]
    exact GL.app (GL.app (tm_good K hnl hp e _ sc.1 op') (popN_good K.p K.nl 1 hnl hp _ (by omega))) (jal0_good _)
  | .const v, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .loc s w, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .bin o a b, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .pair cs, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .call n as, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .prim pn as, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
  | .loop z s, h, X, Hd, sc, op' => by
    simp only [ScT] at sc; simp only [tmT]; exact GL.app (tm_good K hnl hp _ _ sc op') (jal0_good _)
theorem tmR_good (K : SC) (hnl : K.nl < 251) (hp : K.p ≤ K.nl) :
    ∀ (cs : List Nd) (m h : Nat), ScL K cs → OpL cs → GL (tmR K cs m h)
  | [], m, h, _, _ => by simp only [tmR]; exact GL.nil
  | _ :: cs, m + 1, h, sc, op' => by
    simp only [ScL] at sc; simp only [OpL] at op'
    simp only [tmR]; exact tmR_good K hnl hp cs m h sc.2.1 op'.2
  | c :: cs, 0, h, sc, op' => by
    simp only [ScL] at sc; simp only [OpL] at op'
    simp only [tmR]; exact GL.app (tm_good K hnl hp c h sc.1 op'.1) (tmR_good K hnl hp cs 0 _ sc.2.1 op'.2)
end

theorem defT_good (S : SC) (e : Nd) (f q : Nat) (hnl : S.nl < 251) (hp : S.p ≤ S.nl) (hq : q < 251)
    (sc : ScV S e) (op' : OpV e) : GL (defT S e f q) := by
  unfold defT proA epi
  refine GL.app (GL.app ?_
    (tm_good S hnl hp e _ sc op')) (GL.app ?_ (GL.app (copyS_good S.p q (by omega) hq) ?_))
  · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega
  · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [GoodX, GoodW]
  · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [GoodX, GoodW] <;> omega

theorem defsJ_good (P : PC) (ds : List DefA) (N : Nat) (hok : ∀ k, k < N → (dA ds k).nslots < 251 ∧
    (dA ds k).npw ≤ (dA ds k).nslots ∧ (dA ds k).nres < 251 ∧ ScV (scAt P ds k) (dA ds k).body ∧ OpV (dA ds k).body) :
    ∀ k n, k + n ≤ N → GL (defsJ P ds k n)
  | _, 0, _ => GL.nil
  | k, n + 1, hk => by
    simp only [defsJ]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok k (by omega)
    exact GL.app (defT_good _ _ _ _ h1 h2 h3 h4 h5) (defsJ_good P ds N hok (k + 1) n (by omega))

/-- Gen's words for a GoodX program are the RISC-V encoder's words (`SimW.encJX`) -/
theorem words_encJX {C : List J} (h : GL C) : (C.map encG).map UInt64.toNat = C.map SimW.encJX := by
  rw [List.map_map]; apply List.map_congr_left; intro i hi; exact encG_encJX i (h i hi)

/-- the whole program C = stubs ++ defs ++ start code is GoodX -/
theorem prog_good (P : PC) (ds : List DefA) (S w n : Nat) (hok : ∀ k, k < n → (dA ds k).nslots < 251 ∧
    (dA ds k).npw ≤ (dA ds k).nslots ∧ (dA ds k).nres < 251 ∧ ScV (scAt P ds k) (dA ds k).body ∧ OpV (dA ds k).body) :
    GL (stubJ S ++ defsJ P ds 0 n ++ startJ S w) :=
  GL.app (GL.app (stubJ_good S) (defsJ_good P ds n hok 0 n (by omega))) (startJ_good S w)

end Templates
