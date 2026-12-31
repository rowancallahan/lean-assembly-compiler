/- Machine bridge (Opus box E): no instruction of the whole program writes a2 / a3 (x12 / x13), so the start
code's a2 / a3 survive the call to main.  `ok i` = the destination register of `i` is not 12 or 13. -/
import Nano.Run.StartCode
import Nano.Run.NdProgW
namespace Templates
open CallProbe ParSpec

/-- registers no instruction of C writes: a2, a3 (work, output base) and the ABI-saved sp, gp, tp, s1, s2..s11 -/
def keepR (r : Nat) : Bool := r == 2 || r == 3 || r == 4 || r == 9 || r == 12 || r == 13 || (18 ≤ r && r ≤ 27)

def nk (d : Nat) : Bool := !keepR d

def dstOk : J → Bool
  | .addi d _ _ | .ld d _ _ | .jal d _ | .jalr d _ | .alu _ d _ _ | .slli d _ _ | .lbu d _ _ | .srli d _ _ => nk d
  | _ => true

theorem liQ_ok (d v : Nat) (h : nk d = true) : ∀ k, (liQ d v k).all dstOk = true
  | 0 => rfl
  | k + 1 => by simp only [liQ, List.all_cons, liQ_ok d v h k]; simp [dstOk, h]
theorem liT_ok (d : Nat) (v : UInt64) (h : nk d = true) : (liT d v).all dstOk = true := by
  simp only [liT, List.all_cons, liQ_ok d v.toNat h]; simp [dstOk, h]

theorem popG_ok (p k0 : Nat) : ∀ w d, (popG p k0 d w).all dstOk = true
  | 0, _ => rfl
  | w + 1, d => by simp [nk, keepR, popG, popSlot, dstOk, popG_ok p k0 w]
theorem popN_ok (p k0 w : Nat) : (popN p k0 w).all dstOk = true := by
  unfold popN; split <;> simp [nk, keepR, dstOk, popG_ok]

theorem localT_ok (tgt p : Nat) : ∀ k q w, (localT tgt p k q w).all dstOk = true
  | _, _, 0 => rfl
  | k, q, w + 1 => by simp [nk, keepR, localT, pushA, push, dstOk, localT_ok tgt p (k + 1) (q + 5) w]

theorem copy_ok (p q : Nat) : ∀ k, (copy p q k).all dstOk = true
  | 0 => rfl
  | k + 1 => by simp [nk, keepR, copy, copyJ, dstOk, copy_ok p q k]

theorem copyS_ok (p q : Nat) : (copyS p q).all dstOk = true := by
  cases q <;> simp [copyS, copy_ok, dstOk]

theorem natT_ok (pn q : Nat) : (natT pn q).all dstOk = true := by
  unfold natT; repeat' split
  all_goals rfl
theorem primT_ok (K : SC) (pn q : Nat) : (primT K pn q).all dstOk = true := by
  unfold primT
  repeat' split
  all_goals try exact natT_ok _ _
  all_goals simp [nk, keepR, lenT, pushA, push, rdT, bsizeT, bgetT, bsetT, bpushT, dstOk]

theorem cmpJ_ok (c : Nat) : dstOk (cmpJ c) = true := by unfold cmpJ; cases (CmpTab.row c).br <;> rfl

theorem rightT_ok (p : Nat) (b : Nd) (z : Nat) (l : List J) (hl : l.all dstOk = true) : (rightT p b z l).all dstOk = true := by
  have hlf : ∀ lf, leafJ p b = some lf → lf.all dstOk = true := by
    intro lf h; unfold leafJ at h; split at h
    · obtain rfl := Option.some.inj h; exact liT_ok 6 _ rfl
    · obtain rfl := Option.some.inj h; rfl
    · simp at h
  unfold rightT
  cases h : leafJ p b with
  | none => simp only [List.all_append, hl]; rfl
  | some lf => simp only [List.all_append, hlf lf h]; by_cases hz : z = 16 <;> simp [hz, dstOk, nk, keepR]

theorem grpT_ok (p : Nat) (ws : List PushW.PW) (h : Nat) : (grpT p ws h).all dstOk = true := by
  have hj : ∀ ws : List PushW.PW, (grpJ p ws).all dstOk = true := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih => cases w <;> simp [grpJ, pwJ, ih, dstOk, nk, keepR, liT_ok]
  unfold grpT; split
  · rfl
  · simp [hj ws, dstOk, nk, keepR]

theorem letC_ok (p s h : Nat) (o : Option Nat) (l : List J) (hl : l.all dstOk = true) : (letC p s h o l).all dstOk = true := by
  cases o with
  | none => exact hl
  | some j => rfl

mutual
theorem tm_ok (K : SC) : ∀ (e : Nd) (h : Nat), (tm K e h).all dstOk = true
  | .const v, h => by simp [nk, keepR, tm, constT, pushA, push, dstOk, liT_ok]
  | .loc s w, h => by simp [tm, localT_ok]
  | .bin op a b, h => by simp [nk, keepR, tm, binO, binG, dstOk, tm_ok K a, rightT_ok _ _ _ _ (tm_ok K b _)]; intro x _ hx; rcases hx with rfl | rfl | rfl <;> rfl
  | .ite c a b t e, h => by
    simp only [tm]
    split
    · simp [nk, keepR, brHd, dstOk, localT_ok, rightT_ok _ _ _ _ (localT_ok _ _ _ _ _), tm_ok K t, tm_ok K e]
      simpa [dstOk, nk, keepR] using cmpJ_ok 3
    · simp [nk, keepR, brHd, dstOk, tm_ok K a, rightT_ok _ _ _ _ (tm_ok K b _), tm_ok K t, tm_ok K e]
      simpa [dstOk, nk, keepR] using cmpJ_ok c
  | .letE s w v b, h => by
    simp only [tm, List.all_append, tm_ok K b, Bool.and_true]; exact letC_ok _ _ _ _ _ (by simp [popN_ok, tm_ok K v])
  | .pair cs, h => by simp [tm, grpT_ok, tmR_ok K cs]
  | .call id as, h => by simp [nk, keepR, tm, dstOk, grpT_ok, tmR_ok K as]
  | .prim pn as, h => by
    simp only [tm]; simp [grpT_ok, tmR_ok K as, primT_ok]
  | .loop z s, h => by simp [nk, keepR, tm, loopHead, loopDec, dstOk, tmT_ok K z, tmT_ok K s]
  | .cont _, h => by simp [tm]
theorem tmT_ok (K : SC) : ∀ (e : Nd) (h X Hd : Nat), (tmT K e h X Hd).all dstOk = true
  | .ite c a b t e, h, X, Hd => by
    simp only [tmT]
    split
    · simp [nk, keepR, brHd, dstOk, localT_ok, rightT_ok _ _ _ _ (localT_ok _ _ _ _ _), tmT_ok K t, tmT_ok K e]
      simpa [dstOk, nk, keepR] using cmpJ_ok 3
    · simp [nk, keepR, brHd, dstOk, tm_ok K a, rightT_ok _ _ _ _ (tm_ok K b _), tmT_ok K t, tmT_ok K e]
      simpa [dstOk, nk, keepR] using cmpJ_ok c
  | .letE s w v b, h, X, Hd => by
    simp only [tmT, List.all_append, tmT_ok K b, Bool.and_true]; exact letC_ok _ _ _ _ _ (by simp [popN_ok, tm_ok K v])
  | .cont e, h, X, Hd => by simp [nk, keepR, tmT, popN_ok, dstOk, tm_ok K e]
  | .const v, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.const v)]
  | .loc s w, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.loc s w)]
  | .bin op a b, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.bin op a b)]
  | .pair cs, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.pair cs)]
  | .call id as, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.call id as)]
  | .prim pn as, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.prim pn as)]
  | .loop z s, h, X, Hd => by simp only [tmT]; simp [nk, keepR, dstOk, tm_ok K (.loop z s)]
theorem tmR_ok (K : SC) : ∀ (cs : List Nd) (m h : Nat), (tmR K cs m h).all dstOk = true
  | [], m, h => by simp [tmR]
  | _ :: cs, m + 1, h => by simp [tmR, tmR_ok K cs]
  | c :: cs, 0, h => by simp [tmR, tm_ok K c, tmR_ok K cs]
end

theorem defsJ_ok (P : PC) (ds : List DefA) : ∀ k n, (defsJ P ds k n).all dstOk = true
  | _, 0 => rfl
  | k, n + 1 => by
    simp [nk, keepR, defsJ, defT, proA, push, epi, dstOk, copyS_ok, tm_ok, defsJ_ok P ds (k + 1) n]

theorem stubJ_ok (S : Nat) : (stubJ S).all dstOk = true := by rw [stubJ, List.all_cons, show stubT.all dstOk = true by decide +kernel]; rfl
theorem startJ_ok (S w : Nat) : (startJ S w).all dstOk = true := by simp [nk, keepR, startJ, exitT, dstOk]

theorem wr_keep {s : St} {d r : Nat} {v : UInt64} (h : nk d = true) (hr : keepR r = true) :
    (CallProbe.wr s d v).x r = s.x r := by
  unfold CallProbe.wr; split; · rfl
  simp only [upd]; rw [ite_eq_right]; simp [nk, keepR] at h hr; omega

theorem step_keep {C : List J} (hC : C.all dstOk = true) {a c : Nat × St} (h : step C a = some c) {r : Nat}
    (hr : keepR r = true) : c.2.x r = a.2.x r := by
  obtain ⟨pc, s⟩ := a
  simp only [step] at h
  cases hi : C[pc]? with
  | none => simp [hi] at h
  | some i =>
    have ok : dstOk i = true := List.all_eq_true.mp hC i (List.mem_of_getElem? hi)
    rw [hi] at h
    cases i <;> simp at h <;> (try (obtain ⟨_, rfl⟩ := h)) <;> (try subst h) <;> simp only [dstOk] at ok <;>
      first | rfl | exact wr_keep ok hr

theorem star_keep {C : List J} (hC : C.all dstOk = true) {a c : Nat × St} (h : Star C a c) {r : Nat}
    (hr : keepR r = true) : c.2.x r = a.2.x r := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [step_keep hC hs hr, ih]

end Templates
