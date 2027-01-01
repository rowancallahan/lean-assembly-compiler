/- Nano/Ownership/OwnPLoops: the inner loops of the walk in mode 0, each = an `OwnSpec` function: dest / ok, end-of-list passes, entry pushes, the flag region, joins.
(parts [OwnP2] … [OwnP7]; each part has its own header comment, marked [OwnPn].) -/
import Nano.Ownership.OwnPBase

/- [OwnP2] `o7` (dead), `o10`/`o9` (destinations = `OwnSpec.dest`), `o12` (= `OwnSpec.ok1`) and the
argument-check loop `o14` (= `OwnSpec.okAll`), all in mode 0 (verify). -/
namespace OwnP
open C OwnSpec

/-- the destinations of a frame (`dsrc` 0 transfer, 1 two words, 2 prim, 3 call, 4 CONTINUE, 5 self-call, 6 the slots of a `let`) -/
def dsOf (W : WCx) (r : Fr) : Option (List Nat) :=
  if r.d = 0 then none else if r.d = 1 then some [0, 0] else if r.d = 2 then some (dsP r.a)
  else if r.d = 3 then some (W.ps.getD r.a []) else if r.d = 4 then some (stD W.K W.npw)
  else if r.d = 5 then some (W.K.take W.npw) else some (ro3 ((W.K.drop r.a).take r.b))

/-- what `o9` needs of a frame -/
def Fr.ok (W : WCx) (r : Fr) : Prop :=
  r.d ≤ 6 ∧ (r.d = 2 → r.a < 14) ∧ (r.d = 3 → r.a < W.ps.length) ∧ (r.d = 6 → r.a + r.b ≤ W.K.length)

theorem u_b2n_beq0 (b : Bool) : (u (b2n b) == u 0) = !b := by cases b <;> decide

theorem o7_eq {W : WCx} {s f : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hB : Bnd W A) {q : Nat} (hq : q < 2 ^ 40) :
    o7 s f (u q) = if q < W.ns then u (b2n (A.F.getD q false)) else 1 := by
  have h6 := (regs hS).2.2.2.2.2.1
  have hns := hB.1
  unfold o7; simp only [h6]
  by_cases h : q < W.ns
  · rw [ite_eq_left ((u_lt (by omega) (by omega)).mpr h), ite_eq_left h, u_add, bget_u f (by omega)]
    exact hF.2.2.2.2.2.1 q h
  · rw [ite_eq_right (fun e => h ((u_lt (by omega) (by omega)).mp e)), ite_eq_right h]

theorem o7_dead {W : WCx} {s f : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hB : Bnd W A) {q : Nat} (hq : q < 2 ^ 40) :
    (o7 s f (u q) == u 0) = !dead A.F q := by
  rw [o7_eq hS hF hB hq]
  unfold dead
  by_cases h : q < W.ns
  · rw [ite_eq_left h, u_b2n_beq0]
    have : q < A.F.length := by rw [hF.1]; exact h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  · rw [ite_eq_right h]
    show (u 1 == u 0) = _
    have : A.F.length ≤ q := by rw [hF.1]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; decide

theorem o10_eq {p o : Nat} (hp : p < 14) (ho : o < 2 ^ 40) : o10 (u p) (u o) = u (dest (some (dsP p)) o) := by
  unfold o10 dest
  have e : ∀ k : Nat, k < 11 → (u p == u k) = decide (p = k) := fun k hk => u_beq (by omega) (by omega)
  have eo : ∀ k : Nat, k < 10 → (u o == u k) = decide (o = k) := fun k hk => u_beq (by omega) (by omega)
  have lo : (u o < u 3) = (o < 3) := propext (u_lt (by omega) (by omega))
  have l2 : (u o < u 2) = (o < 2) := propext (u_lt (by omega) (by omega))
  have l11 : (u p < u 11) = (p < 11) := propext (u_lt (by omega) (by omega))
  have l14 : (u p < u 14) = (p < 14) := propext (u_lt (by omega) (by omega))
  simp only [show (2 : UInt64) = u 2 from rfl, show (4 : UInt64) = u 4 from rfl, show (6 : UInt64) = u 6 from rfl,
    show (7 : UInt64) = u 7 from rfl, show (8 : UInt64) = u 8 from rfl, show (9 : UInt64) = u 9 from rfl, show (10 : UInt64) = u 10 from rfl,
    show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (3 : UInt64) = u 3 from rfl,
    show (11 : UInt64) = u 11 from rfl, show (14 : UInt64) = u 14 from rfl, l11, l14, l2, e 2 (by omega), e 4 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega), e 9 (by omega), e 10 (by omega),
    eo 0 (by omega), eo 1 (by omega), lo]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    rcases o with _ | _ | _ | o <;> simp [dsP] <;> omega

theorem o9_eq {W : WCx} {s f : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hT : RT W) (hB : Bnd W A)
    {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) {o : Nat} (ho : o < 2 ^ 40) :
    o9 s f W.t (u o) = u (dest (dsOf W r) o) := by
  have hb : A.Φ.length ≤ 2 ^ 30 := hB.2.2.2.2.2.1
  have hsm : r.small := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
  have h3 := o1_eq hS hΦ hb (k := 3) (by omega)
  have h6 := o1_eq hS hΦ hb (k := 6) (by omega)
  have h7 := o1_eq hS hΦ hb (k := 7) (by omega)
  have h2 := (regs hS).2.2.1
  have hns := hB.1
  have hnpw := hB.2.1
  have hd := hsm 3 (by omega)
  have ha6 := hsm 6 (by omega)
  have ha7 := hsm 7 (by omega)
  simp only [Fr.fld] at h3 h6 h7 hd ha6 ha7
  unfold o9 dsOf
  simp only [lit] at h2 ⊢
  simp only [h3, h6, h7, h2]
  simp (disch := omega) only [u_beq, u_lt', u_add]
  by_cases d0 : r.d = 0
  · simp [d0, dest]
  by_cases d1 : r.d = 1
  · simp only [d1, decide_true, ite_true, dest]; rcases o with _ | _ | o <;> simp <;> omega
  by_cases d2 : r.d = 2
  · simp only [d2, decide_true, ite_true]; simp; exact o10_eq (hr.2.1 d2) ho
  by_cases d3 : r.d = 3
  · simp only [d3, decide_true, ite_true, dest]
    try simp only [decide_false, Bool.false_eq_true, ite_false]
    have hc := hr.2.2.1 d3
    obtain ⟨a, ha, hlen, hp20, -, hnp, -, hP, -, -, -⟩ := hT.2.2.2 r.a hc
    have ht := hT.2.2.1
    generalize hL : W.ps.getD r.a [] = L at *
    rw [bget_u _ (by omega), ha, bget_u _ (by omega), hnp]
    simp only [u_lt' (show o < 2 ^ 64 by omega) (show L.length < 2 ^ 64 by omega)]
    by_cases ho2 : o < L.length
    · rw [ite_eq_left ho2]; simp only [u_add]; rw [bget_u _ (by omega), hP o ho2]
      congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho2]
    · rw [ite_eq_right ho2]; congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show L.length ≤ o by omega)]
  have hK := hF.2.2.2.2.1
  by_cases d5 : r.d = 5
  · simp only [d5, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, dest, Nat.reduceEqDiff]
    have hnpw' : W.npw ≤ W.K.length := hnpw
    by_cases ho1 : o < W.npw
    · rw [ite_eq_left ho1, bget_u _ (by omega), hK o (by omega)]
      have : o < W.K.length := by omega
      congr 1; simp [List.getD_eq_getElem?_getD, ho1, List.getElem?_eq_getElem this]
    · rw [ite_eq_right ho1]
      congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_take, ho1]
  by_cases d6 : r.d = 6
  · simp only [d6, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, dest, Nat.reduceEqDiff]
    have hab := hr.2.2.2 d6
    have hnsK : W.ns = W.K.length := rfl
    by_cases ho1 : o < r.b
    · have hin : r.a + o < W.K.length := by omega
      have hk2 : W.K.getD (r.a + o) 0 ≤ 2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]; exact hB.2.2.1 _ (List.getElem_mem _)
      have hget : (ro3 ((W.K.drop r.a).take r.b)).getD o 4 = if W.K.getD (r.a + o) 0 = 2 then 3 else W.K.getD (r.a + o) 0 := by
        simp [ro3, List.getD_eq_getElem?_getD, ho1, List.getElem?_eq_getElem hin]
      rw [ite_eq_left ho1, bget_u _ (by omega), hK (r.a + o) (by omega), hget]
      generalize W.K.getD (r.a + o) 0 = k at *
      rw [u_beq (by omega) (by omega)]
      by_cases k2 : k = 2 <;> simp [k2] <;> rfl
    · rw [ite_eq_right ho1]
      congr 1; simp [ro3, List.getD_eq_getElem?_getD, List.getElem?_take, ho1]
  have d4 : r.d = 4 := by have := hr.1; omega
  simp only [d4, decide_false, Bool.false_eq_true, ite_false, ite_true, dest, Nat.reduceEqDiff]
  have hnsK : W.ns = W.K.length := rfl
  have hlen : (stD W.K W.npw).length = W.npw - 1 := by simp [stD]; omega
  by_cases ho1 : o + 1 < W.npw
  · rw [ite_eq_left ho1, bget_u _ (by omega), hK (o + 1) (by omega)]
    have hk2 : W.K.getD (o + 1) 0 ≤ 2 := by
      have : o + 1 < W.K.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact hB.2.2.1 _ (List.getElem_mem _)
    have hget : (stD W.K W.npw).getD o 4 = if W.K.getD (o + 1) 0 = 2 then 3 else W.K.getD (o + 1) 0 := by
      have : o + 1 < W.K.length := by omega
      simp [stD, List.getD_eq_getElem?_getD, show o < W.npw - 1 by omega,
        List.getElem?_eq_getElem this]
    rw [hget]
    generalize W.K.getD (o + 1) 0 = k at *
    rw [u_beq (by omega) (by omega)]
    by_cases k2 : k = 2 <;> simp [k2] <;> rfl
  · rw [ite_eq_right ho1]
    congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (stD W.K W.npw).length ≤ o by omega)]

theorem err_set1 {s : Buf} (h : 2 ≤ s.length) : bget (bset s 1 1) 1 = 1 := by
  simp only [bget, bset]; rw [show (1 : UInt64).toNat = 1 from rfl, BufL.getD_set]; simp; omega

theorem err_o5 {s : Buf} (h : 6 ≤ s.length) : bget (o5 s) 1 = 1 := by
  unfold o5; simp only [bget, bset]
  rw [show (1 : UInt64).toNat = 1 from rfl, show (5 : UInt64).toNat = 5 from rfl, BufL.getD_set, BufL.getD_set]; simp; omega

theorem o12_eq {W : WCx} {s f : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hB : Bnd W A) {e d : Nat}
    (he : e < 2 ^ 30) (hd : d < 2 ^ 30) : o12 s f (u e) (u d) = u (if ok1 A.F e d then 1 else 0) := by
  unfold o12 ok1
  simp only [lit]
  simp (disch := omega) only [u_lt', u_beq, u_and3, u_shr2, OwnP.u_sub]
  by_cases e4 : e < 4
  · simp only [e4, ite_true]
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with h | h | h | h <;> subst h <;>
      by_cases d4 : d < 4 <;> by_cases d1 : d = 1 <;> by_cases d2 : d = 2 <;> simp [d4, d1, d2]
  · simp only [e4, ite_false]
    have q1 : 1 ≤ e / 4 := by omega
    rw [o7_dead hS hF hB (q := e / 4 - 1) (by omega)]
    by_cases k0 : e % 4 = 0
    · simp [k0]; by_cases d4 : d < 4 <;> simp [d4]
    by_cases k1 : e % 4 = 1
    · simp [k1]
      by_cases d1 : d = 1 <;> by_cases d2 : d = 2 <;> by_cases dd : dead A.F (e / 4 - 1) <;> simp [d1, d2, dd] <;> omega
    by_cases k2 : e % 4 = 2
    · simp [k2]; by_cases d2 : d = 2 <;> by_cases d3 : d = 3 <;> simp [d2, d3] <;> omega
    · simp [k0, k1, k2]

theorem o53_eq {W : WCx} {s f : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hB : Bnd W A) {Φ0 : List Fr} {r : Fr} (hΦ : A.Φ = Φ0 ++ [r]) {e o : Nat}
    (he : e < 2 ^ 30) (hd : dest (dsOf W r) o < 2 ^ 30) :
    o53 s f (u e) (u (dest (dsOf W r) o)) = u (if (ok1 A.F e (dest (dsOf W r) o) && wOk (dsOf W r) e o) = true then 1 else 0) := by
  have h3 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 3) (by omega)
  have hr := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp) 3 (by omega)
  simp only [Fr.fld] at h3 hr
  have hn : (dsOf W r).isNone = decide (r.d = 0) := by
    unfold dsOf; by_cases h0 : r.d = 0
    · simp [h0]
    · simp only [h0, ite_false]; repeat' split
      all_goals rfl
  unfold o53 wOk; rw [o12_eq hS hF hB he hd]; simp only [lit]; rw [h3, hn]
  simp (disch := omega) only [u_beq, u_and3]
  by_cases d1 : dest (dsOf W r) o = 1
  · by_cases k0 : e % 4 = 0
    · by_cases r0 : r.d = 0
      · have : ok1 A.F e 1 = true := by
          unfold ok1; by_cases e4 : e < 4
          · have : e = 0 := by omega
            subst this; rfl
          · simp [e4, k0]
        simp [d1, k0, r0, this]
      · simp [d1, k0, r0]
    · simp [d1, k0]
  · simp [d1]

/- [OwnP3] the inner loops of the walk in mode 0, each = an `OwnSpec` function or an error. -/
theorem es_get {v : Buf} {A : AS} (hV : RV v A) {q : Nat} (hq : q < A.es.length) (hq' : q < 2 ^ 64) :
    bget v (u q) = u (A.es.getD q 0) := by rw [bget_u v hq']; exact hV.2.2 q hq

theorem es_lt {W : WCx} {A : AS} (hB : Bnd W A) {q : Nat} : A.es.getD q 0 < 2 ^ 30 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : A.es[q]? with
  | none => simp
  | some e => simp; exact hB.2.2.2.2.2.2.2.2.1 e (List.mem_of_getElem? h)

theorem drop_cons {l : List Nat} {q : Nat} (h : q < l.length) : l.drop q = l.getD q 0 :: l.drop (q + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem dest_le {W : WCx} {A : AS} (hT : RT W) (hB : Bnd W A) {r : Fr} (hr : r.ok W) (o : Nat) :
    dest (dsOf W r) o ≤ 4 := by
  unfold dest dsOf
  have gl : ∀ (l : List Nat), (∀ k ∈ l, k ≤ 4) → l.getD o 4 ≤ 4 := by
    intro l hl; rw [List.getD_eq_getElem?_getD]; cases h : l[o]? with
    | none => simp
    | some e => simpa using hl e (List.mem_of_getElem? h)
  by_cases h0 : r.d = 0
  · simp [h0]
  by_cases h1 : r.d = 1
  · simp only [h1, ite_true]; exact gl _ (by simp)
  by_cases h2 : r.d = 2
  · simp only [h2, ite_true]
    exact gl _ (by intro k hk; unfold dsP at hk; split at hk <;> simp at hk <;> omega)
  by_cases h3 : r.d = 3
  · simp only [h3, ite_true]
    obtain ⟨-, -, -, -, -, -, -, -, -, hk, -⟩ := hT.2.2.2 r.a (hr.2.2.1 h3)
    exact gl _ (fun k h => by have := hk k h; omega)
  by_cases h4 : r.d = 4
  · simp only [h4, ite_true]
    exact gl _ (by
      intro k hk; unfold stD at hk; rw [List.mem_map] at hk; obtain ⟨a, ha, rfl⟩ := hk
      have := hB.2.2.1 a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      split <;> omega)
  by_cases h5 : r.d = 5
  · simp only [h5, ite_true]
    exact gl _ (fun k hk => by have := hB.2.2.1 k (List.mem_of_mem_take hk); omega)
  · simp only [h0, h1, h2, h3, h4, h5, ite_false]
    exact gl _ (by
      intro k hk; unfold ro3 at hk; rw [List.mem_map] at hk; obtain ⟨a, ha, rfl⟩ := hk
      have := hB.2.2.1 a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      split <;> omega)

/-- `o14` = `okAll` on the entries from q, or an error -/
theorem o14_ok {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) : ∀ (n q : Nat), r.vb ≤ q → q ≤ A.es.length →
    (o14 n s f v W.t (u q) (u A.es.length) = (s, f) ∧ okAll (dsOf W r) A.F (q - r.vb) (A.es.drop q) = true) ∨
    bget (o14 n s f v W.t (u q) (u A.es.length)).1 1 = 1 := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  have hl := hS.1
  intro n
  induction n with
  | zero => intro q _ _; right; simp only [o14]; exact err_o5 (by omega)
  | succ n ih =>
    intro q hq1 hq2
    have hes := hB.2.2.2.2.2.2.2.1
    have h4 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 4) (by omega)
    have h8 := (regs hS).2.2.2.2.2.2.2.1
    simp only [Fr.fld] at h4
    have hsm := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
    have hvb := hsm 4 (by omega); simp only [Fr.fld] at hvb
    rw [o14]; simp only [lit] at h8 ⊢
    by_cases hqb : q < A.es.length
    · simp only [u_lt' (show q < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), hqb, ite_true]
      simp only [h4, h8, OwnP.u_sub hq1 (by omega), es_get hV hqb (by omega), o9_eq hS hF hT hB hΦ hr (o := q - r.vb) (by omega),
        beq_self_eq_true, ite_true]
      have hd : dest (dsOf W r) (q - r.vb) < 2 ^ 30 := by have := dest_le hT hB hr (q - r.vb); omega
      rw [o53_eq hS hF hB hΦ (es_lt hB) hd, drop_cons hqb]
      simp only [okAll]
      by_cases hok : (ok1 A.F (A.es.getD q 0) (dest (dsOf W r) (q - r.vb)) && wOk (dsOf W r) (A.es.getD q 0) (q - r.vb)) = true
      · simp only [hok, ite_true, Bool.true_and, u_add]
        rcases ih (q + 1) (by omega) (by omega) with h | h
        · left; rw [h.1]; refine ⟨rfl, ?_⟩; rw [show q - r.vb + 1 = q + 1 - r.vb by omega]; exact h.2
        · right; exact h
      · simp only [hok, Bool.false_eq_true, ite_false]; right
        rw [show (u 0 == u 1) = false by decide]; simp only [Bool.false_eq_true, ite_false]
        rw [← lit 1]; exact err_set1 (by omega)
    · have : q = A.es.length := by omega
      subst this
      left; simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), Nat.lt_irrefl,
        ite_false, List.drop_length, okAll, and_self]

/-! ## state updates used by the loops -/
theorem rs_congr {W : WCx} {s : Buf} {A A' : AS} (h : RS W s A) (hi : A'.i = A.i) (hΦ : A'.Φ = A.Φ)
    (he : A'.es.length = A.es.length) (hsn : A'.sn.length = A.sn.length) (hph : A'.ph = A.ph) : RS W s A' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have : regL W A' = regL W A := by simp [regL, hi, hΦ, he, hsn, hph]
  exact ⟨by rw [hΦ]; exact h1, h2, by rw [this]; exact h3, by rw [hΦ]; exact h4⟩

theorem rv_set {v : Buf} {A : AS} (hV : RV v A) {q : Nat} (hq : q < A.es.length) {w : Nat} :
    RV (bset v (u q) (u w)) { A with es := A.es.set q w } := by
  obtain ⟨h1, h2, h3⟩ := hV
  rw [bset_u v (by omega)]
  refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
  simp only [List.length_set] at hj
  rw [BufL.getD_set]
  by_cases hjq : q = j
  · subst hjq; simp only [show q < v.length by omega, and_self, ite_true, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self hq]; rfl
  · simp only [hjq, false_and, ite_false]; rw [h3 j hj]
    simp [List.getD_eq_getElem?_getD, hjq]

theorem rf_dead {W : WCx} {f : Buf} {A : AS} (hF : RF W f A) (hns : W.ns < 2 ^ 20) {x : Nat} (hx : x < W.ns) :
    RF W (bset f (u (W.ns + x)) (u 1)) { A with F := A.F.set x true } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  rw [bset_u f (by omega)]
  refine ⟨by simp [h1], h2, by simp; exact h3, by simp; exact h4, fun q hq => ?_, fun q hq => ?_, fun j hj q hq => ?_⟩
  · rw [BufL.getD_set, ite_eq_right (by omega)]; exact h5 q hq
  · rw [BufL.getD_set]
    by_cases hqx : x = q
    · subst hqx; simp [show W.ns + x < f.length by omega, List.getD_eq_getElem?_getD, show x < A.F.length by omega, b2n]
    · rw [ite_eq_right (by omega), h6 q hq]; simp [List.getD_eq_getElem?_getD, hqx]
  · rw [BufL.getD_set, ite_eq_right (by omega)]; exact h7 j hj q hq

theorem set_drop (l : List Nat) (q w : Nat) : (l.set q w).drop (q + 1) = l.drop (q + 1) := by
  apply List.ext_getElem?; intro j; simp [List.getElem?_set]; omega

theorem set_take {l : List Nat} {q : Nat} (h : q < l.length) (w : Nat) : (l.set q w).take (q + 1) = l.take q ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), List.take_set_of_le (by omega)]; rfl

theorem take_succ' {l : List Nat} {q : Nat} (h : q < l.length) : l.take (q + 1) = l.take q ++ [l.getD q 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem bnd_es_set {W : WCx} {A : AS} (hB : Bnd W A) {q w : Nat} (hw : w < 2 ^ 30) :
    Bnd W { A with es := A.es.set q w } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  refine ⟨b1, b2, b3, b4, b5, b6, b7, by simpa using b8, fun e he => ?_, b10, b11⟩
  rcases List.mem_or_eq_of_mem_set he with h | h
  · exact b9 e h
  · omega

/-- `o15` = `trK` (`tr` for r = 0, `trR` for r = 2) on the entries from q (in place), or an error -/
theorem o15_ok {W : WCx} {s : Buf} {r : Nat} (r02 : r = 0 ∨ r = 2) : ∀ (n : Nat) (A : AS) (f v : Buf) (q : Nat), RS W s A → RF W f A → RV v A →
    Bnd W A → q ≤ A.es.length →
    (∃ F' ks f' v', trK r A.F (A.es.drop q) = some (F', ks) ∧ o15 n s f v (u q) (u A.es.length) (u r) = (s, (f', v')) ∧
      RF W f' { A with F := F' } ∧ RV v' { A with es := A.es.take q ++ ks }) ∨
    bget (o15 n s f v (u q) (u A.es.length) (u r)).1 1 = 1 := by
  intro n
  induction n with
  | zero => intro A f v q hS _ _ _ _; right; simp only [o15]; exact err_o5 (by have := hS.1; omega)
  | succ n ih =>
    intro A f v q hS hF hV hB hq
    have hl := hS.1
    have hes := hB.2.2.2.2.2.2.2.1
    have hns := hB.1
    have h8 := (regs hS).2.2.2.2.2.2.2.1
    have h6 := (regs hS).2.2.2.2.2.1
    have h2 := (regs hS).2.2.1
    rw [o15]; simp only [lit] at h8 h6 h2 ⊢
    by_cases hqb : q < A.es.length
    rotate_left
    · have : q = A.es.length := by omega
      subst this
      left; refine ⟨A.F, [], f, v, by simp [trK], ?_, by exact hF, by simpa using hV⟩
      simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show q < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), hqb, ite_true]
    have he := es_lt hB (q := q)
    generalize hE : A.es.getD q 0 = e at he
    simp only [es_get hV hqb (by omega), hE, h8, h6, h2]
    simp (disch := omega) only [u_lt', u_and3, u_shr2, u_beq, u_add]
    rw [drop_cons hqb, hE]
    by_cases e4 : e < 4
    · simp only [e4, ite_true, trK, decide_true]
      by_cases e2 : e < 2
      · simp only [e2, ite_true, show e ≤ 1 ∨ e = r by omega]
        rcases ih A f v (q + 1) hS hF hV hB (by omega) with ⟨F', ks, f', v', h1, h2', h3, h4⟩ | h
        · left; refine ⟨F', e :: ks, f', v', by simp [h1], h2', h3, ?_⟩
          rw [take_succ' hqb, hE] at h4; simpa using h4
        · right; exact h
      · simp only [e2, ite_false]
        by_cases er : e = r
        · simp only [er, decide_true, ite_true, or_true]
          rcases ih A f v (q + 1) hS hF hV hB (by omega) with ⟨F', ks, f', v', h1, h2', h3, h4⟩ | h
          · left; refine ⟨F', e :: ks, f', v', by simp [h1, er], h2', h3, ?_⟩
            rw [take_succ' hqb, hE] at h4; simpa using h4
          · right; exact h
        · simp only [er, decide_false, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
    simp only [e4, ite_false]
    simp (disch := omega) only [OwnP.u_sub, u_add]
    have hq64 : q < 2 ^ 64 := by omega
    by_cases k0 : e % 4 = 0
    · simp only [k0, decide_true, ite_true]
      have := ih { A with es := A.es.set q 0 } f (bset v (u q) (u 0)) (q + 1)
        (rs_congr hS rfl rfl (by simp) rfl rfl) hF (rv_set hV hqb) (bnd_es_set hB (by omega)) (by simp; omega)
      simp only [List.length_set, set_drop] at this
      rcases this with ⟨F', ks, f', v', h1, h2', h3, h4⟩ | h
      · left; refine ⟨F', 0 :: ks, f', v', by simp [trK, e4, k0, h1], h2', h3, ?_⟩
        rw [set_take hqb] at h4; simpa using h4
      · right; exact h
    by_cases k1 : e % 4 = 1
    · simp only [k1, decide_true, ite_true]
      have hx : e / 4 - 1 < 2 ^ 40 := by omega
      rw [o7_dead hS hF hB hx]
      by_cases hd : dead A.F (e / 4 - 1) = true
      · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]
        right; rw [ite_eq_right (by decide)]; rw [← lit 1]; exact err_set1 (by omega)
      · simp only [hd, Bool.not_false, ite_true]
        have hxn : e / 4 - 1 < W.ns := by
          rcases Nat.lt_or_ge (e / 4 - 1) W.ns with hc | hc
          · exact hc
          · exfalso; apply hd; unfold dead; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hF.1]; omega)]; rfl
        have := ih { A with F := A.F.set (e / 4 - 1) true, es := A.es.set q 1 } (bset f (u (W.ns + (e / 4 - 1))) (u 1))
          (bset v (u q) (u 1)) (q + 1) (rs_congr hS rfl rfl (by simp) rfl rfl) (rf_dead hF hns hxn) (rv_set hV hqb)
          (bnd_es_set hB (by omega)) (by simp; omega)
        simp only [List.length_set, set_drop] at this
        rcases this with ⟨F', ks, f', v', h1, h2', h3, h4⟩ | h
        · left; refine ⟨F', 1 :: ks, f', v', ?_, h2', h3, ?_⟩
          · simp [trK, e4, k1, consume1, show dead A.F (e / 4 - 1) = false by simpa using hd, h1]
          · rw [set_take hqb] at h4; simp at h4; exact h4
        · right; exact h
    · simp only [k0, k1, decide_false, Bool.false_eq_true, ite_false]
      rw [ite_eq_left (by decide)]
      by_cases kr : e % 4 = r
      · simp only [kr, decide_true, ite_true]
        have := ih { A with es := A.es.set q 2 } f (bset v (u q) (u 2)) (q + 1)
          (rs_congr hS rfl rfl (by simp) rfl rfl) hF (rv_set hV hqb) (bnd_es_set hB (by omega)) (by simp; omega)
        simp only [List.length_set, set_drop] at this
        rcases this with ⟨F', ks, f', v', h1, h2', h3, h4⟩ | h
        · left; refine ⟨F', 2 :: ks, f', v', ?_, h2', h3, ?_⟩
          · rw [trK, ite_eq_right e4, ite_eq_right k0, ite_eq_right k1, ite_eq_left kr, h1]; rfl
          · rw [set_take hqb] at h4; simpa using h4
        · right; exact h
      · simp only [kr, decide_false, Bool.false_eq_true, ite_false]
        right; rw [← lit 1]; exact err_set1 (by omega)

/- [OwnP4] the end-of-list passes `o17` (= `OwnSpec.finC`), `o18` (= `finB`), `o19` (= `low`). -/
theorem own_iff (e : Nat) : own e = (decide (4 ≤ e) && decide (e % 4 = 1)) := by
  unfold own; by_cases h : 4 ≤ e <;> by_cases h2 : e % 4 = 1 <;> simp [h, h2]

/-- `o17` = `finC`, or an error -/
theorem o17_ok {W : WCx} {s v : Buf} {Φ0 : List Fr} {r : Fr} (hr : r.ok W) : ∀ (n : Nat) (A : AS) (f : Buf) (q : Nat),
    A.Φ = Φ0 ++ [r] → RS W s A → RF W f A → RV v A → RT W → Bnd W A → r.vb ≤ q → q ≤ A.es.length →
    (∃ F' f', finC (dsOf W r) A.F (q - r.vb) (A.es.drop q) = some F' ∧
      o17 n s f v W.t (u q) (u A.es.length) = (s, f') ∧ RF W f' { A with F := F' }) ∨
    bget (o17 n s f v W.t (u q) (u A.es.length)).1 1 = 1 := by
  intro n
  induction n with
  | zero => intro A f q _ hS _ _ _ _ _ _; right; simp only [o17]; exact err_o5 (by have := hS.1; omega)
  | succ n ih =>
    intro A f q hΦ hS hF hV hT hB hq1 hq
    have hl := hS.1
    have hes := hB.2.2.2.2.2.2.2.1
    have hns := hB.1
    have h6 := (regs hS).2.2.2.2.2.1
    have h4 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 4) (by omega)
    simp only [Fr.fld] at h4
    have hsm := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
    have hvb := hsm 4 (by omega); simp only [Fr.fld] at hvb
    rw [o17]; simp only [lit] at h6 h4 ⊢
    by_cases hqb : q < A.es.length
    rotate_left
    · have : q = A.es.length := by omega
      subst this
      left; refine ⟨A.F, f, by simp [finC], ?_, by exact hF⟩
      simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show q < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), hqb, ite_true]
    have he := es_lt hB (q := q)
    generalize hE : A.es.getD q 0 = e at he
    simp only [es_get hV hqb (by omega), hE, h6, h4, OwnP.u_sub hq1 (by omega),
      o9_eq hS hF hT hB hΦ hr (o := q - r.vb) (by omega)]
    have hd := dest_le hT hB hr (q - r.vb)
    simp (disch := omega) only [u_lt', u_and3, u_shr2, u_beq, u_add]
    rw [drop_cons hqb, hE]
    have hrest : ∀ F', finC (dsOf W r) F' (q - r.vb + 1) (A.es.drop (q + 1)) =
        finC (dsOf W r) F' (q + 1 - r.vb) (A.es.drop (q + 1)) := fun F' => by rw [show q - r.vb + 1 = q + 1 - r.vb by omega]
    have skip : ¬ (own e && dest (dsOf W r) (q - r.vb) == 1) = true →
        ((∃ F' f', finC (dsOf W r) A.F (q - r.vb) (e :: A.es.drop (q + 1)) = some F' ∧
          o17 n s f v W.t (u (q + 1)) (u A.es.length) = (s, f') ∧ RF W f' { A with F := F' }) ∨
        bget (o17 n s f v W.t (u (q + 1)) (u A.es.length)).1 1 = 1) := by
      intro hn
      rcases ih A f (q + 1) hΦ hS hF hV hT hB (by omega) (by omega) with ⟨F', f', h1, h2, h3⟩ | h
      · left; refine ⟨F', f', ?_, h2, h3⟩; simp only [finC, hn, ite_false, Bool.false_eq_true]; rw [hrest]; exact h1
      · right; exact h
    by_cases e4 : e < 4
    · simp only [e4, ite_true]; exact skip (by simp [own_iff]; omega)
    simp only [e4, ite_false]
    simp (disch := omega) only [OwnP.u_sub]
    by_cases k1 : e % 4 = 1
    rotate_left
    · simp only [k1, decide_false, Bool.false_eq_true, ite_false]; exact skip (by simp [own_iff, k1])
    simp only [k1, decide_true, ite_true]
    by_cases d1 : dest (dsOf W r) (q - r.vb) = 1
    rotate_left
    · simp only [d1, decide_false, Bool.false_eq_true, ite_false]; exact skip (by simp [own_iff, d1])
    simp only [d1, decide_true, ite_true]
    rw [o7_dead hS hF hB (by omega)]
    by_cases hd' : dead A.F (e / 4 - 1) = true
    · simp only [hd', Bool.not_true, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
    simp only [hd', Bool.not_false, ite_true, u_add]
    have hxn : e / 4 - 1 < W.ns := by
      rcases Nat.lt_or_ge (e / 4 - 1) W.ns with hc | hc
      · exact hc
      · exfalso; apply hd'; unfold dead; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hF.1]; omega)]; rfl
    have := ih { A with F := A.F.set (e / 4 - 1) true } (bset f (u (W.ns + (e / 4 - 1))) (u 1)) (q + 1) hΦ
      (rs_congr hS rfl rfl rfl rfl rfl) (rf_dead hF hns hxn) hV hT hB (by omega) (by dsimp only; omega)
    dsimp only at this
    rcases this with ⟨F', f', h1, h2, h3⟩ | h
    · left; refine ⟨F', f', ?_, h2, h3⟩
      simp only [finC, own_iff, d1, k1, show 4 ≤ e by omega, decide_true, Bool.and_true, beq_self_eq_true, ite_true,
        consume1, show dead A.F (e / 4 - 1) = false by simpa using hd', Bool.false_eq_true, ite_false, Option.bind_some]
      rw [hrest]; exact h1
    · right; exact h

/-- `o18` = `finB`, or an error -/
theorem o18_ok {W : WCx} {s f v : Buf} {A : AS} {Φ0 : List Fr} {r : Fr} (hr : r.ok W) (hΦ : A.Φ = Φ0 ++ [r])
    (hS : RS W s A) (hF : RF W f A) (hV : RV v A) (hT : RT W) (hB : Bnd W A) : ∀ (n q : Nat), r.vb ≤ q → q ≤ A.es.length →
    (o18 n s f v W.t (u q) (u A.es.length) = s ∧ finB (dsOf W r) A.F (q - r.vb) (A.es.drop q) = true) ∨
    bget (o18 n s f v W.t (u q) (u A.es.length)) 1 = 1 := by
  have hl := hS.1
  have hes := hB.2.2.2.2.2.2.2.1
  have hns := hB.1
  have h4 := o1_eq hS hΦ hB.2.2.2.2.2.1 (k := 4) (by omega)
  simp only [Fr.fld] at h4
  have hsm := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
  have hvb := hsm 4 (by omega); simp only [Fr.fld] at hvb
  intro n
  induction n with
  | zero => intro q _ _; right; simp only [o18]; exact err_o5 (by omega)
  | succ n ih =>
    intro q hq1 hq
    rw [o18]; simp only [lit] at h4 ⊢
    by_cases hqb : q < A.es.length
    rotate_left
    · have : q = A.es.length := by omega
      subst this
      left; refine ⟨?_, by simp [finB]⟩
      simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show q < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), hqb, ite_true]
    have he := es_lt hB (q := q)
    generalize hE : A.es.getD q 0 = e at he
    simp only [es_get hV hqb (by omega), hE, h4, OwnP.u_sub hq1 (by omega), o9_eq hS hF hT hB hΦ hr (o := q - r.vb) (by omega)]
    have hd := dest_le hT hB hr (q - r.vb)
    simp (disch := omega) only [u_lt', u_and3, u_shr2, u_beq, u_add]
    rw [drop_cons hqb, hE]
    have hrest : finB (dsOf W r) A.F (q - r.vb + 1) (A.es.drop (q + 1)) =
        finB (dsOf W r) A.F (q + 1 - r.vb) (A.es.drop (q + 1)) := by rw [show q - r.vb + 1 = q + 1 - r.vb by omega]
    have skip : (!(own e && dest (dsOf W r) (q - r.vb) == 2) || !dead A.F (e / 4 - 1)) = true →
        ((o18 n s f v W.t (u (q + 1)) (u A.es.length) = s ∧ finB (dsOf W r) A.F (q - r.vb) (e :: A.es.drop (q + 1)) = true) ∨
        bget (o18 n s f v W.t (u (q + 1)) (u A.es.length)) 1 = 1) := by
      intro hn
      rcases ih (q + 1) (by omega) (by omega) with ⟨h1, h2⟩ | h
      · left; refine ⟨h1, ?_⟩; simp only [finB, hn, Bool.true_and]; rw [hrest]; exact h2
      · right; exact h
    by_cases e4 : e < 4
    · simp only [e4, ite_true]; exact skip (by simp [own_iff]; omega)
    simp only [e4, ite_false]
    simp (disch := omega) only [OwnP.u_sub]
    by_cases k1 : e % 4 = 1
    rotate_left
    · simp only [k1, decide_false, Bool.false_eq_true, ite_false]; exact skip (by simp [own_iff, k1])
    simp only [k1, decide_true, ite_true]
    by_cases d2 : dest (dsOf W r) (q - r.vb) = 2
    rotate_left
    · simp only [d2, decide_false, Bool.false_eq_true, ite_false]; exact skip (by simp [own_iff, d2])
    simp only [d2, decide_true, ite_true]
    rw [o7_dead hS hF hB (by omega)]
    by_cases hd' : dead A.F (e / 4 - 1) = true
    · simp only [hd', Bool.not_true, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
    · simp only [hd', Bool.not_false, ite_true]; exact skip (by simp [hd'])

/-- the kinds of entries, a read-only LOCAL word included -/
def low (es : List Nat) : List Nat := es.map (· % 4)

/-- `o19` = `low` from q (in place) -/
theorem o19_ok {W : WCx} : ∀ (n : Nat) (A : AS) (v : Buf) (q : Nat), RV v A → Bnd W A → q ≤ A.es.length →
    A.es.length - q ≤ n → RV (o19 n v (u q) (u A.es.length)) { A with es := A.es.take q ++ low (A.es.drop q) } := by
  intro n
  induction n with
  | zero =>
    intro A v q hV _ hq hn
    have : q = A.es.length := by omega
    subst this; simp only [o19, List.drop_length, List.take_length, low, List.map_nil, List.append_nil]; exact hV
  | succ n ih =>
    intro A v q hV hB hq hn
    have hes := hB.2.2.2.2.2.2.2.1
    rw [o19]; simp only [lit]
    by_cases hqb : q < A.es.length
    rotate_left
    · have : q = A.es.length := by omega
      subst this
      simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false,
        List.drop_length, List.take_length, low, List.map_nil, List.append_nil]; exact hV
    simp only [u_lt' (show q < 2 ^ 64 by omega) (show A.es.length < 2 ^ 64 by omega), hqb, ite_true]
    have he := es_lt hB (q := q)
    have hst : low (A.es.drop q) = A.es.getD q 0 % 4 :: low (A.es.drop (q + 1)) := by rw [drop_cons hqb]; rfl
    generalize hE : A.es.getD q 0 = e at he hst
    simp only [es_get hV hqb (by omega), hE, u_add]
    simp (disch := omega) only [u_and3]
    have := ih { A with es := A.es.set q (e % 4) } (bset v (u q) (u (e % 4))) (q + 1) (rv_set hV hqb) (bnd_es_set hB (by omega))
      (by simp; omega) (by simp; omega)
    simp only [List.length_set, set_drop, set_take hqb, List.append_assoc] at this
    rw [hst]; exact this

theorem o11_eq {p : Nat} (hp : p < 14) : o11 (u p) = u (dsP p).length := by
  unfold o11; simp only [lit]
  have e : ∀ k : Nat, k < 11 → (u p == u k) = decide (p = k) := fun k hk => u_beq (by omega) (by omega)
  have l11 : (u p < u 11) = (p < 11) := propext (u_lt (by omega) (by omega))
  have l14 : (u p < u 14) = (p < 14) := propext (u_lt (by omega) (by omega))
  simp only [e 2 (by omega), e 4 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega), e 9 (by omega), e 10 (by omega), l11, l14]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [dsP]

/-- an error stays an error through `o18` -/
theorem o18_err (f v t : Buf) : ∀ (n : Nat) (s : Buf) (q b : UInt64), 6 ≤ s.length → bget s 1 = 1 →
    bget (o18 n s f v t q b) 1 = 1 := by
  intro n; induction n with
  | zero => intro s q b hl _; simp only [o18]; exact err_o5 hl
  | succ n ih =>
    intro s q b hl he
    rw [o18]; split
    · dsimp only; split
      · exact ih _ _ _ hl he
      · split
        · split
          · split
            · exact ih _ _ _ hl he
            · exact err_set1 (by omega)
          · exact ih _ _ _ hl he
        · exact ih _ _ _ hl he
    · exact he

theorem o17_len (v t : Buf) : ∀ (n : Nat) (s f : Buf) (q b : UInt64), (o17 n s f v t q b).1.length = s.length := by
  intro n; induction n with
  | zero => intro s f q b; simp [o17, o5, bset]
  | succ n ih =>
    intro s f q b
    rw [o17]; split
    · dsimp only; split
      · exact ih _ _ _ _
      · split
        · split
          · split
            · exact ih _ _ _ _
            · simp [bset]
          · exact ih _ _ _ _
        · exact ih _ _ _ _
    · rfl

/-- `o29` = `fin` (without the strip), or an error -/
theorem o29_ok {W : WCx} {s f v : Buf} {A : AS} {Φ0 : List Fr} {r : Fr} (hr : r.ok W) (hΦ : A.Φ = Φ0 ++ [r])
    (hS : RS W s A) (hF : RF W f A) (hV : RV v A) (hT : RT W) (hB : Bnd W A) (hvb : r.vb ≤ A.es.length) :
    (∃ F2 f', fin (dsOf W r) A.F (A.es.drop r.vb) = some (F2, strip (A.es.drop r.vb)) ∧ o29 s f v W.t = (s, f') ∧
      RF W f' { A with F := F2 }) ∨ bget (o29 s f v W.t).1 1 = 1 := by
  have hl := hS.1
  have hes := hB.2.2.2.2.2.2.2.1
  have hb := hB.2.2.2.2.2.1
  have h3 := o1_eq hS hΦ hb (k := 3) (by omega)
  have h4 := o1_eq hS hΦ hb (k := 4) (by omega)
  have h6 := o1_eq hS hΦ hb (k := 6) (by omega)
  have hb7 := o1_eq hS hΦ hb (k := 7) (by omega)
  have h7 := (regs hS).2.2.2.2.2.2.1
  have h8 := (regs hS).2.2.2.2.2.2.2.1
  have h2 := (regs hS).2.2.1
  simp only [Fr.fld] at h3 h4 h6 hb7
  have hsm := hB.2.2.2.2.2.2.2.2.2.1 r (by rw [hΦ]; simp)
  have hd := hsm 3 (by omega); have ha6 := hsm 6 (by omega); simp only [Fr.fld] at hd ha6
  -- the two passes
  have pass : (∃ F2 f', finC (dsOf W r) A.F 0 (A.es.drop r.vb) = some F2 ∧ finB (dsOf W r) F2 0 (A.es.drop r.vb) = true ∧
      (let (s1, f1) := o17 16777216 s f v W.t (u r.vb) (u A.es.length); (o18 16777216 s1 f1 v W.t (u r.vb) (u A.es.length), f1))
        = (s, f') ∧ RF W f' { A with F := F2 }) ∨
      bget (let (s1, f1) := o17 16777216 s f v W.t (u r.vb) (u A.es.length);
        (o18 16777216 s1 f1 v W.t (u r.vb) (u A.es.length), f1)).1 1 = 1 := by
    rcases o17_ok hr 16777216 A f r.vb hΦ hS hF hV hT hB (Nat.le_refl _) hvb with ⟨F2, f1, h1, h2', h3'⟩ | h
    · rw [h2']; simp only [Nat.sub_self] at h1
      have hS1 : RS W s { A with F := F2 } := rs_congr hS rfl rfl rfl rfl rfl
      rcases o18_ok (A := { A with F := F2 }) hr hΦ hS1 h3' hV hT hB 16777216 r.vb (Nat.le_refl _) hvb with ⟨h4', h5⟩ | h
      · left; exact ⟨F2, f1, h1, by simpa using h5, by simp only [h4'], h3'⟩
      · right; simpa using h
    · right
      have hlz := o17_len v W.t 16777216 s f (u r.vb) (u A.es.length)
      revert h hlz; generalize o17 16777216 s f v W.t (u r.vb) (u A.es.length) = z; intro h hlz
      obtain ⟨s1, f1⟩ := z
      exact o18_err f1 v W.t _ s1 _ _ (by simp at hlz; omega) h
  have finEq : ∀ F2, finC (dsOf W r) A.F 0 (A.es.drop r.vb) = some F2 → finB (dsOf W r) F2 0 (A.es.drop r.vb) = true →
      (∀ l, dsOf W r = some l → (A.es.drop r.vb).length = l.length) →
      fin (dsOf W r) A.F (A.es.drop r.vb) = some (F2, strip (A.es.drop r.vb)) := by
    intro F2 h1 h2 h3; unfold fin
    revert h1 h2 h3; cases dsOf W r with
    | none => intro h1 h2 _; simp [h1, h2]
    | some l => intro h1 h2 h3; simp [h1, h2, h3 l rfl]
  have usePass : (∀ l, dsOf W r = some l → (A.es.drop r.vb).length = l.length) →
      ((∃ F2 f', fin (dsOf W r) A.F (A.es.drop r.vb) = some (F2, strip (A.es.drop r.vb)) ∧
        (let (s1, f1) := o17 16777216 s f v W.t (u r.vb) (u A.es.length);
          (o18 16777216 s1 f1 v W.t (u r.vb) (u A.es.length), f1)) = (s, f') ∧ RF W f' { A with F := F2 }) ∨
       bget (let (s1, f1) := o17 16777216 s f v W.t (u r.vb) (u A.es.length);
          (o18 16777216 s1 f1 v W.t (u r.vb) (u A.es.length), f1)).1 1 = 1) := by
    intro hc
    rcases pass with ⟨F2, f', h1, h2, h3, h4⟩ | h
    · left; exact ⟨F2, f', finEq F2 h1 h2 hc, h3, h4⟩
    · right; exact h
  unfold o29; simp only [lit] at h7 h8 h2 ⊢
  simp only [h3, h4, h6, hb7, h7, h8, h2, beq_self_eq_true, ite_true]
  have e : ∀ k : Nat, k < 10 → (u r.d == u k) = decide (r.d = k) := fun k hk => u_beq (by omega) (by omega)
  simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 5 (by omega), e 6 (by omega), OwnP.u_sub hvb (by omega)]
  have hlen : (A.es.drop r.vb).length = A.es.length - r.vb := List.length_drop
  by_cases d0 : r.d = 0
  · simp only [d0, decide_true, ite_true]; exact usePass (by simp [dsOf, d0])
  simp only [d0, decide_false, Bool.false_eq_true, ite_false]
  -- the expected count `w` = the destination list's length, as a word
  have hw : ∃ l, dsOf W r = some l ∧ l.length < 2 ^ 20 ∧
      ((if r.d = 1 then u 2 else if r.d = 2 then o11 (u r.a) else if r.d = 3 then bget W.t (bget W.t (u r.a))
        else if r.d = 5 then u W.npw else if r.d = 6 then u r.b else u W.npw - u 1) = u l.length ∨ W.npw = 0 ∧ r.d = 4 ∧ l = []) := by
    by_cases d1 : r.d = 1
    · exact ⟨[0, 0], by simp [dsOf, d1], by simp, .inl (by simp [d1])⟩
    by_cases d2 : r.d = 2
    · exact ⟨dsP r.a, by simp [dsOf, d2], by unfold dsP; split <;> simp,
        .inl (by simp [d2]; exact o11_eq (hr.2.1 d2))⟩
    by_cases d3 : r.d = 3
    · obtain ⟨a, ha, hl', hp20, -, hnp, -⟩ := hT.2.2.2 r.a (hr.2.2.1 d3)
      refine ⟨W.ps.getD r.a [], by simp [dsOf, d3], hp20, .inl ?_⟩
      simp only [d3, ite_true]
      have ht := hT.2.2.1
      rw [bget_u _ (by omega), ha, bget_u _ (by omega), hnp]
      all_goals first | rfl | omega
    by_cases d5 : r.d = 5
    · have hnpw := hB.2.1; have hns := hB.1; have hnsK : W.ns = W.K.length := rfl
      refine ⟨W.K.take W.npw, by simp [dsOf, d5], by rw [List.length_take]; omega, .inl ?_⟩
      simp only [d5, ite_true]
      simp; congr 1; omega
    by_cases d6 : r.d = 6
    · have hab := hr.2.2.2 d6; have hns := hB.1; have hnsK : W.ns = W.K.length := rfl
      have hl : (ro3 ((W.K.drop r.a).take r.b)).length = r.b := by simp [ro3]; omega
      exact ⟨ro3 ((W.K.drop r.a).take r.b), by simp [dsOf, d6], by rw [hl]; omega, .inl (by rw [hl]; simp [d6])⟩
    · have d4 : r.d = 4 := by have := hr.1; omega
      have hnpw := hB.2.1; have hns := hB.1; have hnsK : W.ns = W.K.length := rfl
      refine ⟨stD W.K W.npw, by simp [dsOf, d4], by simp [stD]; omega, ?_⟩
      simp only [d1, d2, d3, d5, d6, ite_false]
      by_cases hn0 : W.npw = 0
      · right; exact ⟨hn0, d4, by simp [stD, hn0]⟩
      · left; rw [OwnP.u_sub (by omega) (by omega)]; simp [stD]; congr 1; omega
  obtain ⟨l, hl', hl20, hw⟩ := hw
  generalize hW : (if r.d = 1 then u 2 else if r.d = 2 then o11 (u r.a) else if r.d = 3 then bget W.t (bget W.t (u r.a))
        else if r.d = 5 then u W.npw else if r.d = 6 then u r.b else u W.npw - u 1) = w at hw
  have hWgoal : (if (decide (r.d = 1)) = true then u 2 else if (decide (r.d = 2)) = true then o11 (u r.a)
      else if (decide (r.d = 3)) = true then bget W.t (bget W.t (u r.a))
      else if (decide (r.d = 5)) = true then u W.npw else if (decide (r.d = 6)) = true then u r.b else u W.npw - u 1) = w := by
    rw [← hW]; simp only [decide_eq_true_eq]
  rw [hWgoal]
  rcases hw with hw | ⟨hn0, d4, hl0⟩
  · subst hw
    rw [u_beq (by omega) (by omega)]
    by_cases hc : A.es.length - r.vb = l.length
    · simp only [hc, decide_true, ite_true]; exact usePass (by intro l' h'; rw [hl'] at h'; cases h'; rw [hlen, hc])
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
  · have d5 : ¬ r.d = 5 := by omega
    have : w = u (2 ^ 64 - 1) := by rw [← hW]; simp [d4, hn0]; decide
    subst this
    rw [u_beq (by omega) (by omega), ite_eq_right (by simp; omega)]; right; rw [← lit 1]; exact err_set1 (by omega)

/- [OwnP5] entry pushes: `o6` (one entry), `o27` (= `OwnSpec.locE`), `o20` (a callee's result kinds). -/
theorem rs_es {W : WCx} {s : Buf} {A : AS} (hS : RS W s A) (es' : List Nat) :
    RS W (bset s (u 7) (u es'.length)) { A with es := es' } :=
  rs_set hS (r := 7) (by omega) _ (by simp [regL]) rfl

theorem rv_push {v : Buf} {A : AS} (hV : RV v A) (e : Nat) (hl : A.es.length < 2 ^ 40) :
    RV (o0 v (u A.es.length) (u e)) { A with es := A.es ++ [e] } := by
  obtain ⟨h1, h2, h3⟩ := hV
  have := o0_step (b := v) (j := A.es.length) h1 h2 (u e)
  refine ⟨by simp; omega, by omega, fun j hj => ?_⟩
  rw [this.2]; simp only [List.length_append, List.length_singleton] at hj
  by_cases hje : j = A.es.length
  · subst hje; simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hje, h3 j (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < A.es.length by omega)]

theorem bnd_push {W : WCx} {A : AS} (hB : Bnd W A) {e : Nat} (he : e < 2 ^ 30) (hl : A.es.length < 2 ^ 24) :
    Bnd W { A with es := A.es ++ [e] } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  refine ⟨b1, b2, b3, b4, b5, b6, b7, by simp; omega, fun x hx => ?_, b10, b11⟩
  rcases List.mem_append.mp hx with h | h
  · exact b9 x h
  · simp at h; omega

/-- `o6`: push one entry (or an error at the 2^24 cap) -/
theorem o6_ok {W : WCx} {s v : Buf} {A : AS} (hS : RS W s A) (hV : RV v A) (hB : Bnd W A) {e : Nat} (he : e < 2 ^ 30) :
    (A.es.length < 2 ^ 24 ∧ o6 s v (u e) = (bset s (u 7) (u (A.es.length + 1)), o0 v (u A.es.length) (u e)) ∧
      RS W (bset s (u 7) (u (A.es.length + 1))) { A with es := A.es ++ [e] } ∧
      RV (o0 v (u A.es.length) (u e)) { A with es := A.es ++ [e] } ∧ Bnd W { A with es := A.es ++ [e] }) ∨
    bget (o6 s v (u e)).1 1 = 1 := by
  have h7 := (regs hS).2.2.2.2.2.2.1
  have hes := hB.2.2.2.2.2.2.2.1
  unfold o6; simp only [lit] at h7 ⊢; simp only [h7]
  by_cases hl : A.es.length < 2 ^ 24
  · left
    simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show 16777216 < 2 ^ 64 by omega), show A.es.length < 16777216 by omega,
      ite_true, u_add]
    refine ⟨trivial, trivial, ?_, rv_push hV e (by omega), bnd_push hB he hl⟩
    have := rs_es hS (A.es ++ [e]); simpa using this
  · right
    simp only [u_lt' (show A.es.length < 2 ^ 64 by omega) (show 16777216 < 2 ^ 64 by omega), show ¬ A.es.length < 16777216 by omega,
      ite_false]
    exact err_o5 (by have := hS.1; omega)

theorem err_bset {s : Buf} {i v : UInt64} (hi : i ≠ 1) (h : bget s 1 = 1) : bget (bset s i v) 1 = 1 := by
  simp only [bget, bset] at h ⊢; rw [BufL.getD_set]
  have : i.toNat ≠ 1 := fun e => hi (UInt64.toNat_inj.mp (by rw [e]; rfl))
  rw [ite_eq_right (fun hc => this hc.1)]; exact h

/-- an error stays through `o6` -/
theorem o6_err {s v : Buf} {e : UInt64} (hl : 6 ≤ s.length) (h : bget s 1 = 1) :
    bget (o6 s v e).1 1 = 1 ∧ 6 ≤ (o6 s v e).1.length := by
  unfold o6; dsimp only; split
  · exact ⟨err_bset (by decide) h, by simp [BufL.length_bset]; omega⟩
  · exact ⟨err_o5 hl, by simp [o5, BufL.length_bset]; omega⟩

theorem o6_len {s v : Buf} {e : UInt64} : (o6 s v e).1.length = s.length := by
  unfold o6; dsimp only; split <;> simp [o5, BufL.length_bset]

theorem o27_err (f : Buf) (x w : UInt64) : ∀ (n : Nat) (s v : Buf) (j : UInt64), 6 ≤ s.length → bget s 1 = 1 →
    bget (o27 n s f v x j w).1 1 = 1 := by
  intro n; induction n with
  | zero => intro s v j hl _; simp only [o27]; exact err_o5 hl
  | succ n ih =>
    intro s v j hl h; rw [o27]; dsimp only; split
    · have := o6_err (v := v) (e := o52 f (x + j)) hl h
      revert this; generalize o6 s v (o52 f (x + j)) = z; obtain ⟨s1, v1⟩ := z
      intro ⟨h1, h2⟩; exact ih s1 v1 _ h2 h1
    · exact h

/-- the entry `o27` pushes for slot q, when its kind is a kind (mode 0) -/
theorem o52_eq {f : Buf} {q k : Nat} (hq : q < 2 ^ 40) (hk : k ≤ 2) (h : bget f (u q) = u k) :
    o52 f (u q) = u (k + 4 * (q + 1)) := by
  unfold o52; simp only [lit]
  rw [h]; simp only [u_lt' (show k < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), show k < 4 by omega, ite_true, u_add, u_mul]

theorem locE_drop {K : List Nat} {x w j : Nat} (hj : j < w) :
    (locE K x w).drop j = (K.getD (x + j) 0 + 4 * (x + j + 1)) :: (locE K x w).drop (j + 1) := by
  have hl : j < (locE K x w).length := by simp [locE]; exact hj
  rw [drop_cons hl]; congr 1
  simp [locE, List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- `o27` pushes the entries of `LOCAL x w` from j (or an error) -/
theorem o27_ok {W : WCx} {f : Buf} {x w : Nat} (hxw : x + w ≤ W.ns) : ∀ (n : Nat) (A : AS) (s v : Buf) (j : Nat),
    RS W s A → RF W f A → RV v A → Bnd W A → j ≤ w →
    (∃ s' v', o27 n s f v (u x) (u j) (u w) = (s', v') ∧ RS W s' { A with es := A.es ++ (locE W.K x w).drop j } ∧
      RV v' { A with es := A.es ++ (locE W.K x w).drop j } ∧ Bnd W { A with es := A.es ++ (locE W.K x w).drop j }) ∨
    bget (o27 n s f v (u x) (u j) (u w)).1 1 = 1 := by
  intro n
  induction n with
  | zero => intro A s v j hS _ _ _ _; right; simp only [o27]; exact err_o5 (by have := hS.1; omega)
  | succ n ih =>
    intro A s v j hS hF hV hB hj
    have hns := hB.1
    have hnsK : W.ns = W.K.length := rfl
    rw [o27]; simp only [lit]
    by_cases hjw : j < w
    rotate_left
    · have : j = w := by omega
      subst this
      have hd : (locE W.K x j).drop j = [] := List.drop_of_length_le (by simp [locE])
      left; refine ⟨s, v, ?_, by simpa [hd] using hS, by simpa [hd] using hV, by simpa [hd] using hB⟩
      simp only [u_lt' (show j < 2 ^ 64 by omega) (show j < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show j < 2 ^ 64 by omega) (show w < 2 ^ 64 by omega), hjw, ite_true, u_add]
    have hk : W.K.getD (x + j) 0 ≤ 2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x + j < W.K.length by omega)]
      exact hB.2.2.1 _ (List.getElem_mem _)
    rw [o52_eq (by omega) hk (by rw [bget_u f (by omega), hF.2.2.2.2.1 (x + j) (by omega)])]
    generalize hE : W.K.getD (x + j) 0 + 4 * (x + j + 1) = e
    have he : e < 2 ^ 30 := by omega
    rcases o6_ok hS hV hB he with ⟨hl, ho6, hS1, hV1, hB1⟩ | herr
    · rw [ho6]; simp only
      have hF1 : RF W f { A with es := A.es ++ [e] } := hF
      rcases ih { A with es := A.es ++ [e] } _ _ (j + 1) hS1 hF1 hV1 hB1 (by omega) with ⟨s', v', h1, h2, h3, h4⟩ | h
      · have key : A.es ++ (locE W.K x w).drop j = (A.es ++ [e]) ++ (locE W.K x w).drop (j + 1) := by
          rw [locE_drop hjw, hE]; simp
        left; refine ⟨s', v', h1, ?_, ?_, ?_⟩ <;> rw [key] <;> assumption
      · right; exact h
    · right
      have hl6 : 6 ≤ (o6 s v (u e)).1.length := by rw [o6_len]; have := hS.1; omega
      revert herr hl6; generalize o6 s v (u e) = z; obtain ⟨s1, v1⟩ := z; intro herr hl6
      exact o27_err f _ _ n s1 v1 _ hl6 herr

theorem o20_err (t : Buf) (a n0 : UInt64) : ∀ (n : Nat) (s v : Buf) (j : UInt64), 6 ≤ s.length → bget s 1 = 1 →
    bget (o20 n s v t a j n0).1 1 = 1 := by
  intro n; induction n with
  | zero => intro s v j hl _; simp only [o20]; exact err_o5 hl
  | succ n ih =>
    intro s v j hl h; rw [o20]; dsimp only; split
    · have := o6_err (v := v) (e := bget t (a + j)) hl h
      revert this; generalize o6 s v (bget t (a + j)) = z; obtain ⟨s1, v1⟩ := z
      intro ⟨h1, h2⟩; exact ih s1 v1 _ h2 h1
    · exact h

theorem o43_err : ∀ (n : Nat) (s v : Buf) (j m : UInt64), 6 ≤ s.length → bget s 1 = 1 →
    bget (o43 n s v j m).1 1 = 1 := by
  intro n; induction n with
  | zero => intro s v j m hl _; simp only [o43]; exact err_o5 hl
  | succ n ih =>
    intro s v j m hl h; rw [o43]; dsimp only; split
    · have := o6_err (v := v) (e := bget v j) hl h
      revert this; generalize o6 s v (bget v j) = z; obtain ⟨s1, v1⟩ := z
      intro ⟨h1, h2⟩; exact ih s1 v1 _ _ h2 h1
    · exact h

/-- `o43` pushes the entries `es[j, m0)` (read from `v`, which hold them below `A.es.length`) (or an error) -/
theorem o43_ok {W : WCx} {m0 : Nat} : ∀ (n : Nat) (A : AS) (s v : Buf) (j : Nat),
    RS W s A → RV v A → Bnd W A → j ≤ m0 → m0 ≤ A.es.length →
    (∃ s' v', o43 n s v (u j) (u m0) = (s', v') ∧ RS W s' { A with es := A.es ++ (A.es.take m0).drop j } ∧
      RV v' { A with es := A.es ++ (A.es.take m0).drop j } ∧ Bnd W { A with es := A.es ++ (A.es.take m0).drop j }) ∨
    bget (o43 n s v (u j) (u m0)).1 1 = 1 := by
  intro n
  induction n with
  | zero => intro A s v j hS _ _ _ _; right; simp only [o43]; exact err_o5 (by have := hS.1; omega)
  | succ n ih =>
    intro A s v j hS hV hB hj hm
    have hesb := hB.2.2.2.2.2.2.2.1
    rw [o43]; simp only [lit]
    by_cases hjw : j < m0
    rotate_left
    · have : j = m0 := by omega
      subst this
      have hd : (A.es.take j).drop j = [] := by simp
      left; refine ⟨s, v, ?_, by simpa [hd] using hS, by simpa [hd] using hV, by simpa [hd] using hB⟩
      simp only [u_lt' (show j < 2 ^ 64 by omega) (show j < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show j < 2 ^ 64 by omega) (show m0 < 2 ^ 64 by omega), hjw, ite_true, u_add]
    rw [es_get hV (show j < A.es.length by omega) (by omega)]
    have he := es_lt hB (q := j)
    generalize hE : A.es.getD j 0 = e at he
    rcases o6_ok hS hV hB (e := e) he with ⟨hl, ho6, hS1, hV1, hB1⟩ | herr
    · rw [ho6]; simp only
      rcases ih { A with es := A.es ++ [e] } _ _ (j + 1) hS1 hV1 hB1 (by omega) (by simp; omega) with ⟨s', v', h1, h2, h3, h4⟩ | h
      · have key : A.es ++ (A.es.take m0).drop j = (A.es ++ [e]) ++ ((A.es ++ [e]).take m0).drop (j + 1) := by
          rw [List.take_append_of_le_length hm,
            drop_cons (l := A.es.take m0) (q := j) (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_take,
            ite_eq_left hjw, ← List.getD_eq_getElem?_getD, hE]
          simp
        left; refine ⟨s', v', h1, ?_, ?_, ?_⟩ <;> rw [key] <;> assumption
      · right; exact h
    · right
      have hl6 : 6 ≤ (o6 s v (u e)).1.length := by rw [o6_len]; have := hS.1; omega
      revert herr hl6; generalize o6 s v (u e) = z; obtain ⟨s1, v1⟩ := z; intro herr hl6
      exact o43_err _ _ _ _ _ hl6 herr

/-- `o20` pushes `L.drop j` read from `t` at `a` (or an error) -/
theorem o20_ok {W : WCx} {a : Nat} {L : List Nat} (hL : ∀ j < L.length, W.t.getD (a + j) 0 = u (L.getD j 0))
    (hLv : ∀ k ∈ L, k ≤ 1) (ha : a + L.length < 2 ^ 40) : ∀ (n : Nat) (A : AS) (s v : Buf) (j : Nat),
    RS W s A → RV v A → Bnd W A → j ≤ L.length →
    (∃ s' v', o20 n s v W.t (u a) (u j) (u L.length) = (s', v') ∧ RS W s' { A with es := A.es ++ L.drop j } ∧
      RV v' { A with es := A.es ++ L.drop j } ∧ Bnd W { A with es := A.es ++ L.drop j }) ∨
    bget (o20 n s v W.t (u a) (u j) (u L.length)).1 1 = 1 := by
  intro n
  induction n with
  | zero => intro A s v j hS _ _ _; right; simp only [o20]; exact err_o5 (by have := hS.1; omega)
  | succ n ih =>
    intro A s v j hS hV hB hj
    rw [o20]; simp only [lit]
    by_cases hjw : j < L.length
    rotate_left
    · have : j = L.length := by omega
      subst this
      have hd : L.drop L.length = [] := List.drop_length
      left; refine ⟨s, v, ?_, by simpa [hd] using hS, by simpa [hd] using hV, by simpa [hd] using hB⟩
      simp only [u_lt' (show L.length < 2 ^ 64 by omega) (show L.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
    simp only [u_lt' (show j < 2 ^ 64 by omega) (show L.length < 2 ^ 64 by omega), hjw, ite_true, u_add]
    rw [bget_u _ (by omega), hL j hjw]
    have hk : L.getD j 0 ≤ 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw]; exact hLv _ (List.getElem_mem _)
    generalize hE : L.getD j 0 = e at hk
    rcases o6_ok hS hV hB (e := e) (by omega) with ⟨hl, ho6, hS1, hV1, hB1⟩ | herr
    · rw [ho6]; simp only
      rcases ih { A with es := A.es ++ [e] } _ _ (j + 1) hS1 hV1 hB1 (by omega) with ⟨s', v', h1, h2, h3, h4⟩ | h
      · have key : A.es ++ L.drop j = (A.es ++ [e]) ++ L.drop (j + 1) := by
          rw [drop_cons hjw, hE]; simp
        left; refine ⟨s', v', h1, ?_, ?_, ?_⟩ <;> rw [key] <;> assumption
      · right; exact h
    · right
      have hl6 : 6 ≤ (o6 s v (u e)).1.length := by rw [o6_len]; have := hS.1; omega
      revert herr hl6; generalize o6 s v (u e) = z; obtain ⟨s1, v1⟩ := z; intro herr hl6
      exact o20_err _ _ _ n s1 v1 _ hl6 herr

/- [OwnP6] the flag-region loop `o22` (c = 0 copy, 1 swap, 2 or, 3 zero) on lists, then on `RF`. -/
theorem o22_zero : ∀ (m : Nat) (f : Buf) (a b j n : Nat), a + n ≤ f.length → f.length < 2 ^ 62 → n - j ≤ m → j ≤ n →
    n < 2 ^ 40 →
    (o22 m f (u a) (u b) (u j) (u n) (u 3)).length = f.length ∧
    ∀ k, (o22 m f (u a) (u b) (u j) (u n) (u 3)).getD k 0 = if a + j ≤ k ∧ k < a + n then 0 else f.getD k 0 := by
  intro m; induction m with
  | zero => intro f a b j n _ _ hm _ _; rw [o22]; exact ⟨rfl, fun k => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro f a b j n hl hl2 hm hjn hn
    rw [o22]
    by_cases hj : j < n
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_true, u_add]
      simp only [show (u 3 == 0) = false from rfl, show (u 3 == 1) = false from rfl, show (u 3 == 2) = false from rfl,
        show (u 3 == 3) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
      rw [show (1 : UInt64) = u 1 from rfl, u_add]
      have s0 := o0_step (b := f) (j := a + j) (by omega) hl2 0
      have := ih (o0 f (u (a + j)) 0) a b (j + 1) n (by rw [s0.1]; omega) (by rw [s0.1]; omega) (by omega) (by omega) hn
      refine ⟨by rw [this.1, s0.1]; omega, fun k => ?_⟩
      rw [this.2, s0.2]
      by_cases hk : a + (j + 1) ≤ k ∧ k < a + n
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk]; by_cases hk2 : k = a + j
        · rw [ite_eq_left hk2, ite_eq_left (by omega)]
        · rw [ite_eq_right hk2, ite_eq_right (by omega)]
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_false]
      exact ⟨trivial, fun k => by rw [ite_eq_right (by omega)]⟩

theorem o22_copy : ∀ (m : Nat) (f : Buf) (a b j n : Nat), a + n ≤ b → b + j ≤ f.length → f.length < 2 ^ 62 → n - j ≤ m →
    j ≤ n → b + n < 2 ^ 62 →
    (o22 m f (u a) (u b) (u j) (u n) (u 0)).length = max f.length (b + n) ∧
    ∀ k, (o22 m f (u a) (u b) (u j) (u n) (u 0)).getD k 0 = if b + j ≤ k ∧ k < b + n then f.getD (a + (k - b)) 0 else f.getD k 0 := by
  intro m; induction m with
  | zero => intro f a b j n _ hl _ hm hjn _; rw [o22]; exact ⟨by omega, fun k => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro f a b j n hab hl hl2 hm hjn hn
    rw [o22]
    by_cases hj : j < n
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_true, u_add]
      simp only [show (u 0 == 0) = true from rfl, ite_true]
      rw [show u j + 1 = u (j + 1) from u_add j 1, bget_u f (by omega)]
      have s0 := o0_step (b := f) (j := b + j) hl hl2 (f.getD (a + j) 0)
      have := ih (o0 f (u (b + j)) (f.getD (a + j) 0)) a b (j + 1) n hab (by rw [s0.1]; omega) (by rw [s0.1]; omega)
        (by omega) (by omega) hn
      refine ⟨by rw [this.1, s0.1]; omega, fun k => ?_⟩
      rw [this.2, s0.2, s0.2]
      repeat' split
      all_goals first | rfl | omega | (congr 1; omega)
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_false]
      exact ⟨by omega, fun k => by rw [ite_eq_right (by omega)]⟩

theorem o22_swap : ∀ (m : Nat) (f : Buf) (a b j n : Nat), a + n ≤ b → b + n ≤ f.length → f.length < 2 ^ 62 → n - j ≤ m →
    j ≤ n → b + n < 2 ^ 62 →
    (o22 m f (u a) (u b) (u j) (u n) (u 1)).length = f.length ∧
    ∀ k, (o22 m f (u a) (u b) (u j) (u n) (u 1)).getD k 0 =
      if a + j ≤ k ∧ k < a + n then f.getD (b + (k - a)) 0
      else if b + j ≤ k ∧ k < b + n then f.getD (a + (k - b)) 0 else f.getD k 0 := by
  intro m; induction m with
  | zero => intro f a b j n _ hl _ hm hjn _; rw [o22]; exact ⟨rfl, fun k => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro f a b j n hab hl hl2 hm hjn hn
    rw [o22]
    by_cases hj : j < n
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_true, u_add]
      simp only [show (u 1 == 0) = false from rfl, show (u 1 == 1) = true from rfl, Bool.false_eq_true,
        ite_false, ite_true]
      rw [show u j + 1 = u (j + 1) from u_add j 1, bget_u f (by omega), bget_u f (by omega), bset_u _ (by omega),
        bset_u _ (by omega)]
      generalize hf1 : (f.set (a + j) (f.getD (b + j) 0)).set (b + j) (f.getD (a + j) 0) = f1
      have g1 : f1.length = f.length := by rw [← hf1]; simp
      have g2 : ∀ k, f1.getD k 0 = if k = b + j then f.getD (a + j) 0 else if k = a + j then f.getD (b + j) 0 else f.getD k 0 := by
        intro k; rw [← hf1, BufL.getD_set, BufL.getD_set]
        by_cases h1 : k = b + j
        · rw [ite_eq_left ⟨h1.symm, by simp; omega⟩, ite_eq_left h1]
        · rw [ite_eq_right (fun h => h1 h.1.symm), ite_eq_right h1]
          by_cases h2 : k = a + j
          · rw [ite_eq_left ⟨h2.symm, by omega⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.1.symm), ite_eq_right h2]
      have := ih f1 a b (j + 1) n hab (by omega) (by omega) (by omega) (by omega) hn
      refine ⟨by rw [this.1, g1], fun k => ?_⟩
      rw [this.2, g2, g2, g2]
      repeat' split
      all_goals first | rfl | omega | (congr 1; omega)
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_false]
      exact ⟨trivial, fun k => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem o22_or : ∀ (m : Nat) (f : Buf) (a b j n : Nat), a + n ≤ b → b + n ≤ f.length → f.length < 2 ^ 62 → n - j ≤ m →
    j ≤ n → b + n < 2 ^ 62 →
    (o22 m f (u a) (u b) (u j) (u n) (u 2)).length = f.length ∧
    ∀ k, (o22 m f (u a) (u b) (u j) (u n) (u 2)).getD k 0 =
      if a + j ≤ k ∧ k < a + n then f.getD k 0 ||| f.getD (b + (k - a)) 0 else f.getD k 0 := by
  intro m; induction m with
  | zero => intro f a b j n _ hl _ hm hjn _; rw [o22]; exact ⟨rfl, fun k => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro f a b j n hab hl hl2 hm hjn hn
    rw [o22]
    by_cases hj : j < n
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_true, u_add]
      simp only [show (u 2 == 0) = false from rfl, show (u 2 == 1) = false from rfl,
        show (u 2 == 2) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
      rw [show u j + 1 = u (j + 1) from u_add j 1, bget_u f (by omega), bget_u f (by omega), bset_u _ (by omega)]
      have := ih (f.set (a + j) (f.getD (a + j) 0 ||| f.getD (b + j) 0)) a b (j + 1) n hab (by simp; omega)
        (by simp; omega) (by omega) (by omega) hn
      refine ⟨by rw [this.1]; simp, fun k => ?_⟩
      rw [this.2]; simp only [BufL.getD_set]
      repeat' split
      all_goals first | rfl | omega | (congr 1 <;> omega) | (congr 2 <;> omega) | (simp_all; omega)
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), hj, ite_false]
      exact ⟨trivial, fun k => by rw [ite_eq_right (by omega)]⟩

/-- clear the dead flags (loop arms) -/
theorem rf_zero {W : WCx} {f : Buf} {A : AS} (hF : RF W f A) (hB : Bnd W A) :
    RF W (o22 16777216 f (u W.ns) (u W.ns) (u 0) (u W.ns) (u 3)) { A with F := List.replicate W.ns false } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hns := hB.1
  have z := o22_zero 16777216 f W.ns W.ns 0 W.ns (by have := Nat.zero_le (W.ns * A.sn.length); omega) h4
    (by omega) (by omega) (by omega)
  refine ⟨by simp, h2, by rw [z.1]; exact h3, by rw [z.1]; exact h4, fun q hq => ?_, fun q hq => ?_, fun j hj q hq => ?_⟩
  · rw [z.2, ite_eq_right (by omega)]; exact h5 q hq
  · rw [z.2, ite_eq_left (by omega)]; simp [List.getD_eq_getElem?_getD, hq, b2n]; rfl
  · rw [z.2, ite_eq_right (by have : 0 ≤ W.ns * j := Nat.zero_le _; omega)]; exact h7 j hj q hq

theorem mul_le' {ns j k : Nat} (h : j ≤ k) : ns * j ≤ ns * k := Nat.mul_le_mul_left ns h

/-- push a snapshot of the flags (IF: before the then-branch) -/
theorem rf_snap {W : WCx} {f : Buf} {A : AS} (hF : RF W f A) (hB : Bnd W A) :
    RF W (o22 16777216 f (u W.ns) (u (2 * W.ns + W.ns * A.sn.length)) (u 0) (u W.ns) (u 0)) { A with sn := A.sn ++ [A.F] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hns := hB.1; have hsn := hB.2.2.2.2.2.2.1
  have hb : W.ns * A.sn.length ≤ W.ns * 2 ^ 30 := mul_le' hsn
  have z : _ ∧ ∀ k, _ := o22_copy 16777216 f W.ns (2 * W.ns + W.ns * A.sn.length) 0 W.ns (by omega) (by omega) h4 (by omega) (by omega)
    (by omega)
  have hm : W.ns * (A.sn.length + 1) = W.ns * A.sn.length + W.ns := Nat.mul_succ _ _
  refine ⟨h1, ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun j hj q hq => ?_⟩
  · intro l hl; rcases List.mem_append.mp hl with h | h
    · exact h2 l h
    · simp at h; rw [h]; exact h1
  · rw [z.1]; simp; omega
  · rw [z.1]; omega
  · rw [z.2, ite_eq_right (by omega)]; exact h5 q hq
  · rw [z.2, ite_eq_right (by omega)]; exact h6 q hq
  · simp only [List.length_append, List.length_singleton] at hj
    rw [z.2]
    by_cases hjl : j = A.sn.length
    · subst hjl
      rw [ite_eq_left (by omega), show 2 * W.ns + W.ns * A.sn.length + q - (2 * W.ns + W.ns * A.sn.length) = q by omega, h6 q hq]
      simp [List.getD_eq_getElem?_getD]
    · have hj' : j < A.sn.length := by omega
      have : W.ns * j + W.ns ≤ W.ns * A.sn.length := by rw [← Nat.mul_succ]; exact mul_le' hj'
      rw [ite_eq_right (by omega), h7 j hj' q hq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']

/-- swap the flags with the top snapshot (IF: between the branches) -/
theorem rf_swap {W : WCx} {f : Buf} {A : AS} (hF : RF W f A) (hB : Bnd W A) {sn0 : List (List Bool)} {S : List Bool}
    (hsn : A.sn = sn0 ++ [S]) :
    RF W (o22 16777216 f (u W.ns) (u (2 * W.ns + W.ns * sn0.length)) (u 0) (u W.ns) (u 1)) { A with F := S, sn := sn0 ++ [A.F] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hns := hB.1; have hsnb := hB.2.2.2.2.2.2.1
  rw [hsn] at h2 h3 h7 hsnb; simp only [List.length_append, List.length_singleton] at h3 h7 hsnb
  have hm : W.ns * (sn0.length + 1) = W.ns * sn0.length + W.ns := Nat.mul_succ _ _
  have hb : W.ns * sn0.length ≤ W.ns * 2 ^ 30 := mul_le' (by omega)
  have z : _ ∧ ∀ k, _ := o22_swap 16777216 f W.ns (2 * W.ns + W.ns * sn0.length) 0 W.ns (by omega) (by omega) h4 (by omega)
    (by omega) (by omega)
  have hS : S.length = W.ns := h2 S (by simp)
  unfold RF; dsimp only
  have gS : (sn0 ++ [S]).getD sn0.length [] = S := by simp [List.getD_eq_getElem?_getD]
  refine ⟨hS, ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun j hj q hq => ?_⟩
  · intro l hl; rcases List.mem_append.mp hl with h | h
    · exact h2 l (by simp [h])
    · simp at h; rw [h]; exact h1
  · rw [z.1]; simp; omega
  · rw [z.1]; omega
  · rw [z.2, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h5 q hq
  · rw [z.2, ite_eq_left (by omega), show 2 * W.ns + W.ns * sn0.length + (W.ns + q - W.ns) = 2 * W.ns + W.ns * sn0.length + q by omega,
      h7 sn0.length (by omega) q hq, gS]
  · simp only [List.length_append, List.length_singleton] at hj
    rw [z.2]
    by_cases hjl : j = sn0.length
    · subst hjl
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show W.ns + (2 * W.ns + W.ns * sn0.length + q - (2 * W.ns + W.ns * sn0.length)) =
        W.ns + q by omega, h6 q hq]
      simp [List.getD_eq_getElem?_getD]
    · have hj' : j < sn0.length := by omega
      have : W.ns * j + W.ns ≤ W.ns * sn0.length := by rw [← Nat.mul_succ]; exact mul_le' hj'
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h7 j (by omega) q hq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']

theorem b2n_or (a b : Bool) : u (b2n a) ||| u (b2n b) = u (b2n (a || b)) := by cases a <;> cases b <;> decide

/-- or the top snapshot into the flags and drop it (IF: after the else-branch) -/
theorem rf_or {W : WCx} {f : Buf} {A : AS} (hF : RF W f A) (hB : Bnd W A) {sn0 : List (List Bool)} {S : List Bool}
    (hsn : A.sn = sn0 ++ [S]) :
    RF W (o22 16777216 f (u W.ns) (u (2 * W.ns + W.ns * sn0.length)) (u 0) (u W.ns) (u 2))
      { A with F := List.zipWith (· || ·) A.F S, sn := sn0 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hns := hB.1; have hsnb := hB.2.2.2.2.2.2.1
  rw [hsn] at h2 h3 h7 hsnb; simp only [List.length_append, List.length_singleton] at h3 h7 hsnb
  have hm : W.ns * (sn0.length + 1) = W.ns * sn0.length + W.ns := Nat.mul_succ _ _
  have hb : W.ns * sn0.length ≤ W.ns * 2 ^ 30 := mul_le' (by omega)
  have z : _ ∧ ∀ k, _ := o22_or 16777216 f W.ns (2 * W.ns + W.ns * sn0.length) 0 W.ns (by omega) (by omega) h4 (by omega)
    (by omega) (by omega)
  have hS : S.length = W.ns := h2 S (by simp)
  unfold RF; dsimp only
  refine ⟨by simp [h1, hS], fun l hl => h2 l (by simp [hl]), ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun j hj q hq => ?_⟩
  · rw [z.1]; have : W.ns * sn0.length ≤ W.ns * sn0.length + W.ns := by omega
    omega
  · rw [z.1]; omega
  · rw [z.2, ite_eq_right (by omega)]; exact h5 q hq
  · rw [z.2, ite_eq_left (by omega), h6 q hq,
      show 2 * W.ns + W.ns * sn0.length + (W.ns + q - W.ns) = 2 * W.ns + W.ns * sn0.length + q by omega,
      h7 sn0.length (by omega) q hq, b2n_or]
    congr 2
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, show q < A.F.length by omega, show q < S.length by omega]
  · have : W.ns * j + W.ns ≤ W.ns * sn0.length := by rw [← Nat.mul_succ]; exact mul_le' hj
    rw [z.2, ite_eq_right (by omega), h7 j (by omega) q hq]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/- [OwnP7] branch join (`o25`, `o28` = `OwnSpec.join`) and the `let` check (`o26`). -/
def mx (x y : UInt64) : UInt64 := if x < y then y else x

theorem mx_u {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : mx (u a) (u b) = u (max a b) := by
  unfold mx; simp only [u_lt' ha hb]
  by_cases h : a < b
  · rw [ite_eq_left h, Nat.max_eq_right (by omega)]
  · rw [ite_eq_right h, Nat.max_eq_left (by omega)]

/-- `o25` on lists -/
theorem o25_spec : ∀ (m : Nat) (v : Buf) (a b j w : Nat), a + w ≤ b → b + w ≤ v.length → v.length < 2 ^ 62 → w - j ≤ m →
    j ≤ w →
    (o25 m v (u a) (u b) (u j) (u w)).length = v.length ∧
    ∀ k, (o25 m v (u a) (u b) (u j) (u w)).getD k 0 =
      if a + j ≤ k ∧ k < a + w then mx (v.getD k 0) (v.getD (b + (k - a)) 0) else v.getD k 0 := by
  intro m; induction m with
  | zero => intro v a b j w _ _ _ hm hj; rw [o25]; exact ⟨rfl, fun k => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro v a b j w hab hl hl2 hm hj
    rw [o25]
    by_cases hjw : j < w
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show w < 2 ^ 64 by omega), hjw, ite_true, u_add]
      rw [show u j + 1 = u (j + 1) from u_add j 1, bget_u v (by omega), bget_u v (by omega)]
      have key : ∀ v' : Buf, v'.length = v.length → (∀ k, v'.getD k 0 = if k = a + j then mx (v.getD (a + j) 0) (v.getD (b + j) 0)
          else v.getD k 0) →
          (o25 m v' (u a) (u b) (u (j + 1)) (u w)).length = v.length ∧
          ∀ k, (o25 m v' (u a) (u b) (u (j + 1)) (u w)).getD k 0 =
            if a + j ≤ k ∧ k < a + w then mx (v.getD k 0) (v.getD (b + (k - a)) 0) else v.getD k 0 := by
        intro v' hl' hg
        have := ih v' a b (j + 1) w hab (by omega) (by omega) (by omega) (by omega)
        refine ⟨by rw [this.1, hl'], fun k => ?_⟩
        simp only [this.2, hg]
        repeat' split
        all_goals first | rfl | omega | (subst_vars; simp [Nat.add_sub_cancel_left])
      by_cases hxy : v.getD (a + j) 0 < v.getD (b + j) 0
      · simp only [hxy, ite_true]
        rw [bset_u v (by omega)]
        refine key _ (by simp) (fun k => ?_)
        rw [BufL.getD_set]
        by_cases hk : k = a + j
        · subst hk; simp only [show a + j < v.length by omega, and_self, ite_true, mx, hxy]
        · simp [Ne.symm hk, hk]
      · simp only [hxy, ite_false]
        refine key _ rfl (fun k => ?_)
        by_cases hk : k = a + j
        · subst hk; simp only [ite_true, mx, hxy, ite_false]
        · simp [hk]
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show w < 2 ^ 64 by omega), hjw, ite_false]
      exact ⟨trivial, fun k => by rw [ite_eq_right (by omega)]⟩

theorem bnd_es {W : WCx} {A : AS} (hB : Bnd W A) (es' : List Nat) (hl : es'.length ≤ 2 ^ 24) (he : ∀ e ∈ es', e < 2 ^ 30) :
    Bnd W { A with es := es' } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hB
  exact ⟨b1, b2, b3, b4, b5, b6, b7, hl, he, b10, b11⟩

theorem getD_app3 (pre t e : List Nat) (j : Nat) :
    (pre ++ t ++ e).getD j 0 = if j < pre.length then pre.getD j 0 else if j < pre.length + t.length then t.getD (j - pre.length) 0
      else e.getD (j - pre.length - t.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append]
  by_cases h1 : j < pre.length
  · simp [h1]
  · by_cases h2 : j < pre.length + t.length
    · simp [h1, show j - pre.length < t.length by omega, h2]
    · simp [h1, h2, show ¬ j - pre.length < t.length by omega]

/-- `o28` = `join` of the entries `t` (from a) and `e` (from m), result from a; or an error -/
theorem o28_ok {W : WCx} {s v : Buf} {A : AS} (hS : RS W s A) (hV : RV v A) (hB : Bnd W A) {pre t e : List Nat}
    (hes : A.es = pre ++ t ++ e) :
    (∃ k s' v', join t e = some k ∧ o28 s v (u pre.length) (u (pre.length + t.length)) (u A.es.length) = (s', v') ∧
      RS W s' { A with es := pre ++ k } ∧ RV v' { A with es := pre ++ k } ∧ Bnd W { A with es := pre ++ k }) ∨
    bget (o28 s v (u pre.length) (u (pre.length + t.length)) (u A.es.length)).1 1 = 1 := by
  have hl := hS.1
  have hesl := hB.2.2.2.2.2.2.2.1
  have hlen : A.es.length = pre.length + t.length + e.length := by rw [hes]; simp; omega
  have h8 := (regs hS).2.2.2.2.2.2.2.1
  unfold o28; simp only [lit] at h8 ⊢
  rw [u_beq (by omega) (by omega)]
  by_cases ht : t = []
  · subst ht; left
    refine ⟨e, s, v, by simp [join], by simp, ?_⟩
    have : pre ++ e = A.es := by rw [hes]; simp
    rw [this]; exact ⟨hS, hV, hB⟩
  have ht0 : t.length ≠ 0 := fun h => ht (List.eq_nil_of_length_eq_zero h)
  simp only [show ¬ (pre.length + t.length = pre.length) by omega, decide_false, Bool.false_eq_true, ite_false]
  rw [u_beq (by omega) (by omega)]
  by_cases he : e = []
  · subst he; left
    refine ⟨t, s, v, by simp [join, ht], by simp [hlen], ?_⟩
    have : pre ++ t = A.es := by rw [hes]; simp
    rw [this]; exact ⟨hS, hV, hB⟩
  have he0 : e.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
  simp only [show ¬ (A.es.length = pre.length + t.length) by omega, decide_false, Bool.false_eq_true, ite_false]
  rw [OwnP.u_sub (by omega) (by omega), OwnP.u_sub (by omega) (by omega), u_beq (by omega) (by omega)]
  by_cases hte : pre.length + t.length - pre.length = A.es.length - (pre.length + t.length)
  · simp only [hte, decide_true, ite_true]
    left
    have htl : t.length = e.length := by omega
    refine ⟨List.zipWith max t e, _, _, by simp [join, ht, he, htl], rfl, ?_, ?_, ?_⟩
    · have := rs_es hS (pre ++ List.zipWith max t e)
      have hz : (pre ++ List.zipWith max t e).length = pre.length + t.length := by simp [htl]
      rw [← hz]; exact this
    · obtain ⟨h1, h2, h3⟩ := hV
      have z := o25_spec 16777216 v pre.length (pre.length + t.length) 0 (A.es.length - (pre.length + t.length))
        (by omega) (by omega) h2 (by omega) (by omega)
      refine ⟨by simp; omega, by rw [z.1]; exact h2, fun j hj => ?_⟩
      simp only [List.length_append, List.length_zipWith] at hj
      dsimp only
      rw [z.2]
      by_cases hj1 : j < pre.length
      · rw [ite_eq_right (by omega), h3 j (by omega), hes, getD_app3]
        simp [hj1, List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
      · rw [ite_eq_left (by omega), h3 j (by omega), h3 _ (by omega), hes, getD_app3, getD_app3,
          ite_eq_right hj1, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have ht1 : (t.getD (j - pre.length) 0) < 2 ^ 30 := by
          have := es_lt hB (q := j); rw [hes, getD_app3, ite_eq_right hj1, ite_eq_left (by omega)] at this; exact this
        have he1 : (e.getD (pre.length + t.length + (j - pre.length) - pre.length - t.length) 0) < 2 ^ 30 := by
          have := es_lt hB (q := pre.length + t.length + (j - pre.length))
          rw [hes, getD_app3, ite_eq_right (by omega), ite_eq_right (by omega)] at this; exact this
        rw [mx_u (by omega) (by omega)]
        congr 1
        simp only [List.getD_eq_getElem?_getD]
        rw [show pre.length + t.length + (j - pre.length) - pre.length - t.length = j - pre.length by omega,
          List.getElem?_append_right (by omega), List.getElem?_zipWith,
          List.getElem?_eq_getElem (show j - pre.length < t.length by omega),
          List.getElem?_eq_getElem (show j - pre.length < e.length by omega)]
        simp
    · apply bnd_es hB _ (by simp; omega)
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hB.2.2.2.2.2.2.2.2.1 x (by rw [hes]; simp [h])
      · rcases List.mem_iff_getElem.mp h with ⟨i, hi, rfl⟩
        simp only [List.getElem_zipWith]
        simp only [List.length_zipWith] at hi
        have a1 := hB.2.2.2.2.2.2.2.2.1 (t[i]'(by omega)) (by rw [hes]; simp)
        have a2 := hB.2.2.2.2.2.2.2.2.1 (e[i]'(by omega)) (by rw [hes]; simp)
        omega
  · simp only [hte, decide_false, Bool.false_eq_true, ite_false, h8, show (u 0 == u 0) = true from rfl, ite_true]
    right; exact err_bset (by decide) (by rw [← lit 1]; exact err_set1 (by omega))

theorem notDeadR_iff (F : List Bool) (x : Nat) : ∀ w, notDeadR F x w = true ↔ ∀ i < w, dead F (x + i) = false
  | 0 => by simp [notDeadR]
  | w + 1 => by
    rw [notDeadR, Bool.and_eq_true, notDeadR_iff F x w]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiw : i = w
      · subst hiw; simpa using h1
      · exact h2 i (by omega)
    · intro h; exact ⟨by simpa using h w (by omega), fun i hi => h i (by omega)⟩

/-- `o26` (mode 0): the `let` value's entries `kv` (from a) equal `K[x ..]` and the slots are live; or an error -/
theorem o26_ok {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hF : RF W f A) (hV : RV v A) (hB : Bnd W A)
    {pre kv : List Nat} (hes : A.es = pre ++ kv) {x : Nat} (hx : x + kv.length ≤ W.ns) :
    ∀ (n j : Nat), j ≤ kv.length →
    (o26 n s f v (u x) (u j) (u kv.length) (u pre.length) = (s, f) ∧
      ∀ i, j ≤ i → i < kv.length → kv.getD i 0 = W.K.getD (x + i) 0 ∧ dead A.F (x + i) = false) ∨
    bget (o26 n s f v (u x) (u j) (u kv.length) (u pre.length)).1 1 = 1 := by
  have hl := hS.1
  have hns := hB.1
  have hesl := hB.2.2.2.2.2.2.2.1
  have h8 := (regs hS).2.2.2.2.2.2.2.1
  have hlen : A.es.length = pre.length + kv.length := by rw [hes]; simp
  have hnsK : W.ns = W.K.length := rfl
  intro n
  induction n with
  | zero => intro j hj; right; rw [o26]; exact err_o5 (by omega)
  | succ n ih =>
    intro j hj
    rw [o26]; simp only [lit] at h8 ⊢
    by_cases hjw : j < kv.length
    · simp only [u_lt' (show j < 2 ^ 64 by omega) (show kv.length < 2 ^ 64 by omega), hjw, ite_true, u_add]
      have hq : pre.length + j < A.es.length := by omega
      rw [es_get hV hq (by omega), bget_u f (by omega), hF.2.2.2.2.1 (x + j) (by omega)]
      have he := es_lt hB (q := pre.length + j)
      have hk : W.K.getD (x + j) 0 ≤ 2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x + j < W.K.length by omega)]
        exact hB.2.2.1 _ (List.getElem_mem _)
      have hkv : A.es.getD (pre.length + j) 0 = kv.getD j 0 := by
        rw [hes]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      rw [u_beq (by omega) (by omega)]
      by_cases heq : A.es.getD (pre.length + j) 0 = W.K.getD (x + j) 0
      · simp only [heq, decide_true, ite_true]
        rw [o7_dead hS hF hB (by omega)]
        by_cases hd : dead A.F (x + j) = true
        · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
        · simp only [hd, Bool.not_false, ite_true]
          rcases ih (j + 1) (by omega) with ⟨h1, h2⟩ | h
          · left; refine ⟨h1, fun i hi1 hi2 => ?_⟩
            by_cases hij : i = j
            · subst hij; exact ⟨hkv ▸ heq, by simpa using hd⟩
            · exact h2 i (by omega) hi2
          · right; exact h
      · simp only [heq, decide_false, Bool.false_eq_true, ite_false]; right; rw [← lit 1]; exact err_set1 (by omega)
    · have : j = kv.length := by omega
      subst this
      left; simp only [u_lt' (show kv.length < 2 ^ 64 by omega) (show kv.length < 2 ^ 64 by omega), Nat.lt_irrefl, ite_false]
      exact ⟨trivial, fun i h1 h2 => absurd h2 (by omega)⟩

end OwnP
