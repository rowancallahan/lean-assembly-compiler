/- Nano/Tests/ByHand/App: a routine with a loop: `app` appends two lists to a third one.  The two are only lent to it, so they may be the same list (`app n bnew a a 0`);
the third one is given to it, so it is another list than they are, which the proof needs (`does`). -/
import Nano.Main.ByHandRules
namespace NanoMain.ByHandApp
open ParSpec Templates CallProbe SimW

/-! ## 1. the def

    def app : Nat → Buf → Buf → Buf → UInt64 → Buf
      | 0, c, a, b, i => c
      | n + 1, c, a, b, i => if i < bsize a then app n (bpush c (bget a i)) a b (i + 1) else
          if i - bsize a < bsize b then app n (bpush c (bget b (i - bsize a))) a b (i + 1) else c -/
def d : DefA := ⟨0, 5, 5, 1, 1, .loop (.loc 1 1) (.ite 2 (.loc 4 1) (.prim 6 [.loc 2 1])
  (.cont (.pair [.prim 9 [.loc 1 1, .prim 7 [.loc 2 1, .loc 4 1]], .loc 2 1, .loc 3 1, .bin 1 (.loc 4 1) (.const 1)]))
  (.ite 2 (.bin 2 (.loc 4 1) (.prim 6 [.loc 2 1])) (.prim 6 [.loc 3 1])
    (.cont (.pair [.prim 9 [.loc 1 1, .prim 7 [.loc 3 1, .bin 2 (.loc 4 1) (.prim 6 [.loc 2 1])]], .loc 2 1, .loc 3 1, .bin 1 (.loc 4 1) (.const 1)]))
    (.loc 1 1)))⟩

/-! ## 2. the machine code.  A routine may use x1, x5, x6, x7, x10, x11, x14, x15 on every target: x10 = c + 16 (the first number of c), x11 = a + 16, x14 = a's length, x15 = i.
The rest lies in the places of the arguments n, c, a, b, i, at x31 + 32, .. , x31: there are n at x31 + 32, c's length at x31 + 16, b + 16 at x31 + 8 and b's length at x31.
The length is written to the list at the end -/
def code (L : Nat) : List J :=
  [.ld 10 31 24, .ld 11 31 16, .ld 7 31 8, .ld 15 31 0, .ld 14 11 0, .ld 6 7 0, .ld 5 10 0,
   .addi 11 11 16, .addi 7 7 16, .addi 10 10 16, .sd 6 31 0, .sd 7 31 8, .sd 5 31 16,
   -- 13, the loop: n = 0?
   .ld 5 31 32, .beq 5 0 2, .jal 0 2, .jal 0 31,
   -- 17: x7 := the next number, from a or from b, or to the end
   .bgeu 15 14 4, .slli 6 15 3, .alu 1 6 11 6, .jal 0 9,
   .alu 2 7 15 14, .ld 5 31 0, .bgeu 7 5 2, .jal 0 2, .jal 0 22,
   .slli 6 7 3, .ld 5 31 8, .alu 1 6 5 6,
   .ld 7 6 0,
   -- 30: is c full?
   .addi 5 0 1, .slli 5 5 21, .ld 6 31 16, .bgeu 6 5 2, .jal 0 2, .jal 0 ((6 : Nat) - ((L + 35 : Nat) : Int)),
   -- 36: the length grows, and x7 is written behind the last number
   .addi 5 6 1, .sd 5 31 16, .slli 6 6 3, .alu 1 6 10 6, .sd 7 6 0,
   .ld 5 31 32, .addi 5 5 (-1), .sd 5 31 32, .addi 5 0 1, .alu 1 15 15 5, .jal 0 (-33),
   -- 47, the end
   .ld 5 31 16, .sd 5 10 (-16), .addi 5 10 (-16), .addi 31 31 32, .sd 5 31 0, .jalr 0 1]

/-! ## 3. what it does to memory -/
/-- word i of the list at p, as the code computes its address -/
def at8 (p i : UInt64) : Nat := (p + (16 : UInt64) + (i <<< (3 : UInt64))).toNat
def nextM (hb : Nat) (H : Hp) (a la b lb i : UInt64) : Option (Option UInt64) :=
  if i.toNat < la.toNat then (hread hb H (at8 a i)).map some else
  if (i - la).toNat < lb.toNat then (hread hb H (at8 b (i - la))).map some else some none
def go (hb : Nat) (c a la b lb : UInt64) : Nat → Hp → UInt64 → UInt64 → Except Fail (UInt64 × Hp)
  | 0, H, lc, _ => .ok (lc, H)
  | n + 1, H, lc, i => match nextM hb H a la b lb i with
    | none => .error .stuck
    | some none => .ok (lc, H)
    | some (some x) => if κC ≤ lc.toNat then .error .cap else match hput hb H (at8 c lc) x with
      | none => .error .stuck
      | some H' => go hb c a la b lb n H' (lc + 1) (i + 1)
def run (hb : Nat) (ws : List UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [n, c, a, b, i] => (ofO .stuck (hread hb H a.toNat)).bind fun la => (ofO .stuck (hread hb H b.toNat)).bind fun lb => (ofO .stuck (hread hb H c.toNat)).bind fun lc =>
    (go hb c a la b lb n.toNat H lc i).bind fun r => ofO .stuck ((hput hb r.2 c.toNat r.1).map fun H' => ([c], H'))
  | _ => .error .stuck

/-! ## 4. the code does that -/
/-- what the loop leaves as it is: `s` = the state at the call -/
structure Core (hb top : Nat) (c a la b lb : UInt64) (s st : St) : Prop where
  x10 : st.x 10 = c + 16
  x11 : st.x 11 = a + 16
  x14 : st.x 14 = la
  m0 : st.m (s.x 31).toNat = lb
  m8 : st.m ((s.x 31).toNat + 8) = b + 16
  same : ∀ r, r ∈ [0, 1, 8, 28, 29, 30, 31] → st.x r = s.x r
  mem : ∀ y, y < hb ∨ (s.x 31).toNat + 40 ≤ y → st.m y = s.m y
  b : st.b = s.b
  ly : st.ly = s.ly

section
variable {KL : LayW} {C : List J} {hb E0 L top : Nat} {c a la b lb : UInt64} {s st : St} {H : Hp}
/-- the registers of the loop -/
theorem Core.put (h : Core hb top c a la b lb s st) {r : Nat} (hr : r ∈ [5, 6, 7, 15]) (w : UInt64) : Core hb top c a la b lb s (put st r w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 15 := by simpa using hr
  refine ⟨?_, ?_, ?_, h4, h5, fun q hq => ?_, h7, h8, h9⟩
  all_goals first
    | (rw [put_x, ite_eq_right (by omega)]; assumption)
    | (have hq' := hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'; rw [put_x, ite_eq_right (by omega)]; exact h6 q hq)
/-- a write into the heap, which ends below the stack, or into one of the places for n and the length -/
theorem Core.poke (h : Core hb top c a la b lb s st) {y : Nat} (hy : hb ≤ y ∧ (y < (s.x 31).toNat ∨ ((s.x 31).toNat + 16 ≤ y ∧ y < (s.x 31).toNat + 40))) (w : UInt64) :
    Core hb top c a la b lb s (poke st y w) :=
  ⟨h.x10, h.x11, h.x14, (ite_eq_right (by omega)).trans h.m0, (ite_eq_right (by omega)).trans h.m8, h.same, fun z hz => (ite_eq_right (by omega)).trans (h.mem z hz), h.b, h.ly⟩

/-- words 17 to 29 find the next number -/
theorem find (hC : At C L (code L)) (hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18) (h : Core hb top c a la b lb s st) (M : Mid KL C hb E0 st H)
    (wk : ∀ j, j < 5 → wok KL ((s.x 31).toNat + 8 * j)) {i : UInt64} (hi : st.x 15 = i) {o : Option UInt64} (ho : nextM hb H a la b lb i = some o) :
    ∃ st', SStarX KL C (L + 17, st) (match o with | none => L + 47 | some _ => L + 30, st') ∧ Core hb top c a la b lb s st' ∧ Mid KL C hb E0 st' H ∧
      st'.x 15 = i ∧ st'.m = st.m ∧ ∀ x, o = some x → st'.x 7 = x := by
  have w := fun i (hi : i < 53) => hC i hi
  have w17 := w 17 (by decide); have w18 := w 18 (by decide); have w19 := w 19 (by decide); have w20 := w 20 (by decide); have w21 := w 21 (by decide); have w22 := w 22 (by decide)
  have w23 := w 23 (by decide); have w24 := w 24 (by decide); have w25 := w 25 (by decide); have w26 := w 26 (by decide); have w27 := w 27 (by decide); have w28 := w 28 (by decide)
  have w29 := w 29 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ] at w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29
  have x31 : st.x 31 = s.x 31 := h.same _ (by decide)
  have wk0 := wk 0 (by decide); have wk8 := wk 1 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at wk0 wk8
  -- the read at word 29
  have rd : ∀ (st1 : St) (p j x : UInt64), Core hb top c a la b lb s st1 → Mid KL C hb E0 st1 H → st1.x 15 = i → st1.m = st.m →
      st1.x 6 = p + 16 + (j <<< (3 : UInt64)) → hread hb H (at8 p j) = some x → ∃ st', SStarX KL C (L + 29, st1) (L + 30, st') ∧ Core hb top c a la b lb s st' ∧ Mid KL C hb E0 st' H ∧
      st'.x 15 = i ∧ st'.m = st.m ∧ st'.x 7 = x := fun st1 p j x C1 M1 q15 qm q6 hr => by
    obtain ⟨m, wk⟩ := M1.word hr
    refine ⟨Templates.put st1 7 x, ?_, C1.put (by decide) x, M1.put (by decide) x, by simpa using q15, by simpa using qm, by simp⟩
    refine SStarX.ld w29 (at8 p j) (by rw [q6]; simp [at8]) wk (by decide) ?_
    rw [m]; exact .refl _
  unfold nextM at ho
  by_cases h1 : i.toNat < la.toNat
  · rw [ite_eq_left h1] at ho
    obtain ⟨x, hr, rfl⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨st', r, C', M', q1, q2, q4⟩ := rd (Templates.put (Templates.put st 6 (i <<< (3 : UInt64))) 6 (a + 16 + (i <<< (3 : UInt64)))) a i x ((h.put (by decide) _).put (by decide) _)
      ((M.put (by decide) _).put (by decide) _) (by simpa using hi) (by simp) (by simp) hr
    refine ⟨st', ?_, C', M', q1, q2, fun y hy => by cases hy; exact q4⟩
    refine SStarX.bgeu (off := 4) w17 (by decide) (fun q => absurd q (by rw [hi, h.x14]; omega)) fun _ => ?_
    refine SStarX.slli w18 (by decide) ?_
    rw [hi]
    refine SStarX.alu w19 (by decide) ?_
    refine SStarX.jmp w20 (L + 29) (by omega) (by omega) ?_
    simpa [aluf, OpTab.row, h.x11] using r
  · rw [ite_eq_right h1] at ho
    have go : ∀ z, SStarX KL C (L + 23, Templates.put (Templates.put st 7 (i - la)) 5 lb) z → SStarX KL C (L + 17, st) z := fun z q => by
      refine SStarX.bgeu (off := 4) w17 (by decide) (fun _ => ?_) fun q' => absurd q' (by rw [hi, h.x14]; omega)
      refine SStarX.alu w21 (by decide) ?_
      refine SStarX.ld w22 (s.x 31).toNat (by simp [x31]) wk0 (by decide) ?_
      simpa [aluf, OpTab.row, hi, h.x14, h.m0] using q
    by_cases h2 : (i - la).toNat < lb.toNat
    · rw [ite_eq_left h2] at ho
      obtain ⟨x, hr, rfl⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨st', r, C', M', q1, q2, q4⟩ := rd (Templates.put (Templates.put (Templates.put (Templates.put (Templates.put st 7 (i - la)) 5 lb) 6 ((i - la) <<< (3 : UInt64))) 5 (b + 16)) 6
          (b + 16 + ((i - la) <<< (3 : UInt64)))) b (i - la) x
        (((((h.put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _)
        (((((M.put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _) (by simpa using hi) (by simp) (by simp) hr
      refine ⟨st', go _ ?_, C', M', q1, q2, fun y hy => by cases hy; exact q4⟩
      refine SStarX.bgeu (off := 2) w23 (by decide) (fun q => absurd q (by simp; omega)) fun _ => ?_
      refine SStarX.jmp w24 (L + 26) (by omega) (by omega) ?_
      refine SStarX.slli w26 (by decide) ?_
      refine SStarX.ld w27 ((s.x 31).toNat + 8) (by simp [x31]) wk8 (by decide) ?_
      refine SStarX.alu w28 (by decide) ?_
      simpa [aluf, OpTab.row, h.m8] using r
    · rw [ite_eq_right h2] at ho; cases ho
      refine ⟨Templates.put (Templates.put st 7 (i - la)) 5 lb, go _ ?_, (h.put (by decide) _).put (by decide) _, (M.put (by decide) _).put (by decide) _, by simpa using hi, by simp,
        fun _ q => by cases q⟩
      refine SStarX.bgeu (off := 2) w23 (by decide) (fun _ => ?_) fun q => absurd q (by simp; omega)
      exact SStarX.jmp w25 (L + 47) (by omega) (by omega) (.refl _)

/-- the loop -/
theorem loop (hC : At C L (code L)) (hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18) (hc8 : c.toNat % 8 = 0) (hts : top ≤ (s.x 31).toNat ∧ hb ≤ top)
    (wk : ∀ j, j < 5 → wok KL ((s.x 31).toNat + 8 * j)) : ∀ (n : Nat) (H : Hp) (lc i : UInt64) (st : St),
    Core hb top c a la b lb s st → Mid KL C hb E0 st H → H.top = top → (st.m ((s.x 31).toNat + 32)).toNat = n → st.m ((s.x 31).toNat + 16) = lc → st.x 15 = i →
    (∀ lc' H', go hb c a la b lb n H lc i = .ok (lc', H') → ∃ st', SStarX KL C (L + 13, st) (L + 47, st') ∧ Core hb top c a la b lb s st' ∧ Mid KL C hb E0 st' H' ∧
      H'.top = top ∧ st'.m ((s.x 31).toNat + 16) = lc') ∧
    (∀ fk, fk ≠ .stuck → go hb c a la b lb n H lc i = .error fk → ∃ st', SStarX KL C (L + 13, st) (stubW fk, st') ∧ Core hb top c a la b lb s st') := by
  have w := fun i (hi : i < 53) => hC i hi
  have w13 := w 13 (by decide); have w14 := w 14 (by decide); have w15 := w 15 (by decide); have w16 := w 16 (by decide); have w30 := w 30 (by decide); have w31 := w 31 (by decide)
  have w32 := w 32 (by decide); have w33 := w 33 (by decide); have w34 := w 34 (by decide); have w35 := w 35 (by decide); have w36 := w 36 (by decide); have w37 := w 37 (by decide)
  have w38 := w 38 (by decide); have w39 := w 39 (by decide); have w40 := w 40 (by decide); have w41 := w 41 (by decide); have w42 := w 42 (by decide); have w43 := w 43 (by decide)
  have w44 := w 44 (by decide); have w45 := w 45 (by decide); have w46 := w 46 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ] at w13 w14 w15 w16 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46
  have wk16 := wk 2 (by decide); have wk32 := wk 4 (by decide)
  simp only [Nat.reduceMul] at wk16 wk32
  have hs64 := (s.x 31).toNat_lt
  intro n
  induction n with
  | zero =>
    intro H lc i st K M ht h16 h17 h15
    refine ⟨fun lc' H' q => ?_, fun fk hk q => by cases q⟩
    cases q
    have x31 : st.x 31 = s.x 31 := K.same _ (by decide)
    refine ⟨Templates.put st 5 (st.m ((s.x 31).toNat + 32)), ?_, K.put (by decide) _, M.put (by decide) _, ht, h17⟩
    refine SStarX.ld w13 ((s.x 31).toNat + 32) (by simp [x31]) wk32 (by decide) ?_
    refine SStarX.beq (off := 2) w14 (by decide) (fun _ => ?_) fun q => absurd (UInt64.toNat_inj.1 (by simp [M.x0, h16])) q
    exact SStarX.jmp w16 (L + 47) (by omega) (by omega) (.refl _)
  | succ n ih =>
    intro H lc i st K M ht h16 h17 h15
    have x31 : st.x 31 = s.x 31 := K.same _ (by decide)
    have go1 : ∀ z, SStarX KL C (L + 17, Templates.put st 5 (st.m ((s.x 31).toNat + 32))) z → SStarX KL C (L + 13, st) z := fun z q => by
      refine SStarX.ld w13 ((s.x 31).toNat + 32) (by simp [x31]) wk32 (by decide) ?_
      refine SStarX.beq (off := 2) w14 (by decide) (fun q => absurd (congrArg UInt64.toNat q) (by simp [M.x0, h16])) fun _ => ?_
      exact SStarX.jmp w15 (L + 17) (by omega) (by omega) q
    simp only [go]
    cases ho : nextM hb H a la b lb i with
    | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
    | some o =>
    obtain ⟨s1, r1, K1, M1, q15, qm, q7⟩ := find hC hlen (K.put (r := 5) (by decide) (st.m ((s.x 31).toNat + 32))) (M.put (r := 5) (by decide) _) wk (by simpa using h15) ho
    rw [put_m] at qm
    cases o with
    | none =>
      refine ⟨fun lc' H' q => ?_, fun fk hk q => by cases q⟩
      cases q; exact ⟨s1, go1 _ r1, K1, M1, ht, by rw [qm]; exact h17⟩
    | some x =>
    have q7 := q7 x rfl
    simp only at r1 ⊢
    have y31 : s1.x 31 = s.x 31 := K1.same _ (by decide)
    -- words 30 to 32: x5 := the capacity, x6 := the length
    have K5 := ((K1.put (r := 5) (by decide) 1).put (r := 5) (by decide) 2097152).put (r := 6) (by decide) lc
    have M5 := ((M1.put (r := 5) (by decide) 1).put (r := 5) (by decide) 2097152).put (r := 6) (by decide) lc
    have go2 : ∀ z, SStarX KL C (L + 33, Templates.put (Templates.put (Templates.put s1 5 1) 5 2097152) 6 lc) z → SStarX KL C (L + 13, st) z := fun z q => by
      refine go1 _ (r1.trans ?_)
      refine SStarX.addi w30 1 (by simp [M1.x0]) (by omega) (by decide) ?_
      refine SStarX.slli w31 (by decide) ?_
      rw [show (Templates.put s1 5 (UInt64.ofNat 1)).x 5 = 1 from rfl, show (1 : UInt64) <<< (21 : Nat).toUInt64 = 2097152 by decide]
      refine SStarX.ld w32 ((s.x 31).toNat + 16) (by simp [y31]) wk16 (by decide) ?_
      rw [put_m, put_m, qm, h17]
      exact q
    generalize hs2 : Templates.put (Templates.put (Templates.put s1 5 1) 5 2097152) 6 lc = s2 at K5 M5 go2
    have y5 : (s2.x 5).toNat = κC := by subst hs2; rw [put_x, ite_eq_right (by decide), put_x, ite_eq_left rfl]; decide
    have y6 : s2.x 6 = lc := by subst hs2; simp
    have y7 : s2.x 7 = x := by subst hs2; simpa using q7
    have y15 : s2.x 15 = i := by subst hs2; simpa using q15
    have ym : s2.m = st.m := by subst hs2; exact qm
    have z31 : s2.x 31 = s.x 31 := K5.same _ (by decide)
    by_cases hf : κC ≤ lc.toNat
    · rw [ite_eq_left hf]
      refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
      cases q
      refine ⟨s2, go2 _ ?_, K5⟩
      refine SStarX.bgeu (off := 2) w33 (by decide) (fun _ => ?_) fun q => absurd q (by rw [y5, y6]; omega)
      exact SStarX.jmp w35 6 (by omega) (by omega) (.refl _)
    · rw [ite_eq_right hf]
      cases hp : hput hb H (at8 c lc) x with
      | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
      | some H1 =>
      obtain ⟨p1, rfl⟩ := hput_some hp
      have κ : κC = 2097152 := rfl
      have p8 : at8 c lc % 8 = 0 := by unfold at8; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
      have hnl : n < 2 ^ 64 := by have := (st.m ((s.x 31).toNat + 32)).toNat_lt; omega
      have hn : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt hnl
      have K6 := (((K5.put (r := 5) (by decide) (lc + 1)).poke (y := (s.x 31).toNat + 16) (by omega) (lc + 1)).put (r := 6) (by decide) (lc <<< (3 : UInt64))).put (r := 6) (by decide)
        (c + 16 + (lc <<< (3 : UInt64)))
      have M6 := (((M5.put (r := 5) (by decide) (lc + 1)).stack (a := (s.x 31).toNat + 16) (by omega) (lc + 1)).put (r := 6) (by decide) (lc <<< (3 : UInt64))).put (r := 6) (by decide)
        (c + 16 + (lc <<< (3 : UInt64)))
      obtain ⟨wkc, M7⟩ := M6.write x p1.1 p1.2 p8
      have K7 := K6.poke (y := at8 c lc) (by omega) x
      have K8 := ((((K7.put (r := 5) (by decide) (st.m ((s.x 31).toNat + 32))).put (r := 5) (by decide) (UInt64.ofNat n)).poke (y := (s.x 31).toNat + 32) (by omega) (UInt64.ofNat n)).put (r := 5) (by decide) 1).put
        (r := 15) (by decide) (i + 1)
      have M8 := ((((M7.put (r := 5) (by decide) (st.m ((s.x 31).toNat + 32))).put (r := 5) (by decide) (UInt64.ofNat n)).stack (a := (s.x 31).toNat + 32) (by show H.top ≤ _; omega) (UInt64.ofNat n)).put (r := 5)
        (by decide) 1).put (r := 15) (by decide) (i + 1)
      have IH := ih _ (lc + 1) (i + 1) _ K8 M8 ht (by simpa using hn) (by simp only [put_m, poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by trivial)]) (by simp)
      have go3 : ∀ z, SStarX KL C (L + 13, Templates.put (Templates.put (Templates.poke (Templates.put (Templates.put (Templates.poke (Templates.put (Templates.put (Templates.poke (Templates.put s2 5 (lc + 1))
          ((s.x 31).toNat + 16) (lc + 1)) 6 (lc <<< (3 : UInt64))) 6 (c + 16 + (lc <<< (3 : UInt64)))) (at8 c lc) x) 5 (st.m ((s.x 31).toNat + 32))) 5 (UInt64.ofNat n)) ((s.x 31).toNat + 32) (UInt64.ofNat n)) 5 1) 15 (i + 1)) z →
          SStarX KL C (L + 13, st) z := fun z q => by
        refine go2 _ ?_
        refine SStarX.bgeu (off := 2) w33 (by decide) (fun q => absurd q (by rw [y5, y6]; omega)) fun _ => ?_
        refine SStarX.jmp w34 (L + 36) (by omega) (by omega) ?_
        refine SStarX.addi w36 (lc.toNat + 1) (by simp [y6]) (by omega) (by decide) ?_
        rw [show UInt64.ofNat (lc.toNat + 1) = lc + 1 by simp]
        refine SStarX.sd w37 ((s.x 31).toNat + 16) (by simp [z31]) wk16 (by decide) ?_
        rw [show (Templates.put s2 5 (lc + 1)).x 5 = lc + 1 from rfl]
        refine SStarX.slli w38 (by decide) ?_
        rw [show (Templates.poke (Templates.put s2 5 (lc + 1)) ((s.x 31).toNat + 16) (lc + 1)).x 6 = lc by simpa using y6]
        refine SStarX.alu w39 (by decide) ?_
        rw [show aluf 1 ((Templates.put (Templates.poke (Templates.put s2 5 (lc + 1)) ((s.x 31).toNat + 16) (lc + 1)) 6 (lc <<< (3 : Nat).toUInt64)).x 10)
            ((Templates.put (Templates.poke (Templates.put s2 5 (lc + 1)) ((s.x 31).toNat + 16) (lc + 1)) 6 (lc <<< (3 : Nat).toUInt64)).x 6) = c + 16 + (lc <<< (3 : UInt64)) by
          simp [aluf, OpTab.row, K5.x10]]
        refine SStarX.sd w40 (at8 c lc) (by simp [at8]) wkc (by decide) ?_
        rw [show (Templates.put (Templates.put (Templates.poke (Templates.put s2 5 (lc + 1)) ((s.x 31).toNat + 16) (lc + 1)) 6 (lc <<< (3 : Nat).toUInt64)) 6 (c + 16 + (lc <<< (3 : UInt64)))).x 7 = x by simpa using y7]
        refine SStarX.ld w41 ((s.x 31).toNat + 32) (by simp [z31]) wk32 (by decide) ?_
        rw [show CallProbe.St.m _ ((s.x 31).toNat + 32) = st.m ((s.x 31).toNat + 32) by
          simp only [put_m, poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ym]]
        refine SStarX.addi w42 n (by rw [put_x, ite_eq_left rfl, h16]; omega) hnl (by decide) ?_
        refine SStarX.sd w43 ((s.x 31).toNat + 32) (by simp [z31]) wk32 (by decide) ?_
        refine SStarX.addi w44 1 (by simp [M5.x0]) (by omega) (by decide) ?_
        refine SStarX.alu w45 (by decide) ?_
        refine SStarX.jmp w46 (L + 13) (by omega) (by omega) ?_
        simpa [aluf, OpTab.row, y15] using q
      exact ⟨fun lc' H' q => by obtain ⟨st', r, rest⟩ := IH.1 lc' H' q; exact ⟨st', go3 _ r, rest⟩,
        fun fk hk q => by obtain ⟨st', r, rest⟩ := IH.2 fk hk q; exact ⟨st', go3 _ r, rest⟩⟩
end

theorem placed : Placed 5 1 code (noStack run) := by
  refine placed_of (fun L i hi => ?_) (fun L => by simp [code]) (fun L => rfl) fun KL C IG hb E0 L hH hC s args H ret h => ?_
  · simp only [code, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [GoodX, GoodW]
  have hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18 := ⟨by have := At.len hC (by simp [code]); simpa [code] using this, hH.len⟩
  have w := fun i (hi : i < 53) => hC i hi
  have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide); have w4 := w 4 (by decide); have w5 := w 5 (by decide)
  have w6 := w 6 (by decide); have w7 := w 7 (by decide); have w8 := w 8 (by decide); have w9 := w 9 (by decide); have w10 := w 10 (by decide); have w11 := w 11 (by decide)
  have w12 := w 12 (by decide); have w47 := w 47 (by decide); have w48 := w 48 (by decide); have w49 := w 49 (by decide); have w50 := w 50 (by decide); have w51 := w 51 (by decide); have w52 := w 52 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w47 w48 w49 w50 w51 w52
  have hns : ¬ (s.x 31).toNat < H.top := by have := h.heap.topSp; omega
  have hl := h.len; have h8 := h.heap.top8; have h3 := h.sp8; have hrm := h.room; have h62 := hH.e62; have htp := h.heap.topSp; have hbt := h.heap.hbTop
  match args, hl with
  | [n, c, a, b, i], _ =>
  have g0 := h.arg 0 (by omega); have g1 := h.arg 1 (by omega); have g2 := h.arg 2 (by omega); have g3 := h.arg 3 (by omega); have g4 := h.arg 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceSub, Nat.add_zero] at g0 g1 g2 g3 g4
  have s0 := h.slot (i := 0) (by decide); have s1 := h.slot (i := 1) (by decide); have s2 := h.slot (i := 2) (by decide); have s3 := h.slot (i := 3) (by decide)
  have s4 := h.slot (i := 4) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at s0 s1 s2 s3 s4
  have e : (noStack run).run hb [n, c, a, b, i] (s.x 31).toNat H = run hb [n, c, a, b, i] H := ite_eq_right hns
  rw [e]; simp only [run]
  cases ha : hread hb H a.toNat with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some la =>
  cases hb' : hread hb H b.toNat with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some lb =>
  cases hc : hread hb H c.toNat with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some lc =>
  obtain ⟨ma, wa, ra, -⟩ := h.word ha
  obtain ⟨mb, wb, rb, -⟩ := h.word hb'
  obtain ⟨mc, wc, rc, -⟩ := h.word hc
  simp only [ofO, Except.bind]
  -- the thirteen words in front of the loop
  have M0 := h.mid hH (by decide)
  obtain ⟨st, r0, K, M, q16, q17, q15⟩ : ∃ st, SStarX KL C (L, s) (L + 13, st) ∧ Core hb H.top c a la b lb s st ∧ Mid KL C hb E0 st H ∧ st.m ((s.x 31).toNat + 32) = n ∧
      st.m ((s.x 31).toNat + 16) = lc ∧ st.x 15 = i := by
    have p16 : ∀ p : UInt64, UInt64.ofNat (p.toNat + 16) = p + 16 := fun p => by simp
    refine ⟨poke (poke (poke (put (put (put (put (put (put (put (put (put (put s 10 c) 11 a) 7 b) 15 i) 14 la) 6 lb) 5 lc) 11 (a + 16)) 7 (b + 16)) 10 (c + 16)) (s.x 31).toNat lb)
      ((s.x 31).toNat + 8) (b + 16)) ((s.x 31).toNat + 16) lc, ?_, ⟨by simp, by simp, by simp, by simp, by simp, fun r hr => ?_, fun y hy => ?_, rfl, rfl⟩, ?_, by simp [g0], by simp, by simp⟩
    · refine SStarX.ld w0 ((s.x 31).toNat + 24) (by omega) s3 (by decide) ?_
      rw [g1]
      refine SStarX.ld w1 ((s.x 31).toNat + 16) (by simp) s2 (by decide) ?_
      rw [put_m, g2]
      refine SStarX.ld w2 ((s.x 31).toNat + 8) (by simp) s1 (by decide) ?_
      rw [put_m, put_m, g3]
      refine SStarX.ld w3 (s.x 31).toNat (by simp) s0 (by decide) ?_
      rw [put_m, put_m, put_m, g4]
      refine SStarX.ld w4 a.toNat (by simp) wa (by decide) ?_
      rw [put_m, put_m, put_m, put_m, ma]
      refine SStarX.ld w5 b.toNat (by simp) wb (by decide) ?_
      rw [put_m, put_m, put_m, put_m, put_m, mb]
      refine SStarX.ld w6 c.toNat (by simp) wc (by decide) ?_
      rw [put_m, put_m, put_m, put_m, put_m, put_m, mc]
      refine SStarX.addi w7 (a.toNat + 16) (by simp) (by omega) (by decide) ?_
      refine SStarX.addi w8 (b.toNat + 16) (by simp) (by omega) (by decide) ?_
      refine SStarX.addi w9 (c.toNat + 16) (by simp) (by omega) (by decide) ?_
      rw [p16, p16, p16]
      refine SStarX.sd w10 (s.x 31).toNat (by simp) s0 (by decide) ?_
      refine SStarX.sd w11 ((s.x 31).toNat + 8) (by simp) s1 (by decide) ?_
      refine SStarX.sd w12 ((s.x 31).toNat + 16) (by simp) s2 (by decide) ?_
      exact .refl _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [put_x, poke_x]; repeat rw [ite_eq_right (by omega)]
    · simp only [poke_m, put_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · refine Mid.stack (Mid.stack (Mid.stack ?_ htp _) (by omega) _) (by omega) _
      iterate 10 refine Mid.put ?_ (by decide) _
      exact M0
  have LP := loop (c := c) hC hlen wc.2.2 ⟨htp, hbt⟩ (fun j hj => h.slot hj) n.toNat H lc i st K M rfl (by rw [q16]) q17 q15
  have keep : ∀ {st' : St} {r : Nat}, Core hb H.top c a la b lb s st' → r ∈ [0, 1, 8, 28, 29, 30, 31] → st'.x r = s.x r := fun K hr => K.same _ hr
  cases hg : go hb c a la b lb n.toNat H lc i with
  | error fl =>
    refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
    cases q
    obtain ⟨st', r, K'⟩ := LP.2 _ hk hg
    exact ⟨st', r0.trans r, (keep K' (by decide)).trans h.x0, keep K' (by decide), keep K' (by decide), fun y hy => K'.mem y (.inr (by omega)), fun y hy => K'.mem y (.inl hy)⟩
  | ok r =>
  obtain ⟨l', H1⟩ := r
  obtain ⟨st', r, K', M', t1, q17'⟩ := LP.1 l' H1 hg
  simp only
  cases hp : hput hb H1 c.toNat l' with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some H2 =>
  obtain ⟨p1, rfl⟩ := hput_some hp
  refine ⟨fun vs H' q => ?_, fun fk hk q => by cases q⟩
  cases q
  obtain ⟨wk, M2⟩ := (M'.put (r := 5) (by decide) l').write l' p1.1 p1.2 wc.2.2
  have e31 : (UInt64.ofNat ((s.x 31).toNat + 32)).toNat = (s.x 31).toNat + 32 := toNat_ofNat_lt (by omega)
  have x31 : st'.x 31 = s.x 31 := keep K' (by decide)
  have M3 := (M2.put (r := 5) (by decide) c).keep (s' := poke (put (put (poke (put st' 5 l') c.toNat l') 5 c) 31 (UInt64.ofNat ((s.x 31).toNat + 32))) ((s.x 31).toNat + 32) c)
    (by simp [M'.x0]) (by simp) rfl rfl (by show (UInt64.ofNat _).toNat % 8 = 0; rw [e31]; omega) (by show (UInt64.ofNat _).toNat ≤ E0; rw [e31]; omega)
    (by show H1.top ≤ (UInt64.ofNat _).toNat; rw [e31]; omega) (by show (UInt64.ofNat _).toNat + 8 < _; rw [e31]; omega)
    (fun y q1 q2 => ite_eq_right (by have : y < H1.top := q2; omega))
  have mm : ∀ y, y < hb ∨ (s.x 31).toNat + 40 ≤ y → (poke (put (put (poke (put st' 5 l') c.toNat l') 5 c) 31 (UInt64.ofNat ((s.x 31).toNat + 32))) ((s.x 31).toNat + 32) c).m y = s.m y := fun y hy => by
    simp only [poke_m, put_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact K'.mem y (by omega)
  have c16 : (c + 16).toNat = c.toNat + 16 := by rw [UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl]; omega
  refine ⟨_, r0.trans (r.trans ?_), M3.x0, ?_, ?_, ?_, ?_, rfl, ?_, M3.heap, M3.cells, ?_, fun y hy => mm y (.inr hy), fun y hy => mm y (.inl hy)⟩
  · refine SStarX.ld w47 ((s.x 31).toNat + 16) (by simp [x31]) s2 (by decide) ?_
    rw [q17']
    refine SStarX.sd w48 c.toNat (by rw [put_x, ite_eq_right (by decide), K'.x10, c16]; omega) wk (by decide) ?_
    refine SStarX.addi w49 c.toNat (by rw [poke_x, put_x, ite_eq_right (by decide), K'.x10, c16]; omega) (UInt64.toNat_lt _) (by decide) ?_
    refine SStarX.addi w50 ((s.x 31).toNat + 32) (by simp [x31]) (by omega) (by decide) ?_
    refine SStarX.sd w51 ((s.x 31).toNat + 32) (by simp only [put_x, ite_true]; omega) s4 (by decide) ?_
    rw [UInt64.ofNat_toNat]
    have ll : st'.lo = s.lo := CallProbe.St.w_eq K'.ly
    refine SStarX.ret w52 (n := ret) ?_ ?_ ?_
    · show st'.x 1 = UInt64.ofNat (st'.b + st'.lo ret); rw [keep K' (by decide), K'.b, ll]; exact h.link
    · show st'.b + st'.lo ret < _; rw [K'.b, ll]; exact h.link64
    · exact K'.b.trans h.base
  · simpa using keep K' (r := 8) (by decide)
  · simpa using keep K' (r := 28) (by decide)
  · simpa using keep K' (r := 29) (by decide)
  · show (UInt64.ofNat _).toNat = _; rw [e31]; omega
  · intro j hj; rw [show j = 0 by omega]; exact ite_eq_left (by omega)
  · intro _; show c = if (UInt64.ofNat _).toNat = _ then c else _; rw [e31, ite_eq_left rfl]

/-! ## 5. on memory it is what the def says -/
/-- the number that the loop appends in round i -/
def next (a b : List UInt64) (i : UInt64) : Option UInt64 :=
  if i.toNat < a.length then some (a.getD i.toNat 0) else
  if (i - UInt64.ofNat a.length).toNat < b.length then some (b.getD (i - UInt64.ofNat a.length).toNat 0) else none
/-- the value of the def -/
def app (a b : List UInt64) : Nat → List UInt64 → UInt64 → Except Stop (List UInt64)
  | 0, l, _ => .ok l
  | n + 1, l, i => match next a b i with
    | none => .ok l
    | some x => if l.length < κC then app a b n (l ++ [x]) (i + 1) else .error .cap

theorem lt_len {i : UInt64} {l : List UInt64} (h : l.length < 2 ^ 64) : (i < UInt64.ofNat l.length) = (i.toNat < l.length) := by
  rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt h]

def stepOf : Nd → Nd | .loop _ s => s | x => x
theorem step (cx : Ctx) (hc : cx.κ = κC) (a b : List UInt64) (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64) (l : List UInt64) (i u : UInt64) :
    ev cx (stepOf d.body) [.w u, .b l, .b a, .b b, .w i] = match next a b i with
      | none => .ok (.inl [.b l])
      | some x => if l.length < κC then .ok (.inr [.b (l ++ [x]), .b a, .b b, .w (i + 1)]) else .error .cap := by
  have e1 := lt_len (i := i) ha
  have e2 := lt_len (i := i - UInt64.ofNat a.length) hb
  simp only [next]
  by_cases hl : l.length < κC <;> by_cases h1 : i.toNat < a.length
  · simp [d, stepOf, bind, Except.bind, ev, evL, val, prim, push, binop, pure, Except.pure, hc, e1, h1, hl]
  · by_cases h2 : (i - UInt64.ofNat a.length).toNat < b.length <;>
      simp [d, stepOf, bind, Except.bind, ev, evL, val, prim, push, binop, pure, Except.pure, hc, e1, h1, e2, h2, hl]
  · simp [d, stepOf, bind, Except.bind, ev, evL, val, prim, push, binop, pure, Except.pure, hc, e1, h1, hl]
  · by_cases h2 : (i - UInt64.ofNat a.length).toNat < b.length <;>
      simp [d, stepOf, bind, Except.bind, ev, evL, val, prim, push, binop, pure, Except.pure, hc, e1, h1, e2, h2, hl]

theorem mean_loop {fz fs : List W → Out} {a b : List UInt64} (h0 : ∀ l i u, fz [.w u, .b l, .b a, .b b, .w i] = .ok (.inl [.b l]))
    (h1 : ∀ l i u, fs [.w u, .b l, .b a, .b b, .w i] = match next a b i with
      | none => .ok (.inl [.b l])
      | some x => if l.length < κC then .ok (.inr [.b (l ++ [x]), .b a, .b b, .w (i + 1)]) else .error .cap) : ∀ (n : Nat) (l : List UInt64) (i u : UInt64),
    loopRun fz fs n [.w u, .b l, .b a, .b b, .w i] = (app a b n l i).map fun l' => [.b l']
  | 0, l, i, u => by simp [loopRun, h0, val, app, Except.map]
  | n + 1, l, i, u => by
    rw [loopRun, app]
    simp only [setSlots, bind, Except.bind, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, List.take_zero, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero, h1]
    cases next a b i with
    | none => rfl
    | some x =>
      by_cases hl : l.length < κC
      · simp [hl, mean_loop h0 h1 n]
      · simp [hl, Except.map]

theorem mean (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (n i : UInt64) (c a b : List UInt64) (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64) :
    defMeanX inp κC ms d [.w n, .b c, .b a, .b b, .w i] = (app a b n.toNat c i).map fun l => [.b l] := by
  have key : ∀ ms', defMean inp κC ms' d [.w n, .b c, .b a, .b b, .w i] = (app a b n.toNat c i).map fun l => [.b l] := fun ms' => by
    have h := mean_loop (fz := fun e => ev ⟨inp, κC, ms'⟩ (.loc 1 1) e) (fs := fun e => ev ⟨inp, κC, ms'⟩ (stepOf d.body) e) (a := a) (b := b)
      (fun l i u => by simp [ev]) (fun l i u => step _ rfl a b ha hb l i u) n.toNat c i n
    have e : ev ⟨inp, κC, ms'⟩ d.body [.w n, .b c, .b a, .b b, .w i] =
        (loopRun (fun e => ev ⟨inp, κC, ms'⟩ (.loc 1 1) e) (fun e => ev ⟨inp, κC, ms'⟩ (stepOf d.body) e) n.toNat [.w n, .b c, .b a, .b b, .w i]).map .inl := by
      simp only [d, stepOf, ev]; generalize loopRun _ _ _ _ = r; cases r <;> rfl
    rw [h] at e
    simp only [defMean]; rw [show [.w n, .b c, .b a, .b b, .w i] ++ List.replicate (d.nslots - d.npw) (.w 0) = [W.w n, .b c, .b a, .b b, .w i] from rfl, e]
    cases app a b n.toNat c i <;> rfl
  rw [show defMeanX inp κC ms d [.w n, .b c, .b a, .b b, .w i] = defMeanR inp κC ms d (n.toNat + 1) [.w n, .b c, .b a, .b b, .w i] from rfl, defMeanR]
  exact key _

theorem shl3 (i : UInt64) : (i <<< (3 : UInt64)).toNat = i.toNat * 8 % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
theorem at8_eq {p i : UInt64} (hi : i.toNat < κC) (hp : p.toNat + 8 * κC < 2 ^ 62) : at8 p i = p.toNat + 16 + 8 * i.toNat := by
  unfold at8; rw [UInt64.toNat_add, UInt64.toNat_add, shl3, show (16 : UInt64).toNat = 16 from rfl]; omega

/-- the heap in the loop: `H0` is the one at the start; the list at c, `l0` there, has the numbers `l` now, but its length is still the old one -/
structure Mids (hb : Nat) (c : UInt64) (l0 : List UInt64) (H0 H : Hp) (l : List UInt64) : Prop where
  buf : BufAt hb κC H c l0
  top : H.top = H0.top
  rest : ∀ y, ¬ WrBuf κC c y → H.m y = H0.m y
  room : l0.length ≤ l.length ∧ l.length ≤ κC
  cell : ∀ j (h : j < l.length), H.m (c.toNat + 16 + 8 * j) = some l[j]

section
variable {hb : Nat} {c a b : UInt64} {l0 A B : List UInt64} {H0 : Hp}
/-- a number of a lent list: it is not in the list that is written -/
theorem read_lent {H : Hp} {l X : List UInt64} {p i : UInt64} (h : Mids hb c l0 H0 H l) (hX : BufAt hb κC H0 p X)
    (hd : p.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ p.toNat) (hi : i.toNat < X.length) : hread hb H (at8 p i) = some (X.getD i.toNat 0) := by
  have hX := hX.flat.2; have := hX.2.2.1; have := hX.2.2.2.1; have := hX.2.2.2.2.1; have := hX.1; have := h.top
  rw [at8_eq (by omega) (by omega)]
  refine hread_of (by omega) (by omega) ?_
  rw [h.rest _ (by unfold WrBuf InBuf; omega), hX.2.2.2.2.2.2.2.2 _ hi]; simp [hi]

theorem next_ok {H : Hp} {l : List UInt64} (i : UInt64) (h : Mids hb c l0 H0 H l) (hA : BufAt hb κC H0 a A) (hB : BufAt hb κC H0 b B)
    (da : a.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ a.toNat) (db : b.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ b.toNat) :
    nextM hb H a (UInt64.ofNat A.length) b (UInt64.ofNat B.length) i = some (next A B i) := by
  have l1 := (read_len hA).2; have l2 := (read_len hB).2
  unfold nextM next; rw [l1, l2]
  by_cases h1 : i.toNat < A.length
  · rw [ite_eq_left h1, ite_eq_left h1, read_lent h hA da h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (i - UInt64.ofNat A.length).toNat < B.length
    · rw [ite_eq_left h2, ite_eq_left h2, read_lent h hB db h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]

theorem go_ok (hA : BufAt hb κC H0 a A) (hB : BufAt hb κC H0 b B)
    (da : a.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ a.toNat) (db : b.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ b.toNat) :
    ∀ (n : Nat) (H : Hp) (l : List UInt64) (i : UInt64), Mids hb c l0 H0 H l →
      (∃ l' H', app A B n l i = .ok l' ∧ go hb c a (UInt64.ofNat A.length) b (UInt64.ofNat B.length) n H (UInt64.ofNat l.length) i = .ok (UInt64.ofNat l'.length, H') ∧
        Mids hb c l0 H0 H' l') ∨
      (app A B n l i = .error .cap ∧ go hb c a (UInt64.ofNat A.length) b (UInt64.ofNat B.length) n H (UInt64.ofNat l.length) i = .error .cap)
  | 0, H, l, i, h => .inl ⟨l, H, rfl, rfl, h⟩
  | n + 1, H, l, i, h => by
    have κ : κC = 2097152 := rfl
    have hr := h.room
    have hl : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
    simp only [app, go]; rw [next_ok i h hA hB da db]
    cases next A B i with
    | none => exact .inl ⟨l, H, rfl, rfl, h⟩
    | some x =>
      simp only [hl]
      by_cases hf : l.length < κC
      · rw [ite_eq_left hf, ite_eq_right (by omega)]
        have b1 := h.buf.flat.2.1; have b2 := h.buf.flat.2.2.2.1; have b3 := h.buf.flat.2.2.2.2.1
        have e8 : at8 c (UInt64.ofNat l.length) = c.toNat + 16 + 8 * l.length := by rw [at8_eq (by omega) (by omega), hl]
        obtain ⟨H1, e1, B1, t1, v1, m1⟩ := write_free h.buf (i := l.length) ⟨hr.1, hf⟩ x
        rw [e8, e1]
        have := go_ok hA hB da db n H1 (l ++ [x]) (i + 1) ⟨B1, t1.trans h.top, fun y hy => (m1 y (fun e => hy (by unfold WrBuf InBuf; omega))).trans (h.rest y hy),
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun j hj => by
            simp only [List.length_append, List.length_cons, List.length_nil] at hj
            by_cases e : j < l.length
            · rw [m1 _ (by omega), h.cell j e, List.getElem_append_left e]
            · have e : j = l.length := by omega
              subst e; rw [v1]; simp⟩
        rwa [show UInt64.ofNat (l ++ [x]).length = UInt64.ofNat l.length + 1 by simp] at this
      · rw [ite_eq_right hf, ite_eq_left (by omega)]; exact .inr ⟨rfl, rfl⟩
end

theorem does (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (hb : Nat) :
    Does hb [.w, .b, .b, .b, .w] [0, 1, 2, 2, 0] [1] (defMeanX inp κC ms d) ((noStack run).run hb) := by
  refine noStack_does fun σ args ws H hS h8 hhb hk ⟨la, lw, hv, _, hx⟩ => ?_
  match args, ws, la, lw, hk with
  | [.w n', .b C, .b A, .b B, .w i'], [n, c, a, b, i], _, _, _ =>
    have h0 := hv 0 _ _ rfl rfl; have h1 := hv 1 _ _ rfl rfl; have h2 := hv 2 _ _ rfl rfl; have h3 := hv 3 _ _ rfl rfl; have h4 := hv 4 _ _ rfl rfl
    simp only [VR] at h0 h1 h2 h3 h4; subst h0 h4
    -- the list that is given is neither of the lent ones; those two may be the same
    have na : c ≠ a := hx 1 2 _ _ _ _ (by decide) rfl rfl rfl rfl rfl
    have nb : c ≠ b := hx 1 3 _ _ _ _ (by decide) rfl rfl rfl rfl rfl
    have dj : ∀ {p X}, σ p.toNat = some X → c ≠ p → p.toNat + 16 + 8 * κC ≤ c.toNat ∨ c.toNat + 16 + 8 * κC ≤ p.toNat := fun {p X} hp hne => by
      obtain ⟨_, F⟩ := hS
      have q := F.heap.2 _ _ (fun e => hne (UInt64.toNat_inj.1 e).symm) (by rw [hp]; rfl) (by rw [h1]; rfl)
      have hS : AHeap hb κC H σ := ⟨_, F⟩
      unfold ApartB at q; have r1 := (hS.buf hp).flat.1; have r2 := (hS.buf h1).flat.1; rwa [r1, r2] at q
    have hC := hS.buf h1; have hA := hS.buf h2; have hB := hS.buf h3
    have lA := hA.len.1; have lB := hB.len.1; have lC := hC.len.1
    have κ : κC = 2097152 := rfl
    have R := go_ok (c := c) (l0 := C) hA hB (dj h2 na) (dj h3 nb) n.toNat H C i
      ⟨hC, rfl, fun _ _ => rfl, ⟨Nat.le_refl _, lC⟩, fun j hj => hC.flat.2.2.2.2.2.2.2.2.2 j hj⟩
    have er : run hb [n, c, a, b, i] H = (go hb c a (UInt64.ofNat A.length) b (UInt64.ofNat B.length) n.toNat H (UInt64.ofNat C.length) i).bind fun r =>
        ofO .stuck ((hput hb r.2 c.toNat r.1).map fun H' => ([c], H')) := by
      simp only [run, (read_len hA).1, (read_len hB).1, (read_len hC).1, ofO, Except.bind]
    rw [mean inp ms n i C A B (by omega) (by omega), er]
    rcases R with ⟨l', H', e1, e2, M⟩ | ⟨e1, e2⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := M.buf.flat.2
      have hr := M.room
      have hw : hput hb H' c.toNat (UInt64.ofNat l'.length) = some ⟨H'.top, fun y => if y = c.toNat then some (UInt64.ofNat l'.length) else H'.m y⟩ := ite_eq_left ⟨b1, by omega⟩
      refine .inl ⟨[.b l'], [c], _, _, by rw [e1]; rfl, by rw [e2]; simp only [Except.bind, hw]; rfl,
        ⟨hS.write (H' := ⟨H'.top, fun y => if y = c.toNat then some (UInt64.ofNat l'.length) else H'.m y⟩) (x' := l') h1
          ⟨κC, ini_C, b1, b2, b3, b4, hr.2, b6, ite_eq_left rfl, (ite_eq_right (by omega)).trans b8, fun j hj => (ite_eq_right (by omega)).trans (M.cell j hj)⟩ M.top
          (by rw [hC.flat.1]; exact fun y hy => (ite_eq_right (fun e => hy (by unfold WrBuf InBuf; omega))).trans (M.rest y hy)), by have := M.top; simp only; omega, by have := M.top; simp only; omega, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩⟩
      · intro j e x u hj hx hu
        match j with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hu; subst hj hx hu
          exact ⟨by simp [VR, NanoMain.upd], by simp, fun _ _ _ => .inr ⟨1, C, rfl, rfl, rfl⟩⟩
        | j + 1 => simp at hj
      · intro j j' l1 l2 u u' hne hj hj'
        match j, j' with
        | 0, 0 => exact absurd rfl hne
        | 0, j' + 1 => simp at hj'
        | j + 1, _ => simp at hj
      · intro y _ hn
        have : c.toNat ≠ y := hn 1 C c rfl rfl rfl
        simp [NanoMain.upd, Ne.symm this]
    · exact .inr ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩

/-! ## 6. it does not matter where the heap lies -/
section
variable {δ hb : Nat} {H H' : Hp}
theorem at8_sh (hH : HR δ hb H H') (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {p p' : UInt64} (hp : p'.toNat = p.toNat + δ) (i : UInt64) :
    at8 p' i = at8 p i + δ ∨ (H.top ≤ at8 p i ∧ at8 p' i < hb + δ) := by
  obtain ⟨b1, b2, b3⟩ := hB
  have l := (i <<< (3 : UInt64)).toNat_lt; have lp := p.toNat_lt
  unfold at8; simp only [UInt64.toNat_add, hp, show (16 : UInt64).toNat = 16 from rfl]; omega
theorem read8_sh (hH : HR δ hb H H') (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {p p' : UInt64} (hp : p'.toNat = p.toNat + δ) (i : UInt64) :
    hread (hb + δ) H' (at8 p' i) = hread hb H (at8 p i) := by
  rcases at8_sh hH hB hδ hp i with e | ⟨e1, e2⟩
  · rw [e, hread_sh hH]
  · unfold hread; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem next_sh (hH : HR δ hb H H') (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {a a' b b' : UInt64} (ha : a'.toNat = a.toNat + δ) (hb' : b'.toNat = b.toNat + δ) (la lb i : UInt64) :
    nextM (hb + δ) H' a' la b' lb i = nextM hb H a la b lb i := by
  simp only [nextM, read8_sh hH hB hδ ha, read8_sh hH hB hδ hb']
theorem go_sh (hδ : δ ≤ 2 ^ 32) {c c' a a' b b' : UInt64} (hc : c'.toNat = c.toNat + δ) (ha : a'.toNat = a.toNat + δ) (hb' : b'.toNat = b.toNat + δ) (la lb : UInt64) :
    ∀ (n : Nat) (H H' : Hp) (lc i : UInt64), HR δ hb H H' → Bnd hb H → OutR (fun x x' => x' = x) δ hb H (go hb c a la b lb n H lc i) (go (hb + δ) c' a' la b' lb n H' lc i)
  | 0, _, _, _, _, hH, hB => ⟨rfl, hH, hB, Nat.le_refl _⟩
  | n + 1, H, H', lc, i, hH, hB => by
    simp only [go, next_sh hH hB hδ ha hb']
    cases nextM hb H a la b lb i with
    | none => rfl
    | some o => cases o with
      | none => exact ⟨rfl, hH, hB, Nat.le_refl _⟩
      | some x =>
        simp only
        by_cases hf : κC ≤ lc.toNat
        · rw [ite_eq_left hf, ite_eq_left hf]; rfl
        · rw [ite_eq_right hf, ite_eq_right hf]
          have key : (hput hb H (at8 c lc) x = none ∧ hput (hb + δ) H' (at8 c' lc) x = none) ∨
              ∃ H1 H1', hput hb H (at8 c lc) x = some H1 ∧ hput (hb + δ) H' (at8 c' lc) x = some H1' ∧ HR δ hb H1 H1' ∧ H1.top = H.top := by
            rcases at8_sh hH hB hδ hc lc with e | ⟨e1, e2⟩
            · rw [e]; exact hput_sh hH _ x
            · exact .inl ⟨ite_eq_right (by omega), ite_eq_right (by omega)⟩
          rcases key with ⟨e1, e2⟩ | ⟨H1, H1', e1, e2, h1, t1⟩ <;> rw [e1, e2]
          · rfl
          have := go_sh hδ hc ha hb' la lb n H1 H1' (lc + 1) (i + 1) h1 ⟨hB.1, by rw [t1]; exact hB.2.1, by rw [t1]; exact hB.2.2⟩
          rw [show H = ⟨H.top, H.m⟩ from rfl]
          revert this; simp only
          cases go hb c a la b lb n H1 (lc + 1) (i + 1) <;> cases go (hb + δ) c' a' la b' lb n H1' (lc + 1) (i + 1) <;> intro F
          · exact F
          · exact F
          · exact F
          · exact ⟨F.1, F.2.1, F.2.2.1, by have := F.2.2.2; rw [t1] at this; exact this⟩

theorem place (hδ : δ ≤ 2 ^ 32) : SimD δ hb [.w, .b, .b, .b, .w] [.b] ((noStack run).run hb) ((noStack run).run (hb + δ)) := by
  refine noStack_place fun args args' H H' hL hH hB => ?_
  have hl := LR.len hL
  match args, args', hl.1, hl.2, hL with
  | [n, c, a, b, i], [n', c', a', b', i'], _, _, ⟨h0, h1, h2, h3, h4, _⟩ =>
    simp only [WR] at h0 h1 h2 h3 h4; subst h0 h4
    simp only [run, h1, h2, h3, hread_sh hH]
    cases hread hb H a.toNat with
    | none => rfl
    | some la =>
    cases hread hb H b.toNat with
    | none => rfl
    | some lb =>
    cases hread hb H c.toNat with
    | none => rfl
    | some lc =>
    simp only [ofO, Except.bind]
    refine bind_sim (go_sh hδ h1 h2 h3 la lb _ H H' lc _ hH hB) fun x x' H1 H1' e hH1 hB1 ht => ?_
    subst e
    simp only
    rcases hput_sh hH1 c.toNat x' with ⟨e1, e2⟩ | ⟨H2, H2', e1, e2, h2, t2⟩ <;> rw [e1, e2]
    · rfl
    · exact ⟨⟨h1, trivial⟩, h2, ⟨hB1.1, by rw [t2]; exact hB1.2.1, by rw [t2]; exact hB1.2.2⟩, by rw [t2]; exact ht⟩
end

/-! ## 7. the entry of the table -/
def app2 : ByHand where
  name := "app"
  d := d
  sig := ([.w, .b, .b, .b, .w], [.b])
  take := [0, 1, 2, 2, 0]
  give := [1]
  code := code
  run := noStack run
  placed := placed
  does := does
  place := fun _ _ _ h => place h

/-- the same routine for callers that promise more: all three lists are given to it, so no two are the same.  It is proved too, but the compiler refuses it: it has found that
a and b are only lent, so there may be callers with a = b -/
def appGiven : ByHand := { app2 with
  take := [0, 1, 1, 1, 0]
  does := fun inp ms hb σ args ws H a1 a2 a3 a4 a5 => by
    obtain ⟨l1, l2, l3, l4, l5⟩ := a5
    have sub : ∀ j : Nat, ([0, 1, 2, 2, 0] : List Nat)[j]? = some 1 → ([0, 1, 1, 1, 0] : List Nat)[j]? = some 1 := fun j h => by
      match j with
      | 0 | 1 | 2 | 3 | 4 => simp at h ⊢
      | j + 5 => simp at h
    have sub0 : ∀ j : Nat, ([0, 1, 2, 2, 0] : List Nat)[j]? = some 0 → ([0, 1, 1, 1, 0] : List Nat)[j]? = some 0 := fun j h => by
      match j with
      | 0 | 1 | 2 | 3 | 4 => simp at h ⊢
      | j + 5 => simp at h
    obtain ⟨N, hN⟩ := does inp ms hb σ args ws H a1 a2 a3 a4 ⟨l1, l2, l3, fun j x q => l4 j x (sub0 j q), fun j j' l l' u u' ne q => l5 j j' l l' u u' ne (sub j q)⟩
    refine ⟨N, fun sp => ?_⟩
    rcases hN sp with h | ⟨res, rs, H', σ', e1, e2, L⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨res, rs, H', σ', e1, e2, ⟨L.heap, L.top8, L.top, L.len, fun j e x u q1 q2 q3 => ?_, L.own, fun y hy hn => L.rest y hy fun j l u q => hn j l u (sub j q)⟩⟩)
      obtain ⟨r1, r2, r3⟩ := L.results j e x u q1 q2 q3
      exact ⟨r1, r2, fun he l hl => (r3 he l hl).imp id fun ⟨j', l', q, rest⟩ => ⟨j', l', sub j' q, rest⟩⟩
    · exact .inr (.inr h) }
end NanoMain.ByHandApp
