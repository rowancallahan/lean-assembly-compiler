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

/-! ## 2. the machine code.  A routine may use x1, x5, x6, x7, x10, x11, x14, x15 on every target.  Here n, c, a, b, i stay in their places, at x31 + 32, .. , x31, because `growT`
(word 53 of every program), which moves a full list to a larger block, loses all these registers -/
def code (L : Nat) : List J :=
  [.ld 5 31 32, .beq 5 0 2, .jal 0 2, .jal 0 46,
   -- 4: x6 := the next number, from a or from b, or to the end
   .ld 15 31 0, .ld 11 31 16, .ld 14 11 0, .bgeu 15 14 2, .jal 0 7,
   .ld 11 31 8, .alu 2 15 15 14, .ld 14 11 0, .bgeu 15 14 2, .jal 0 2, .jal 0 35,
   .slli 15 15 3, .addi 11 11 16, .alu 1 15 11 15, .ld 6 15 0,
   -- 19: is c full?
   .ld 5 31 24, .ld 7 5 0, .ld 14 5 8, .addi 7 7 1, .bgeu 14 7 2, .jal 0 2, .jal 0 12,
   -- 26: it is.  Room for x1, for c and for what growT needs; then c moves
   .addi 10 30 32, .bgeu 31 10 2, .jal 0 ((1 : Nat) - ((L + 28 : Nat) : Int)),
   .addi 31 31 (-16), .sd 1 31 8, .sd 5 31 0, .sd 6 31 (-8), .jal 1 ((53 : Nat) - ((L + 33 : Nat) : Int)), .ld 1 31 8, .addi 31 31 16, .sd 5 31 24,
   -- 37: x6 goes behind the last number; x7 is the new length
   .slli 15 7 3, .alu 1 15 15 5, .sd 6 15 8, .sd 7 5 0,
   -- 41: n - 1, i + 1
   .ld 5 31 32, .addi 5 5 (-1), .sd 5 31 32, .ld 15 31 0, .addi 5 0 1, .alu 1 15 15 5, .sd 15 31 0, .jal 0 (-48),
   -- 49, the end
   .ld 5 31 24, .addi 31 31 32, .sd 5 31 0, .jalr 0 1]

/-! ## 3. what it does to memory -/
/-- word i of the list at p, as the code computes its address -/
def at8 (p i : UInt64) : Nat := (p + (16 : UInt64) + (i <<< (3 : UInt64))).toNat
def nextM (hb : Nat) (H : Hp) (a b i : UInt64) : Option (Option UInt64) :=
  (hread hb H a.toNat).bind fun la => if i.toNat < la.toNat then (hread hb H (at8 a i)).map some else
    (hread hb H b.toNat).bind fun lb => if (i - la).toNat < lb.toNat then (hread hb H (at8 b (i - la))).map some else some none
/-- append x: `bpushFF`, the push of every program, from 24 bytes below the stack pointer.  A full list needs these bytes -/
def app1 (hb : Nat) (c x : UInt64) (sp : Nat) (H : Hp) : Except Fail (UInt64 × Hp) := (ofO .stuck (bufInfo hb H c)).bind fun lc =>
  if lc.1.toNat < lc.2.toNat ∨ H.top + 32 ≤ sp then bpushFF hb c x (sp - 24) H else .error .room
def go (hb : Nat) (a b : UInt64) : Nat → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)
  | 0, c, _, _, H => .ok (c, H)
  | n + 1, c, i, sp, H => match nextM hb H a b i with
    | none => .error .stuck
    | some none => .ok (c, H)
    | some (some x) => (app1 hb c x sp H).bind fun r => go hb a b n r.1 (i + 1) sp r.2

theorem app1_mo (hb : Nat) (c x : UInt64) : MoX (app1 hb c x) := by
  intro sp sp' H h1 h2 h
  unfold app1 at h ⊢
  refine bindX (fun _ => rfl) (fun lc h => ?_) h
  by_cases q : lc.1.toNat < lc.2.toNat ∨ H.top + 32 ≤ sp
  · rw [ite_eq_left q] at h ⊢; rw [ite_eq_left (by omega)]; exact bpushFF_mo hb c x _ _ _ (by omega) (by omega) h
  · rw [ite_eq_right q] at h; exact absurd rfl h
theorem go_mo (hb : Nat) (a b : UInt64) : ∀ (n : Nat) (c i : UInt64), MoX (go hb a b n c i)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, c, i, sp, sp', H, h1, h2, h => by
    simp only [go] at h ⊢
    cases e : nextM hb H a b i with
    | none => rfl
    | some o => cases o with
      | none => rfl
      | some x => rw [e] at h; exact bindX (app1_mo hb c x _ _ _ h1 h2) (fun r h => go_mo hb a b n r.1 (i + 1) _ _ _ h1 h2 h) h

theorem app1_keep {hb : Nat} {c x : UInt64} {sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : app1 hb c x sp H = .ok r) : Kept sp H r.2 := by
  obtain ⟨lc, -, h⟩ := ok_bind h; split at h
  · exact Kept.trans .refl (keep_push h) (by omega)
  · cases h
theorem go_keep {hb : Nat} {a b : UInt64} {sp : Nat} : ∀ {n : Nat} {c i : UInt64} {H : Hp} {r : UInt64 × Hp}, go hb a b n c i sp H = .ok r → Kept sp H r.2
  | 0, _, _, _, _, h => by cases h; exact .refl
  | n + 1, c, i, H, r, h => by
    simp only [go] at h; split at h
    · cases h
    · cases h; exact .refl
    · obtain ⟨r1, h1, h2⟩ := ok_bind h; exact (app1_keep h1).trans (go_keep h2) (Nat.le_refl _)

def run : HandRun where
  run hb ws sp H := if sp < H.top then .error .room else match ws with
    | [n, c, a, b, i] => (go hb a b n.toNat c i sp H).map fun r => ([r.1], r.2)
    | _ => .error .stuck
  low hb ws sp H h := ite_eq_left h
  mo hb ws sp sp' H h1 h2 h := by
    by_cases q : sp < H.top
    · exact absurd (ite_eq_left q) h
    · simp only at h ⊢; rw [ite_eq_right q] at h ⊢; rw [ite_eq_right (by omega)]
      split
      · exact mapX _ (go_mo hb _ _ _ _ _ _ _ _ h1 h2) h
      · rfl
  keep hb ws sp H r h := by
    split at h
    · cases h
    split at h
    · obtain ⟨t, h1, h2⟩ := ok_map h; cases h2; exact (go_keep h1 : Kept sp H t.2)
    · cases h

/-! ## 4. the code does that -/
/-- the state in the loop: `s` = the state at the call -/
structure Core (hb : Nat) (n c a b i : UInt64) (s st : St) : Prop where
  m0 : st.m (s.x 31).toNat = i
  m8 : st.m ((s.x 31).toNat + 8) = b
  m16 : st.m ((s.x 31).toNat + 16) = a
  m24 : st.m ((s.x 31).toNat + 24) = c
  m32 : st.m ((s.x 31).toNat + 32) = n
  same : ∀ r, r ∈ [0, 1, 8, 28, 29, 31] → st.x r = s.x r
  mem : ∀ y, y < hb ∨ (s.x 31).toNat + 40 ≤ y → st.m y = s.m y
  b : st.b = s.b
  ly : st.ly = s.ly

section
variable {KL : LayW} {C : List J} {hb E0 L : Nat} {n c a b i : UInt64} {s st : St} {H : Hp}
/-- the registers of the loop -/
theorem Core.put (h : Core hb n c a b i s st) {r : Nat} (hr : r ∈ [5, 6, 7, 10, 11, 14, 15]) (w : UInt64) : Core hb n c a b i s (put st r w) := by
  have : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 10 ∨ r = 11 ∨ r = 14 ∨ r = 15 := by simpa using hr
  refine { h with same := fun q hq => ?_ }
  have hq' := hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'; rw [put_x, ite_eq_right (by omega)]; exact h.same q hq

/-- words 4 to 18 find the next number -/
theorem find (hC : At C L (code L)) (hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18) (h : Core hb n c a b i s st) (M : Mid KL C hb E0 st H)
    (wk : ∀ j, j < 5 → wok KL ((s.x 31).toNat + 8 * j)) {o : Option UInt64} (ho : nextM hb H a b i = some o) :
    ∃ st', SStarX KL C (L + 4, st) (match o with | none => L + 49 | some _ => L + 19, st') ∧ Core hb n c a b i s st' ∧ Mid KL C hb E0 st' H ∧ ∀ x, o = some x → st'.x 6 = x := by
  have w := fun i (hi : i < 53) => hC i hi
  have w4 := w 4 (by decide); have w5 := w 5 (by decide); have w6 := w 6 (by decide); have w7 := w 7 (by decide); have w8 := w 8 (by decide); have w9 := w 9 (by decide)
  have w10 := w 10 (by decide); have w11 := w 11 (by decide); have w12 := w 12 (by decide); have w13 := w 13 (by decide); have w14 := w 14 (by decide); have w15 := w 15 (by decide)
  have w16 := w 16 (by decide); have w17 := w 17 (by decide); have w18 := w 18 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ] at w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18
  have x31 : st.x 31 = s.x 31 := h.same _ (by decide)
  have wk0 := wk 0 (by decide); have wk8 := wk 1 (by decide); have wk16 := wk 2 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at wk0 wk8 wk16
  have ht := M.heap.topSp; have h62 := M.s62
  -- words 15 to 18: number j of the list p
  have rd : ∀ (st1 : St) (p j x : UInt64), Core hb n c a b i s st1 → Mid KL C hb E0 st1 H → st1.x 15 = j → st1.x 11 = p → p.toNat < H.top → hread hb H (at8 p j) = some x →
      ∃ st', SStarX KL C (L + 15, st1) (L + 19, st') ∧ Core hb n c a b i s st' ∧ Mid KL C hb E0 st' H ∧ st'.x 6 = x := fun st1 p j x C1 M1 q15 q11 hp hr => by
    obtain ⟨m, wk⟩ := M1.word hr
    have e16 : UInt64.ofNat (p.toNat + 16) = p + 16 := by simp
    refine ⟨Templates.put (Templates.put (Templates.put (Templates.put st1 15 (j <<< (3 : UInt64))) 11 (p + 16)) 15 (p + 16 + (j <<< (3 : UInt64)))) 6 x, ?_,
      (((C1.put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _, (((M1.put (by decide) _).put (by decide) _).put (by decide) _).put (by decide) _, by simp⟩
    refine SStarX.slli w15 (by decide) ?_
    rw [q15]
    refine SStarX.addi w16 (p.toNat + 16) (by simp [q11]) (by omega) (by decide) ?_
    rw [e16]
    refine SStarX.alu w17 (by decide) ?_
    refine SStarX.ld w18 (at8 p j) (by simp [at8, aluf, OpTab.row]) wk (by decide) ?_
    simp only [put_m, m, put_x, ite_true, show ((11 : Nat) = 15) = False by decide, ite_false]; exact .refl _
  simp only [nextM, Option.bind_eq_some_iff] at ho
  obtain ⟨la, ha, ho⟩ := ho
  obtain ⟨ma, wa⟩ := M.word ha
  have la1 := (hread_lt ha).2
  have go : ∀ z, SStarX KL C (L + 7, Templates.put (Templates.put (Templates.put st 15 i) 11 a) 14 la) z → SStarX KL C (L + 4, st) z := fun z q => by
    refine SStarX.ld w4 (s.x 31).toNat (by simp [x31]) wk0 (by decide) ?_
    rw [h.m0]
    refine SStarX.ld w5 ((s.x 31).toNat + 16) (by simp [x31]) wk16 (by decide) ?_
    rw [put_m, h.m16]
    refine SStarX.ld w6 a.toNat (by simp) wa (by decide) ?_
    rw [put_m, put_m, ma]; exact q
  have K1 := ((h.put (r := 15) (by decide) i).put (r := 11) (by decide) a).put (r := 14) (by decide) la
  have M1 := ((M.put (r := 15) (by decide) i).put (r := 11) (by decide) a).put (r := 14) (by decide) la
  by_cases h1 : i.toNat < la.toNat
  · rw [ite_eq_left h1] at ho
    obtain ⟨x, hr, rfl⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨st', r, C', M', q⟩ := rd _ a i x K1 M1 (by simp) (by simp) la1 hr
    refine ⟨st', go _ ?_, C', M', fun y hy => by cases hy; exact q⟩
    refine SStarX.bgeu (off := 2) w7 (by decide) (fun q => absurd q (by simp; omega)) fun _ => ?_
    exact SStarX.jmp w8 (L + 15) (by omega) (by omega) r
  · rw [ite_eq_right h1] at ho
    obtain ⟨lb, hb', ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨mb, wb⟩ := M.word hb'
    have K2 := ((K1.put (r := 11) (by decide) b).put (r := 15) (by decide) (i - la)).put (r := 14) (by decide) lb
    have M2 := ((M1.put (r := 11) (by decide) b).put (r := 15) (by decide) (i - la)).put (r := 14) (by decide) lb
    have go2 : ∀ z, SStarX KL C (L + 12, Templates.put (Templates.put (Templates.put (Templates.put (Templates.put (Templates.put st 15 i) 11 a) 14 la) 11 b) 15 (i - la)) 14 lb) z → SStarX KL C (L + 4, st) z :=
      fun z q => by
      refine go _ ?_
      refine SStarX.bgeu (off := 2) w7 (by decide) (fun _ => ?_) fun q => absurd q (by simp; omega)
      refine SStarX.ld w9 ((s.x 31).toNat + 8) (by simp [x31]) wk8 (by decide) ?_
      rw [put_m, put_m, put_m, h.m8]
      refine SStarX.alu w10 (by decide) ?_
      refine SStarX.ld w11 b.toNat (by simp) wb (by decide) ?_
      simp only [put_m, mb]
      simpa [aluf, OpTab.row] using q
    by_cases h2 : (i - la).toNat < lb.toNat
    · rw [ite_eq_left h2] at ho
      obtain ⟨x, hr, rfl⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨st', r, C', M', q⟩ := rd _ b (i - la) x K2 M2 (by simp) (by simp) (hread_lt hb').2 hr
      refine ⟨st', go2 _ ?_, C', M', fun y hy => by cases hy; exact q⟩
      refine SStarX.bgeu (off := 2) w12 (by decide) (fun q => absurd q (by simp; omega)) fun _ => ?_
      exact SStarX.jmp w13 (L + 15) (by omega) (by omega) r
    · rw [ite_eq_right h2] at ho; cases ho
      refine ⟨_, go2 _ ?_, K2, M2, fun _ q => by cases q⟩
      refine SStarX.bgeu (off := 2) w12 (by decide) (fun _ => ?_) fun q => absurd q (by simp; omega)
      exact SStarX.jmp w14 (L + 49) (by omega) (by omega) (.refl _)

/-- words 19 to 40 append x6 to c, which may have to move -/
theorem append (hC : At C L (code L)) (hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18) (hR : Routines C) (h : Core hb n c a b i s st) (M : Mid KL C hb E0 st H)
    (wk : ∀ j, j < 5 → wok KL ((s.x 31).toNat + 8 * j)) (hE : (s.x 31).toNat + 40 ≤ E0) {x : UInt64} (h6 : st.x 6 = x) :
    (∀ c' H', app1 hb c x (s.x 31).toNat H = .ok (c', H') → ∃ st', SStarX KL C (L + 19, st) (L + 41, st') ∧ Core hb n c' a b i s st' ∧ Mid KL C hb E0 st' H') ∧
    (∀ fk, fk ≠ .stuck → app1 hb c x (s.x 31).toNat H = .error fk → ∃ st', SStarX KL C (L + 19, st) (stubW fk, st') ∧ Stopped hb 5 s st') := by
  have w := fun i (hi : i < 53) => hC i hi
  have w19 := w 19 (by decide); have w20 := w 20 (by decide); have w21 := w 21 (by decide); have w22 := w 22 (by decide); have w23 := w 23 (by decide); have w24 := w 24 (by decide)
  have w25 := w 25 (by decide); have w26 := w 26 (by decide); have w27 := w 27 (by decide); have w28 := w 28 (by decide); have w29 := w 29 (by decide); have w30 := w 30 (by decide)
  have w31 := w 31 (by decide); have w32 := w 32 (by decide); have w33 := w 33 (by decide); have w34 := w 34 (by decide); have w35 := w 35 (by decide); have w36 := w 36 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ] at w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36
  have wP : At C (L + 37) putT := fun j hj => by
    simp only [putT, List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact w 37 (by decide)
    · exact w 38 (by decide)
    · exact w 39 (by decide)
    · exact w 40 (by decide)
  have x31 : st.x 31 = s.x 31 := h.same _ (by decide)
  have wk24 := wk 3 (by decide); simp only [Nat.reduceMul] at wk24
  have h62 := M.s62; have hT := M.heap.topSp; have h8 := M.sp8; have hbt := M.heap.hbTop; have t30 := M.heap.t5; have hlo := M.lo; have hhi := M.hi
  rw [x31] at h62 hT h8
  unfold app1
  cases hi : bufInfo hb H c with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some lc =>
  obtain ⟨k, r⟩ := lc
  obtain ⟨i1, i2, i3, i4, i5⟩ := bufInfo_spec hi
  have i8 := bufInfo_al hi
  obtain ⟨mk, wl⟩ := M.word i2
  obtain ⟨mr, wr⟩ := M.word i3
  simp only [ofO, Except.bind]
  -- words 19 to 21: x5 := c, x7 := its length, x14 := its room; word 22: x7 := the length with x6
  have k64 : k.toNat + 1 < 2 ^ 64 := by omega
  have ek1 : UInt64.ofNat (k.toNat + 1) = k + 1 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp)
  have ek2 : (k + 1).toNat = k.toNat + 1 := by rw [← ek1]; exact toNat_ofNat_lt k64
  have K1 := (((h.put (r := 5) (by decide) c).put (r := 7) (by decide) k).put (r := 14) (by decide) r).put (r := 7) (by decide) (k + 1)
  have M1 := (((M.put (r := 5) (by decide) c).put (r := 7) (by decide) k).put (r := 14) (by decide) r).put (r := 7) (by decide) (k + 1)
  have go1 : ∀ z, SStarX KL C (L + 23, Templates.put (Templates.put (Templates.put (Templates.put st 5 c) 7 k) 14 r) 7 (k + 1)) z → SStarX KL C (L + 19, st) z := fun z q => by
    refine SStarX.ld w19 ((s.x 31).toNat + 24) (by simp [x31]) wk24 (by decide) ?_
    rw [h.m24]
    refine SStarX.ld w20 c.toNat (by simp) wl (by decide) ?_
    rw [put_m, mk]
    refine SStarX.ld w21 (c.toNat + 8) (by simp) wr (by decide) ?_
    rw [put_m, put_m, mr]
    refine SStarX.addi w22 (k.toNat + 1) (by simp) k64 (by decide) ?_
    rw [ek1]; exact q
  generalize hs1 : Templates.put (Templates.put (Templates.put (Templates.put st 5 c) 7 k) 14 r) 7 (k + 1) = s1 at K1 M1 go1
  have y5 : s1.x 5 = c := by subst hs1; simp
  have y6 : s1.x 6 = x := by subst hs1; simpa using h6
  have y7 : s1.x 7 = k + 1 := by subst hs1; simp
  have y14 : s1.x 14 = r := by subst hs1; simp
  have y31 : s1.x 31 = s.x 31 := K1.same _ (by decide)
  have y30 : (s1.x 30).toNat = H.top := M1.heap.t5
  by_cases hlt : k.toNat < r.toNat
  · -- there is room in the block
    have e : bpushFF hb c x ((s.x 31).toNat - 24) H = .ok (putS c k x H) := by simp only [bpushFF, hi, ofO, Except.bind, hlt, ite_true]
    rw [ite_eq_left (.inl hlt), e]
    refine ⟨fun c' H' q => ?_, fun fk hk q => by cases q⟩
    cases q
    obtain ⟨st', r', M', rg, hm, hb1, hl1⟩ := SStarX.append M1 wP y5 y6 y7 ⟨i1, i8, by omega⟩
    refine ⟨st', go1 _ ?_, ⟨(hm _ (by omega)).trans K1.m0, (hm _ (by omega)).trans K1.m8, (hm _ (by omega)).trans K1.m16, (hm _ (by omega)).trans K1.m24, (hm _ (by omega)).trans K1.m32,
      fun q hq => (rg q (fun e => by subst e; exact absurd hq (by decide)) (fun e => by subst e; exact absurd hq (by decide))).trans (K1.same q hq),
      fun y hy => (hm y (by omega)).trans (K1.mem y hy), hb1.trans K1.b, hl1.trans K1.ly⟩, M'⟩
    refine SStarX.bgeu (off := 2) w23 (by decide) (fun _ => ?_) fun q => absurd q (by rw [y7, y14, ek2]; omega)
    exact SStarX.jmp w25 (L + 37) (by omega) (by omega) r'
  · -- the list is full
    have go2 : ∀ z, SStarX KL C (L + 27, Templates.put s1 10 (UInt64.ofNat (H.top + 32))) z → SStarX KL C (L + 19, st) z := fun z q => by
      refine go1 _ ?_
      refine SStarX.bgeu (off := 2) w23 (by decide) (fun q => absurd q (by rw [y7, y14, ek2]; omega)) fun _ => ?_
      refine SStarX.jmp w24 (L + 26) (by omega) (by omega) ?_
      exact SStarX.addi w26 (H.top + 32) (by rw [y30]; omega) (by omega) (by decide) q
    have e10 : (UInt64.ofNat (H.top + 32)).toNat = H.top + 32 := toNat_ofNat_lt (by omega)
    have K2 := K1.put (r := 10) (by decide) (UInt64.ofNat (H.top + 32))
    have M2 := M1.put (r := 10) (by decide) (UInt64.ofNat (H.top + 32))
    by_cases hs : H.top + 32 ≤ (s.x 31).toNat
    case neg =>
      rw [ite_eq_right (by omega)]
      refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
      cases q
      refine ⟨_, go2 _ ?_, K2.same 0 (by decide) |>.trans ?_, K2.same 28 (by decide), K2.same 29 (by decide), fun y hy => K2.mem y (.inr (by omega)), fun y hy => K2.mem y (.inl hy)⟩
      · refine SStarX.bgeu (off := 2) w27 (by decide) (fun q => absurd q (by simp only [put_x, ite_true]; rw [e10]; simp [y31]; omega)) fun _ => ?_
        exact SStarX.jmp w28 1 (by omega) (by omega) (.refl _)
      · rw [← K2.same 0 (by decide)]; exact M2.x0
    rw [ite_eq_left (.inr hs)]
    -- words 29 to 32: x1, c and x on the stack
    have e31 : (UInt64.ofNat ((s.x 31).toNat - 16)).toNat = (s.x 31).toNat - 16 := toNat_ofNat_lt (by omega)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = poke (poke (poke (Templates.put (Templates.put s1 10 (UInt64.ofNat (H.top + 32))) 31 (UInt64.ofNat ((s.x 31).toNat - 16))) ((s.x 31).toNat - 8) (s.x 1)) ((s.x 31).toNat - 16) c)
      ((s.x 31).toNat - 24) x := ⟨_, rfl⟩
    have wS : ∀ y, hb ≤ y → y < (s.x 31).toNat → y % 8 = 0 → wok KL y := fun y q1 q2 q3 => ⟨by omega, by omega, q3⟩
    have go3 : ∀ z, SStarX KL C (L + 33, s2) z → SStarX KL C (L + 19, st) z := fun z q => by
      refine go2 _ ?_
      refine SStarX.bgeu (off := 2) w27 (by decide) (fun _ => ?_) fun q => absurd q (by simp only [put_x, ite_true]; rw [e10]; simp [y31]; omega)
      refine SStarX.addi w29 ((s.x 31).toNat - 16) (by simp [y31]; omega) (by omega) (by decide) ?_
      refine SStarX.sd w30 ((s.x 31).toNat - 8) (by simp only [put_x, ite_true, e31]; omega) (wS _ (by omega) (by omega) (by omega)) (by decide) ?_
      refine SStarX.sd w31 ((s.x 31).toNat - 16) (by simp only [put_x, poke_x, ite_true, e31]; omega) (wS _ (by omega) (by omega) (by omega)) (by decide) ?_
      refine SStarX.sd w32 ((s.x 31).toNat - 24) (by simp only [put_x, poke_x, ite_true, e31]; omega) (wS _ (by omega) (by omega) (by omega)) (by decide) ?_
      simp only [put_x, poke_x, show ((1 : Nat) = 31) = False by decide, show ((1 : Nat) = 10) = False by decide, show ((5 : Nat) = 31) = False by decide, show ((5 : Nat) = 10) = False by decide,
        show ((6 : Nat) = 31) = False by decide, show ((6 : Nat) = 10) = False by decide, ite_false, y5, y6, K1.same 1 (by decide)]
      rw [← hs2]; exact q
    have z31 : (s2.x 31).toNat = (s.x 31).toNat - 16 := by rw [hs2]; simpa using e31
    have zr : ∀ q, q ≠ 10 → q ≠ 31 → s2.x q = s1.x q := fun q q1 q2 => by rw [hs2]; simp [q1, q2]
    have zm : ∀ y, y ≠ (s.x 31).toNat - 8 → y ≠ (s.x 31).toNat - 16 → y ≠ (s.x 31).toNat - 24 → s2.m y = s1.m y := fun y q1 q2 q3 => by rw [hs2]; simp [q1, q2, q3]
    have m8 : s2.m ((s.x 31).toNat - 8) = s.x 1 := by rw [hs2]; simp only [poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by trivial)]
    have m16 : s2.m ((s.x 31).toNat - 16) = c := by rw [hs2]; simp only [poke_m]; rw [ite_eq_right (by omega), ite_eq_left (by trivial)]
    have m24 : s2.m ((s.x 31).toNat - 24) = x := by rw [hs2]; simp only [poke_m]; rw [ite_eq_left (by trivial)]
    have b2 : s2.b = s1.b := by rw [hs2]; rfl
    have l2 : s2.ly = s1.ly := by rw [hs2]; rfl
    have M3 : Mid KL C hb E0 s2 H := M1.keep ((zr 0 (by decide) (by decide)).trans M1.x0) (zr 30 (by decide) (by decide)) b2 l2 (by omega) (by omega) (by omega) (by omega)
      fun y q1 q2 => zm y (by omega) (by omega) (by omega)
    -- a stop
    have stop : ∀ fk, (∃ s', SStarX KL C (L + 33, s2) (stubW fk, s') ∧ Stopped hb 7 s2 s') → ∃ st', SStarX KL C (L + 19, st) (stubW fk, st') ∧ Stopped hb 5 s st' := fun fk ⟨s', r', S⟩ =>
      ⟨s', go3 _ r', S.x0, by rw [S.x28, zr 28 (by decide) (by decide)]; exact K1.same _ (by decide), by rw [S.x29, zr 29 (by decide) (by decide)]; exact K1.same _ (by decide),
        fun y hy => by rw [S.above y (by omega), zm y (by omega) (by omega) (by omega)]; exact K1.mem y (.inr (by omega)),
        fun y hy => by rw [S.below y hy, zm y (by omega) (by omega) (by omega)]; exact K1.mem y (.inl hy)⟩
    have hB : s2.m (s2.x 31).toNat = c := by rw [z31]; exact m16
    have e24 : (s.x 31).toNat - 24 = (s2.x 31).toNat - 8 := by omega
    simp only [bpushFF, hi, ofO, Except.bind, hlt, ite_false]
    by_cases hrm : maxRoom ≤ r.toNat
    · rw [ite_eq_left hrm]
      refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
      cases q
      exact stop .cap (SStarX.grow_full M3 hR w33 (by omega) (by omega) hB hi hlt hrm)
    rw [ite_eq_right hrm]
    have ek : k.toNat = r.toNat := by omega
    refine ⟨fun c' H' q => ?_, fun fk hk q => ?_⟩
    · cases hg : growF hb c r.toNat ((s.x 31).toNat - 24) H with
      | error f => rw [hg] at q; cases q
      | ok v =>
      obtain ⟨c1, H1⟩ := v
      rw [hg] at q; cases q
      have hgS : growS hb c r.toNat ((s2.x 31).toNat - 8) H = some (c1, H1) := by rw [← e24, ← growF_ok, hg]; rfl
      obtain ⟨g1, g2, g3⟩ := growS_top hgS M.heap.top8 M.cells i8
      obtain ⟨g4, g5, g6⟩ := growS_fit hgS
      obtain ⟨s3, r3, M4, v5, v6, v7, v31, v, vm, vb, vl⟩ := SStarX.grow M3 hR w33 (by omega) (by omega) hB hi hlt (by omega) hgS
      rw [← e24, m24] at v6
      rw [z31] at v31 vm
      have u31 : (s3.x 31).toNat = (s.x 31).toNat - 16 := by rw [v 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact z31
      have f31 : (UInt64.ofNat (s.x 31).toNat).toNat = (s.x 31).toNat := toNat_ofNat_lt (UInt64.toNat_lt _)
      -- words 34 to 36
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = poke (Templates.put (Templates.put s3 1 (s.x 1)) 31 (UInt64.ofNat (s.x 31).toNat)) ((s.x 31).toNat + 24) c1 := ⟨_, rfl⟩
      have r4 : SStarX KL C (L + 34, s3) (L + 37, s4) := by
        refine SStarX.ld w34 ((s.x 31).toNat - 8) (by omega) (wS _ (by omega) (by omega) (by omega)) (by decide) ?_
        rw [vm _ (by omega) (by omega) (by omega), m8]
        refine SStarX.addi w35 (s.x 31).toNat (by simp only [put_x, show ((31 : Nat) = 1) = False by decide, ite_false]; omega) (UInt64.toNat_lt _) (by decide) ?_
        refine SStarX.sd w36 ((s.x 31).toNat + 24) (by simp only [put_x, ite_true, f31]; omega) wk24 (by decide) ?_
        simp only [put_x, show ((5 : Nat) = 31) = False by decide, show ((5 : Nat) = 1) = False by decide, ite_false, v5]
        rw [← hs4]; exact .refl _
      have t31 : (s4.x 31).toNat = (s.x 31).toNat := by rw [hs4]; simpa using f31
      have tr : ∀ q, q ≠ 1 → q ≠ 31 → s4.x q = s3.x q := fun q q1 q2 => by rw [hs4]; simp [q1, q2]
      have tm : ∀ y, y ≠ (s.x 31).toNat + 24 → s4.m y = s3.m y := fun y q1 => by rw [hs4]; simp [q1]
      have M5 : Mid KL C hb E0 s4 H1 := M4.keep ((tr 0 (by decide) (by decide)).trans M4.x0) (tr 30 (by decide) (by decide)) (by rw [hs4]; rfl) (by rw [hs4]; rfl) (by omega) (by omega) (by omega)
        (by omega) fun y q1 q2 => tm y (by omega)
      obtain ⟨st', r', M', rg, hm, hb1, hl1⟩ := SStarX.append M5 wP ((tr 5 (by decide) (by decide)).trans v5) ((tr 6 (by decide) (by decide)).trans v6) ((tr 7 (by decide) (by decide)).trans v7)
        ⟨g4, g5, by omega⟩
      have mm : ∀ y, y < hb ∨ (s.x 31).toNat ≤ y → y ≠ (s.x 31).toNat + 24 → st'.m y = s1.m y := fun y q1 q2 => by
        rw [hm y (by omega), tm y q2, vm y (by omega) (by omega) (by omega), zm y (by omega) (by omega) (by omega)]
      refine ⟨st', go3 _ (r3.trans (r4.trans r')), ⟨(mm _ (by omega) (by omega)).trans K1.m0, (mm _ (by omega) (by omega)).trans K1.m8, (mm _ (by omega) (by omega)).trans K1.m16, ?_,
        (mm _ (by omega) (by omega)).trans K1.m32, fun q hq => ?_, fun y hy => (mm y (by omega) (by omega)).trans (K1.mem y hy), ?_, ?_⟩, M'⟩
      · rw [hm _ (by omega), hs4]; simp
      · have hq' := hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rw [rg q (by omega) (by omega)]
        by_cases q1 : q = 1
        · subst q1; rw [hs4]; simp
        by_cases q2 : q = 31
        · subst q2; exact UInt64.toNat_inj.1 t31
        rw [tr q q1 q2, v q q1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zr q (by omega) q2]; exact K1.same q hq
      · rw [hb1, hs4]; exact vb.trans (b2.trans K1.b)
      · rw [hl1, hs4]; exact vl.trans (l2.trans K1.ly)
    · have hF := map_cap q
      cases fk with
      | stuck => exact absurd rfl hk
      | cap =>
        exfalso; unfold growF at hF
        rcases bind_cap hF with hF | ⟨i, -, hF⟩
        · exact absurd hF (ofO_ne_cap hk _)
        split at hF
        · rcases bind_cap hF with hF | ⟨_, _, hF⟩
          · exact takeF_cap _ _ _ _ hF
          · exact absurd hF (ofO_ne_cap hk _)
        · cases hF
      | big =>
        exfalso; unfold growF at hF
        rcases bind_cap hF with hF | ⟨i, -, hF⟩
        · exact absurd hF (ofO_ne_cap hk _)
        split at hF
        · rcases bind_cap hF with hF | ⟨_, _, hF⟩
          · exact takeF_big _ _ _ _ hF
          · exact absurd hF (ofO_ne_cap hk _)
        · cases hF
      | room => exact stop .room (SStarX.grow_room M3 hR w33 (by omega) (by omega) hB hi hlt (by omega) (by rw [← e24]; exact hF))

/-- the loop -/
theorem loop (hC : At C L (code L)) (hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18) (hR : Routines C) (wk : ∀ j, j < 5 → wok KL ((s.x 31).toNat + 8 * j)) (hE : (s.x 31).toNat + 40 ≤ E0) :
    ∀ (k : Nat) (H : Hp) (n c i : UInt64) (st : St), Core hb n c a b i s st → Mid KL C hb E0 st H → n.toNat = k →
    (∀ c' H', go hb a b k c i (s.x 31).toNat H = .ok (c', H') → ∃ st' n' i', SStarX KL C (L, st) (L + 49, st') ∧ Core hb n' c' a b i' s st' ∧ Mid KL C hb E0 st' H') ∧
    (∀ fk, fk ≠ .stuck → go hb a b k c i (s.x 31).toNat H = .error fk → ∃ st', SStarX KL C (L, st) (stubW fk, st') ∧ Stopped hb 5 s st') := by
  have w := fun i (hi : i < 53) => hC i hi
  have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide); have w41 := w 41 (by decide); have w42 := w 42 (by decide)
  have w43 := w 43 (by decide); have w44 := w 44 (by decide); have w45 := w 45 (by decide); have w46 := w 46 (by decide); have w47 := w 47 (by decide); have w48 := w 48 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at w0 w1 w2 w3 w41 w42 w43 w44 w45 w46 w47 w48
  have wk0 := wk 0 (by decide); have wk32 := wk 4 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at wk0 wk32
  have hs64 := (s.x 31).toNat_lt
  intro k
  induction k with
  | zero =>
    intro H n c i st K M hn
    refine ⟨fun c' H' q => ?_, fun fk hk q => by cases q⟩
    cases q
    have x31 : st.x 31 = s.x 31 := K.same _ (by decide)
    refine ⟨Templates.put st 5 n, n, i, ?_, K.put (by decide) _, M.put (by decide) _⟩
    refine SStarX.ld w0 ((s.x 31).toNat + 32) (by simp [x31]) wk32 (by decide) ?_
    rw [K.m32]
    refine SStarX.beq (off := 2) w1 (by decide) (fun q => ?_) fun q => absurd (UInt64.toNat_inj.1 (by simp [M.x0, hn])) q
    exact SStarX.jmp w3 (L + 49) (by omega) (by omega) (.refl _)
  | succ k ih =>
    intro H n c i st K M hn
    have x31 : st.x 31 = s.x 31 := K.same _ (by decide)
    have go1 : ∀ z, SStarX KL C (L + 4, Templates.put st 5 n) z → SStarX KL C (L, st) z := fun z q => by
      refine SStarX.ld w0 ((s.x 31).toNat + 32) (by simp [x31]) wk32 (by decide) ?_
      rw [K.m32]
      refine SStarX.beq (off := 2) w1 (by decide) (fun q => absurd (congrArg UInt64.toNat q) (by simp [M.x0, hn])) fun _ => ?_
      exact SStarX.jmp w2 (L + 4) (by omega) (by omega) q
    simp only [go]
    cases ho : nextM hb H a b i with
    | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
    | some o =>
    obtain ⟨s1, r1, K1, M1, q6⟩ := find hC hlen (K.put (r := 5) (by decide) n) (M.put (r := 5) (by decide) n) wk ho
    cases o with
    | none =>
      refine ⟨fun lc' H' q => ?_, fun fk hk q => by cases q⟩
      cases q; exact ⟨s1, n, i, go1 _ r1, K1, M1⟩
    | some x =>
    simp only at r1 ⊢
    obtain ⟨P1, P2⟩ := append hC hlen hR K1 M1 wk hE (q6 x rfl)
    cases hp : app1 hb c x (s.x 31).toNat H with
    | error fl =>
      refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
      cases q
      obtain ⟨st', r2, S⟩ := P2 _ hk hp
      exact ⟨st', go1 _ (r1.trans r2), S⟩
    | ok v =>
    obtain ⟨c1, H1⟩ := v
    obtain ⟨s2, r2, K2, M2⟩ := P1 c1 H1 hp
    simp only [Except.bind]
    have hnl : k < 2 ^ 64 := by have := n.toNat_lt; omega
    have hk' : (UInt64.ofNat k).toNat = k := toNat_ofNat_lt hnl
    have t1 := M2.heap.topSp; have y31 : s2.x 31 = s.x 31 := K2.same _ (by decide)
    rw [y31] at t1
    -- words 41 to 48
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = poke (Templates.put (Templates.put (Templates.put (poke (Templates.put (Templates.put s2 5 n) 5 (UInt64.ofNat k)) ((s.x 31).toNat + 32) (UInt64.ofNat k)) 15 i) 5 1) 15 (i + 1))
      (s.x 31).toNat (i + 1) := ⟨_, rfl⟩
    have r3 : SStarX KL C (L + 41, s2) (L, s3) := by
      refine SStarX.ld w41 ((s.x 31).toNat + 32) (by simp [y31]) wk32 (by decide) ?_
      rw [K2.m32]
      refine SStarX.addi w42 k (by simp [hn]; omega) hnl (by decide) ?_
      refine SStarX.sd w43 ((s.x 31).toNat + 32) (by simp [y31]) wk32 (by decide) ?_
      refine SStarX.ld w44 (s.x 31).toNat (by simp [y31]) wk0 (by decide) ?_
      rw [show CallProbe.St.m _ (s.x 31).toNat = i by simp only [poke_m, put_m]; rw [ite_eq_right (by omega)]; exact K2.m0]
      refine SStarX.addi w45 1 (by simp [M2.x0]) (by omega) (by decide) ?_
      refine SStarX.alu w46 (by decide) ?_
      refine SStarX.sd w47 (s.x 31).toNat (by simp [y31]) wk0 (by decide) ?_
      refine SStarX.jmp w48 L (by omega) (by omega) ?_
      have e : aluf 1 i 1 = i + 1 := rfl
      simp only [put_x, ite_true, show ((15 : Nat) = 5) = False by decide, ite_false, show UInt64.ofNat 1 = 1 from rfl, e]
      rw [← hs3]; exact .refl _
    have K3 : Core hb (UInt64.ofNat k) c1 a b (i + 1) s s3 := by
      have X := (((K2.put (r := 5) (by decide) n).put (r := 5) (by decide) (UInt64.ofNat k)))
      have mm : ∀ y, y ≠ (s.x 31).toNat → y ≠ (s.x 31).toNat + 32 → s3.m y = s2.m y := fun y q1 q2 => by rw [hs3]; simp [q1, q2]
      refine ⟨by rw [hs3]; simp, (mm _ (by omega) (by omega)).trans K2.m8, (mm _ (by omega) (by omega)).trans K2.m16, (mm _ (by omega) (by omega)).trans K2.m24, by rw [hs3]; simp, fun q hq => ?_,
        fun y hy => (mm y (by have := M2.heap.hbTop; omega) (by have := M2.heap.hbTop; omega)).trans (K2.mem y hy), by rw [hs3]; exact K2.b, by rw [hs3]; exact K2.ly⟩
      have hq' := hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rw [← K2.same q hq, hs3]; simp only [poke_x, put_x]; repeat rw [ite_eq_right (by omega)]
    have M3 : Mid KL C hb E0 s3 H1 := M2.keep (by rw [hs3]; simp [M2.x0]) (by rw [hs3]; simp) (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3]; simpa using M2.sp8) (by rw [hs3]; simpa using M2.sp)
      (by rw [hs3]; simpa using M2.heap.topSp) (by rw [hs3]; simpa using M2.s62) fun y q1 q2 => by rw [hs3]; simp only [poke_m, put_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨I1, I2⟩ := ih H1 (UInt64.ofNat k) c1 (i + 1) s3 K3 M3 hk'
    have go4 := fun z q => go1 z (r1.trans (r2.trans (r3.trans q)))
    exact ⟨fun c' H' q => by obtain ⟨st', n', i', r, rest⟩ := I1 c' H' q; exact ⟨st', n', i', go4 _ r, rest⟩, fun fk hk q => by obtain ⟨st', r, S⟩ := I2 fk hk q; exact ⟨st', go4 _ r, S⟩⟩
end

/-- it never stops for a Nat of 2^64 or more -/
theorem go_big (hb : Nat) (a b : UInt64) : ∀ (n : Nat) (c i : UInt64) (sp : Nat) (H : Hp), go hb a b n c i sp H ≠ .error .big
  | 0, _, _, _, _, h => by cases h
  | n + 1, c, i, sp, H, h => by
    simp only [go] at h
    split at h
    · cases h
    · cases h
    · rcases bind_cap h with h | ⟨_, -, h⟩
      · unfold app1 at h
        rcases bind_cap h with h | ⟨_, -, h⟩
        · exact ofO_ne_cap (by decide) _ h
        · split at h
          · exact bpushFF_big _ _ _ _ _ h
          · cases h
      · exact go_big hb a b n _ _ _ _ h
theorem no_big (hb : Nat) (ws : List UInt64) (sp : Nat) (H : Hp) : run.run hb ws sp H ≠ .error .big := by
  intro h; simp only [run] at h
  split at h
  · cases h
  · split at h
    · exact go_big _ _ _ _ _ _ _ _ (map_cap h)
    · cases h

theorem placed : Placed 5 1 code run := by
  refine placed_of (fun L i hi => ?_) (fun L => by simp [code]) (fun L => rfl) no_big fun KL C IG hb E0 L hH hC s args H ret h => ?_
  · simp only [code, List.mem_cons, List.not_mem_nil, or_false] at hi
    repeat first | (rcases hi with rfl | hi; · simp [GoodX, GoodW]) | (subst hi; simp [GoodX, GoodW])
  have hlen : L + 53 ≤ C.length ∧ C.length < 2 ^ 18 := ⟨by have := At.len hC (by simp [code]); simpa [code] using this, hH.len⟩
  have w := fun i (hi : i < 53) => hC i hi
  have w49 := w 49 (by decide); have w50 := w 50 (by decide); have w51 := w 51 (by decide); have w52 := w 52 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at w49 w50 w51 w52
  have hns : ¬ (s.x 31).toNat < H.top := by have := h.heap.topSp; omega
  have hl := h.len; have h3 := h.sp8; have hrm := h.room; have h62 := hH.e62
  match args, hl with
  | [n, c, a, b, i], _ =>
  have g0 := h.arg 0 (by omega); have g1 := h.arg 1 (by omega); have g2 := h.arg 2 (by omega); have g3 := h.arg 3 (by omega); have g4 := h.arg 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceSub, Nat.add_zero] at g0 g1 g2 g3 g4
  have s0 := h.slot (i := 0) (by decide); have s3 := h.slot (i := 3) (by decide); have s4 := h.slot (i := 4) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at s0 s3 s4
  have e : run.run hb [n, c, a, b, i] (s.x 31).toNat H = (go hb a b n.toNat c i (s.x 31).toNat H).map fun r => ([r.1], r.2) := ite_eq_right hns
  rw [e]
  have LP := loop hC hlen hH.alloc (fun j hj => h.slot hj) (by omega) n.toNat H n c i s ⟨g4, g3, g2, g1, g0, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ (h.mid hH (by decide)) rfl
  cases hg : go hb a b n.toNat c i (s.x 31).toNat H with
  | error fl =>
    refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
    cases q
    exact LP.2 _ hk hg
  | ok r =>
  obtain ⟨c', H1⟩ := r
  obtain ⟨st, n', i', r, K, M⟩ := LP.1 c' H1 hg
  refine ⟨fun vs H' q => ?_, fun fk hk q => by cases q⟩
  cases q
  have e31 : (UInt64.ofNat ((s.x 31).toNat + 32)).toNat = (s.x 31).toNat + 32 := toNat_ofNat_lt (by omega)
  have x31 : st.x 31 = s.x 31 := K.same _ (by decide)
  have t1 := M.heap.topSp; rw [x31] at t1
  obtain ⟨s', hs'⟩ : ∃ s', s' = poke (Templates.put (Templates.put st 5 c') 31 (UInt64.ofNat ((s.x 31).toNat + 32))) ((s.x 31).toNat + 32) c' := ⟨_, rfl⟩
  have y31 : (s'.x 31).toNat = (s.x 31).toNat + 32 := by rw [hs']; simpa using e31
  have yr : ∀ q, q ≠ 5 → q ≠ 31 → s'.x q = st.x q := fun q q1 q2 => by rw [hs']; simp [q1, q2]
  have ym : ∀ y, y ≠ (s.x 31).toNat + 32 → s'.m y = st.m y := fun y q => by rw [hs']; simp [q]
  have M3 : Mid KL C hb E0 s' H1 := M.keep ((yr 0 (by decide) (by decide)).trans M.x0) (yr 30 (by decide) (by decide)) (by rw [hs']; rfl) (by rw [hs']; rfl) (by omega) (by omega) (by omega) (by omega)
    fun y q1 q2 => ym y (by omega)
  have hbt := M.heap.hbTop
  have mm : ∀ y, y < hb ∨ (s.x 31).toNat + 40 ≤ y → s'.m y = s.m y := fun y hy => (ym y (by omega)).trans (K.mem y hy)
  refine ⟨s', r.trans ?_, M3.x0, (yr 8 (by decide) (by decide)).trans (K.same _ (by decide)), (yr 28 (by decide) (by decide)).trans (K.same _ (by decide)), (yr 29 (by decide) (by decide)).trans (K.same _ (by decide)),
    by omega, rfl, ?_, M3.heap, M3.cells, ?_, fun y hy => mm y (.inr hy), fun y hy => mm y (.inl hy)⟩
  · refine SStarX.ld w49 ((s.x 31).toNat + 24) (by simp [x31]) s3 (by decide) ?_
    rw [K.m24]
    refine SStarX.addi w50 ((s.x 31).toNat + 32) (by simp [x31]) (by omega) (by decide) ?_
    refine SStarX.sd w51 ((s.x 31).toNat + 32) (by simp only [put_x, ite_true]; omega) s4 (by decide) ?_
    simp only [put_x, show ((5 : Nat) = 31) = False by decide, ite_false, ite_true]
    rw [← hs']
    have l1 : s'.b = s.b := by rw [hs']; exact K.b
    have ll : s'.lo = s.lo := CallProbe.St.w_eq (by rw [hs']; exact K.ly)
    refine SStarX.ret w52 (n := ret) ?_ ?_ ?_
    · rw [yr 1 (by decide) (by decide), K.same 1 (by decide), l1, ll]; exact h.link
    · rw [l1, ll]; exact h.link64
    · exact l1.trans h.base
  · intro j hj; rw [show j = 0 by omega, hs']; simp
  · intro _; rw [y31, hs']; simp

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
theorem at8_eq {p i : UInt64} (h : p.toNat + 16 + 8 * i.toNat < 2 ^ 62) : at8 p i = p.toNat + 16 + 8 * i.toNat := by
  unfold at8; rw [UInt64.toNat_add, UInt64.toNat_add, shl3, show (16 : UInt64).toNat = 16 from rfl]; omega

section
variable {hb : Nat} {c a b : UInt64} {A B : List UInt64}
theorem read8 {H : Hp} {X : List UInt64} {p i : UInt64} (hX : BufAt hb κC H p X) (hi : i.toNat < X.length) : hread hb H (at8 p i) = some (X.getD i.toNat 0) := by
  have q := hX.at.2; have := q.2.2.2.1; have := q.2.2.2.2.1
  rw [at8_eq (by omega), read_at hX hi]; simp [hi]

theorem next_ok {H : Hp} (i : UInt64) (hA : BufAt hb κC H a A) (hB : BufAt hb κC H b B) : nextM hb H a b i = some (next A B i) := by
  obtain ⟨a1, a2⟩ := read_len hA; obtain ⟨b1, b2⟩ := read_len hB
  simp only [nextM, next, a1, b1, Option.bind_some, a2, b2]
  by_cases h1 : i.toNat < A.length
  · rw [ite_eq_left h1, ite_eq_left h1, read8 hA h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (i - UInt64.ofNat A.length).toNat < B.length
    · rw [ite_eq_left h2, ite_eq_left h2, read8 hB h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- the loop's result: the list l' lies at c', which is c or was in nobody's use, and all other lists are as before -/
def Went (hb : Nat) (c : UInt64) (σ : AH) (c' : UInt64) (H' : Hp) (l' : List UInt64) : Prop :=
  ∃ σ', AHeap hb κC H' σ' ∧ σ' c'.toNat = some l' ∧ (c' = c ∨ σ c'.toNat = none) ∧ ∀ y, (σ y).isSome → y ≠ c.toNat → σ' y = σ y

/-- one number more -/
theorem app1_ok {σ : AH} {H : Hp} {l : List UInt64} (x : UInt64) (hS : AHeap hb κC H σ) (hc : σ c.toNat = some (lay64.blk l)) (sp : Nat) :
    (app1 hb c x sp H = .error .room ∧ (l.length < κC → sp < H.top + (2048 + 8 * (2 * l.length + 2)) ∨ 2 ^ 62 ≤ sp) ∧ (sp < H.top + 56 ∨ l.length < κC)) ∨
    (l.length < κC ∧ ∃ c' H', app1 hb c x sp H = .ok (c', H') ∧ Went hb c σ c' H' (l ++ [x])) ∨ (l.length = κC ∧ app1 hb c x sp H = .error .cap) := by
  have hB := (hS.buf hc)
  have hle := hB.len.1
  unfold app1; rw [bufInfo_at hB]; simp only [ofO, Except.bind]
  by_cases q : (UInt64.ofNat l.length).toNat < (UInt64.ofNat (room H c.toNat)).toNat ∨ H.top + 32 ≤ sp
  · rw [ite_eq_left q]
    cases e : bpushFF hb c x (sp - 24) H with
    | error f =>
      rcases hS.push_fail hc e with rfl | ⟨rfl, h⟩
      · refine .inl ⟨rfl, fun hl => ?_, ?_⟩
        · by_cases h1 : sp < H.top + (2048 + 8 * (2 * l.length + 2))
          · exact .inl h1
          by_cases h2 : 2 ^ 62 ≤ sp
          · exact .inr h2
          obtain ⟨r, hr⟩ := hS.push_room (v := x) (sp := sp - 24) hc hl (by omega) (by omega)
          rw [← toO_bpush, e] at hr; cases hr
        · rcases Nat.lt_or_ge l.length κC with h | h
          · exact .inr h
          · rw [hS.push_cap hc h] at e; cases e
      · exact .inr (.inr ⟨h, rfl⟩)
    | ok r =>
      obtain ⟨c', H'⟩ := r
      obtain ⟨h1, h2, h3⟩ := hS.push hc (H' := H') (a := c') (v := x) (sp := sp - 24) (by rw [← toO_bpush, e]; rfl)
      refine .inr (.inl ⟨h1, c', H', rfl, _, h3, by simp [NanoMain.upd], h2, fun y hy hn => ?_⟩)
      have hn2 : y ≠ c'.toNat := fun q1 => by
        rcases h2 with rfl | h2
        · exact hn q1
        · rw [q1, h2] at hy; cases hy
      simp only [NanoMain.upd, NanoMain.rel, hn, hn2, ite_false]
  · rw [ite_eq_right q]
    exact .inl ⟨rfl, fun _ => .inl (by omega), .inl (by omega)⟩

theorem Went.trans {c' c2 : UInt64} {σ σ1 : AH} {H2 : Hp} {l l2 : List UInt64} (h1 : σ1 c'.toNat = some (lay64.blk l)) (hc : c' = c ∨ σ c'.toNat = none) (hr : ∀ y, (σ y).isSome → y ≠ c.toNat → σ1 y = σ y)
    (h : Went hb c' σ1 c2 H2 l2) : Went hb c σ c2 H2 l2 := by
  obtain ⟨σ2, w1, w2, w3, w4⟩ := h
  refine ⟨σ2, w1, w2, ?_, fun y hy hn => ?_⟩
  · rcases w3 with rfl | w3
    · exact hc
    by_cases e : c2 = c
    · exact .inl e
    cases e2 : σ c2.toNat with
    | none => exact .inr rfl
    | some z => rw [hr _ (by rw [e2]; rfl) (fun q => e (UInt64.toNat_inj.1 q)), e2] at w3; cases w3
  · have n1 : y ≠ c'.toNat := fun q => by
      rcases hc with rfl | hc
      · exact hn q
      · rw [q, hc] at hy; cases hy
    rw [w4 y (by rw [hr y hy hn]; exact hy) n1, hr y hy hn]

theorem go_ok : ∀ (n : Nat) (σ : AH) (H : Hp) (c : UInt64) (l : List UInt64) (i : UInt64), AHeap hb κC H σ → σ c.toNat = some (lay64.blk l) → σ a.toNat = some (lay64.blk A) → σ b.toNat = some (lay64.blk B) → c ≠ a → c ≠ b →
    ∃ N, ∀ sp, (go hb a b n c i sp H = .error .room ∧ (sp < H.top + N ∨ 2 ^ 62 ≤ sp)) ∨
      (∃ l' c' H', app A B n l i = .ok l' ∧ go hb a b n c i sp H = .ok (c', H') ∧ Went hb c σ c' H' l') ∨
      (app A B n l i = .error .cap ∧ go hb a b n c i sp H = .error .cap)
  | 0, σ, H, c, l, i, hS, hc, _, _, _, _ => ⟨0, fun sp => .inr (.inl ⟨l, c, H, rfl, rfl, σ, hS, hc, .inl rfl, fun _ _ _ => rfl⟩)⟩
  | n + 1, σ, H, c, l, i, hS, hc, ha, hb', na, nb => by
    simp only [app, go]; rw [next_ok i (hS.buf ha) (hS.buf hb')]
    cases next A B i with
    | none => exact ⟨0, fun sp => .inr (.inl ⟨l, c, H, rfl, rfl, σ, hS, hc, .inl rfl, fun _ _ _ => rfl⟩)⟩
    | some x =>
      simp only
      by_cases hl : l.length < κC
      case neg =>
        rw [ite_eq_right hl]
        refine ⟨56, fun sp => ?_⟩
        rcases app1_ok x hS hc sp with ⟨e, -, h⟩ | ⟨h, -⟩ | ⟨-, e⟩
        · exact .inl ⟨by rw [e]; rfl, .inl (h.resolve_right hl)⟩
        · exact absurd h hl
        · exact .inr (.inr ⟨rfl, by rw [e]; rfl⟩)
      rw [ite_eq_left hl]
      -- the rest of the loop, from the heap behind this push
      have next : ∀ c1 H1, Went hb c σ c1 H1 (l ++ [x]) → ∃ N, ∀ sp, (go hb a b n c1 (i + 1) sp H1 = .error .room ∧ (sp < H1.top + N ∨ 2 ^ 62 ≤ sp)) ∨
          (∃ l' c' H', app A B n (l ++ [x]) (i + 1) = .ok l' ∧ go hb a b n c1 (i + 1) sp H1 = .ok (c', H') ∧ Went hb c σ c' H' l') ∨
          (app A B n (l ++ [x]) (i + 1) = .error .cap ∧ go hb a b n c1 (i + 1) sp H1 = .error .cap) := fun c1 H1 ⟨σ1, w1, w2, w3, w4⟩ => by
        have ne : ∀ {p : UInt64} {X : List UInt64}, σ p.toNat = some X → c ≠ p → c1 ≠ p := fun {p X} hp q e => by
          rcases w3 with rfl | w3
          · exact q e
          · rw [e, hp] at w3; cases w3
        have ke : ∀ {p : UInt64} {X : List UInt64}, σ p.toNat = some X → c ≠ p → σ1 p.toNat = some X := fun {p X} hp q => by
          rw [w4 _ (by rw [hp]; rfl) (fun e => q (UInt64.toNat_inj.1 e).symm), hp]
        obtain ⟨N, hN⟩ := go_ok n σ1 H1 c1 (l ++ [x]) (i + 1) w1 w2 (ke ha na) (ke hb' nb) (ne ha na) (ne hb' nb)
        exact ⟨N, fun sp => (hN sp).imp id (.imp (fun ⟨l', c', H', e1, e2, w⟩ => ⟨l', c', H', e1, e2, w.trans w2 w3 w4⟩) id)⟩
      -- with the most memory
      have top := app1_ok x hS hc (2 ^ 62 - 1)
      have same : ∀ sp r, sp < 2 ^ 62 → app1 hb c x sp H = .ok r → app1 hb c x (2 ^ 62 - 1) H = .ok r := fun sp r h e =>
        (app1_mo hb c x sp (2 ^ 62 - 1) H (by omega) (by omega) (by rw [e]; intro q; cases q)).trans e
      obtain ⟨N, hN⟩ : ∃ N, ∀ c1 H1, app1 hb c x (2 ^ 62 - 1) H = .ok (c1, H1) → Went hb c σ c1 H1 (l ++ [x]) → ∀ sp, go hb a b n c1 (i + 1) sp H1 = .error .room → sp < N ∨ 2 ^ 62 ≤ sp := by
        rcases top with ⟨e, -⟩ | ⟨-, c1, H1, e, w⟩ | ⟨-, e⟩
        · exact ⟨0, fun c1 H1 q => by rw [e] at q; cases q⟩
        · obtain ⟨N, hN⟩ := next c1 H1 w
          refine ⟨H1.top + N, fun c1 H1 q _ sp g => ?_⟩
          rw [e] at q; cases q
          rcases hN sp with h | ⟨_, _, _, _, h, _⟩ | ⟨_, h⟩
          · exact h.2
          · rw [g] at h; cases h
          · rw [g] at h; cases h
        · exact ⟨0, fun c1 H1 q => by rw [e] at q; cases q⟩
      refine ⟨2048 + 8 * (2 * l.length + 2) + N, fun sp => ?_⟩
      rcases app1_ok x hS hc sp with ⟨e, h, -⟩ | ⟨-, c1, H1, e, w⟩ | ⟨h, -⟩
      · exact .inl ⟨by rw [e]; rfl, (h hl).imp (by omega) id⟩
      · rw [e]; simp only [Except.bind]
        obtain ⟨N1, h1⟩ := next c1 H1 w
        rcases h1 sp with ⟨g, -⟩ | h | h
        · refine .inl ⟨g, ?_⟩
          by_cases h2 : 2 ^ 62 ≤ sp
          · exact .inr h2
          · exact (hN c1 H1 (same sp _ (by omega) e) w sp g).imp (by omega) id
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · omega
end

theorem does (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (hb : Nat) :
    Does hb [.w, .b, .b, .b, .w] [0, 1, 2, 2, 0] [1] (defMeanX inp κC ms d) (run.run hb) := by
  intro σ args ws H hS h8 hhb hk ⟨la, lw, hv, _, hx⟩
  match args, ws, la, lw, hk with
  | [.w n', .b C, .b A, .b B, .w i'], [n, c, a, b, i], _, _, _ =>
    have h0 := hv 0 _ _ rfl rfl; have h1 := hv 1 _ _ rfl rfl; have h2 := hv 2 _ _ rfl rfl; have h3 := hv 3 _ _ rfl rfl; have h4 := hv 4 _ _ rfl rfl
    simp only [VR] at h0 h1 h2 h3 h4; subst h0 h4
    -- the list that is given is neither of the lent ones; those two may be the same
    have na : c ≠ a := hx 1 2 _ _ _ _ (by decide) rfl rfl rfl rfl rfl
    have nb : c ≠ b := hx 1 3 _ _ _ _ (by decide) rfl rfl rfl rfl rfl
    have lA := (hS.buf h2).len.1; have lB := (hS.buf h3).len.1
    have κ : κC = 268435456 := rfl
    obtain ⟨N, hN⟩ := go_ok n.toNat σ H c C i hS h1 h2 h3 na nb
    refine ⟨N, fun sp => ?_⟩
    by_cases hs : sp < H.top
    · exact .inl ⟨ite_eq_left hs, .inl (by omega)⟩
    have er : run.run hb [n, c, a, b, i] sp H = (go hb a b n.toNat c i sp H).map fun r => ([r.1], r.2) := ite_eq_right hs
    rw [mean inp ms n i C A B (by omega) (by omega), er]
    rcases hN sp with ⟨e, h⟩ | ⟨l', c', H', e1, e2, σ', w1, w2, w3, w4⟩ | ⟨e1, e2⟩
    · exact .inl ⟨by rw [e]; rfl, h⟩
    · refine .inr (.inl ⟨[.b l'], [c'], H', σ', by rw [e1]; rfl, by rw [e2]; rfl, ⟨w1, w1.top.1, w1.top.2, ⟨rfl, rfl⟩, ?_, ?_, fun y hy hn => ?_⟩⟩)
      · intro j e x u hj hx hu
        match j with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hu; subst hj hx hu
          refine ⟨w2, by simp, fun _ _ _ => ?_⟩
          rcases w3 with rfl | w3
          · exact .inr ⟨1, C, rfl, rfl, rfl⟩
          · exact .inl w3
        | j + 1 => simp at hj
      · intro j j' l1 l2 u u' hne hj hj'
        match j, j' with
        | 0, 0 => exact absurd rfl hne
        | 0, j' + 1 => simp at hj'
        | j + 1, _ => simp at hj
      · exact w4 y hy (Ne.symm (hn 1 C c rfl rfl rfl))
    · exact .inr (.inr ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩)

/-! ## 6. it does not matter where the heap lies -/
section
variable {δ hb : Nat} {H H' : Hp}
theorem at8_sh (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {p p' : UInt64} (hp : p'.toNat = p.toNat + δ) (i : UInt64) :
    at8 p' i = at8 p i + δ ∨ (H.top ≤ at8 p i ∧ at8 p' i < hb + δ) := by
  obtain ⟨b1, b2, b3⟩ := hB
  have l := (i <<< (3 : UInt64)).toNat_lt; have lp := p.toNat_lt
  unfold at8; simp only [UInt64.toNat_add, hp, show (16 : UInt64).toNat = 16 from rfl]; omega
theorem read8_sh (hH : HR δ hb H H') (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {p p' : UInt64} (hp : p'.toNat = p.toNat + δ) (i : UInt64) :
    hread (hb + δ) H' (at8 p' i) = hread hb H (at8 p i) := by
  rcases at8_sh hB hδ hp i with e | ⟨e1, e2⟩
  · rw [e, hread_sh hH]
  · unfold hread; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem next_sh (hH : HR δ hb H H') (hB : Bnd hb H) (hδ : δ ≤ 2 ^ 32) {a a' b b' : UInt64} (ha : a'.toNat = a.toNat + δ) (hb' : b'.toNat = b.toNat + δ) (i : UInt64) :
    nextM (hb + δ) H' a' b' i = nextM hb H a b i := by
  simp only [nextM, ha, hb', hread_sh hH, read8_sh hH hB hδ ha, read8_sh hH hB hδ hb']
theorem app1_sh (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) {c c' : UInt64} (hc : c'.toNat = c.toNat + δ) (x : UInt64) {sp sp' : Nat} (hH : HR δ hb H H') (hB : Bnd hb H) (hS : SpR δ H sp sp') :
    OutR (WR δ .b) δ hb H (app1 hb c x sp H) (app1 (hb + δ) c' x sp' H') := by
  unfold app1; rw [bufInfo_sh hδ8 hH hc]
  cases bufInfo hb H c with
  | none => rfl
  | some lc =>
    simp only [ofO, Except.bind]
    have e := room_iff (c := 32) hH.1 hS
    by_cases q : lc.1.toNat < lc.2.toNat ∨ H.top + 32 ≤ sp
    · rw [ite_eq_left q, ite_eq_left (q.imp id e.1)]
      exact bpush_sh hδ8 hδ c c' x x _ _ H H' hc rfl hH hB (spR_sub 24 hS (Nat.le_refl _) (by have := hB.1; have := hB.2.1; omega))
    · rw [ite_eq_right q, ite_eq_right (fun h => q (h.imp id e.2))]; rfl
theorem go_sh (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) {a a' b b' : UInt64} (ha : a'.toNat = a.toNat + δ) (hb' : b'.toNat = b.toNat + δ) {sp sp' : Nat} :
    ∀ (n : Nat) (H H' : Hp) (c c' i : UInt64), c'.toNat = c.toNat + δ → HR δ hb H H' → Bnd hb H → SpR δ H sp sp' →
      OutR (WR δ .b) δ hb H (go hb a b n c i sp H) (go (hb + δ) a' b' n c' i sp' H')
  | 0, _, _, _, _, _, hc, hH, hB, _ => ⟨hc, hH, hB, Nat.le_refl _⟩
  | n + 1, H, H', c, c', i, hc, hH, hB, hS => by
    simp only [go, next_sh hH hB hδ ha hb']
    cases nextM hb H a b i with
    | none => rfl
    | some o => cases o with
      | none => exact ⟨hc, hH, hB, Nat.le_refl _⟩
      | some x =>
        exact bind_sim (app1_sh hδ8 hδ hc x hH hB hS) fun c1 c1' H1 H1' h1 hH1 hB1 ht =>
          out_trans (go_sh hδ8 hδ ha hb' n H1 H1' c1 c1' (i + 1) h1 hH1 hB1 (by have := spR_sub 0 hS ht (by have := hB1.1; have := hB1.2.1; omega); simpa using this)) ht

theorem place (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) : SimD δ hb [.w, .b, .b, .b, .w] [.b] (run.run hb) (run.run (hb + δ)) := by
  intro args args' sp sp' H H' hL hH hB hS
  have hl := LR.len hL
  have e := room_iff (c := 0) hH.1 hS
  by_cases hs : sp < H.top
  · rw [show run.run hb args sp H = .error .room from ite_eq_left hs, show run.run (hb + δ) args' sp' H' = .error .room from ite_eq_left (by omega)]; rfl
  match args, args', hl.1, hl.2, hL with
  | [n, c, a, b, i], [n', c', a', b', i'], _, _, ⟨h0, h1, h2, h3, h4, _⟩ =>
    simp only [WR] at h0 h1 h2 h3 h4; subst h0 h4
    have G := go_sh hδ8 hδ h2 h3 n'.toNat H H' c c' i' h1 hH hB hS
    rw [show run.run hb [n', c, a, b, i'] sp H = (go hb a b n'.toNat c i' sp H).map fun r => ([r.1], r.2) from ite_eq_right hs,
      show run.run (hb + δ) [n', c', a', b', i'] sp' H' = (go (hb + δ) a' b' n'.toNat c' i' sp' H').map fun r => ([r.1], r.2) from ite_eq_right (by omega)]
    revert G
    cases go hb a b n'.toNat c i' sp H <;> cases go (hb + δ) a' b' n'.toNat c' i' sp' H' <;> intro G
    · exact G
    · exact G
    · exact G
    · exact ⟨⟨G.1, trivial⟩, G.2⟩
end

/-! ## 7. the entry of the table -/
def app2 : ByHand where
  name := "app"
  d := d
  sig := ([.w, .b, .b, .b, .w], [.b])
  take := [0, 1, 2, 2, 0]
  give := [1]
  code := code
  run := run
  placed := placed
  does := does
  place := fun _ _ h8 h => place h8 h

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
