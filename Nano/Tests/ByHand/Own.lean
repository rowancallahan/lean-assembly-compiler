/- Nano/Tests/ByHand/Own: a routine that manages a block of its own: it takes one from the allocator, keeps two products in it, reads them back and gives the block back.
The def says nothing of that; for the compiler this is a function from words to a word. -/
import Nano.Main.ByHandRules
namespace NanoMain.ByHandOwn
open ParSpec Templates CallProbe SimW

/-! ## 1. the def

    def dot2 (a b c d : UInt64) : UInt64 := let t := bpush (bpush bnew (a * c)) (b * d); bget t 0 + bget t 1 -/
def d : DefA := ⟨0, 4, 5, 0, 1, .letE 4 1 (.prim 9 [.prim 9 [.prim 5 [], .bin 3 (.loc 0 1) (.loc 2 1)], .bin 3 (.loc 1 1) (.loc 3 1)])
  (.bin 1 (.prim 7 [.loc 4 1, .const 0]) (.prim 7 [.loc 4 1, .const 1]))⟩

/-! ## 2. the machine code: a, b, c, d lie at x31 + 24, .. , x31; `jal 1` to word 25 takes a block, to word 11 gives it back; both lose x1, x5 to x7, x14, x15 (at most) -/
def code (L : Nat) : List J :=
  [.addi 10 1 0,                                -- the return address
   .jal 1 ((25 : Nat) - ((L + 1 : Nat) : Int)), -- x5 := a new block, pushed too: the stack is one word longer from here on
   .ld 6 31 32, .ld 7 31 16, .alu 3 6 6 7, .sd 6 5 16,  -- word 0 of the block := a * c
   .ld 6 31 24, .ld 7 31 8, .alu 3 6 6 7, .sd 6 5 24,   -- word 1 := b * d
   .ld 6 5 16, .ld 7 5 24, .alu 1 11 6 7,       -- x11 := the sum
   .jal 1 ((11 : Nat) - ((L + 13 : Nat) : Int)),-- the block is given back
   .addi 31 31 32, .sd 11 31 0, .addi 5 11 0,   -- the result in place of the four arguments, and in x5
   .addi 1 10 0, .jalr 0 1]

/-! ## 3. what it does to memory; `t` is the block, which `withBlock` takes -/
def run (hb : Nat) (ws : List UInt64) (t : UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [a, b, c, e] => ofO .stuck <| (hput hb H (t.toNat + 16) (a * c)).bind fun H1 => (hput hb H1 (t.toNat + 24) (b * e)).bind fun H2 =>
    (hread hb H2 (t.toNat + 16)).bind fun x => (hread hb H2 (t.toNat + 24)).bind fun y => (giveS hb t H2).bind fun H3 => some ([x + y], H3)
  | _ => .error .stuck

/-- the lists take no new memory but the block -/
theorem still : Still fun hb (x : List UInt64 × UInt64) => run hb x.1 x.2 := by
  intro hb ⟨ws, t⟩ H r h; simp only at h; unfold run at h; split at h
  · obtain ⟨H1, h1, h⟩ := Option.bind_eq_some_iff.1 (ok_ofO h); obtain ⟨H2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨H3, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact (keep_give h3).trans ((hput_top h2).trans (hput_top h1))
  · cases h

/-- it never stops for a Nat of 2^64 or more -/
theorem no_big (hb : Nat) (ws : List UInt64) (sp : Nat) (H : Hp) : (withBlock run still).run hb ws sp H ≠ .error .big := by
  intro h; simp only [withBlock] at h
  split at h
  · cases h
  · rcases bind_cap h with h | ⟨r, -, h⟩
    · exact takeF_big _ _ _ _ h
    · unfold run at h; split at h
      · exact ofO_ne_cap (by decide) _ h
      · cases h

/-! ## 4. the code does that -/
theorem placed : Placed 4 1 code (withBlock run still) := by
  refine placed_of (fun L i hi => ?_) (fun L => by simp [code]) (fun L => rfl) no_big fun KL C IG hb E0 L hH hC s args H ret h => ?_
  · simp only [code, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [GoodX, GoodW]
  have c := fun i (hi : i < 19) => hC i hi
  have c0 := c 0 (by decide); have c1 := c 1 (by decide); have c2 := c 2 (by decide); have c3 := c 3 (by decide); have c4 := c 4 (by decide)
  have c5 := c 5 (by decide); have c6 := c 6 (by decide); have c7 := c 7 (by decide); have c8 := c 8 (by decide); have c9 := c 9 (by decide)
  have c10 := c 10 (by decide); have c11 := c 11 (by decide); have c12 := c 12 (by decide); have c13 := c 13 (by decide); have c14 := c 14 (by decide)
  have c15 := c 15 (by decide); have c16 := c 16 (by decide); have c17 := c 17 (by decide); have c18 := c 18 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
  have hns : ¬ (s.x 31).toNat < H.top := by have := h.heap.topSp; omega
  have hl := h.len; have h8 := h.heap.top8; have h3 := h.sp8; have hsp := (s.x 31).toNat_lt; have hrm := h.room
  have h62 := (h.mid hH (by decide)).s62
  match args, hl with
  | [a, b, c, u], _ =>
  have g0 := h.arg 0 (by omega); have g1 := h.arg 1 (by omega); have g2 := h.arg 2 (by omega); have g3 := h.arg 3 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceSub, Nat.add_zero] at g0 g1 g2 g3
  have e : (withBlock run still).run hb [a, b, c, u] (s.x 31).toNat H = (takeF hb iniSize (s.x 31).toNat H).bind fun r => run hb [a, b, c, u] r.1 r.2 := ite_eq_right hns
  rw [e]
  have M0 : Mid KL C hb E0 (put s 10 (s.x 1)) H := (h.mid hH (by decide)).keep (by simp [h.x0]) (by simp) rfl rfl (by simpa using h.sp8)
    (by simp; omega) (by simp; omega) (by simpa using h62) fun _ _ _ => rfl
  have s1 : ∀ z, SStarX KL C (L + 1, put s 10 (s.x 1)) z → SStarX KL C (L, s) z := fun z q =>
    SStarX.addi c0 (s.x 1).toNat (by simp) (UInt64.toNat_lt _) (by decide) (by simpa using q)
  cases ht : takeF hb iniSize (s.x 31).toNat H with
  | error fl =>
    refine ⟨fun _ _ q => (by cases q), fun fk hk q => ?_⟩
    have : fk = .room := by cases q; exact (takeF_err ht).resolve_left hk
    subst this; cases q
    obtain ⟨s', r, S⟩ := SStarX.take_room (p := 4) M0 hH.alloc c1 ht
    exact ⟨s', s1 _ r, S.x0, by simpa using S.x28, by simpa using S.x29, fun a q => by simpa using S.above a (by simpa using q), fun a q => by simpa using S.below a q⟩
  | ok r =>
  obtain ⟨t, H1⟩ := r
  have hr : takeS hb iniSize (s.x 31).toNat H = some (t, H1) := by rw [← takeF_ok, ht]; rfl
  obtain ⟨w1, w2, w3⟩ := takeS_at hr h.cells h8 hsp
  obtain ⟨t1, t2, t3, t4, -⟩ := takeS_top hr h8 h.cells
  simp only [Except.bind, run]
  cases e1 : hput hb H1 (t.toNat + 16) (a * c) with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some H2 =>
  obtain ⟨p1, rfl⟩ := hput_some e1
  simp only [Option.bind_some]
  cases e2 : hput hb _ (t.toNat + 24) (b * u) with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some H3 =>
  obtain ⟨p2, rfl⟩ := hput_some e2
  simp only [Option.bind_some]
  cases e3 : hread hb _ (t.toNat + 16) with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some x =>
  cases e4 : hread hb _ (t.toNat + 24) with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some y =>
  simp only [Option.bind_some]
  cases e5 : giveS hb t _ with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some H4 =>
  refine ⟨fun vs H' q => ?_, fun fk hk q => by cases q⟩
  cases q
  simp only at p2
  -- the block is taken
  obtain ⟨s2, r2, M2, x31, -, x5, rg2, m2, b2, l2⟩ := SStarX.take M0 hH.alloc c1 hr
  simp only [put_x, put_m, put_b, put_ly, show (31 : Nat) = 10 ↔ False by decide, ite_false] at x31 rg2 m2 b2 l2
  have s8 := h.slot (i := 0) (by decide); have s9 := h.slot (i := 1) (by decide); have s10 := h.slot (i := 2) (by decide); have s11 := h.slot (i := 3) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at s8 s9 s10 s11
  have top2 := M2.heap.topSp
  have a0 : s2.m ((s.x 31).toNat + 24) = a := (m2 _ (.inr (by omega)) (by omega)).trans g0
  have a1 : s2.m ((s.x 31).toNat + 16) = b := (m2 _ (.inr (by omega)) (by omega)).trans g1
  have a2 : s2.m ((s.x 31).toNat + 8) = c := (m2 _ (.inr (by omega)) (by omega)).trans g2
  have a3 : s2.m (s.x 31).toNat = u := (m2 _ (.inr (by omega)) (by omega)).trans g3
  have hst : (s.x 31).toNat = (s2.x 31).toNat + 8 := by have := h.heap.topSp; omega
  -- its two words are written and read
  obtain ⟨o1, M3⟩ := (((M2.put (r := 6) (by decide) a).put (r := 7) (by decide) c).put (r := 6) (by decide) (a * c)).write (a := t.toNat + 16) (a * c) p1.1 p1.2 (by omega)
  obtain ⟨o2, M4⟩ := (((M3.put (r := 6) (by decide) b).put (r := 7) (by decide) u).put (r := 6) (by decide) (b * u)).write (a := t.toNat + 24) (b * u) p2.1 p2.2 (by omega)
  have M5 := ((M4.put (r := 6) (by decide) x).put (r := 7) (by decide) y).put (r := 11) (by decide) (x + y)
  obtain ⟨m5, -⟩ := M5.word e3
  obtain ⟨m6, -⟩ := M5.word e4
  generalize hs5 : put (put (put _ 6 x) 7 y) 11 (x + y) = s5 at M5 m5 m6
  have r5 : SStarX KL C (L + 2, s2) (L + 13, s5) := by
    subst hs5
    refine SStarX.ld c2 ((s.x 31).toNat + 24) (by omega) s11 (by decide) ?_
    rw [a0]
    refine SStarX.ld c3 ((s.x 31).toNat + 8) (by simp; omega) s9 (by decide) ?_
    simp only [put_m]; rw [a2]
    refine SStarX.alu c4 (by decide) ?_
    show SStarX KL C (_, put (put (put s2 6 a) 7 c) 6 (a * c)) _
    refine SStarX.sd c5 (t.toNat + 16) (by simp [x5]) o1 (by decide) ?_
    show SStarX KL C (_, poke (put (put (put s2 6 a) 7 c) 6 (a * c)) (t.toNat + 16) (a * c)) _
    refine SStarX.ld c6 ((s.x 31).toNat + 16) (by simp; omega) s10 (by decide) ?_
    simp only [put_m, poke_m]; rw [ite_eq_right (by omega), a1]
    refine SStarX.ld c7 (s.x 31).toNat (by simp; omega) s8 (by decide) ?_
    simp only [put_m, poke_m]; rw [ite_eq_right (by omega), a3]
    refine SStarX.alu c8 (by decide) ?_
    show SStarX KL C (_, put (put (put (poke (put (put (put s2 6 a) 7 c) 6 (a * c)) (t.toNat + 16) (a * c)) 6 b) 7 u) 6 (b * u)) _
    refine SStarX.sd c9 (t.toNat + 24) (by simp [x5]) o2 (by decide) ?_
    show SStarX KL C (_, poke (put (put (put (poke (put (put (put s2 6 a) 7 c) 6 (a * c)) (t.toNat + 16) (a * c)) 6 b) 7 u) 6 (b * u)) (t.toNat + 24) (b * u)) _
    refine SStarX.ld c10 (t.toNat + 16) (by simp [x5]) o1 (by decide) ?_
    simp only [put_m, poke_m] at m5 m6 ⊢; rw [m5]
    refine SStarX.ld c11 (t.toNat + 24) (by simp [x5]) o2 (by decide) ?_
    simp only [put_m, poke_m]; rw [m6]
    exact SStarX.alu c12 (by decide) (.refl _)
  have q5 : s5.x 5 = t ∧ s5.x 11 = x + y ∧ s5.b = s.b ∧ s5.ly = s.ly ∧ s5.x 31 = s2.x 31 ∧ ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 11 → s5.x r = s2.x r := by
    subst hs5; exact ⟨by simp [x5], by simp, by simpa using b2, by simpa using l2, by simp, fun r q1 q2 q3 q4 => by simp [q2, q3, q4]⟩
  have m7 : ∀ y, y < hb ∨ (s.x 31).toNat + 32 ≤ y → s5.m y = s.m y := fun y hy => by
    subst hs5; simp only [put_m, poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact m2 y (by omega) (by omega)
  obtain ⟨y5, y11, yb, yl, y31, yr⟩ := q5
  -- the block is given back
  obtain ⟨s6, r6, M6, rg6, m8, b6, l6⟩ := SStarX.give M5 hH.alloc c13 (H' := H4) (by rw [y5]; exact ⟨w1, w2, by show t.toNat + 16 ≤ H1.top; omega⟩) (by rw [y5]; exact e5)
  have top6 := M6.heap.topSp
  -- the return
  have z31 : (s6.x 31).toNat = (s2.x 31).toNat := by rw [rg6 31 (by decide) (by decide) (by decide) (by decide) (by decide), y31]
  have keepR : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s6.x r = if r = 10 then s.x 1 else s.x r := fun r q1 q5 q6 q7 q11 q14 q15 q30 q31 =>
    (rg6 r q1 q6 q7 q14 q15).trans ((yr r q5 q6 q7 q11).trans (rg2 r q1 q5 q6 q7 q14 q15 q30 q31))
  have e31 : (UInt64.ofNat ((s.x 31).toNat + 24)).toNat = (s.x 31).toNat + 24 := toNat_ofNat_lt (by omega)
  have x11 : s6.x 11 = x + y := by rw [rg6 11 (by decide) (by decide) (by decide) (by decide) (by decide), y11]
  have x10 : s6.x 10 = s.x 1 := by rw [keepR 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
  refine ⟨put (put (poke (put s6 31 (UInt64.ofNat ((s.x 31).toNat + 24))) ((s.x 31).toNat + 24) (x + y)) 5 (x + y)) 1 (s.x 1), s1 _ (r2.trans (r5.trans (r6.trans ?_))), ?_⟩
  · refine SStarX.addi c14 ((s.x 31).toNat + 24) (by omega) (by omega) (by decide) ?_
    refine SStarX.sd c15 ((s.x 31).toNat + 24) (by simp only [put_x, ite_true]; omega) s11 (by decide) ?_
    rw [show (put s6 31 (UInt64.ofNat ((s.x 31).toNat + 24))).x 11 = x + y from x11]
    refine SStarX.addi c16 (x + y).toNat (by simp [x11]) (UInt64.toNat_lt _) (by decide) ?_
    refine SStarX.addi c17 (s.x 1).toNat (by simp [x10]) (UInt64.toNat_lt _) (by decide) ?_
    simp only [UInt64.ofNat_toNat]
    have bb : s6.b = s.b := b6.trans yb
    have ll : s6.lo = s.lo := CallProbe.St.w_eq (l6.trans yl)
    refine SStarX.ret c18 (n := ret) ?_ ?_ ?_
    · show s.x 1 = UInt64.ofNat (s6.b + s6.lo ret); rw [bb, ll]; exact h.link
    · show s6.b + s6.lo ret < _; rw [bb, ll]; exact h.link64
    · exact bb.trans h.base
  · have M7 := M6.keep (s' := put (put (poke (put s6 31 (UInt64.ofNat ((s.x 31).toNat + 24))) ((s.x 31).toNat + 24) (x + y)) 5 (x + y)) 1 (s.x 1))
      (by simp [M6.x0]) (by simp) rfl rfl (by show (UInt64.ofNat _).toNat % 8 = 0; rw [e31]; omega) (by show (UInt64.ofNat _).toNat ≤ E0; rw [e31]; omega)
      (by show H4.top ≤ (UInt64.ofNat _).toNat; rw [e31]; omega) (by show (UInt64.ofNat _).toNat + 8 < _; rw [e31]; have := hH.e62; omega) (fun y q1 q2 => by simp only [put_m, poke_m]; rw [ite_eq_right (by omega)])
    refine ⟨M7.x0, ?_, ?_, ?_, ?_, rfl, ?_, M7.heap, M7.cells, ?_, ?_, ?_⟩
    · simpa using keepR 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa using keepR 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa using keepR 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · show (UInt64.ofNat _).toNat = _; rw [e31]; omega
    · intro i hi; rw [show i = 0 by omega]; exact ite_eq_left (by omega)
    · intro _; show x + y = if (UInt64.ofNat _).toNat = _ then x + y else _; rw [e31, ite_eq_left rfl]
    · intro y hy; simp only [put_m, poke_m]; rw [ite_eq_right (by omega), m8 y (.inr (by show H1.top ≤ y; omega))]; exact m7 y (.inr hy)
    · intro y hy; simp only [put_m, poke_m]; rw [ite_eq_right (by omega), m8 y (.inl hy)]; exact m7 y (.inl hy)

/-! ## 5. on memory it is what the def says -/
theorem mean (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (a b c e : UInt64) :
    defMeanX inp κC ms d [.w a, .w b, .w c, .w e] = .ok [.w (a * c + b * e)] := by
  simp [defMeanX, depthD, d, defMeanR, defMean, ev, evL, prim, val, bind, Except.bind, pure, Except.pure, setSlots, binop, push, κC]

theorem does (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (hb : Nat) :
    Does hb [.w, .w, .w, .w] [0, 0, 0, 0] [0] (defMeanX inp κC ms d) ((withBlock run still).run hb) := by
  refine withBlock_does fun σ args ws t H hn hA hk hR => .inl ?_
  obtain ⟨la, lw, hv, _, _⟩ := hR
  match args, ws, la, lw with
  | [.w a, .w b, .w c, .w e], [a', b', c', e'], _, _ =>
    have h0 := hv 0 _ _ rfl rfl; have h1 := hv 1 _ _ rfl rfl; have h2 := hv 2 _ _ rfl rfl; have h3 := hv 3 _ _ rfl rfl
    simp only [VR] at h0 h1 h2 h3; subst h0 h1 h2 h3
    have ha : NanoMain.upd σ t.toNat .empty t.toNat = some (lay64.blk []) := by simp [NanoMain.upd, blk64_nil]
    have hB := hA.buf ha
    have r4 := room_4 hB
    obtain ⟨H1, e1, B1, t1, v1, m1⟩ := write_free hB (i := 0) ⟨Nat.zero_le _, by omega⟩ (a' * c')
    obtain ⟨H2, e2, B2, t2, v2, m2⟩ := write_free B1 (i := 1) ⟨Nat.zero_le _, by have := room_4 B1; omega⟩ (b' * e')
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc] at e1 e2 v1 v2 m1 m2
    obtain ⟨q, -, q2, -⟩ := hB.at.2
    have r1 : hread hb H2 (t.toNat + 16) = some (a' * c') := hread_of (by omega) (by omega) ((m2 _ (by omega)).trans v1)
    have r2 : hread hb H2 (t.toNat + 24) = some (b' * e') := hread_of (by omega) (by omega) v2
    have hA2 := hA.writeL ha B2 (by omega) fun y hy => (m2 y fun e => hy (by unfold WrBuf InBuf; omega)).trans (m1 y fun e => hy (by unfold WrBuf InBuf; omega))
    obtain ⟨H3, g, hA3⟩ := hA2.give (b := t) (by simp [NanoMain.upd])
    have tp := hA3.top
    refine ⟨_, _, H3, _, mean inp ms a' b' c' e', by simp only [run, e1, e2, r1, r2, g, Option.bind_some]; rfl, ⟨hA3, tp.1, tp.2, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩⟩
    · intro j e' x u hj hx hu
      match j with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hu; subst hj hx hu
        exact ⟨rfl, fun _ => ⟨_, rfl⟩, by simp⟩
      | j + 1 => simp at hj
    · intro j j' l1 l2 u u' hne hj hj'
      match j with
      | 0 => simp at hj
      | j + 1 => simp at hj
    · intro x hx _
      have : x ≠ t.toNat := fun q => by rw [q, hn] at hx; cases hx
      simp [rel, NanoMain.upd, this]

/-! ## 6. it does not matter where the heap lies -/
theorem place (hb δ : Nat) (hδ : δ ≤ 2 ^ 32) : SimD δ hb [.w, .w, .w, .w] [.w] ((withBlock run still).run hb) ((withBlock run still).run (hb + δ)) := by
  refine withBlock_place hδ fun args args' t t' H H' hL ht hH hB => ?_
  obtain ⟨rfl, hl⟩ := LR.words (n := 4) hL
  match args', hl with
  | [a, b, c, e], _ =>
  simp only [run, ht, show t.toNat + δ + 16 = t.toNat + 16 + δ by omega, show t.toNat + δ + 24 = t.toNat + 24 + δ by omega]
  rcases hput_sh hH (t.toNat + 16) (a * c) with ⟨e1, e2⟩ | ⟨H1, H1', e1, e2, h1, t1⟩ <;> rw [e1, e2]
  · rfl
  simp only [Option.bind_some]
  rcases hput_sh h1 (t.toNat + 24) (b * e) with ⟨e1, e2⟩ | ⟨H2, H2', e1, e2, h2, t2⟩ <;> rw [e1, e2]
  · rfl
  simp only [Option.bind_some, hread_sh h2]
  cases hread hb H2 (t.toNat + 16) with
  | none => rfl
  | some x =>
  cases hread hb H2 (t.toNat + 24) with
  | none => rfl
  | some y =>
  simp only [Option.bind_some]
  have hB2 : Bnd hb H2 := ⟨hB.1, by rw [t2, t1]; exact hB.2.1, by rw [t2, t1]; exact hB.2.2⟩
  rcases giveS_sh h2 hB2 ht with ⟨e1, e2⟩ | ⟨H3, H3', e1, e2, h3, t3⟩ <;> rw [e1, e2]
  · rfl
  exact ⟨⟨rfl, trivial⟩, h3, ⟨hB.1, by rw [t3]; exact hB2.2.1, by rw [t3]; exact hB2.2.2⟩, by rw [t3, t2, t1]; exact Nat.le_refl _⟩

/-! ## 7. the entry of the table -/
def dot2 : ByHand where
  name := "dot2"
  d := d
  sig := ([.w, .w, .w, .w], [.w])
  take := [0, 0, 0, 0]
  give := [0]
  code := code
  run := withBlock run still
  placed := placed
  does := does
  place := fun hb δ _ h => place hb δ h
end NanoMain.ByHandOwn
