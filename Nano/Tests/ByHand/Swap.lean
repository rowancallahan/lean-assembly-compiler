/- Nano/Tests/ByHand/Swap: a routine written by hand, from beginning to end: `swap01` exchanges the first two numbers of a list, in place. -/
import Nano.Main.ByHandRules
namespace NanoMain.ByHandSwap
open ParSpec Templates CallProbe SimW

/-! ## 1. the def, as the parser gives it (Testing/nano/memory/byhand/show.lean prints it)

    def swap01 (b : Buf) : Buf := if bsize b < 2 then b else (let x := bget b 0; let y := bget b 1; bset (bset b 0 y) 1 x) -/
def d : DefA := ⟨0, 1, 3, 0, 1, .ite 2 (.prim 6 [.loc 0 1]) (.const 2) (.loc 0 1) (.letE 1 1 (.prim 7 [.loc 0 1, .const 0]) (.letE 2 1 (.prim 7 [.loc 0 1, .const 1])
  (.prim 8 [.prim 8 [.loc 0 1, .const 0, .loc 2 1], .const 1, .loc 1 1])))⟩
/-- its value -/
def swap (l : List UInt64) : List UInt64 := if h : 2 ≤ l.length then (l.set 0 l[1]).set 1 l[0] else l

/-! ## 2. the machine code: a call has the list's address at x31 and wants the result there and in x5 -/
def code (_ : Nat) : List J :=
  [.ld 5 31 0,        -- x5 := the list
   .ld 6 5 0,         -- x6 := its length
   .addi 7 0 2,
   .bgeu 6 7 2,       -- 2 ≤ length: go on
   .jalr 0 1,         -- else return
   .ld 6 5 16, .ld 7 5 24, .sd 7 5 16, .sd 6 5 24,
   .jalr 0 1]

/-! ## 3. what it does to memory -/
def run (hb : Nat) (ws : List UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [a] => ofO .stuck <| (hread hb H a.toNat).bind fun n =>
    if n.toNat < 2 then some ([a], H) else
    (hread hb H (a.toNat + 16)).bind fun x => (hread hb H (a.toNat + 24)).bind fun y =>
    (hput hb H (a.toNat + 16) y).bind fun H1 => (hput hb H1 (a.toNat + 24) x).bind fun H2 => some ([a], H2)
  | _ => .error .stuck

/-- the lists take no new memory -/
theorem still : Still run := by
  intro hb ws H r h; unfold run at h; split at h
  · obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.1 (ok_ofO h); split at h
    · cases h; rfl
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨H1, h1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨H2, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h; exact (hput_top h2).trans (hput_top h1)
  · cases h

/-- it never stops for a Nat of 2^64 or more -/
theorem no_big (hb : Nat) (ws : List UInt64) (sp : Nat) (H : Hp) : (noStack run still).run hb ws sp H ≠ .error .big := by
  intro h; simp only [noStack] at h
  split at h
  · cases h
  · unfold run at h; split at h
    · exact ofO_ne_cap (by decide) _ h
    · cases h

/-! ## 4. the code does that -/
theorem placed : Placed 1 1 code (noStack run still) := by
  refine placed_of (fun L i hi => ?_) (fun L => by simp [code]) (fun L => rfl) no_big fun KL C IG hb E0 L hH hC s args H ret h => ?_
  · simp only [code, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [GoodX, GoodW]
  have c := fun i (hi : i < 10) => hC i hi
  have c0 := c 0 (by decide); have c1 := c 1 (by decide); have c2 := c 2 (by decide); have c3 := c 3 (by decide); have c4 := c 4 (by decide)
  have c5 := c 5 (by decide); have c6 := c 6 (by decide); have c7 := c 7 (by decide); have c8 := c 8 (by decide); have c9 := c 9 (by decide)
  simp only [code, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hns : ¬ (s.x 31).toNat < H.top := by have := h.heap.topSp; omega
  have hl := h.len; have h8 := h.heap.top8; have h3 := h.sp8; have hsp := (s.x 31).toNat_lt
  match args, hl with
  | [a], _ =>
  have ha := h.arg 0 (by omega); simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at ha
  have e : (noStack run still).run hb [a] (s.x 31).toNat H = run hb [a] H := ite_eq_right hns
  rw [e]; simp only [run]
  cases hn : hread hb H a.toNat with
  | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
  | some n =>
  obtain ⟨m1, w1, r1, -⟩ := h.word hn
  simp only [Option.bind_some]
  -- up to the test
  have go : ∀ z, (n.toNat < 2 → SStarX KL C (L + 4, put (put (put s 5 a) 6 n) 7 2) z) → (2 ≤ n.toNat → SStarX KL C (L + 5, put (put (put s 5 a) 6 n) 7 2) z) → SStarX KL C (L, s) z := by
    intro z q1 q2
    refine SStarX.ld c0 (s.x 31).toNat (by omega) (h.slot (i := 0) (by omega)) (by decide) ?_
    rw [ha]
    refine SStarX.ld c1 a.toNat (by simp) w1 (by decide) ?_
    simp only [put_m, m1]
    refine SStarX.addi c2 2 (by simp [h.x0]) (by decide) (by decide) ?_
    refine SStarX.bgeu (off := 2) c3 (by decide) (fun q => ?_) (fun q => ?_)
    · exact q2 (by simpa using q)
    · exact q1 (by simpa using q)
  -- what every return has in common
  have back : ∀ (s' : St) (H' : Hp), s'.x 0 = 0 → s'.x 8 = s.x 8 → s'.x 28 = s.x 28 → s'.x 29 = s.x 29 → s'.x 30 = s.x 30 → s'.x 31 = s.x 31 → s'.x 5 = a → H'.top = H.top →
      (∀ c v, hb ≤ c → c < H.top → H'.m c = some v → s'.m c = v) → HAl H' → (∀ c, H.top ≤ c ∨ c < hb → s'.m c = s.m c) → Returned hb 1 1 s s' [a] H' := by
    intro s' H' x0 x8 x28 x29 x30 x31 x5 ht hc hal hm
    have t1 := h.heap.topSp; have t2 := h.heap.hbTop
    have hs : s'.m (s.x 31).toNat = a := by rw [hm _ (.inl t1), ha]
    exact ⟨x0, x8, x28, x29, by rw [x31]; omega, rfl, fun i hi => by rw [show i = 0 by omega]; simpa using hs,
      ⟨h.heap.hb16, by omega, by rw [x31]; omega, by omega, by rw [x30, ht]; exact h.heap.t5, fun c v q1 q2 q3 => hc c v q1 (by omega) q3⟩, hal,
      fun _ => by rw [x31, hs, x5], fun c q => hm c (.inl (by omega)), fun c q => hm c (.inr q)⟩
  by_cases h2 : n.toNat < 2
  · rw [ite_eq_left h2]
    refine ⟨fun vs H' q => ?_, fun fk hk q => by cases q⟩
    cases q
    refine ⟨put (put (put s 5 a) 6 n) 7 2, go _ (fun _ => SStarX.ret c4 (by simp [h.link]; rfl) h.link64 h.base) (fun q => absurd h2 (by omega)), ?_⟩
    exact back _ _ (by simp [h.x0]) rfl rfl rfl rfl rfl rfl rfl h.heap.cells h.cells fun _ _ => rfl
  · rw [ite_eq_right h2]
    cases hx : hread hb H (a.toNat + 16) with
    | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
    | some x =>
    cases hy : hread hb H (a.toNat + 24) with
    | none => exact ⟨fun _ _ q => (by cases q), fun fk hk q => absurd (by cases q; rfl) hk⟩
    | some y =>
    obtain ⟨m2, w2, r2, b2⟩ := h.word hx
    obtain ⟨m3, w3, r3, b3⟩ := h.word hy
    have lx := hread_lt hx; have ly := hread_lt hy
    simp only [Option.bind_some, hput, lx, ly, and_self, ite_true]
    refine ⟨fun vs H' q => ?_, fun fk hk q => by cases q⟩
    cases q
    refine ⟨poke (poke (put (put (put (put (put s 5 a) 6 n) 7 2) 6 x) 7 y) (a.toNat + 16) y) (a.toNat + 24) x, go _ (fun q => absurd q h2) (fun _ => ?_), ?_⟩
    · refine SStarX.ld c5 (a.toNat + 16) (by simp) w2 (by decide) ?_
      simp only [put_m, m2]
      refine SStarX.ld c6 (a.toNat + 24) (by simp) w3 (by decide) ?_
      simp only [put_m, m3]
      refine SStarX.sd c7 (a.toNat + 16) (by simp) w2 (by decide) ?_
      refine SStarX.sd c8 (a.toNat + 24) (by simp) w3 (by decide) ?_
      exact SStarX.ret c9 (by simp only [poke_x, put_x]; exact h.link) h.link64 h.base
    · refine back _ _ (by simp [h.x0]) rfl rfl rfl rfl rfl rfl rfl (fun c v q1 q2 q3 => ?_) (fun c v q => ?_) fun c q => ?_
      · simp only [poke_m] at q3 ⊢; split at q3
        · rename_i e; rw [ite_eq_left e]; cases q3; rfl
        · rename_i e; rw [ite_eq_right e]; split at q3
          · rename_i e; rw [ite_eq_left e]; cases q3; rfl
          · rename_i e; rw [ite_eq_right e]; exact h.heap.cells c v q1 q2 q3
      · simp only at q; split at q
        · rename_i e; rw [e]; exact w3.2.2
        · split at q
          · rename_i e; rw [e]; exact w2.2.2
          · exact h.cells c v q
      · simp only [poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-! ## 5. on memory it is what the def says -/
theorem mean (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (l : List UInt64) (h : l.length < 2 ^ 64) : defMeanX inp κC ms d [.b l] = .ok [.b (swap l)] := by
  have e : (UInt64.ofNat l.length < 2) ↔ l.length < 2 := by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt h]; exact Iff.rfl
  by_cases h2 : l.length < 2
  · have e := e.2 h2
    simp [defMeanX, depthD, d, defMeanR, defMean, ev, evL, prim, val, bind, Except.bind, pure, Except.pure, setSlots, e, swap, show ¬ 2 ≤ l.length by omega]
  · have e : ¬ UInt64.ofNat l.length < 2 := fun q => h2 (e.1 q)
    have g : 2 ≤ l.length := by omega
    simp [defMeanX, depthD, d, defMeanR, defMean, ev, evL, prim, val, bind, Except.bind, pure, Except.pure, setSlots, e, swap, g, show 0 < l.length by omega, show 1 < l.length by omega]

theorem does (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (hb : Nat) : Does hb [.b] [1] [1] (defMeanX inp κC ms d) ((noStack run still).run hb) := by
  refine noStack_does fun σ args ws H hA h8 hhb hk ⟨la, lw, hv, _, _⟩ => .inl ?_
  match args, ws, la, lw with
  | [.w x], [a], _, _ => simp [kOf, W.k] at hk
  | [.b l], [a], _, _ =>
    have ha : σ a.toNat = some (lay64.blk l) := hv 0 _ _ rfl rfl
    have hB := hA.buf ha
    obtain ⟨n1, n2⟩ := read_len hB
    have hl := hB.len.1
    have key : ∃ H', run hb [a] H = .ok ([a], H') ∧ BufAt hb κC H' a (swap l) ∧ H'.top = H.top ∧ ∀ c, ¬ WrBuf (room H a.toNat) a c → H'.m c = H.m c := by
      simp only [run, n1, Option.bind_some, n2, swap]
      by_cases h2 : 2 ≤ l.length
      · rw [ite_eq_right (by omega), dite_eq_left h2]
        have r0 := read_at hB (i := 0) (by omega); have r1 := read_at hB (i := 1) (by omega)
        obtain ⟨H1, e1, B1, t1, m1⟩ := write_at hB (i := 0) (by omega) l[1]
        obtain ⟨H2, e2, B2, t2, m2⟩ := write_at B1 (i := 1) (by rw [List.length_set]; omega) l[0]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc] at r0 r1 e1 e2
        refine ⟨H2, ?_, B2, by omega, fun c hc => (m2 c (by rw [room_write m1]; exact hc)).trans (m1 c hc)⟩
        simp only [r0, r1, e1, e2, Option.bind_some]; rfl
      · rw [ite_eq_left (by omega), dite_eq_right h2]
        exact ⟨H, rfl, hB, rfl, fun _ _ => rfl⟩
    obtain ⟨H', e, hB1, ht, hm⟩ := key
    refine ⟨[.b (swap l)], [a], H', _, mean inp ms l (by have : κC = 268435456 := rfl; omega), e, ⟨hA.writeL ha hB1 ht hm, by omega, by omega, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩⟩
    · intro j e x u hj hx hu
      match j with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hu; subst hj hx hu
        exact ⟨by simp [VR, NanoMain.upd], by simp, fun _ _ _ => .inr ⟨0, l, rfl, rfl, rfl⟩⟩
      | j + 1 => simp at hj
    · intro j j' l1 l2 u u' hne hj hj'
      match j, j' with
      | 0, 0 => exact absurd rfl hne
      | 0, j' + 1 => simp at hj'
      | j + 1, _ => simp at hj
    · intro c _ hn
      have : a.toNat ≠ c := hn 0 l a rfl rfl rfl
      simp [NanoMain.upd, Ne.symm this]

/-! ## 6. it does not matter where the heap lies -/
theorem place (hb δ : Nat) : SimD δ hb [.b] [.b] ((noStack run still).run hb) ((noStack run still).run (hb + δ)) := by
  refine noStack_place fun args args' H H' hL hH hB => ?_
  obtain ⟨a, a', rfl, rfl, hw⟩ := LR.one hL
  simp only [WR] at hw
  simp only [run, hw, show a.toNat + δ + 16 = a.toNat + 16 + δ by omega, show a.toNat + δ + 24 = a.toNat + 24 + δ by omega, hread_sh hH]
  cases hread hb H a.toNat with
  | none => rfl
  | some n =>
  simp only [Option.bind_some]
  by_cases h2 : n.toNat < 2
  · rw [ite_eq_left h2, ite_eq_left h2]; exact ⟨⟨hw, trivial⟩, hH, hB, Nat.le_refl _⟩
  rw [ite_eq_right h2, ite_eq_right h2]
  cases hread hb H (a.toNat + 16) with
  | none => rfl
  | some x =>
  cases hread hb H (a.toNat + 24) with
  | none => rfl
  | some y =>
  simp only [Option.bind_some]
  rcases hput_sh hH (a.toNat + 16) y with ⟨e1, e2⟩ | ⟨H1, H1', e1, e2, h1, t1⟩ <;> rw [e1, e2]
  · rfl
  simp only [Option.bind_some]
  rcases hput_sh h1 (a.toNat + 24) x with ⟨e1, e2⟩ | ⟨H2, H2', e1, e2, h2, t2⟩ <;> rw [e1, e2]
  · rfl
  exact ⟨⟨hw, trivial⟩, h2, ⟨hB.1, by rw [t2, t1]; exact hB.2.1, by rw [t2, t1]; exact hB.2.2⟩, by rw [t2, t1]; exact Nat.le_refl _⟩

/-! ## 7. the entry of the table -/
def swap01 : ByHand where
  name := "swap01"
  d := d
  sig := ([.b], [.b])
  take := [1]
  give := [1]
  code := code
  run := noStack run still
  placed := placed
  does := does
  place := fun hb δ _ _ => place hb δ
end NanoMain.ByHandSwap
