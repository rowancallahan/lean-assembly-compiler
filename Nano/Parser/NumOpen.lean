/- Nano/Parser/NumOpen: lets with a written type whose value stays open (`NumSpec.openP`): the check `C.u127` is sound (`u127_ok`). -/
import Nano.Parser.NumBase
set_option linter.unusedSectionVars false
namespace NumP
open C ParSpec OwnP NumSpec
open Templates (NB NBL)

theorem isC_tag {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62) :
    (bget x (u q) == 1) = isC e := by
  rw [tag_rd hx hl]; cases e <;> rfl

/-- `u35`: `+ - *` on Nats -/
theorem u35_ok {np : Nat} {x : Buf} {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r) (hl : x.length < 2 ^ 62) (hnb : NB np e) :
    u35 x (u i) = if (match e with | .prim q _ => decide (10 < q) | _ => false) = true then 1 else 0 := by
  unfold u35
  rw [tag_rd hx hl]
  cases e with
  | prim p as =>
    have r1 : bget x (u i + 1) = u p := by
      have := tag1_rd hx hl (by simp [hdr]); simpa [hdr] using this
    obtain ⟨hp32, -, -⟩ := hnb
    rw [r1, ite_eq_left (show ((hdr (.prim p as)).getD 0 0 == 9) = true from rfl), show (10 : UInt64) = u 10 from rfl]
    by_cases c : 10 < p
    · rw [ite_eq_left ((u_lt (by omega) (by omega)).2 c)]; simp [c]
    · rw [ite_eq_right (fun g => c ((u_lt (by omega) (by omega)).1 g))]; simp [c]
  | _ => rfl
/-- its operands are two -/
theorem nat_two {np p : Nat} {as : List Nd} (hnb : NB np (.prim p as)) (h : 10 < p) : ∃ a b, as = [a, b] := by
  obtain ⟨hp32, har, -⟩ := hnb
  have : (g33 p.toUInt64).toNat = 2 := by
    have ne : ∀ k : Nat, k ≤ 10 → (p.toUInt64 == k.toUInt64) = false := fun k hk => by
      rw [beq_eq_false_iff_ne]; intro e; have := congrArg UInt64.toNat e; simp at this; omega
    have e1 := ne 1 (by omega); have e2 := ne 2 (by omega); have e3 := ne 3 (by omega); have e5 := ne 5 (by omega); have e6 := ne 6 (by omega)
    have e8 := ne 8 (by omega); have e10 := ne 10 (by omega)
    simp only [show (1 : Nat).toUInt64 = 1 from rfl, show (2 : Nat).toUInt64 = 2 from rfl, show (3 : Nat).toUInt64 = 3 from rfl, show (5 : Nat).toUInt64 = 5 from rfl,
      show (6 : Nat).toUInt64 = 6 from rfl, show (8 : Nat).toUInt64 = 8 from rfl, show (10 : Nat).toUInt64 = 10 from rfl] at e1 e2 e3 e5 e6 e8 e10
    simp only [g33, e1, e2, e3, e5, e6, e8, e10, Bool.false_eq_true, ite_false]; rfl
  rw [this] at har
  match as, har with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- `u121`: a node it passes is not `numN` -/
theorem u121_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (h : u121 x (u i) = 0) : numN e = false := by
  have n10 : (1 : UInt64) ≠ 0 := by decide
  unfold u121 at h
  rw [u35_ok hx (by omega) hnb, tag_rd hx (by omega)] at h
  cases e with
  | prim p as =>
    by_cases c : 10 < p
    · obtain ⟨a, b, rfl⟩ := nat_two hnb c
      have hna := nb_kids hnb a (by simp [kids])
      have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ r) := by
        have := drop_shift (l1 := [9, u p]) (l2 := a.ser ++ b.ser) (r := r) (by rw [hx, ser_hdr]; simp [hdr, kids, serL])
        simpa using this
      have g0 : u34 x (u i) = 0 := by unfold u34; rw [tag_rd hx (by omega)]; rfl
      rw [ite_eq_left (by simp [c]), g0, ite_eq_right (by decide), show u i + 2 = u (i + 2) by rw [lit, u_add], isC_tag hxa (by omega)] at h
      by_cases g2 : isC a = true
      · rw [ite_eq_left g2] at h; exact absurd h n10
      rw [ite_eq_right g2] at h
      rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, _⟩
      · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n10
      rw [h15] at h
      by_cases hq : (u (i + 2 + a.ser.length) == 0) = true
      · rw [ite_eq_left hq] at h; exact absurd h n10
      rw [ite_eq_right hq, isC_tag (drop_shift hxa) (by omega)] at h
      by_cases g3 : isC b = true
      · rw [ite_eq_left g3] at h; exact absurd h n10
      simp [numN, g2, g3]
    · unfold numN
      split <;> first | rfl | (rename_i e; injection e with e1 e2; subst e1; simp [c]) | (rename_i e; cases e)
  | bin op a b =>
    have hna := nb_kids hnb a (by simp [kids])
    have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ r) := by
      have := drop_shift (l1 := [3, u op]) (l2 := a.ser ++ b.ser) (r := r) (by rw [hx, ser_hdr]; simp [hdr, kids, serL])
      simpa using this
    simp only [Bool.false_eq_true, ite_false, show ((0 : UInt64) == 1) = false from rfl] at h
    rw [ite_eq_left (show ((hdr (.bin op a b)).getD 0 0 == 3) = true from rfl), u34_ok hx (by omega) hnb,
      show u i + 2 = u (i + 2) by rw [lit, u_add], isC_tag hxa (by omega)] at h
    simp only [shN] at h
    by_cases g1 : isShift op = true
    · simp [numN, g1]
    simp only [g1] at h
    rw [ite_eq_right (by decide)] at h
    by_cases g2 : isC a = true
    · rw [ite_eq_left g2] at h; exact absurd h n10
    rw [ite_eq_right g2] at h
    rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, _⟩
    · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n10
    rw [h15] at h
    by_cases hq : (u (i + 2 + a.ser.length) == 0) = true
    · rw [ite_eq_left hq] at h; exact absurd h n10
    rw [ite_eq_right hq, isC_tag (drop_shift hxa) (by omega)] at h
    by_cases g3 : isC b = true
    · rw [ite_eq_left g3] at h; exact absurd h n10
    simp [numN, g2, g3]
  | ite c a b t e =>
    have hna := nb_kids hnb a (by simp [kids])
    have hnb' := nb_kids hnb b (by simp [kids])
    have hnt := nb_kids hnb t (by simp [kids])
    have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ (t.ser ++ (e.ser ++ r))) := by
      have := drop_shift (l1 := [4, u c]) (l2 := a.ser ++ (b.ser ++ (t.ser ++ e.ser))) (r := r)
        (by rw [hx, ser_hdr]; simp [hdr, kids, serL])
      simpa using this
    simp only [Bool.false_eq_true, ite_false, show ((0 : UInt64) == 1) = false from rfl] at h
    rw [ite_eq_right (show ¬ ((hdr (.ite c a b t e)).getD 0 0 == 3) = true from by simp [hdr]),
      ite_eq_left (show ((hdr (.ite c a b t e)).getD 0 0 == 4) = true from rfl),
      show u i + 2 = u (i + 2) by rw [lit, u_add]] at h
    try dsimp only at h
    have hxb := drop_shift hxa
    have hxt := drop_shift hxb
    have hxe := drop_shift hxt
    rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, _⟩
    · rw [h15, u15_zero', ite_eq_left (by decide)] at h; exact absurd h n10
    rw [h15] at h
    rcases u15_ok (by omega) hxb hnb' with h16 | ⟨h16, _⟩
    · rw [h16, ite_eq_left (by decide)] at h; exact absurd h n10
    rw [h16] at h
    by_cases hq : (u (i + 2 + a.ser.length + b.ser.length) == 0) = true
    · rw [ite_eq_left hq] at h; exact absurd h n10
    rw [ite_eq_right hq, isC_tag hxt (by omega)] at h
    by_cases g2 : isC t = true
    · rw [ite_eq_left g2] at h; exact absurd h n10
    rw [ite_eq_right g2] at h
    rcases u15_ok (by omega) hxt hnt with h17 | ⟨h17, _⟩
    · rw [h17, ite_eq_left (by decide)] at h; exact absurd h n10
    rw [h17] at h
    by_cases hq : (u (i + 2 + a.ser.length + b.ser.length + t.ser.length) == 0) = true
    · rw [ite_eq_left hq] at h; exact absurd h n10
    rw [ite_eq_right hq, isC_tag hxe (by omega)] at h
    by_cases g3 : isC e = true
    · rw [ite_eq_left g3] at h; exact absurd h n10
    simp [numN, g2, g3]
  | _ => rfl

/-- `u122`: 0 only if no pending node is `numN` -/
theorem u122_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) : ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) →
    u122 n x (u i) (u es.length) = 0 → (es.flatMap fun p => nodes p.2 p.1).any numN = false
  | 0, _, _, _, _, _, h => absurd h (show (1 : UInt64) ≠ 0 by decide)
  | n + 1, [], _, _, _, _, _ => rfl
  | n + 1, (e, k) :: es, r, i, hx, hnb, h => by
    obtain ⟨k', rfl, hx', hne, h77, hx2, hnb2, hne0, hfl, hlen⟩ := wl_step hl hx hnb
    rw [List.length_cons] at h
    simp only [u122] at h
    rw [ite_eq_right (kne hne0), h77] at h
    dsimp only at h
    by_cases g : (u121 x (u i) == 1) = true
    · rw [ite_eq_left g] at h; exact absurd h (by decide)
    rw [ite_eq_right g] at h
    have h0 : u121 x (u i) = 0 := by
      revert g; unfold u121; dsimp only
      repeat' split
      all_goals first | (intro _; rfl) | (intro g; exact absurd rfl g)
    rw [hfl, List.any_cons, u121_ok hl hx' hne h0, u122_ok hl n _ r _ hx2 hnb2 h]; rfl

/-- `u123`: 0 only if the block does not wait -/
theorem u123_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) (f : Nat) : ∀ (n : Nat) (e : Nd) (r : Buf) (i : Nat),
    x.drop i = e.ser ++ r → NB np e → e.ser.length ≤ f → u123 n x (u i) = 0 → waits f e = false
  | 0, _, _, _, _, _, _, h => absurd h (show (1 : UInt64) ≠ 0 by decide)
  | n + 1, e, r, i, hx, hnb, hf, h => by
    have n10 : (1 : UInt64) ≠ 0 := by decide
    cases e with
    | letE s w v b =>
      obtain ⟨hxv, hlen⟩ := let_pos hx
      have hnv := nb_kids hnb v (by simp [kids])
      have hnbd := nb_kids hnb b (by simp [kids])
      simp only [u123] at h
      rw [tag_rd hx (by omega), ite_eq_left (show ((hdr (.letE s w v b)).getD 0 0 == 5) = true from rfl),
        show u i + 3 = u (i + 3) by rw [lit, u_add]] at h
      by_cases g : (u122 16777216 x (u (i + 3)) 1 == 0) = true
      case neg => rw [ite_eq_right g] at h; exact absurd h n10
      rw [ite_eq_left g] at h
      have hv := u122_ok hl 16777216 [(v, f)] _ (i + 3) (by simpa [serL] using hxv)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnv, by simp only; omega⟩)
        (by rw [show u [(v, f)].length = 1 from rfl]; simpa using g)
      rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, _⟩
      · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n10
      rw [h15] at h
      by_cases hq : (u (i + 3 + v.ser.length) == 0) = true
      · rw [ite_eq_left hq] at h; exact absurd h n10
      rw [ite_eq_right hq] at h
      have hb := u123_ok hl f n b r _ (drop_shift hxv) hnbd (by omega) h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv
      simp only [waits, hv, hb, Bool.or_false]
    | _ => rfl

/-- `u124`: a node it passes is `openN` (`hA`: `u128` finds the identity functions) -/
theorem u124_ok {np : Nat} {x : Buf} {P : List DefA} (hA : ∀ j < 2 ^ 32, u128 16777216 x 1 (u j) = 0 → isAt P j = false) (hl : x.length < 2 ^ 23) (f : Nat) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (hf : e.ser.length ≤ f) (h : u124 x (u i) = 1) : openN f P e = true := by
  cases e with
  | letE s w v b =>
    obtain ⟨hxv, hlen⟩ := let_pos hx
    have hnv := nb_kids hnb v (by simp [kids])
    cases v with
    | call id as =>
      match as, hxv, hnv, hlen with
      | [], _, _, _ => rfl
      | _ :: _ :: _, _, _, _ => rfl
      | [e1], hxv, hnv, hlen =>
        have hx1 : x.drop (i + 3 + 3) = e1.ser ++ (b.ser ++ r) := by
          have := drop_shift (l1 := [8, u id, u 1]) (l2 := e1.ser) (r := b.ser ++ r) (by rw [hxv, ser_hdr]; simp [hdr, kids, serL])
          simpa using this
        have hl1 : (Nd.call id [e1]).ser.length = 3 + e1.ser.length := by rw [ser_hdr]; simp [hdr, kids, serL]; omega
        have hcl := drop_len hxv (ser_pos _)
        have a4 : bget x (u (i + 3 + 1)) = u id := by
          have := rdh hxv (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
        have a5 : bget x (u (i + 3 + 2)) = u 1 := by
          have := rdh hxv (by omega : x.length < 2 ^ 62) (k := 2) (by simp [hdr]); simpa [hdr] using this
        unfold u124 at h
        rw [tag_rd hx (by omega), ite_eq_left (by rfl),
          show u i + 3 = u (i + 3) by rw [lit, u_add], tag_rd hxv (by omega), ite_eq_left (by rfl),
          show u i + 4 = u (i + 3 + 1) by rw [lit, u_add], a4,
          show u i + 5 = u (i + 3 + 2) by rw [lit, u_add], a5, ite_eq_left (by rfl),
          show u i + 6 = u (i + 3 + 3) by rw [lit, u_add]] at h
        by_cases g : (u123 16777216 x (u (i + 3 + 3)) == 0) = true
        case neg =>
          rw [ite_eq_right g] at h
          by_cases g2 : (u128 16777216 x 1 (u id) == 0) = true
          · simp [openN, hA id hnv.1 (by simpa using g2)]
          · rw [ite_eq_right g2] at h; exact absurd h (by decide)
        have := u123_ok hl f 16777216 e1 _ _ hx1 (nb_kids hnv e1 (by simp [kids])) (by omega) (by simpa using g)
        simp [openN, this]
    | _ => rfl
  | _ => rfl

/-- `u125`: every node of the pending nodes is `openN` -/
theorem u125_ok {np : Nat} {x : Buf} {P : List DefA} (hA : ∀ j < 2 ^ 32, u128 16777216 x 1 (u j) = 0 → isAt P j = false) (hl : x.length < 2 ^ 23) (f : Nat) : ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) → x.length ≤ f →
    u125 n x (u i) (u es.length) = 1 → (es.flatMap fun p => nodes p.2 p.1).all (openN f P) = true
  | 0, _, _, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, [], _, _, _, _, _, _ => rfl
  | n + 1, (e, k) :: es, r, i, hx, hnb, hf, h => by
    obtain ⟨k', rfl, hx', hne, h77, hx2, hnb2, hne0, hfl, hlen⟩ := wl_step hl hx hnb
    have hcl := drop_len hx' (ser_pos e)
    rw [List.length_cons] at h
    simp only [u125] at h
    rw [ite_eq_right (kne hne0), h77] at h
    dsimp only at h
    by_cases g : (u124 x (u i) == 1) = true
    case neg => rw [ite_eq_right g] at h; exact absurd h (by decide)
    rw [ite_eq_left g] at h
    rw [hfl, List.all_cons, u124_ok hA hl f hx' hne (by omega) (by simpa using g), u125_ok hA hl f n _ r _ hx2 hnb2 hf h]; rfl

end NumP
