/- Nano/Parser/NumPNil: the NIL-LET rule of `NumSpec.numOkD` (`nilOk`: no let's value has `[]` as a result leaf):
`C.u97` (`isNil`), `C.u95` (the result-leaf walk `NumSpec.rl`), `C.u96` (every let of the body) are sound. -/
import Nano.Parser.NumPEv
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- `u97`: a `[]` node is seen -/
theorem u97_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (h : NumSpec.isNil e = true) : u97 x (u i) = 1 := by
  have hcl := drop_len hx (ser_pos e)
  unfold u97
  rw [tag_rd hx (by omega)]
  cases e with
  | prim pn as =>
    have h1 : bget x (u (i + 1)) = u pn := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    have hp : pn = 5 := by simpa [NumSpec.isNil] using h
    subst hp
    rw [show u i + 1 = u (i + 1) by rw [lit, u_add], h1]
    rfl
  | _ => simp [NumSpec.isNil] at h

theorem rl_leaf {k : Nat} {e : Nd} (h : ¬ ((hdr e).getD 0 0 = 4 ∨ (hdr e).getD 0 0 = 5 ∨ (hdr e).getD 0 0 = 6)) :
    NumSpec.rl k e = [e] := by
  cases k with
  | zero => rfl
  | succ k => cases e <;> first | rfl | (simp [hdr] at h)

/-- `u95`: no result leaf of the pending nodes is `[]` -/
theorem u95_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) :
    ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) → 0 < i →
    u95 n x (u i) (u es.length) = 0 → ∀ p ∈ es, ∀ l ∈ NumSpec.rl p.2 p.1, NumSpec.isNil l = false
  | 0, _, _, _, _, _, _, h => by simp [u95] at h
  | n + 1, [], _, _, _, _, _, _ => by simp
  | n + 1, (e, k) :: es, r, i, hx, hnb, hi, h => by
    obtain ⟨hne, hk⟩ := hnb (e, k) (by simp)
    simp only at hne hk
    have hx0 : x.drop i = serL (e :: es.map Prod.fst) ++ r := by simpa using hx
    have hnb0 : ∀ c ∈ e :: es.map Prod.fst, NB np c := by
      intro c hc; simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨p, hp, rfl⟩
      · exact hne
      · exact (hnb p (by simp [hp])).1
    obtain ⟨hx', hx2, hnb2, hkl, hil⟩ := scan_step hx0 hnb0 hl
    simp only [List.length_map] at hkl
    have hne0 : (u (es.length + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    rw [List.length_cons] at h
    simp only [u95] at h
    rw [ite_eq_right (kne hne0), tag_rd hx' (by omega)] at h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := ser_pos e; omega⟩
    have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
    have hsub : u (es.length + 1) - 1 = u es.length := by
      rw [show (1 : UInt64) = u 1 from rfl, u_sub (by omega) (by omega)]; rfl
    have hrest : ∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2 := fun p hp => hnb p (by simp [hp])
    by_cases ht : (hdr e).getD 0 0 = 4 ∨ (hdr e).getD 0 0 = 5 ∨ (hdr e).getD 0 0 = 6
    · cases e with
      | ite c a b t el =>
        have h0 : x.drop i = [4, u c] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ (serL (es.map Prod.fst) ++ r))))) := by
          rw [hx']; simp [Nd.ser, toU]
        have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ (serL (es.map Prod.fst) ++ r)))) := by
          simpa using drop_shift h0
        have hxb := drop_shift hxa
        have hxt := drop_shift hxb
        have hlen : (Nd.ite c a b t el).ser.length = 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length := by
          simp [Nd.ser]; omega
        have hna := nb_kids hne a (by simp [kids])
        have hnbb := nb_kids hne b (by simp [kids])
        have hnt := nb_kids hne t (by simp [kids])
        have hnel := nb_kids hne el (by simp [kids])
        simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 4) = true from rfl, ite_true] at h
        rw [ha i 2] at h
        rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, -⟩
        · rw [h15, u15_zero'] at h; simp at h
        rw [h15] at h
        rcases u15_ok (by omega) hxb hnbb with h15b | ⟨h15b, -⟩
        · rw [h15b] at h; simp at h
        rw [h15b] at h
        have hq : (u (i + 2 + a.ser.length + b.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hq, Bool.false_eq_true, ite_false] at h
        rw [ha (es.length + 1) 1] at h
        have ih := u95_ok hl n ((t, k') :: (el, k') :: es) r _ (by rw [hxt]; simp [serL]) (by
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨hnt, by simp only; omega⟩
            · exact ⟨hnel, by simp only; omega⟩
            · exact hrest p hp) (by omega) h
        intro p hp l hl'
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [NumSpec.rl, List.mem_append] at hl'
          rcases hl' with hl' | hl'
          · exact ih (t, k') (by simp) l hl'
          · exact ih (el, k') (by simp) l hl'
        · exact ih p (by simp [hp]) l hl'
      | letE s w v b =>
        have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ (serL (es.map Prod.fst) ++ r))) := by
          rw [hx']; simp [Nd.ser, toU]
        have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ (serL (es.map Prod.fst) ++ r)) := by simpa using drop_shift h0
        have hxb := drop_shift hxv
        have hlen : (Nd.letE s w v b).ser.length = 3 + v.ser.length + b.ser.length := by simp [Nd.ser]; omega
        have hnv := nb_kids hne v (by simp [kids])
        have hnb' := nb_kids hne b (by simp [kids])
        simp only [hdr, List.getD_cons_zero, show ((5 : UInt64) == 4) = false from rfl, Bool.false_eq_true, ite_false,
          show ((5 : UInt64) == 5) = true from rfl, ite_true] at h
        rw [ha i 3] at h
        rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, -⟩
        · rw [h15] at h; simp at h
        rw [h15] at h
        have hq : (u (i + 3 + v.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hq, Bool.false_eq_true, ite_false] at h
        have ih := u95_ok hl n ((b, k') :: es) r _ (by rw [hxb]; simp [serL]) (by
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hnb', by simp only; omega⟩
            · exact hrest p hp) (by omega) h
        intro p hp l hl'
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ih (b, k') (by simp) l (by simpa [NumSpec.rl] using hl')
        · exact ih p (by simp [hp]) l hl'
      | pair cs =>
        have r1 : bget x (u (i + 1)) = u cs.length := by
          have := rdh hx' (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
        simp only [hdr, List.getD_cons_zero, show ((6 : UInt64) == 4) = false from rfl, Bool.false_eq_true, ite_false,
          show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, ite_true] at h
        rw [ha i 2, ha i 1, r1, hsub, u_add] at h
        have hes : ((cs.map (·, k')) ++ es).map Prod.fst = cs ++ es.map Prod.fst := by
          simp [List.map_append, List.map_map, Function.comp_def]
        have hl2 : ((cs.map (·, k')) ++ es).length = es.length + cs.length := by simp; omega
        have ih := u95_ok hl n ((cs.map (·, k')) ++ es) r (i + 2) (by rw [hes]; simpa [hdr, kids] using hx2) (by
            intro p hp
            simp only [List.mem_append, List.mem_map] at hp
            rcases hp with ⟨c, hc, rfl⟩ | hp
            · have := kid_len (e := Nd.pair cs) (c := c) (by simpa [kids] using hc)
              exact ⟨nb_kids hne c (by simpa [kids] using hc), by simp only; omega⟩
            · exact hrest p hp) (by omega) (by rw [hl2]; exact h)
        intro p hp l hl'
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [NumSpec.rl, List.mem_flatMap] at hl'
          obtain ⟨c, hc, hl'⟩ := hl'
          exact ih (c, k') (by simp [hc]) l hl'
        · exact ih p (by simp [hp]) l hl'
      | _ => simp [hdr] at ht
    · have t4 : ((hdr e).getD 0 0 == 4) = false := by simpa using fun h4 => ht (Or.inl h4)
      have t5 : ((hdr e).getD 0 0 == 5) = false := by simpa using fun h5 => ht (Or.inr (Or.inl h5))
      have t6 : ((hdr e).getD 0 0 == 6) = false := by simpa using fun h6 => ht (Or.inr (Or.inr h6))
      simp only [t4, t5, t6, Bool.false_eq_true, ite_false] at h
      by_cases h97 : (u97 x (u i) == 1) = true
      · rw [ite_eq_left h97] at h; exact absurd h (by decide)
      rw [ite_eq_right h97] at h
      have hnil : NumSpec.isNil e = false := by
        cases hn : NumSpec.isNil e
        · rfl
        · exact absurd (by rw [u97_ok hl hx' hne hn]; rfl) h97
      rcases u15_ok (by omega) hx' hne with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      rw [h15] at h
      have hq : (u (i + e.ser.length) == 0) = false := by
        rw [u0]; exact u_ne (by omega) (by omega) (by omega)
      simp only [hq, Bool.false_eq_true, ite_false] at h
      rw [hsub] at h
      have ih := u95_ok hl n es r _ (drop_shift hx') hrest (by omega) h
      intro p hp l hl'
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [rl_leaf ht] at hl'
        simp only [List.mem_singleton] at hl'
        rw [hl']; exact hnil
      · exact ih p hp l hl'

/-- `u96`: every node of the pending nodes is `nilN` -/
theorem u96_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) (f0 : Nat) :
    ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2 ∧ p.1.ser.length ≤ f0) →
    0 < i → u96 n x (u i) (u es.length) = 1 → ∀ p ∈ es, ∀ nd ∈ NumSpec.nodes p.2 p.1, NumSpec.nilN f0 nd = true
  | 0, _, _, _, _, _, _, h => by simp [u96] at h
  | n + 1, [], _, _, _, _, _, _ => by simp
  | n + 1, (e, k) :: es, r, i, hx, hnb, hi, h => by
    obtain ⟨hne, hk, hkf⟩ := hnb (e, k) (by simp)
    simp only at hne hk hkf
    have hx0 : x.drop i = serL (e :: es.map Prod.fst) ++ r := by simpa using hx
    have hnb0 : ∀ c ∈ e :: es.map Prod.fst, NB np c := by
      intro c hc; simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨p, hp, rfl⟩
      · exact hne
      · exact (hnb p (by simp [hp])).1
    obtain ⟨hx', hx2, hnb2, hkl, hil⟩ := scan_step hx0 hnb0 hl
    simp only [List.length_map] at hkl
    have hne0 : (u (es.length + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    rw [List.length_cons] at h
    simp only [u96] at h
    rw [ite_eq_right (kne hne0), tag_rd hx' (by omega), u77_node hx' hne (by omega) hkl] at h
    dsimp only at h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := ser_pos e; omega⟩
    have hgo : u96 n x (u (i + (hdr e).length)) (u (es.length + (kids e).length)) = 1 ∧ NumSpec.nilN f0 e = true := by
      by_cases h5 : ((hdr e).getD 0 0 == 5) = true
      · rw [ite_eq_left h5] at h
        by_cases h95 : (u95 16777216 x (u i + 3) 1 == 0) = true
        · rw [ite_eq_left h95] at h
          refine ⟨h, ?_⟩
          cases e with
          | letE s w v b =>
            have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ (serL (es.map Prod.fst) ++ r))) := by
              rw [hx']; simp [Nd.ser, toU]
            have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ (serL (es.map Prod.fst) ++ r)) := by simpa using drop_shift h0
            have hlen : (Nd.letE s w v b).ser.length = 3 + v.ser.length + b.ser.length := by simp [Nd.ser]; omega
            have hnv := nb_kids hne v (by simp [kids])
            have h95' : u95 16777216 x (u (i + 3)) (u [(v, f0)].length) = 0 := by
              rw [show u i + 3 = u (i + 3) by rw [lit, u_add]] at h95
              have h1 : u [(v, f0)].length = 1 := rfl
              rw [h1]; simpa using h95
            have := u95_ok hl 16777216 [(v, f0)] _ (i + 3) (by simpa [serL] using hxv)
              (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnv, by simp only; omega⟩)
              (by omega) h95' (v, f0) (by simp)
            simp only [NumSpec.nilN, Bool.not_eq_true', List.any_eq_false]
            intro l hl'; simpa using this l hl'
          | _ => simp [hdr] at h5
        · rw [ite_eq_right h95] at h; exact absurd h (by decide)
      · rw [ite_eq_right h5] at h
        refine ⟨h, ?_⟩
        cases e <;> first | rfl | (simp [hdr] at h5)
    obtain ⟨hrec, hnil⟩ := hgo
    have hes : ((kids e).map (·, k') ++ es).map Prod.fst = kids e ++ es.map Prod.fst := by
      simp [List.map_append, List.map_map, Function.comp_def]
    have hl2 : ((kids e).map (·, k') ++ es).length = es.length + (kids e).length := by simp; omega
    have ih := u96_ok hl f0 n ((kids e).map (·, k') ++ es) r _ (by rw [hes]; exact hx2) (by
        intro p hp
        simp only [List.mem_append, List.mem_map] at hp
        rcases hp with ⟨c, hc, rfl⟩ | hp
        · have := kid_len hc
          exact ⟨nb_kids hne c hc, by simp only; omega, by simp only; omega⟩
        · exact hnb p (by simp [hp]))
      (by omega) (by rw [hl2]; exact hrec)
    intro p hp nd hnd
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [nodes_succ] at hnd
      simp only [List.mem_cons, List.mem_flatMap] at hnd
      rcases hnd with rfl | ⟨c, hc, hnd⟩
      · exact hnil
      · exact ih (c, k') (by simp [hc]) nd hnd
    · exact ih p (by simp [hp]) nd hnd

/-- `u96` on a def body: `nilOk` -/
theorem u96_body {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i f : Nat}
    (hx : x.drop i = e.ser ++ r) (hnb : NB np e) (hf : e.ser.length ≤ f) (hi : 0 < i)
    (h : u96 16777216 x (u i) 1 = 1) : NumSpec.nilOk f e = true := by
  have h1 : u96 16777216 x (u i) (u [(e, f)].length) = 1 := h
  have := u96_ok hl f 16777216 [(e, f)] r i (by simpa [serL] using hx)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnb, hf, hf⟩) hi h1 (e, f) (by simp)
  simp only [NumSpec.nilOk, List.all_eq_true]
  exact this

end NumP
