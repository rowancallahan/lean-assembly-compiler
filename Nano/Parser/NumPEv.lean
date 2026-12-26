/- Nano/Parser/NumPEv: the DEFAULT-EVENT rule of `NumSpec.numOkD` (a def with a let-bound numeral has no event):
`C.u90` (no group has a slot), `C.u91` (the tail walk `NumSpec.tl`), `C.u92` (`NumSpec.evt`) are sound. -/
import Nano.Parser.NumPDef
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- `u90`: no group has a slot -/
theorem u90_ok {g : Buf} (hl : g.length < 2 ^ 62) : ∀ (m : Nat) (A B : List NumSpec.G), g = encG (A ++ B) →
    u90 m g (u (encG A).length) = 1 → ∀ G ∈ B, G.vs = []
  | 0, _, _, _, hr => by simp [u90] at hr
  | m + 1, A, [], _, _ => by simp
  | m + 1, A, G :: B, hg, hr => by
    obtain ⟨r0, r1, r2, hpre, e3, e4, e5, hlt⟩ := rec_rd hg hl
    rw [u90, ite_eq_left (glt hl hlt), r0] at hr
    by_cases h0 : G.vs.length = 0
    · have hv : G.vs = [] := List.eq_nil_of_length_eq_zero h0
      rw [h0, ite_eq_left (keq (show (u 0 == 0) = true from rfl)), e3] at hr
      have e6 : (encG A ++ ghd G).length = (encG (A ++ [G])).length := by rw [← e5, hv]; simp
      rw [e6] at hr
      have ih := u90_ok hl m (A ++ [G]) B (by simpa using hg) hr
      intro G' hG'
      rcases List.mem_cons.1 hG' with rfl | hG'
      · exact hv
      · exact ih G' hG'
    · have hlen := hpre.length_le
      simp at hlen
      rw [ite_eq_right (kne (by rw [u0]; exact u_ne (by omega) (by omega) h0))] at hr
      exact absurd hr (by decide)

theorem tl_letE (f s w : Nat) (v b : Nd) : NumSpec.tl (f + 1) (.letE s w v b) = (NumSpec.reach f v || NumSpec.tl f b) := rfl
theorem tl_ite (f c : Nat) (a b t e : Nd) :
    NumSpec.tl (f + 1) (.ite c a b t e) = (NumSpec.reach f t || NumSpec.tl f e) := rfl

/-- `u91`: the tail walk meets no event -/
theorem u91_ok {np : Nat} {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (e : Nd) (r : Buf) (i f : Nat),
    x.drop i = e.ser ++ r → NB np e → e.ser.length ≤ f → 0 < i → u91 n x (u i) = 0 → NumSpec.tl f e = false
  | 0, _, _, _, _, _, _, _, _, h => by simp [u91] at h
  | n + 1, e, r, i, f, hx, hnb, hf, hi, h => by
    have hcl := drop_len hx (ser_pos e)
    have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := ser_pos e; omega⟩
    have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
    rw [u91, htag] at h
    cases e with
    | letE s w v b =>
      have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ r) := by
        have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
        simpa using drop_shift h0
      have hxb : x.drop (i + 3 + v.ser.length) = b.ser ++ r := drop_shift hxv
      have hlen : (Nd.letE s w v b).ser.length = 3 + v.ser.length + b.ser.length := by simp [Nd.ser]; omega
      have hnv := nb_kids hnb v (by simp [kids])
      have hnbb := nb_kids hnb b (by simp [kids])
      simp only [hdr, List.getD_cons_zero, show ((5 : UInt64) == 5) = true from rfl, ite_true] at h
      rw [ha 3, u87_ok hxl hxv (f := f') (by omega) hnv] at h
      rw [tl_letE]
      cases hr : NumSpec.reach f' v
      · rw [hr] at h
        simp only [w2, Bool.false_eq_true, ite_false, show ((0 : UInt64) == 0) = true from rfl, ite_true] at h
        rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, -⟩
        · rw [h15] at h; simp at h
        · rw [h15] at h
          have hne : (u (i + 3 + v.ser.length) == 0) = false := by
            rw [u0]; exact u_ne (by omega) (by omega) (by omega)
          simp only [hne, Bool.false_eq_true, ite_false] at h
          rw [Bool.false_or]
          exact u91_ok hxl n b r _ f' hxb hnbb (by omega) (by omega) h
      · rw [hr] at h; simp [w2] at h
    | ite c a b t el =>
      have h0 : x.drop i = [4, u c] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r)))) := by rw [hx]; simp [Nd.ser, toU]
      have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r))) := by simpa using drop_shift h0
      have hxb : x.drop (i + 2 + a.ser.length) = b.ser ++ (t.ser ++ (el.ser ++ r)) := drop_shift hxa
      have hxt : x.drop (i + 2 + a.ser.length + b.ser.length) = t.ser ++ (el.ser ++ r) := drop_shift hxb
      have hxe : x.drop (i + 2 + a.ser.length + b.ser.length + t.ser.length) = el.ser ++ r := drop_shift hxt
      have hlen : (Nd.ite c a b t el).ser.length = 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length := by
        simp [Nd.ser]; omega
      have hna := nb_kids hnb a (by simp [kids])
      have hnbb := nb_kids hnb b (by simp [kids])
      have hnt := nb_kids hnb t (by simp [kids])
      have hne' := nb_kids hnb el (by simp [kids])
      simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 5) = false from rfl, Bool.false_eq_true, ite_false,
        show ((4 : UInt64) == 4) = true from rfl, ite_true] at h
      rw [ha 2] at h
      rw [tl_ite]
      rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, -⟩
      · rw [h15, u15_zero'] at h; simp at h
      rw [h15] at h
      rcases u15_ok (by omega) hxb hnbb with h15b | ⟨h15b, -⟩
      · rw [h15b] at h; simp at h
      rw [h15b] at h
      have hne : (u (i + 2 + a.ser.length + b.ser.length) == 0) = false := by
        rw [u0]; exact u_ne (by omega) (by omega) (by omega)
      simp only [hne, Bool.false_eq_true, ite_false] at h
      rw [u87_ok hxl hxt (f := f') (by omega) hnt] at h
      cases hr : NumSpec.reach f' t
      · rw [hr] at h
        simp only [w2, Bool.false_eq_true, ite_false, show ((0 : UInt64) == 0) = true from rfl, ite_true] at h
        rcases u15_ok (by omega) hxt hnt with h15t | ⟨h15t, -⟩
        · rw [h15t] at h; simp at h
        · rw [h15t] at h
          have hne2 : (u (i + 2 + a.ser.length + b.ser.length + t.ser.length) == 0) = false := by
            rw [u0]; exact u_ne (by omega) (by omega) (by omega)
          simp only [hne2, Bool.false_eq_true, ite_false] at h
          rw [Bool.false_or]
          exact u91_ok hxl n el r _ f' hxe hne' (by omega) (by omega) h
      · rw [hr] at h; simp [w2] at h
    | const c => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | loc s w => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | bin op a b => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | pair cs => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | call id as => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | prim p as => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | loop z s => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h
    | cont c => simpa [hdr, NumSpec.tl, u87_ok hxl hx hf hnb, w2] using h

/-- `u92`: the def body has no default event -/
theorem u92_ok {np : Nat} {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i f : Nat}
    (hx : x.drop i = e.ser ++ r) (hnb : NB np e) (hf : e.ser.length ≤ f) (hi : 0 < i) (h : u92 x (u i) = 0) :
    NumSpec.evt f e = false := by
  have hcl := drop_len hx (ser_pos e)
  have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
  have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
  rw [u92, htag] at h
  by_cases hloop : ∃ z s, e = .loop z s
  · obtain ⟨z, s, rfl⟩ := hloop
    have hxz : x.drop (i + 1) = z.ser ++ (s.ser ++ r) := by
      have h0 : x.drop i = [10] ++ (z.ser ++ (s.ser ++ r)) := by rw [hx]; simp [Nd.ser]
      simpa using drop_shift h0
    have hxs : x.drop (i + 1 + z.ser.length) = s.ser ++ r := drop_shift hxz
    have hlen : (Nd.loop z s).ser.length = 1 + z.ser.length + s.ser.length := by simp [Nd.ser]; omega
    have hnz := nb_kids hnb z (by simp [kids])
    have hns := nb_kids hnb s (by simp [kids])
    simp only [hdr, List.getD_cons_zero, show ((10 : UInt64) == 10) = true from rfl, ite_true] at h
    rw [ha 1] at h
    by_cases hz : u91 16777216 x (u (i + 1)) = 0
    · rw [hz] at h
      simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true] at h
      rcases u15_ok (by omega) hxz hnz with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      · rw [h15] at h
        have hne : (u (i + 1 + z.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hne, Bool.false_eq_true, ite_false] at h
        show (NumSpec.tl f z || NumSpec.tl f s) = false
        rw [u91_ok hxl _ z _ _ f hxz hnz (by omega) (by omega) hz, u91_ok hxl _ s _ _ f hxs hns (by omega) (by omega) h]
        rfl
    · rw [ite_eq_right (by simpa using hz)] at h; exact absurd h (by decide)
  · have he : NumSpec.evt f e = NumSpec.tl f e := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => rfl
    have h10 : ((hdr e).getD 0 0 == 10) = false := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => simp [hdr]
    rw [ite_eq_right (kne h10)] at h
    rw [he]
    exact u91_ok hxl _ e r i f hx hnb hf hi h

end NumP
