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

theorem tl_letE (np f s w : Nat) (v b : Nd) : NumSpec.tl np (f + 1) (.letE s w v b) =
    (NumSpec.reach f v || (NumSpec.mLike s b && !NumSpec.typedV np v) || NumSpec.tl np f b) := rfl

/-- word `k` of a prefix read at `i` (OwnP.xw, not imported here) -/
theorem xw' {x : Buf} {i : Nat} {l rest : List UInt64} (h : x.drop i = l ++ rest) {k : Nat} (hk : k < l.length)
    (hi : i + k < 2 ^ 64) : bget x (u (i + k)) = l.getD k 0 := by
  rw [bget_u x hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have : x[i + k]? = (x.drop i)[k]? := by simp
  rw [this, h, List.getElem?_append_left hk]

/-- `u94`: an operand that is not `typedL` is not taken for one (`p`: at most the `P` parameter slots) -/
theorem u94_ok {np P : Nat} {p : UInt64} (hp : p.toNat ≤ P) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {q : Nat}
    (hx : x.drop q = e.ser ++ r) (hnb : NB np e) (ht : NumSpec.typedL P e = false) : u94 x (u q) p = 0 := by
  have hcl := drop_len hx (ser_pos e)
  have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
  unfold u94
  rw [htag]
  cases e with
  | loc s w =>
    have h1 : bget x (u (q + 1)) = u s := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    have hs : s < 2 ^ 32 := hnb.1
    have hnl : ¬ (u s < p) := by
      rw [UInt64.lt_iff_toNat_lt, u_toNat (by omega)]
      simp [NumSpec.typedL] at ht
      omega
    rw [show u q + 1 = u (q + 1) by rw [lit, u_add], h1]
    simp [hdr, hnl]
  | prim pn as => simp [NumSpec.typedL] at ht
  | call id as => simp [NumSpec.typedL] at ht
  | _ => simp [hdr]

/-- `u93`: a match-like let is seen -/
theorem u93_ok {np P : Nat} {p : UInt64} (hp : p.toNat ≤ P) {x : Buf} (hxl : x.length < 2 ^ 23) {s w : Nat} {v b : Nd}
    {r : Buf} {i : Nat} (hx : x.drop i = (Nd.letE s w v b).ser ++ r) (hnv : NB np v)
    (hm : (NumSpec.mLike s b && !NumSpec.typedV P v) = true) :
    u93 x (u i) (u (i + 3 + v.ser.length)) p = 1 := by
  have hcl := drop_len hx (ser_pos _)
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  rw [Bool.and_eq_true] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hm2' : NumSpec.typedV P v = false := by simpa using hm2
  have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
  have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ r) := by simpa using drop_shift h0
  have hxb : x.drop (i + 3 + v.ser.length) = b.ser ++ r := drop_shift hxv
  have hs : bget x (u (i + 1)) = u s := by have := xw' h0 (k := 1) (by simp) (by omega); simpa using this
  have hv : bget x (u (i + 3)) = (hdr v).getD 0 0 := tag_rd hxv (by omega)
  have hlb := drop_len hxb (ser_pos _)
  obtain ⟨T, hxT⟩ : ∃ T, x.drop (i + 3) = v.ser ++ T := ⟨_, hxv⟩
  unfold u93
  simp only [ha]
  rw [hs]
  cases b with
  | ite c a b2 t el =>
    cases a with
    | loc s' w' =>
      cases b2 with
      | const k =>
        simp only [NumSpec.mLike, Bool.and_eq_true, beq_iff_eq] at hm1
        obtain ⟨rfl, rfl⟩ := hm1
        have hb0 : x.drop (i + 3 + v.ser.length) = [4, u 1, 2, u s', u w', 1] ++ ([k] ++ (t.ser ++ (el.ser ++ r))) := by
          rw [hxb]; simp [Nd.ser, toU]
        have hbl := drop_len hb0 (by simp)
        simp at hbl
        have g0 : bget x (u (i + 3 + v.ser.length)) = 4 := by have := xw' hb0 (k := 0) (by simp) (by omega); simpa using this
        have g1 : bget x (u (i + 3 + v.ser.length + 1)) = u 1 := by have := xw' hb0 (k := 1) (by simp) (by omega); simpa using this
        have g2 : bget x (u (i + 3 + v.ser.length + 2)) = 2 := by have := xw' hb0 (k := 2) (by simp) (by omega); simpa using this
        have g3 : bget x (u (i + 3 + v.ser.length + 3)) = u s' := by have := xw' hb0 (k := 3) (by simp) (by omega); simpa using this
        have g5 : bget x (u (i + 3 + v.ser.length + 5)) = 1 := by have := xw' hb0 (k := 5) (by simp) (by omega); simpa using this
        rw [g0, g1, g2, g3, g5]
        have hgo : (if u94 x (u (i + 3)) p == 1 then (0 : UInt64)
            else if bget x (u (i + 3)) == 3 then (if u94 x (u (i + 5)) p == 1 then 0 else 1) else 1) = 1 := by
          cases v with
          | bin op a2 b3 =>
            have hxa : x.drop (i + 3 + 2) = a2.ser ++ (b3.ser ++ T) := by
              have h1 : x.drop (i + 3) = [3, u op] ++ (a2.ser ++ (b3.ser ++ T)) := by rw [hxT]; simp [Nd.ser, toU]
              simpa using drop_shift h1
            rw [u94_ok hp hxl hxv hnv rfl, u94_ok hp hxl hxa hnv.2.1 hm2', hv]
            simp [hdr]
          | const k2 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | loc s2 w2 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | ite c2 a2 b3 t2 e2 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | letE s2 w2 v2 b3 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | pair cs => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | call id as => simp [NumSpec.typedV, NumSpec.typedL] at hm2'
          | prim pn as => simp [NumSpec.typedV, NumSpec.typedL] at hm2'
          | loop z2 s2 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
          | cont c2 => rw [u94_ok hp hxl hxv hnv hm2', hv]; simp [hdr]
        rw [hgo, show u 1 = (1 : UInt64) from rfl]
        simp
      | _ => simp [NumSpec.mLike] at hm1
    | _ => simp [NumSpec.mLike] at hm1
  | _ => simp [NumSpec.mLike] at hm1

theorem tl_ite (np f c : Nat) (a b t e : Nd) :
    NumSpec.tl np (f + 1) (.ite c a b t e) = (NumSpec.reach f t || NumSpec.tl np f e) := rfl

/-- `u91`: the tail walk meets no event -/
theorem u91_ok {np P : Nat} {p : UInt64} (hp : p.toNat ≤ P) {x : Buf} (hxl : x.length < 2 ^ 23) :
    ∀ (n : Nat) (e : Nd) (r : Buf) (i f : Nat),
    x.drop i = e.ser ++ r → NB np e → e.ser.length ≤ f → 0 < i → u91 n x (u i) p = 0 → NumSpec.tl P f e = false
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
          cases hm : (NumSpec.mLike s b && !NumSpec.typedV P v)
          · rw [Bool.false_or]
            by_cases h93 : (u93 x (u i) (u (i + 3 + v.ser.length)) p == 1) = true
            · rw [ite_eq_left h93] at h; exact absurd h (by decide)
            · rw [ite_eq_right h93] at h
              exact u91_ok hp hxl n b r _ f' hxb hnbb (by omega) (by omega) h
          · have := u93_ok hp hxl hx hnv hm
            rw [this] at h; simp at h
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
          exact u91_ok hp hxl n el r _ f' hxe hne' (by omega) (by omega) h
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
theorem u92_ok {np P : Nat} {p : UInt64} (hp : p.toNat ≤ P) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf}
    {i f : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e) (hf : e.ser.length ≤ f) (hi : 0 < i)
    (h : u92 x (u i) p = 0) : NumSpec.evt P f e = false := by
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
    by_cases hz : u91 16777216 x (u (i + 1)) p = 0
    · rw [hz] at h
      simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true] at h
      rcases u15_ok (by omega) hxz hnz with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      · rw [h15] at h
        have hne : (u (i + 1 + z.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hne, Bool.false_eq_true, ite_false] at h
        show (NumSpec.tl P f z || NumSpec.tl P f s) = false
        rw [u91_ok hp hxl _ z _ _ f hxz hnz (by omega) (by omega) hz, u91_ok hp hxl _ s _ _ f hxs hns (by omega) (by omega) h]
        rfl
    · rw [ite_eq_right (by simpa using hz)] at h; exact absurd h (by decide)
  · have he : NumSpec.evt P f e = NumSpec.tl P f e := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => rfl
    have h10 : ((hdr e).getD 0 0 == 10) = false := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => simp [hdr]
    rw [ite_eq_right (kne h10)] at h
    rw [he]
    exact u91_ok hp hxl _ e r i f hx hnb hf hi h

end NumP
