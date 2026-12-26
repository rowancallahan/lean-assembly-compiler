/- Nano/Parser/NumPEv: the DEFAULT-EVENT rule of `NumSpec.numOkD` (a def with a let-bound numeral has no event):
`C.u90` (no group with a slot has UInt64 evidence), `C.u91` (the tail walk `NumSpec.tl`), `C.u92` (`NumSpec.evt`) are sound. -/
import Nano.Parser.NumPDef
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- `u90`: no group with a slot has UInt64 evidence (`f`: the UInt64 marks) -/
theorem u90_ok {g : Buf} (f : Buf) (hl : g.length < 2 ^ 62) : ∀ (m : Nat) (A B : List NumSpec.G), g = encG (A ++ B) →
    u90 m f g (u (encG A).length) = 1 →
    ∀ G ∈ B, G.vs = [] ∨ ((u G.d == 1) || (G.vs.map u).any fun w => bget f w != 0) = false
  | 0, _, _, _, hr => by simp [u90] at hr
  | m + 1, A, [], _, _ => by simp
  | m + 1, A, G :: B, hg, hr => by
    obtain ⟨r0, r1, r2, hpre, e3, e4, e5, hlt⟩ := rec_rd hg hl
    rw [u90] at hr
    zeta_at at hr
    rw [ite_eq_left (glt hl hlt), r0, r1, e3] at hr
    have ih := u90_ok f hl m (A ++ [G]) B (by simpa using hg)
    by_cases h0 : G.vs.length = 0
    · have hv : G.vs = [] := List.eq_nil_of_length_eq_zero h0
      rw [h0, ite_eq_left (keq (show (u 0 == 0) = true from rfl))] at hr
      have e6 : (encG A ++ ghd G).length = (encG (A ++ [G])).length := by rw [← e5, hv]; simp
      rw [e6] at hr
      intro G' hG'
      rcases List.mem_cons.1 hG' with rfl | hG'
      · exact Or.inl hv
      · exact ih hr G' hG'
    · have hlen := hpre.length_le
      simp at hlen
      rw [ite_eq_right (kne (by rw [u0]; exact u_ne (by omega) (by omega) h0))] at hr
      by_cases hq : (u G.d == 1) = true
      · rw [ite_eq_left hq] at hr; exact absurd hr (by decide)
      rw [ite_eq_right hq, e4] at hr
      have hfa := u59_ok f 16777216 _ _ g hpre hl
      generalize u59 16777216 f g (u (encG A ++ ghd G).length) (u ((encG A ++ ghd G).length + (G.vs.map u).length)) = a
        at hr hfa
      by_cases ha : (a == 0) = true
      · rw [ite_eq_left ha, e5] at hr
        have ha0 : a = 0 := by simpa using ha
        intro G' hG'
        rcases List.mem_cons.1 hG' with rfl | hG'
        · right
          have hany : ((G'.vs.map u).any fun w => bget f w != 0) = false := by
            rcases hfa with h2 | h2
            · rw [ha0] at h2; exact absurd h2 (by decide)
            · rw [ha0] at h2
              cases hb : ((G'.vs.map u).any fun w => bget f w != 0)
              · rfl
              · rw [hb] at h2; exact absurd h2 (by decide)
          rw [hany]; simpa using hq
        · exact ih hr G' hG'
      · rw [ite_eq_right ha] at hr; exact absurd hr (by decide)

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

/-- `u103`: a literal test of slot `s` is seen -/
theorem u103_ok {x : Buf} (hxl : x.length < 2 ^ 23) {s : Nat} {a b : Nd} {r : Buf} {q : Nat}
    (hx : x.drop q = a.ser ++ (b.ser ++ r)) (hs : s < 2 ^ 32) (hp : NumSpec.pat s a b = true) :
    u103 x (u s) (u q) = 1 := by
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  unfold u103
  simp only [ha]
  cases a with
  | loc s' w' =>
    cases b with
    | const k =>
      simp only [NumSpec.pat, beq_iff_eq] at hp
      subst hp
      have h0 : x.drop q = [2, u s', u w', 1] ++ ([k] ++ r) := by rw [hx]; simp [Nd.ser, toU]
      have hl := drop_len h0 (by simp)
      simp at hl
      have g0 : bget x (u q) = 2 := by have := xw' h0 (k := 0) (by simp) (by omega); simpa using this
      have g1 : bget x (u (q + 1)) = u s' := by have := xw' h0 (k := 1) (by simp) (by omega); simpa using this
      have g3 : bget x (u (q + 3)) = 1 := by have := xw' h0 (k := 3) (by simp) (by omega); simpa using this
      rw [g0, g1, g3]; simp
    | _ => simp [NumSpec.pat] at hp
  | ite c a2 b2 t e =>
    cases a2 with
    | loc s' w' =>
      cases b2 with
      | const k =>
        simp only [NumSpec.pat, beq_iff_eq] at hp
        subst hp
        have h0 : x.drop q = [4, u c, 2, u s', u w', 1] ++ ([k] ++ (t.ser ++ (e.ser ++ (b.ser ++ r)))) := by
          rw [hx]; simp [Nd.ser, toU]
        have hl := drop_len h0 (by simp)
        simp at hl
        have g0 : bget x (u q) = 4 := by have := xw' h0 (k := 0) (by simp) (by omega); simpa using this
        have g2 : bget x (u (q + 2)) = 2 := by have := xw' h0 (k := 2) (by simp) (by omega); simpa using this
        have g3 : bget x (u (q + 3)) = u s' := by have := xw' h0 (k := 3) (by simp) (by omega); simpa using this
        have g5 : bget x (u (q + 5)) = 1 := by have := xw' h0 (k := 5) (by simp) (by omega); simpa using this
        rw [g0, g2, g3, g5]; simp
      | _ => simp [NumSpec.pat] at hp
    | _ => simp [NumSpec.pat] at hp
  | bin op a2 b2 =>
    cases a2 with
    | bin o1 a3 b3 =>
      cases a3 with
      | loc s1 w1 =>
        cases b3 with
        | const k1 =>
          cases b2 with
          | bin o2 a4 b4 =>
            cases a4 with
            | loc s2 w2' =>
              cases b4 with
              | const k2 =>
                simp only [NumSpec.pat, Bool.or_eq_true, beq_iff_eq] at hp
                have h0 : x.drop q = [3, u op, 3, u o1, 2, u s1, u w1, 1, k1, 3, u o2, 2, u s2, u w2', 1] ++
                    ([k2] ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
                have hl := drop_len h0 (by simp)
                simp at hl
                have g0 : bget x (u q) = 3 := by have := xw' h0 (k := 0) (by simp) (by omega); simpa using this
                have g2 : bget x (u (q + 2)) = 3 := by have := xw' h0 (k := 2) (by simp) (by omega); simpa using this
                have g4 : bget x (u (q + 4)) = 2 := by have := xw' h0 (k := 4) (by simp) (by omega); simpa using this
                have g5 : bget x (u (q + 5)) = u s1 := by have := xw' h0 (k := 5) (by simp) (by omega); simpa using this
                have g7 : bget x (u (q + 7)) = 1 := by have := xw' h0 (k := 7) (by simp) (by omega); simpa using this
                have g9 : bget x (u (q + 9)) = 3 := by have := xw' h0 (k := 9) (by simp) (by omega); simpa using this
                have g11 : bget x (u (q + 11)) = 2 := by have := xw' h0 (k := 11) (by simp) (by omega); simpa using this
                have g12 : bget x (u (q + 12)) = u s2 := by have := xw' h0 (k := 12) (by simp) (by omega); simpa using this
                have g14 : bget x (u (q + 14)) = 1 := by have := xw' h0 (k := 14) (by simp) (by omega); simpa using this
                rw [g0, g2, g4, g5, g7, g9, g11, g12, g14]
                rcases hp with rfl | rfl <;> simp
              | _ => simp [NumSpec.pat] at hp
            | _ => simp [NumSpec.pat] at hp
          | _ => simp [NumSpec.pat] at hp
        | _ => simp [NumSpec.pat] at hp
      | _ => simp [NumSpec.pat] at hp
    | _ => simp [NumSpec.pat] at hp
  | _ => simp [NumSpec.pat] at hp

/-- `u102`: an `if` chain testing slot `s` against a literal is seen -/
theorem u102_ok {np : Nat} {x : Buf} (hxl : x.length < 2 ^ 23) {s : Nat} (hs : s < 2 ^ 32) :
    ∀ (n : Nat) (e : Nd) (r : Buf) (q f : Nat), x.drop q = e.ser ++ r → NB np e → NumSpec.tst s f e = true →
    u102 n x (u s) (u q) = 1
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, e, r, q, f, hx, hnb, ht => by
    have hcl := drop_len hx (ser_pos e)
    have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
    cases f with
    | zero => simp [NumSpec.tst] at ht
    | succ f =>
      cases e with
      | ite c a b t el =>
        have h0 : x.drop q = [4, u c] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r)))) := by rw [hx]; simp [Nd.ser, toU]
        have hxa : x.drop (q + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ r))) := by simpa using drop_shift h0
        have hxb : x.drop (q + 2 + a.ser.length) = b.ser ++ (t.ser ++ (el.ser ++ r)) := drop_shift hxa
        have hxt : x.drop (q + 2 + a.ser.length + b.ser.length) = t.ser ++ (el.ser ++ r) := drop_shift hxb
        have hxe : x.drop (q + 2 + a.ser.length + b.ser.length + t.ser.length) = el.ser ++ r := drop_shift hxt
        have hlen : (Nd.ite c a b t el).ser.length = 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length := by
          simp [Nd.ser]; omega
        have hna := nb_kids hnb a (by simp [kids])
        have hnbb := nb_kids hnb b (by simp [kids])
        have hnt := nb_kids hnb t (by simp [kids])
        have hne := nb_kids hnb el (by simp [kids])
        have g0 : bget x (u q) = 4 := by have := xw' h0 (k := 0) (by simp) (by omega); simpa using this
        have g1 : bget x (u (q + 1)) = u c := by have := xw' h0 (k := 1) (by simp) (by omega); simpa using this
        unfold u102
        simp only [ha]
        rw [g0, if_pos (show ((4 : UInt64) == 4) = true from rfl), g1]
        by_cases hcond : ((if (u c == 1) = true then u103 x (u s) (u (q + 2)) else 0) == 1) = true
        · rw [if_pos hcond]
        rw [if_neg hcond]
        simp only [NumSpec.tst, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
        have hel : NumSpec.tst s f el = true := by
          rcases ht with ⟨rfl, hp⟩ | ht
          · exfalso
            apply hcond
            rw [if_pos (show (u 1 == (1 : UInt64)) = true from rfl), u103_ok hxl hxa hs hp]; rfl
          · exact ht
        rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, -⟩
        · rw [h15, u15_zero', u15_zero']; rfl
        rw [h15]
        rcases u15_ok (by omega) hxb hnbb with h15b | ⟨h15b, -⟩
        · rw [h15b, u15_zero']; rfl
        rw [h15b]
        rcases u15_ok (by omega) hxt hnt with h15t | ⟨h15t, -⟩
        · rw [h15t]; rfl
        rw [h15t]
        have hq : (u (q + 2 + a.ser.length + b.ser.length + t.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hq, Bool.false_eq_true, ite_false]
        exact u102_ok hxl hs n el r _ f hxe hne hel
      | _ => simp [NumSpec.tst] at ht

/-- `u104`: a match-like body is seen -/
theorem u104_ok {np : Nat} {x : Buf} (hxl : x.length < 2 ^ 23) {s : Nat} (hs : s < 2 ^ 32) {b : Nd} {r : Buf} {q f : Nat}
    (hx : x.drop q = b.ser ++ r) (hnb : NB np b) (hm : NumSpec.mLike s f b = true) : u104 x (u s) (u q) = 1 := by
  have hcl := drop_len hx (ser_pos b)
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  unfold u104
  rw [tag_rd hx (by omega)]
  cases b with
  | letE s2 w2' v2 b2 =>
    have h0 : x.drop q = [5, u s2, u w2'] ++ (v2.ser ++ (b2.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
    have hxv : x.drop (q + 3) = v2.ser ++ (b2.ser ++ r) := by simpa using drop_shift h0
    have hxb : x.drop (q + 3 + v2.ser.length) = b2.ser ++ r := drop_shift hxv
    have hlen : (Nd.letE s2 w2' v2 b2).ser.length = 3 + v2.ser.length + b2.ser.length := by simp [Nd.ser]; omega
    simp only [hdr, List.getD_cons_zero, show ((5 : UInt64) == 5) = true from rfl, ite_true, ha]
    rcases u15_ok (by omega) hxv (nb_kids hnb v2 (by simp [kids])) with h15 | ⟨h15, -⟩
    · rw [h15]; rfl
    rw [h15]
    have hq : (u (q + 3 + v2.ser.length) == 0) = false := by rw [u0]; exact u_ne (by omega) (by omega) (by omega)
    simp only [hq, Bool.false_eq_true, ite_false]
    exact u102_ok hxl hs _ b2 r _ f hxb (nb_kids hnb b2 (by simp [kids])) hm
  | ite c a b2 t el =>
    simp only [hdr, List.getD_cons_zero, show ((4 : UInt64) == 5) = false from rfl, Bool.false_eq_true, ite_false]
    exact u102_ok hxl hs _ _ r q f hx hnb hm
  | _ => cases f <;> simp [NumSpec.mLike, NumSpec.tst] at hm

/-- `u93`: a match-like let is seen -/
theorem u93_ok {np P : Nat} {p : UInt64} (hp : p.toNat ≤ P) {x : Buf} (hxl : x.length < 2 ^ 23) {s w : Nat} {v b : Nd}
    {r : Buf} {i f : Nat} (hx : x.drop i = (Nd.letE s w v b).ser ++ r) (hnb : NB np (.letE s w v b))
    (hm : (NumSpec.mLike s f b && !NumSpec.typedV P v) = true) :
    u93 x (u i) (u (i + 3 + v.ser.length)) p = 1 := by
  have hcl := drop_len hx (ser_pos _)
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  rw [Bool.and_eq_true] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hm2' : NumSpec.typedV P v = false := by simpa using hm2
  obtain ⟨hs32, -, hnv, hnbb⟩ := hnb
  have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
  have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ r) := by simpa using drop_shift h0
  have hxb : x.drop (i + 3 + v.ser.length) = b.ser ++ r := drop_shift hxv
  have hs : bget x (u (i + 1)) = u s := by have := xw' h0 (k := 1) (by simp) (by omega); simpa using this
  have hv : bget x (u (i + 3)) = (hdr v).getD 0 0 := tag_rd hxv (by omega)
  obtain ⟨T, hxT⟩ : ∃ T, x.drop (i + 3) = v.ser ++ T := ⟨_, hxv⟩
  unfold u93
  simp only [ha]
  rw [hs, u104_ok hxl hs32 hxb hnbb hm1, if_pos (show ((1 : UInt64) == 1) = true from rfl)]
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

/-- `u94`, exactly (`P`: the parameter slots) -/
theorem u94_eq {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {q : Nat}
    (hx : x.drop q = e.ser ++ r) (hnb : NB np e) : u94 x (u q) (u P) = w2 (NumSpec.typedL P e) := by
  have hcl := drop_len hx (ser_pos e)
  have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
  unfold u94
  rw [htag]
  cases e with
  | loc s w =>
    have h1 : bget x (u (q + 1)) = u s := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    have hs : s < 2 ^ 32 := hnb.1
    rw [show u q + 1 = u (q + 1) by rw [lit, u_add], h1]
    by_cases hsp : s < P
    · have : u s < u P := by rw [UInt64.lt_iff_toNat_lt, u_toNat (by omega), u_toNat (by omega)]; exact hsp
      simp [hdr, NumSpec.typedL, w2, this, hsp]
    · have : ¬ (u s < u P) := by rw [UInt64.lt_iff_toNat_lt, u_toNat (by omega), u_toNat (by omega)]; exact hsp
      simp [hdr, NumSpec.typedL, w2, this, hsp]
  | _ => simp [hdr, NumSpec.typedL, w2]

/-- `u99`: `typedV` -/
theorem u99_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {q : Nat}
    (hx : x.drop q = e.ser ++ r) (hnb : NB np e) : u99 x (u q) (u P) = w2 (NumSpec.typedV P e) := by
  have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
  unfold u99
  rw [htag]
  cases e with
  | bin op a b =>
    have hxa : x.drop (q + 2) = a.ser ++ (b.ser ++ r) := by
      have h0 : x.drop q = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
      simpa using drop_shift h0
    simp only [hdr, List.getD_cons_zero, show ((3 : UInt64) == 3) = true from rfl, ite_true]
    rw [show u q + 2 = u (q + 2) by rw [lit, u_add], u94_eq hP hxl hxa (nb_kids hnb a (by simp [kids]))]
    rfl
  | const c => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | loc s w => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | ite c a b t e => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | letE s w v b => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | pair cs => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | call id as => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | prim pn as => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | loop z s => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb
  | cont c => simpa [hdr, NumSpec.typedV] using u94_eq hP hxl hx hnb

/-- the waiting lets after a let -/
def nxt (P d s w : Nat) (v : Nd) : Nat := if NumSpec.typedV P v then d else NumSpec.act d s w

theorem nxt_lt {P d s w : Nat} {v : Nd} (hd : d < 2 ^ 33) (hs : s < 2 ^ 32) : nxt P d s w v < 2 ^ 33 := by
  unfold nxt NumSpec.act; split
  · exact hd
  · split <;> omega

/-- `u100`: the waiting lets after the let at `i` -/
theorem u100_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) {s w : Nat} {v b : Nd} {r : Buf}
    {i : Nat} (hx : x.drop i = (Nd.letE s w v b).ser ++ r) (hnb : NB np (.letE s w v b)) {d : Nat} (hd : d < 2 ^ 33) :
    u100 x (u i) (u P) (u d) = u (nxt P d s w v) := by
  have hcl := drop_len hx (ser_pos _)
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
  have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ r) := by simpa using drop_shift h0
  have h1 : bget x (u (i + 1)) = u s := by
    have := xw' h0 (k := 1) (by simp) (by omega); simpa using this
  have h2 : bget x (u (i + 2)) = u w := by
    have := xw' h0 (k := 2) (by simp) (by omega); simpa using this
  obtain ⟨hs, hw, hnv, -⟩ := hnb
  unfold u100 nxt NumSpec.act
  rw [ha, ha, ha, u99_ok hP hxl hxv hnv, h1, h2, w2_eq1, u0, u1, u_beq (by omega) (by omega), u_beq (by omega) (by omega)]
  cases NumSpec.typedV P v
  · by_cases hd0 : d = 0 <;> by_cases hw1 : w = 1 <;> simp [hd0, hw1, lit, u_add] <;> rfl
  · simp

/-- `u101`: a `hit` is seen -/
theorem u101_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i : Nat}
    (hx : x.drop i = e.ser ++ r) (hnb : NB np e) {d : Nat} (hd : d < 2 ^ 33)
    (h : u101 x (u i) (u P) (u d) = 0) : NumSpec.hit P d e = false := by
  have hcl := drop_len hx (ser_pos e)
  have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
  unfold u101 at h
  rw [tag_rd hx (by omega)] at h
  cases e with
  | letE s w v b =>
    have h0 : x.drop i = [5, u s, u w] ++ (v.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
    have hxv : x.drop (i + 3) = v.ser ++ (b.ser ++ r) := by simpa using drop_shift h0
    have hlen : (Nd.letE s w v b).ser.length = 3 + v.ser.length + b.ser.length := by simp [Nd.ser]; omega
    have hnv := nb_kids hnb v (by simp [kids])
    have h2 : bget x (u (i + 2)) = u w := by
      have := xw' h0 (k := 2) (by simp) (by omega); simpa using this
    have hnb0 := hnb
    obtain ⟨hs, hw, -, -⟩ := hnb
    simp only [hdr, List.getD_cons_zero, show ((5 : UInt64) == 5) = true from rfl, ite_true] at h
    by_cases hd0 : d = 0
    · subst hd0
      simp only [show (u 0 == 0) = true from rfl, ite_true] at h
      rw [ha, ha] at h
      rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      rw [h15] at h
      have hq : (u (i + 3 + v.ser.length) == 0) = false := by
        rw [u0]; exact u_ne (by omega) (by omega) (by omega)
      have hw1e : (u w == 1) = decide (w = 1) := by rw [u1, u_beq (by omega) (by omega)]
      simp only [hq, Bool.false_eq_true, ite_false] at h
      rw [h2, u99_ok hP hxl hxv hnv, w2_eq1, hw1e] at h
      cases hc : NumSpec.hit P 0 (.letE s w v b)
      · rfl
      · exfalso
        simp only [NumSpec.hit, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
          bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
        obtain ⟨hc1, hc2⟩ := hc
        by_cases hw1 : w = 1
        · have hm : (NumSpec.mLike s (2 ^ 24) b && !NumSpec.typedV P v) = true := by
            rcases hc1 with hc1 | hc1
            · exact absurd hw1 hc1
            · simp [hc1, hc2]
          have h93 := u93_ok (np := np) (P := P) (p := u P) (by rw [u_toNat (by omega)]; exact Nat.le_refl _) hxl hx hnb0 hm
          rw [h93] at h
          simp only [hw1, decide_true, ite_true] at h
          exact absurd h (by decide)
        · rw [hc2] at h
          simp only [hw1, decide_false, Bool.false_eq_true, ite_false] at h
          exact absurd h (by decide)
    · rw [ite_eq_right (kne (by rw [u0]; exact u_ne (by omega) (by omega) hd0))] at h
      exact absurd h (by decide)
  | bin op a b =>
    simp only [hdr, List.getD_cons_zero, show ((3 : UInt64) == 5) = false from rfl, Bool.false_eq_true, ite_false] at h
    rw [u34_ok hx (by omega) hnb, w2_eq1] at h
    cases hsh : NumSpec.isShift op
    · simp [NumSpec.hit, hsh]
    · simp only [shN, hsh, ite_true] at h
      by_cases hd0 : d = 0
      · simp [NumSpec.hit, hd0]
      rw [ite_eq_right (kne (by rw [u0]; exact u_ne (by omega) (by omega) hd0))] at h
      have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ r) := by
        have h0 : x.drop i = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
        simpa using drop_shift h0
      have hxb : x.drop (i + 2 + a.ser.length) = b.ser ++ r := drop_shift hxa
      have hlen : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
      have hna := nb_kids hnb a (by simp [kids])
      have hnbb := nb_kids hnb b (by simp [kids])
      rw [ha] at h
      rcases u15_ok (by omega) hxa hna with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      rw [h15] at h
      have hq : (u (i + 2 + a.ser.length) == 0) = false := by rw [u0]; exact u_ne (by omega) (by omega) (by omega)
      simp only [hq, Bool.false_eq_true, ite_false] at h
      rw [u99_ok hP hxl hxb hnbb, w2_eq1] at h
      cases htb : NumSpec.typedV P b
      · rw [htb] at h
        simp only [Bool.false_eq_true, ite_false] at h
        rw [tag_rd hxb (by omega)] at h
        cases b with
        | loc s2 w2' =>
          have hclb := drop_len hxb (ser_pos _)
          have h1 : bget x (u (i + 2 + a.ser.length + 1)) = u s2 := by
            have := rdh hxb (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
          have hs2 : s2 < 2 ^ 32 := hnbb.1
          simp only [hdr, List.getD_cons_zero, show ((2 : UInt64) == 2) = true from rfl, ite_true] at h
          have e2 : u s2 + 2 = u (s2 + 2) := by rw [lit, u_add]
          rw [ha, h1, e2, u_beq (by omega) (by omega)] at h
          by_cases hds : s2 + 2 = d
          · simp [NumSpec.hit, hsh, hds.symm]
          · simp [hds] at h
        | const c => simp [hdr] at h
        | bin o2 a2 b2 => simp [hdr] at h
        | ite c2 a2 b2 t2 e2 => simp [hdr] at h
        | letE s2 w2' v2 b2 => simp [hdr] at h
        | pair cs => simp [hdr] at h
        | call id as => simp [hdr] at h
        | prim pn as => simp [hdr] at h
        | loop z2 s2 => simp [hdr] at h
        | cont c2 => simp [hdr] at h
      · simp [NumSpec.hit, htb]
  | const c => rfl
  | loc s w => rfl
  | ite c a b t e => rfl
  | pair cs => rfl
  | call id as => rfl
  | prim pn as => rfl
  | loop z s => rfl
  | cont c => rfl

/-- the waiting lets below a node -/
def pd (P d : Nat) : Nd → Nat
  | .pair _ => 1
  | .letE s w v _ => nxt P d s w v
  | _ => d

/-- one step of `sc` -/
theorem sc_step (P f d : Nat) (e : Nd) (es : List Nd) :
    NumSpec.sc P (f + 1) d (e :: es) = (NumSpec.hit P d e || NumSpec.sc P f (pd P d e) (kids e ++ es)) := by
  cases e <;> simp [NumSpec.sc, kids, pd, nxt]

theorem serL_cons (e : Nd) (es : List Nd) : serL (e :: es) = e.ser ++ serL es := by simp [serL]

/-- `u98`: no `hit` among the pending nodes -/
theorem u98_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hl : x.length < 2 ^ 23) :
    ∀ (n : Nat) (es : List Nd) (r : Buf) (i d F : Nat),
    x.drop i = serL es ++ r → (∀ c ∈ es, NB np c) → 0 < i → d < 2 ^ 33 → (serL es).length ≤ F →
    u98 n x (u P) (u i) (u es.length) (u d) = 0 → NumSpec.sc P F d es = false
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [u98] at h
  | n + 1, [], _, _, d, F, _, _, _, _, _, _ => by cases F <;> rfl
  | n + 1, e :: es, r, i, d, F, hx, hnb, hi, hd, hF, h => by
    obtain ⟨hx', hx2, hnb2, hkl, hil⟩ := scan_step hx hnb hl
    have hne := hnb e (by simp)
    have hcl := drop_len hx' (ser_pos e)
    rw [serL_cons, List.length_append] at hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := ser_pos e; omega⟩
    have hk0 : (u (es.length + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    rw [List.length_cons] at h
    simp only [u98] at h
    rw [ite_eq_right (kne hk0)] at h
    by_cases h101 : (u101 x (u i) (u P) (u d) == 0) = true
    · rw [ite_eq_left h101, u77_node hx' hne (by omega) hkl, tag_rd hx' (by omega)] at h
      dsimp only at h
      have hh := u101_ok hP hl hx' hne hd (by simpa using h101)
      have hd2 : (if (hdr e).getD 0 0 == 6 then (1 : UInt64) else if (hdr e).getD 0 0 == 5 then u100 x (u i) (u P) (u d)
          else u d) = u (pd P d e) := by
        cases e with
        | letE s w v b => simpa [hdr, pd] using u100_ok hP hl hx' hne hd
        | pair cs => simp [hdr, pd]; rfl
        | _ => simp [hdr, pd]
      rw [hd2] at h
      have hl2 : (kids e ++ es).length = es.length + (kids e).length := by simp; omega
      have hd3 : pd P d e < 2 ^ 33 := by
        cases e with
        | letE s w v b => exact nxt_lt hd hne.1
        | pair cs => show (1 : Nat) < 2 ^ 33; omega
        | _ => exact hd
      have hF2 : (serL (kids e ++ es)).length ≤ F' := by
        have h1 := ser_hdr e
        have h2 := hdr_pos e
        have h3 : (serL (kids e ++ es)).length = (serL (kids e)).length + (serL es).length := by
          rw [serL_append, List.length_append]
        have h4 : e.ser.length = (hdr e).length + (serL (kids e)).length := by rw [h1]; simp
        omega
      rw [sc_step, hh, Bool.false_or]
      exact u98_ok hP hl n (kids e ++ es) r _ _ F' hx2 hnb2 (by omega) hd3 hF2 (by rw [hl2]; exact h)
    · rw [ite_eq_right h101] at h
      exact absurd h (by decide)

theorem tl_letE (np f d s w : Nat) (v b : Nd) : NumSpec.tl np (f + 1) d (.letE s w v b) =
    (NumSpec.sc np f d [v] || (NumSpec.mLike s f b && !NumSpec.typedV np v) || NumSpec.tl np f (nxt np d s w v) b) := rfl

theorem tl_ite (np f d c : Nat) (a b t e : Nd) :
    NumSpec.tl np (f + 1) d (.ite c a b t e) = (NumSpec.sc np f d [t] || NumSpec.tl np f d e) := rfl

/-- `u98` on one node -/
theorem u98_one {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i d F : Nat}
    (hx : x.drop i = e.ser ++ r) (hnb : NB np e) (hi : 0 < i) (hd : d < 2 ^ 33) (hF : e.ser.length ≤ F)
    (h : u98 16777216 x (u P) (u i) 1 (u d) = 0) : NumSpec.sc P F d [e] = false :=
  u98_ok hP hl 16777216 [e] r i d F (by simpa [serL] using hx)
    (by intro c hc; simp at hc; subst hc; exact hnb) hi hd (by simpa [serL] using hF) h

/-- a node that is no let -/
def nlet : Nd → Bool
  | .letE .. => false
  | _ => true

/-- `u91`: the tail walk meets no event -/
theorem u91_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) :
    ∀ (n : Nat) (e : Nd) (r : Buf) (i f d : Nat),
    x.drop i = e.ser ++ r → NB np e → e.ser.length ≤ f → 0 < i → d < 2 ^ 33 →
    u91 n x (u i) (u P) (u d) = 0 → NumSpec.tl P f d e = false
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [u91] at h
  | n + 1, e, r, i, f, d, hx, hnb, hf, hi, hd, h => by
    have hcl := drop_len hx (ser_pos e)
    have htag := tag_rd hx (by omega : x.length < 2 ^ 62)
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := ser_pos e; omega⟩
    have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
    have hp : (u P).toNat ≤ P := by rw [u_toNat (by omega)]; exact Nat.le_refl _
    have hbase : nlet e = true → (match e with | .ite .. => False | _ => True) →
        u98 16777216 x (u P) (u i) 1 (u d) = 0 → NumSpec.tl P (f' + 1) d e = false := by
      intro h1 h2 h3
      have hnl : nlet e = true := h1
      have := u98_one hP hxl hx hnb hi hd hf h3
      cases e with
      | letE s w v b => simp [nlet] at h1
      | ite c a b t el => exact absurd h2 (by simp)
      | _ => simpa [NumSpec.tl] using this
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
      rw [ha 3] at h
      rw [tl_letE]
      by_cases hh0 : (u98 16777216 x (u P) (u (i + 3)) 1 (u d) == 0) = true
      · · rw [ite_eq_left hh0] at h
          have hsc := u98_one hP hxl hxv hnv (by omega) hd (F := f') (by omega) (by simpa using hh0)
          rw [hsc, Bool.false_or]
          rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, -⟩
          · rw [h15] at h; simp at h
          · rw [h15] at h
            have hne : (u (i + 3 + v.ser.length) == 0) = false := by
              rw [u0]; exact u_ne (by omega) (by omega) (by omega)
            simp only [hne, Bool.false_eq_true, ite_false] at h
            cases hm : (NumSpec.mLike s f' b && !NumSpec.typedV P v)
            · rw [Bool.false_or]
              by_cases h93 : (u93 x (u i) (u (i + 3 + v.ser.length)) (u P) == 1) = true
              · rw [ite_eq_left h93] at h; exact absurd h (by decide)
              · rw [ite_eq_right h93, u100_ok hP hxl hx hnb hd] at h
                exact u91_ok hP hxl n b r _ f' _ hxb hnbb (by omega) (by omega) (nxt_lt hd hnb.1) h
            · have := u93_ok hp hxl hx hnb hm
              rw [this] at h; simp at h
      · rw [ite_eq_right hh0] at h; exact absurd h (by decide)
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
      by_cases hh0 : (u98 16777216 x (u P) (u (i + 2 + a.ser.length + b.ser.length)) 1 (u d) == 0) = true
      · · rw [ite_eq_left hh0] at h
          have hsc := u98_one hP hxl hxt hnt (by omega) hd (F := f') (by omega) (by simpa using hh0)
          rw [hsc, Bool.false_or]
          rcases u15_ok (by omega) hxt hnt with h15t | ⟨h15t, -⟩
          · rw [h15t] at h; simp at h
          · rw [h15t] at h
            have hne2 : (u (i + 2 + a.ser.length + b.ser.length + t.ser.length) == 0) = false := by
              rw [u0]; exact u_ne (by omega) (by omega) (by omega)
            simp only [hne2, Bool.false_eq_true, ite_false] at h
            exact u91_ok hP hxl n el r _ f' d hxe hne' (by omega) (by omega) hd h
      · rw [ite_eq_right hh0] at h; exact absurd h (by decide)
    | const c => exact hbase rfl trivial (by simpa [hdr] using h)
    | loc s w => exact hbase rfl trivial (by simpa [hdr] using h)
    | bin op a b => exact hbase rfl trivial (by simpa [hdr] using h)
    | pair cs => exact hbase rfl trivial (by simpa [hdr] using h)
    | call id as => exact hbase rfl trivial (by simpa [hdr] using h)
    | prim p as => exact hbase rfl trivial (by simpa [hdr] using h)
    | loop z s => exact hbase rfl trivial (by simpa [hdr] using h)
    | cont c => exact hbase rfl trivial (by simpa [hdr] using h)

/-- `u92`: the def body has no default event -/
theorem u92_ok {np P : Nat} (hP : P < 2 ^ 32) {x : Buf} (hxl : x.length < 2 ^ 23) {e : Nd} {r : Buf}
    {i f : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e) (hf : e.ser.length ≤ f) (hi : 0 < i)
    (h : u92 x (u i) (u P) = 0) : NumSpec.evt P f e = false := by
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
    by_cases hz : u91 16777216 x (u (i + 1)) (u P) 0 = 0
    · rw [hz] at h
      simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true] at h
      rcases u15_ok (by omega) hxz hnz with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      · rw [h15] at h
        have hne : (u (i + 1 + z.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hne, Bool.false_eq_true, ite_false] at h
        show (NumSpec.tl P f 0 z || NumSpec.tl P f 0 s) = false
        rw [u91_ok hP hxl _ z _ _ f 0 hxz hnz (by omega) (by omega) (by omega) hz,
          u91_ok hP hxl _ s _ _ f 0 hxs hns (by omega) (by omega) (by omega) h]
        rfl
    · rw [ite_eq_right (by simpa using hz)] at h; exact absurd h (by decide)
  · have he : NumSpec.evt P f e = NumSpec.tl P f 0 e := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => rfl
    have h10 : ((hdr e).getD 0 0 == 10) = false := by
      cases e with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hloop
      | _ => simp [hdr]
    rw [ite_eq_right (kne h10)] at h
    rw [he]
    exact u91_ok hP hxl _ e r i f 0 hx hnb hf hi (by omega) h

end NumP
