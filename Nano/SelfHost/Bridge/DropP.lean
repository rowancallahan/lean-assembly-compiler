/- Nano/SelfHost/Bridge/DropP: **what the stage that writes the frees guarantees** (Nano/Ownership/Drop).  Nothing is proved of the half that finds the places: what goes
out is the old def, word by word, or a new one that the eraser's check (`w24`), the scope check (`w33`) and the ownership check (`o35`) have accepted. -/
import Nano.Ownership.Drop
import Nano.Ownership.OwnWF
import Nano.SelfHost.Bridge.EraseTy
namespace NanoMain
open C ParSpec OwnSpec OwnP
open NumP (kids hdr ser_hdr serL_append hdr_pos ser_len_kids)
open Templates (SerAt SerAt.app SerAt.cons)

/-! ## the walk that looks is the walk -/
theorem ite_ind {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (h1 : P a) (h2 : P b) : P (if c then a else b) := by split <;> assumption
theorem or_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := UInt64.or_eq_zero_iff.1 h
/-- an answer without the mark means that nothing was changed -/
def F5 (c : UInt64) (f : Buf) (r : Buf × (Buf × (Buf × (Buf × UInt64)))) : Prop := r.2.2.2.2 = 0 → c = 0 ∧ r.1 = f
def F4 (f : Buf) (r : Buf × (Buf × (Buf × UInt64))) : Prop := r.2.2.2 = 0 → r.1 = f
theorem f5_one {c : UInt64} {f f' : Buf} {r} (h : F5 1 f' r) : F5 c f r := fun e => absurd (h e).1 (by decide)
theorem w12_same : ∀ (m : Nat) (x s f v : Buf) (i j a q b k : UInt64) (e g h : Buf) (c : UInt64), F5 c f (w12 m x s f v i j a q b k e g h c)
  | 0, x, s, f, v, i, j, a, q, b, k, e, g, h, c => by rw [w12]; exact fun h => ⟨h, rfl⟩
  | m + 1, x, s, f, v, i, j, a, q, b, k, e, g, h, c => by
    have ih := w12_same m x s
    rw [w12]
    revert ih; generalize w12 m = F12; generalize w9 16777216 = F9; generalize w8 16777216 = F8; generalize w49 = F49; intro ih
    dsimp only
    refine ite_ind (ite_ind ?_ ?_) (ite_ind ?_ ?_)
    · exact f5_one (ih _ _ _ _ _ _ _ _ _ _ _ _)
    · exact ih _ _ _ _ _ _ _ _ _ _ _ _
    · exact fun h => ⟨h, rfl⟩
    · exact ih _ _ _ _ _ _ _ _ _ _ _ _
theorem w16_same (x s f v z e : Buf) (i j k a : UInt64) : F4 f (w16 x s f v z e i j k a) := by
  unfold w16
  have h12 := w12_same 16777216 x s f v i j a 0 0 (k + 1) e bnew bnew 0
  revert h12; generalize w12 16777216 = F12; generalize w14 = F14; generalize w15 = F15
  intro h12; dsimp only
  generalize F12 x s f v i j a 0 0 (k + 1) e bnew bnew 0 = r at h12 ⊢
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  by_cases hc : r5 = 0
  · subst hc; exact fun _ => (h12 rfl).2
  · dsimp only; rw [ite_eq_right (by simpa using hc)]
    exact fun h => absurd (show (1 : UInt64) = 0 from h) (by decide)
theorem w26_same (x s f v t z e : Buf) (h k j g c : UInt64) : F4 f (w26 x s f v t z e h k j g c) := by
  unfold w26
  have h16 := w16_same x s f v z e
  revert h16; generalize w16 = F16; generalize w21 256 = F21; generalize w14 = F14; generalize w22 = F22; generalize w45 16777216 = F45; generalize w3 16777216 = F3; generalize w0 = F0
  intro h16; dsimp only
  exact ite_ind (fun _ => rfl) (ite_ind (ite_ind (ite_ind (fun _ => rfl) fun _ => rfl) (ite_ind (fun _ => rfl) (h16 _ _ _ _))) fun _ => rfl)
def F7 (o : Buf × (Buf × Buf)) (r : Buf × (Buf × (Buf × (Buf × (Buf × UInt64))))) : Prop := r.2.2.2.2.2 = 0 → o = (r.1, (r.2.1, r.2.2.1))
theorem w40_same (x s f v t z e : Buf) : F7 (o30 x s f v t) (w40 x s f v t z e) := by
  unfold w40
  have h26 := w26_same x s f v t z e
  revert h26; generalize w26 = F26; generalize w25 = F25; generalize w51 = F51; generalize o30 = F30; revert F26 F25 F30; apply id; intro F26 F25 F30 h26; dsimp only
  generalize (if (bget s 4 == 0) = true then 10 else bget s (8 + 8 * bget s 4)) = g
  generalize (if (bget s 4 == 0) = true then 1 else bget s (10 + 8 * bget s 4)) = c
  have h26 := h26 (bget s 11) (bget s 4) (bget s 0) g c
  generalize F26 x s f v t z e (bget s 11) (bget s 4) (bget s 0) g c = r at h26 ⊢
  obtain ⟨r1, r2, r3, r4⟩ := r
  have h26 : r4 = 0 → r1 = f := h26
  refine ite_ind (P := F7 _) (fun h => ?_) (fun h => ?_)
  · rw [h26 (or_zero h).1]
  · rw [h26 (or_zero (or_zero h).1).1]
/-- **the walk that looks**: if it marks nothing, it is the walk `o34` -/
def F6 (q : UInt64) (r : Buf × (Buf × (Buf × (Buf × (Buf × UInt64))))) (o : Buf × (Buf × Buf)) : Prop := r.2.2.2.2.2 = 0 → q = 0 ∧ o = (r.1, (r.2.1, r.2.2.1))
theorem f6_stop {q : UInt64} {s f v z e : Buf} : F6 q (s, (f, (v, (z, (e, q))))) (s, (f, v)) := fun h => ⟨h, rfl⟩
theorem w17_same : ∀ (n : Nat) (x s f v t z e : Buf) (q : UInt64), F6 q (w17 n x s f v t z e q) (o34 n x s f v t)
  | 0, x, s, f, v, t, z, e, q => by rw [w17, o34]; exact f6_stop
  | n + 1, x, s, f, v, t, z, e, q => by
    have ih := w17_same n x
    have h40 := w40_same x s f v t z e
    rw [o34, w17]
    revert ih h40; generalize w40 = F40; generalize o30 = F30; generalize w17 n = F17; generalize o34 n = F34; intro ih h40
    by_cases c1 : bget s 1 = 1
    · simp only [c1, beq_self_eq_true, ite_true]; exact f6_stop
    by_cases c5 : bget s 5 = 1
    · simp only [c1, c5, beq_iff_eq, beq_self_eq_true, ite_true, ite_false]; exact f6_stop
    simp only [c1, c5, beq_iff_eq, ite_false]
    intro h; obtain ⟨a, b⟩ := ih _ _ _ _ _ _ _ h
    obtain ⟨a1, a2⟩ := or_zero a
    rw [h40 a2]; exact ⟨a1, b⟩

/-! ## copying -/
theorem w5_app : ∀ (m : Nat) (z q : Buf) (j n : UInt64), ∃ L, w5 m z q j n = z ++ L ∧ L.length ≤ m
  | 0, z, _, _, _ => ⟨[], by simp [w5], Nat.le_refl _⟩
  | m + 1, z, q, j, n => by
    simp only [w5]; split
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨L, h1, h2⟩ := w5_app m (bpush z (bget q j)) q (j + 1) (n - 1)
      exact ⟨bget q j :: L, by rw [h1]; simp [bpush], by simp; omega⟩
theorem w5_run : ∀ (m : Nat) (l : List UInt64) (z q : Buf) (j : Nat) {rest : List UInt64}, q.drop j = l ++ rest → l.length ≤ m → j + l.length < 2 ^ 63 →
    w5 m z q (u j) (u l.length) = z ++ l
  | 0, l, z, _, _, _, _, hm, _ => by have : l = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [w5]
  | m + 1, [], z, _, _, _, _, _, _ => by simp only [w5, List.length_nil]; rw [ite_eq_left (show (u 0 == 0) = true from rfl)]; simp
  | m + 1, a :: l, z, q, j, rest, h, hm, hb => by
    simp only [List.length_cons] at hm hb
    simp only [w5, beq_iff_eq]
    rw [ite_eq_right (by rw [lit 0, u_inj (by simp; omega) (by omega)]; simp)]
    have h0 : bget q (u j) = a := xw (k := 0) (l := a :: l) h (by simp) (by omega)
    have h1 : q.drop (j + 1) = l ++ rest := drop_hdr (hdr := [a]) h rfl
    rw [h0, lit 1, u_add, u_sub (by simp) (by simp; omega), show (a :: l).length - 1 = l.length by simp, w5_run m l _ q (j + 1) h1 (by omega) (by omega)]
    simp [bpush]

/-! ## the trees' words -/
theorem wa_mk {e : Nd} (h : Hd e) (hk : ∀ c ∈ kids e, WA c) : WA e := .mk h hk
mutual
theorem wa_of {D : List Sig} (hD : D.length < 2 ^ 64) : ∀ {Γ S e ks}, TyN D Γ S e ks → Γ.length < 2 ^ 20 → OwnWF.NdAr e → e.ser.length < 2 ^ 32 → WA e
  | _, _, _, _, .const, _, _, _ => .mk trivial fun _ h => by cases h
  | _, _, _, _, .loc hk, hl, _, _ => .mk ⟨by have := hk.1; omega, by have := hk.1; omega⟩ fun _ h => by cases h
  | _, _, _, _, .bin o a b, hl, na, hs => by
    simp only [Nd.ser, List.length_cons, List.length_append] at hs
    have h1 := wa_of hD a hl na.1 (by omega); have h2 := wa_of hD b hl na.2 (by omega)
    exact .mk (by have := o.2; simp only [Hd]; omega) (by simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2⟩)
  | _, _, _, _, .ite o a b t e, hl, na, hs => by
    simp only [Nd.ser, List.length_cons, List.length_append] at hs
    have h1 := wa_of hD a hl na.1 (by omega); have h2 := wa_of hD b hl na.2.1 (by omega)
    have h3 := wa_of hD t hl na.2.2.1 (by omega); have h4 := wa_of hD e hl na.2.2.2 (by omega)
    exact .mk (by simp only [Hd]; rcases o with h | h | h <;> omega) (by simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩)
  | _, _, _, _, .letE (vs := vs) hv hw h2 _ hb, hl, na, hs => by
    simp only [Nd.ser, List.length_cons, List.length_append] at hs
    have h1 := wa_of hD hv hl na.1 (by omega); have h3 := wa_of hD hb (by rw [setK_length (by omega)]; exact hl) na.2 (by omega)
    exact .mk ⟨by omega, by omega⟩ (by simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h3⟩)
  | _, _, _, _, .pair (cs := cs) hc, hl, na, hs => by
    simp only [Nd.ser, List.length_cons] at hs
    have := serL_pos cs
    have h1 := waL_of hD hc hl na (by omega)
    exact .mk (by simp only [Hd]; omega) h1
  | _, _, _, _, .call (as := as) hc hd, hl, na, hs => by
    simp only [Nd.ser, List.length_cons] at hs
    have := serL_pos as; have := (List.getElem?_eq_some_iff.1 hd).1
    have h1 := waL_of hD hc hl na (by omega)
    exact .mk ⟨by omega, by omega⟩ h1
  | _, _, _, _, .prim (p := p) (as := as) hc hp _, hl, na, hs => by
    simp only [Nd.ser, List.length_cons] at hs
    have h9 := OwnWF.primK_le hp
    have h1 := waL_of hD hc hl na.2 (by omega)
    refine .mk ⟨by omega, ?_⟩ h1
    have h1 : 1 ≤ p := by rcases kinds_cases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    rw [na.1 h1 (by omega), o11_eq (by omega), u_toNat]
    unfold dsP; split <;> simp
  | _, _, _, _, .cont he, hl, na, hs => by
    simp only [Nd.ser, List.length_cons] at hs
    simp only [OwnWF.NdAr] at na
    have h1 := wa_of hD he hl na (by omega)
    exact .mk trivial (by simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
theorem waL_of {D : List Sig} (hD : D.length < 2 ^ 64) : ∀ {Γ cs ks}, TyL D Γ cs ks → Γ.length < 2 ^ 20 → OwnWF.NdArL cs → (serL cs).length < 2 ^ 32 → ∀ c ∈ cs, WA c
  | _, _, _, .nil, _, _, _ => fun _ h => by cases h
  | _, _, _, .cons hn hr _, hl, na, hs => by
    simp only [serL, List.length_append] at hs
    have h1 := wa_of hD hn hl na.1 (by omega); have h2 := waL_of hD hr hl na.2 (by omega)
    exact List.forall_mem_cons.2 ⟨h1, h2⟩
end

mutual
theorem wfn_wa : ∀ (e : Nd), WA e → WFN e
  | .const _, _ => trivial
  | .loc _ _, h => h.hd
  | .bin _ a b, h => ⟨wfn_wa a (h.kid _ (by simp [kids])), wfn_wa b (h.kid _ (by simp [kids]))⟩
  | .ite _ a b t e, h => ⟨wfn_wa a (h.kid _ (by simp [kids])), wfn_wa b (h.kid _ (by simp [kids])), wfn_wa t (h.kid _ (by simp [kids])), wfn_wa e (h.kid _ (by simp [kids]))⟩
  | .letE _ _ v b, h => ⟨h.hd.1, h.hd.2, wfn_wa v (h.kid _ (by simp [kids])), wfn_wa b (h.kid _ (by simp [kids]))⟩
  | .pair cs, h => wfl_wa cs fun c hc => h.kid c hc
  | .call _ as, h => ⟨h.hd.1, wfl_wa as fun c hc => h.kid c hc⟩
  | .prim p as, h => ⟨h.hd.1, fun h1 h2 => by rw [h.hd.2, o11_eq (by omega), u_toNat]; unfold dsP; split <;> simp, wfl_wa as fun c hc => h.kid c hc⟩
  | .loop _ _, _ => trivial
  | .cont e, h => wfn_wa e (h.kid _ (by simp [kids]))
theorem wfl_wa : ∀ (l : List Nd), (∀ c ∈ l, WA c) → WFL l
  | [], _ => trivial
  | c :: l, h => ⟨wfn_wa c (h c (by simp)), wfl_wa l fun c hc => h c (by simp [hc])⟩
end
theorem wfb_wa {e : Nd} (h : WA e) : WFB e := by
  cases e with
  | loop z s => exact ⟨wfn_wa z (h.kid _ (by simp [kids])), wfn_wa s (h.kid _ (by simp [kids]))⟩
  | _ => exact wfn_wa _ h

/-- the flag of a def in the table: its body is exactly its parameters -/
theorem w36_flag {x : Buf} {j : Nat} {d : DefA} {rest : List UInt64} (hx : x.drop j = d.body.ser ++ rest) (wp : d.npw < 2 ^ 64) (wb : WFB d.body) (hx40 : x.length < 2 ^ 40) :
    w36 x (u j) (u d.npw) = u (b2n (isId d)) := by
  have hp := ser_pos d.body
  have hxl := drop_len hx hp
  have e6 : bget x (u j) = d.body.ser.getD 0 0 := xw (k := 0) hx hp (by omega)
  unfold w36
  cases hb : d.body with
  | loc s w =>
    rw [hb] at hx e6 wb hxl
    simp only [Nd.ser, List.length_cons, List.length_nil] at hxl
    have e7 : bget x (u j + 1) = u s := by rw [lit 1, u_add, xw (k := 1) hx (by simp [Nd.ser]) (by omega)]; rfl
    have e8 : bget x (u j + 2) = u w := by rw [lit 2, u_add, xw (k := 2) hx (by simp [Nd.ser]) (by omega)]; rfl
    simp only [WFB, WFN] at wb
    rw [e6, e7, e8]
    have x2 : ((Nd.loc s w).ser.getD 0 0 ^^^ 2 : UInt64) = 0 := by simp [Nd.ser]
    rw [x2, or0, or0, show ((0 : UInt64) == 0) = true from rfl, Bool.true_and, xor_beq, u_beq wb.2 wp,
      show (0 : UInt64) = u 0 from rfl, u_beq wb.1 (by omega)]
    unfold isId; rw [hb]
    cases s with
    | zero => by_cases hw : w = d.npw <;> simp [hw, b2n] <;> rfl
    | succ s => simp [b2n]; rfl
  | _ =>
    rw [hb] at e6
    have h1 : ((bget x (u j) ^^^ 2) == 0) = false := by rw [e6]; simp only [Nd.ser, List.getD_cons_zero]; decide
    rw [or0, or0, h1]; unfold isId; rw [hb]; rfl

/-! ## one def -/
/-- a def that goes out: the old one, or a new one that passed the eraser's check and that of the scopes; k = its number -/
def Eras (k : Nat) (d' d : DefA) : Prop := d' = d ∨
  (d'.id = d.id ∧ d'.kind = d.kind ∧ d'.npw = d.npw ∧ d'.nres = d.nres ∧ d'.nslots < 2 ^ 20 ∧ d'.ser.length < 2 ^ 30 ∧ WA d'.body ∧ SkE d.nslots k (fun q => q < d.npw) d'.body ∧
    ∀ {D : List Sig} {I : List Bool}, RgB D I d.nslots d'.nslots d'.body → Chkd D I d' d)
/-- what one step guarantees: the def that went out passes the ownership rules behind those before it, and the table knows it; if g, it is the old one -/
def DStep (x z : Buf) (ids : List Bool) (ps rs : List (List Nat)) (i : Nat) (d : DefA) (g : Prop) (r : Buf × (Buf × (Buf × (Buf × Buf)))) : Prop :=
  bget r.2.1 1 ≠ 1 → ∃ d' K R, Eras ps.length d' d ∧ (g → d' = d) ∧ defOk ids ps rs K d' = some R ∧ (∀ k ∈ K, k ≤ 2) ∧
    VInv x (ids ++ [isId d']) (ps ++ [K.take d'.npw]) (rs ++ [R]) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 (i + d.ser.length) ∧ r.1 = z ++ d'.ser

theorem defSer_len (d : DefA) : d.ser.length = 6 + d.body.ser.length + 1 := by simp [DefA.ser]; omega
theorem body_at {x : Buf} {i : Nat} {d : DefA} {rest : List UInt64} (hx : x.drop i = d.ser ++ rest) : x.drop (i + 6) = d.body.ser ++ (21 :: rest) := by
  have := drop_hdr (x := x) (i := i) (hdr := [20, d.id.toUInt64, d.npw.toUInt64, d.nslots.toUInt64, d.kind.toUInt64, d.nres.toUInt64]) (l := d.body.ser) (rest := [21] ++ rest)
    (by rw [hx]; simp [DefA.ser]) rfl
  simpa using this
theorem end_at {x : Buf} {i : Nat} {d : DefA} {rest : List UInt64} (hx : x.drop i = d.ser ++ rest) : x.drop (i + 6 + d.body.ser.length) = [21] ++ rest := by
  have := drop_hdr (x := x) (i := i + 6) (hdr := d.body.ser) (l := [21]) (rest := rest) (by rw [body_at hx]; simp) rfl
  exact this
theorem bset_same (a : Buf) (j : Nat) (w : UInt64) (h : j < a.length) (h2 : j < 2 ^ 64) : bget (bset a (u j) w) (u j) = w := by
  rw [BufL.bget_bset, ite_eq_left ⟨rfl, by rw [u_toNat h2]; exact h⟩]

/-- **the old def**, verified in its place -/
theorem w39_ok {x z a b c t f2 : Buf} {ids : List Bool} {ps rs : List (List Nat)} {i : Nat} {d : DefA} {rest : List UInt64} {g : Prop} (hT : TInv ids ps rs t) (hd : ps.length < 4096)
    (hx40 : x.length < 2 ^ 40) (hx : x.drop i = d.ser ++ rest) (wb : WFB d.body) (hN : VNum d) (hA : VArg d ps.length (i + 6) a b c) :
    DStep x z ids ps rs i d g (w39 x z (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t f2 ps.length d) 0).1 (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t f2 ps.length d) 0).2.1
      (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t f2 ps.length d) 0).2.2 (tab0 t f2 ps.length d) (u i) (u d.npw) (u d.nres) (u ps.length)) := by
  have hv := @ver_ok x t f2 f2 a b c ids ps rs (i + 6) d (21 :: rest) hT hd hx40 (body_at hx) wb hN hA
  have hxl := drop_len hx (by rw [defSer_len]; omega); rw [defSer_len] at hxl
  have hr20 := hN.r
  have he := end_at hx
  generalize o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t f2 ps.length d) 0 = Q at hv ⊢
  generalize tab0 t f2 ps.length d = T1 at hv ⊢
  obtain ⟨a4, b4, c4⟩ := Q
  dsimp only at hv ⊢
  unfold DStep w39 w37
  have hc := w5_run 1099511627776 d.ser z x i hx (by rw [defSer_len]; omega) (by rw [defSer_len]; omega)
  have hx1 : bget x (u (i + 6 + d.body.ser.length)) = 21 := xw (k := 0) (l := [21]) he (by simp) (by omega)
  revert hv hc; generalize w5 1099511627776 = F5; generalize o37 16777216 = F37; revert F5 F37; apply id; intro F5 F37 hv hc
  dsimp only
  by_cases h1 : bget a4 1 = 1
  · rw [ite_eq_left (by rw [h1]; rfl)]; exact fun h => absurd h1 h
  rw [ite_eq_right (by simpa using h1)]
  by_cases h2 : (if bget x (bget a4 0) == 21 then (if bget a4 7 == u d.nres then 1 else 0) else k0) = 1
  rotate_left
  · rw [ite_eq_right (by simpa using h2)]; intro h; exact absurd (err_o5 (by have := (hv h1).1; omega)) h
  rw [ite_eq_left (by simpa using h2)]
  have h7 : bget a4 7 = u d.nres := by
    by_cases c1 : (bget x (bget a4 0) == 21) = true
    · rw [ite_eq_left c1] at h2
      by_cases c2 : (bget a4 7 == u d.nres) = true
      · exact beq_iff_eq.1 c2
      · rw [ite_eq_right c2] at h2; exact absurd h2 (by decide)
    · rw [ite_eq_right c1] at h2; exact absurd h2 (by decide)
  obtain ⟨Q, hQ, K, R, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := (hv h1).2 h7
  subst hQ
  dsimp only at g3 g4 g5 g6 g7 g8 g9 g10 ⊢
  intro _
  refine ⟨d, K, R, .inl rfl, fun _ => rfl, g1, g2, ⟨by simp; omega, by simp; omega, ?_, ?_, ?_, by simp; omega, g8, g9, hx40, g10⟩, ?_⟩
  · rw [BufL.bget_bset, ite_eq_right (by simp), show bget (bset a4 0 (bget a4 0 + 1)) 0 = bget a4 0 + 1 from bset_same _ 0 _ (by omega) (by omega), g5, lit 1, u_add, defSer_len]; congr 1; omega
  · rw [BufL.bget_bset, ite_eq_right (by simp), BufL.bget_bset, ite_eq_right (by simp)]; exact g6
  · refine (bset_same _ 13 _ (by simp; omega) (by omega)).trans ?_; rw [lit 1, u_add]; simp
  · rw [g5, lit 1, u_add, u_sub (by omega) (by omega), show i + 6 + d.body.ser.length + 1 - i = d.ser.length by rw [defSer_len]; omega]; exact hc

theorem ite_yes {c : Prop} [Decidable c] {a b : UInt64} (h : (if c then a else b) = 1) (hb : b ≠ 1) : c ∧ a = 1 := by
  split at h
  · exact ⟨by assumption, h⟩
  · exact absurd h hb
theorem ite_no {c : Prop} [Decidable c] {a b : UInt64} (h : (if c then a else b) = 1) (ha : a ≠ 1) : ¬ c ∧ b = 1 := by
  split at h
  · exact absurd h ha
  · exact ⟨by assumption, h⟩
/-- more fuel changes nothing where `w3` finds an end -/
theorem w3_mono {x : Buf} : ∀ (m k : Nat) (i n : UInt64), w3 m x i n ≠ 0 → w3 (m + k) x i n = w3 m x i n
  | 0, _, _, _, h => absurd rfl h
  | m + 1, k, i, n, h => by
    rw [Nat.add_right_comm]
    simp only [w3] at h ⊢
    by_cases h0 : (n == 0) = true
    · rw [ite_eq_left h0, ite_eq_left h0]
    rw [ite_eq_right h0] at h; rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : (if (bget x i == 7) = true then 11 else if w1 x i < 4294967296 then bget x i - 1 else 11) < (11 : UInt64)
    · rw [ite_eq_left h1] at h; rw [ite_eq_left h1, ite_eq_left h1]; exact w3_mono m k _ _ h
    · rw [ite_eq_right h1, ite_eq_right h1]
theorem w3_end {z : Buf} {y : Nat} {e : Nd} (h : SerAt z y e.ser) (hw : WA e) (hb : y + e.ser.length < 2 ^ 40) (h3 : w3 16777216 z (u y) 1 ≠ 0) :
    w3 16777216 z (u y) 1 = u (y + e.ser.length) := by
  rw [← w3_mono 16777216 (2 ^ 40) (u y) 1 h3]
  have := w3_run (16777216 + 2 ^ 40) [e] y (by simpa [serL] using h) (by simpa using hw) (by simp [serL]; omega) (by simp [serL]; omega)
  rw [show (serL [e]).length = e.ser.length by simp [serL]] at this; exact this
theorem at_drop {x : Buf} {i : Nat} {l rest : List UInt64} (h : x.drop i = l ++ rest) : SerAt x i l := fun j hj => by
  show x.getD (i + j) 0 = l.getD j 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, show x[i + j]? = (x.drop i)[j]? by simp, h, List.getElem?_append_left hj]
/-- the def's flag is written again -/
theorem tab_flag {t f2 : Buf} {ids : List Bool} {ps rs : List (List Nat)} {d d' : DefA} (hT : TInv ids ps rs t) (hd : ps.length < 4096) (hp : d'.npw = d.npw) (hr : d'.nres = d.nres)
    (h20 : d.npw < 2 ^ 20) : bset (tab0 t f2 ps.length d) (4096 + u ps.length) (u (b2n (isId d'))) = tab0 t f2 ps.length d' := by
  have e1 := (tab1 hT hd (p := d.npw) (r := d.nres) h20 f2 (u (b2n (isId d)))).1
  have e2 := (tab1 hT hd (p := d.npw) (r := d.nres) h20 f2 (u (b2n (isId d')))).1
  have hl := hT.2.1
  have c1 := (show tab0 t f2 ps.length d = _ from rfl).trans e1
  have c2 := (show tab0 t f2 ps.length d' = _ by unfold tab0; rw [hp, hr]; rfl).trans e2
  rw [c1, c2, show (4096 : UInt64) = u 4096 from rfl, u_add, bset_u _ (by omega), List.append_assoc, List.append_assoc, List.set_append_left _ _ (by simp; omega), List.set_set]

/-- **a new def**: it goes out only if every check says yes, and the checks read the words that go out -/
theorem w38_ok {x z y t f2 f3 : Buf} {ids : List Bool} {ps rs : List (List Nat)} {i : Nat} {d : DefA} {m : UInt64} {rest : List UInt64} {g : Prop} (hg : ¬ g) (hT : TInv ids ps rs t) (hd : ps.length < 4096)
    (hx40 : x.length < 2 ^ 40) (hz : z.length < 2 ^ 60) (hx : x.drop i = d.ser ++ rest) (wa : WA d.body) (hN : VNum d) :
    DStep x z ids ps rs i d g (w38 x z y f3 (tab0 t f2 ps.length d) (u i) (u d.npw) (u d.nslots) m (u d.nres) (u ps.length)) := by
  have hxl := drop_len hx (by rw [defSer_len]; omega); rw [defSer_len] at hxl
  obtain ⟨hpn, hn20, hr20⟩ := hN
  obtain ⟨n, rfl, hn⟩ : ∃ n, m = u n ∧ n < 2 ^ 64 := ⟨m.toNat, (u_to m).symm, m.toNat_lt⟩
  have x1 : bget x (u i + 1) = u d.id := by rw [lit 1, u_add, xw hx (k := 1) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have x4 : bget x (u i + 4) = u d.kind := by rw [lit 4, u_add, xw hx (k := 4) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have hb := body_at hx
  have h3 : w3 1099511627776 x (u i + 6) 1 = u (i + 6 + d.body.ser.length) := by
    have := w3_run (z := x) 1099511627776 [d.body] (i + 6) (by simpa [serL] using at_drop hb) (by simpa using wa) (by simp [serL]; omega) (by simp [serL]; omega)
    rw [show (serL [d.body]).length = d.body.ser.length by simp [serL]] at this
    rw [lit 6, u_add]; exact this
  unfold DStep w38
  rw [x1, x4, h3]
  obtain ⟨L, hL, lL⟩ := w5_app 1099511627776 (bpush (bpush (bpush (bpush (bpush (bpush z 20) (u d.id)) (u d.npw)) (u n)) (u d.kind)) (u d.nres)) y 6 (bsize y - 6)
  rw [hL]
  generalize hz1 : bpush (bpush (bpush (bpush (bpush (bpush (bpush z 20) (u d.id)) (u d.npw)) (u n)) (u d.kind)) (u d.nres) ++ L) 21 = z1
  have hz1' : z1 = z ++ ([20, u d.id, u d.npw, u n, u d.kind, u d.nres] ++ L ++ [21]) := by rw [← hz1]; simp [bpush]
  have lz1 : z1.length = z.length + 6 + L.length + 1 := by rw [hz1']; simp; omega
  have hj : bsize z + 6 = u (z.length + 6) := by rw [bsize_u, lit 6, u_add]
  have hi6 : u i + 6 = u (i + 6) := by rw [lit 6, u_add]
  have h40 : (bset (o40 64 bnew 16) 1 1) = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
  generalize hC : (if u n < 1048576 then (if u n < u d.nslots then 0 else if bsize z1 < 1073741824 then
      (if w3 16777216 z1 (bsize z + 6) 1 == bsize z1 - 1 then (if w24 16777216 x z1 (u d.nslots) (u i + 6) (bsize z + 6) 1 0 bnew == 1 then
        w33 16777216 z1 (bsize z + 6) 1 (u d.nslots) (u d.npw) (u ps.length) bnew else 0) else 0) else 0) else k0) = C
  by_cases hC1 : C = 1
  rotate_left
  · rw [ite_eq_right (fun h => hC1 (hC.symm.trans (beq_iff_eq.1 h)))]; intro h; exact absurd (show bget (bset (o40 64 bnew 16) 1 1) 1 = 1 by rw [h40]; rfl) h
  rw [ite_eq_left (beq_iff_eq.2 (hC.trans hC1))]
  rw [hC1, hj, hi6] at hC
  obtain ⟨c1, hC⟩ := ite_yes hC k0_ne
  obtain ⟨c2, hC⟩ := ite_no hC (by decide)
  obtain ⟨c3, hC⟩ := ite_yes hC (by decide)
  obtain ⟨c4, hC⟩ := ite_yes hC (by decide)
  obtain ⟨c5, c6⟩ := ite_yes hC (by decide)
  have c1 : n < 1048576 := by rwa [lit 1048576, u_lt hn (by omega)] at c1
  have c2 : d.nslots ≤ n := by rw [u_lt hn (by omega)] at c2; omega
  have c3 : z1.length < 1073741824 := by rwa [bsize_u, lit 1073741824, u_lt (by omega) (by omega)] at c3
  have c4 := beq_iff_eq.1 c4; have c5 := beq_iff_eq.1 c5
  rw [bsize_u, lit 1, u_sub (by omega) (by omega)] at c4
  have c7 : w3 16777216 z1 (u (z.length + 6)) 1 ≠ 0 := by
    have : w3 16777216 z1 (u (z.length + 6)) 1 = u (z1.length - 1) := c4
    rw [this, lit 0]; exact fun h => by have := (u_inj (by omega) (by omega)).1 h; omega
  obtain ⟨N, a1, a2, a3, a4⟩ := chkd_of (at_drop hb) wa c2 (by omega) (by omega) (by omega) (by omega) c7 c5
  have e1 := w3_end a2 a1 (by omega) c7
  have e2 : N.ser.length = L.length := by
    have := (u_inj (by omega) (by omega)).1 (c4.symm.trans e1); omega
  have hd1 : z1.drop (z.length + 6) = L ++ [21] := by
    have := drop_hdr (x := z1) (i := z.length) (hdr := [20, u d.id, u d.npw, u n, u d.kind, u d.nres]) (l := L) (rest := [21]) (by rw [hz1', List.drop_left]) rfl
    exact this
  have e3 : L = N.ser := by
    refine List.ext_getElem e2.symm fun j h1 h2 => ?_
    have b1 := at_drop hd1 j h1; have b2 := a2 j h2
    have := b1.symm.trans b2
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  subst e3
  have wN := wfb_wa a1
  have fl := w36_flag (d := { d with nslots := n, body := N }) hd1 (by show d.npw < _; omega) wN (by omega)
  have fl : w36 z1 (u (z.length + 6)) (u d.npw) = _ := fl
  have tf := tab_flag (f2 := f2) (d := d) (d' := { d with nslots := n, body := N }) hT hd rfl rfl (by omega)
  have hv := ver_ok (f2 := f3) (fk := f2) (a := bset (bset (bset (bset (o40 64 bnew 16) 2 (u d.npw)) 6 (u n)) 12 (u (z.length + 6))) 13 (u ps.length)) (b := bnew) (c := bnew)
    (d := { d with nslots := n, body := N }) hT hd (by omega) hd1 wN ⟨by show d.npw ≤ n; omega, by show n < _; omega, hr20⟩
    (by rw [o40_16]; exact ⟨by simp, by simp, rfl, rfl, rfl, rfl, rfl, by simp [bnew], by simp [bnew]⟩)
  rw [hj, fl, tf]
  dsimp only at hv
  unfold w37
  revert hv; generalize o37 16777216 = F37; generalize o35 = F35; generalize o42 2097152 = F42; generalize o40 64 = F40; generalize w5 1099511627776 = F5
  revert F37 F35 F42 F40 F5; apply id; intro F37 F35 F42 F40 F5 hv
  dsimp only
  generalize tab0 t f2 ps.length { d with nslots := n, body := N } = T1 at hv ⊢
  generalize F35 z1 _ _ bnew T1 0 = Q at hv ⊢
  obtain ⟨a2', b2', c2'⟩ := Q
  dsimp only at hv ⊢
  by_cases h1 : bget a2' 1 = 1
  · rw [ite_eq_left (by rw [h1]; rfl)]; exact fun h => absurd h1 h
  rw [ite_eq_right (by simpa using h1)]
  by_cases h7 : bget a2' 7 = u d.nres
  rotate_left
  · rw [ite_eq_right (by simpa using h7)]; intro h; exact absurd (err_o5 (by have := (hv h1).1; omega)) h
  rw [ite_eq_left (by simpa using h7)]
  obtain ⟨Q, hQ, K, R, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := (hv h1).2 h7
  subst hQ
  dsimp only at g3 g4 g5 g6 g7 g8 g9 g10 ⊢
  intro _
  refine ⟨{ d with nslots := n, body := N }, K, R, .inr ⟨rfl, rfl, rfl, rfl, by show n < _; omega, by rw [defSer_len]; show 6 + N.ser.length + 1 < _; omega, a1, w33_ok (by omega) (by omega) (by omega) a2 a1 (by omega) (by show _ + N.ser.length + 10 < _; omega) c6, a4⟩, fun h => absurd h hg, g1, g2,
    ⟨by simp; omega, by simp; omega, ?_, ?_, ?_, by simp; omega, g8, g9, hx40, g10⟩, ?_⟩
  · rw [BufL.bget_bset, ite_eq_right (by simp), show ∀ w, bget (bset a2' 0 w) 0 = w from fun w => bset_same _ 0 _ (by omega) (by omega), lit 1, u_add, defSer_len]; congr 1; omega
  · rw [BufL.bget_bset, ite_eq_right (by simp), BufL.bget_bset, ite_eq_right (by simp)]; exact g6
  · refine (bset_same _ 13 _ (by simp; omega) (by omega)).trans ?_; rw [lit 1, u_add]; simp
  · rw [hz1']; simp [DefA.ser, toU']

/-- the walk that looks, with the end of `o35`: if it marks nothing, this is `o35` -/
theorem obs_o35 (x a f v t z e : Buf) {n i : UInt64} (hn : bget a 6 = n) (hi : bget a 12 = i) :
    let r := w17 16777216 x (bset (bset (bset (bset (bset (bset (bset (bset a 0 i) 4 0) 5 0) 7 0) 8 0) 10 0) 11 0) 9 0) (o22 16777216 f n n 0 n 3) v t z e 0
    r.2.2.2.2.2 = 0 → (if bget r.1 1 == 1 then (r.1, (r.2.1, r.2.2.1)) else o15 16777216 r.1 r.2.1 r.2.2.1 0 (bget r.1 7) 0) = o35 x a f v t 0 := by
  subst hn hi
  intro r hr
  have h : _ = (r.1, (r.2.1, r.2.2.1)) := (w17_same 16777216 x _ _ v t z e 0 hr).2
  clear_value r
  unfold o35
  revert h; generalize o22 16777216 = F22; generalize o34 16777216 = F34; generalize o15 16777216 = F15
  revert F22 F34 F15; apply id; intro F22 F34 F15 h
  dsimp only; rw [h]

/-- **one def**: what goes out is the old def or a new one that passed the checks, and it passes the ownership rules -/
theorem w29_ok {x z s f v a b c t h : Buf} {g0 : UInt64} {ids : List Bool} {ps rs : List (List Nat)} {i : Nat} {d : DefA} {rest : List UInt64} (hI : VInv x ids ps rs a b c t i)
    (hx : x.drop i = d.ser ++ rest) (hw : WFD d) (wa : WA d.body) (hz : z.length < 2 ^ 60) :
    DStep x z ids ps rs i d (g0 = 0) ((w29 x z s f v a b c t h g0).1, (w29 x z s f v a b c t h g0).2.2.2.2) := by
  obtain ⟨hl, hl2, h0, h1, h13, hps, hb, hc, hx40, hT⟩ := hI
  obtain ⟨wp, wn, wr, wb⟩ := hw
  have hxl := drop_len hx (by rw [defSer_len]; omega); rw [defSer_len] at hxl
  have x2 : bget x (u i + 2) = u d.npw := by rw [lit 2, u_add, xw hx (k := 2) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have x3 : bget x (u i + 3) = u d.nslots := by rw [lit 3, u_add, xw hx (k := 3) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have x5 : bget x (u i + 5) = u d.nres := by rw [lit 5, u_add, xw hx (k := 5) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have hi6 : u i + 6 = u (i + 6) := by rw [lit 6, u_add]
  have xg : w36 x (u i + 6) (u d.npw) = u (b2n (isId d)) := by rw [hi6]; exact w36_flag (body_at hx) wp wb hx40
  have hA : VArg d ps.length (i + 6) (bset (bset (bset (bset a 1 0) 2 (u d.npw)) 6 (u d.nslots)) 12 (u i + 6)) b c := by
    have la : 13 < a.length := by omega
    refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, hb, hc⟩
    · simp [BufL.bget_bset]; omega
    · simp [BufL.bget_bset]; omega
    · simp [BufL.bget_bset]; omega
    · rw [← hi6]; simp [BufL.bget_bset]; omega
    · simp [BufL.bget_bset, h13]
  suffices H : ∀ r, w29 x z s f v a b c t h g0 = r → DStep x z ids ps rs i d (g0 = 0) (r.1, r.2.2.2.2) from H _ rfl
  intro r hr
  have F1 := fun (hN : VNum d) (hd : ps.length < 4096) f2 => w39_ok (g := g0 = 0) (z := z) (f2 := f2) hT hd hx40 hx wb hN hA
  have F2 := fun (hg : ¬ g0 = 0) (hN : VNum d) (hd : ps.length < 4096) y f2 f3 m => w38_ok (y := y) (f2 := f2) (f3 := f3) (m := m) hg hT hd hx40 hz hx wa hN
  have F3 := fun f2 y e => obs_o35 x _ (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t f2 ps.length d) y e hA.g6 (hA.g12.trans hi6.symm)
  have h47 : ∀ f2, w47 x t f2 (u i) (u ps.length) (bsize t) = tab0 t f2 ps.length d := fun f2 => by
    unfold w47 tab0; generalize o37 16777216 = F37; dsimp only; rw [x2, x5, xg]
  unfold w29 at hr
  revert hr F1 F2 F3 h47
  generalize w41 = F36; generalize o22 16777216 = F22; generalize o50 16777216 = F50; generalize w47 = F37
  generalize o42 2097152 = F42; generalize w19 2097152 = F19; generalize w4 16777216 = F4; generalize w17 16777216 = F17; generalize o40 64 = F40; generalize o40 8 = F8
  generalize o15 16777216 = F15; generalize w39 = F39; generalize w14 = F14; generalize w18 2097152 = F18; generalize w38 = F38; generalize o35 = F35
  revert F36 F22 F50 F37 F42 F19 F4 F17 F40 F8 F15 F39 F14 F18 F38 F35; apply id
  intro F36 F22 F50 F37 F42 F19 F4 F17 F40 F8 F15 F39 F14 F18 F38 F35 hr F1 F2 F3 h47
  dsimp only at hr
  rw [h0, x2, x3, x5, h13] at hr
  by_cases hk : (if 1048575 < u d.npw then 1 else if 1048575 < u d.nslots then 1 else if 1048575 < u d.nres then 1 else if u d.nslots < u d.npw then 1 else if 4095 < u ps.length then 1 else k0) = 1
  · rw [ite_eq_left (beq_iff_eq.2 hk)] at hr; subst hr; exact fun h => absurd (err_o5 (by omega)) h
  rw [ite_eq_right (fun h => hk (beq_iff_eq.1 h))] at hr
  obtain ⟨hN, hd⟩ : VNum d ∧ ps.length < 4096 := by
    have c1 : ((1048575 : UInt64) < u d.npw) = (1048575 < d.npw) := u_lt' (a := 1048575) (by omega) wp
    have c2 : ((1048575 : UInt64) < u d.nslots) = (1048575 < d.nslots) := u_lt' (a := 1048575) (by omega) wn
    have c3 : ((1048575 : UInt64) < u d.nres) = (1048575 < d.nres) := u_lt' (a := 1048575) (by omega) wr
    have c4 : (u d.nslots < u d.npw) = (d.nslots < d.npw) := u_lt' wn wp
    have c5 : ((4095 : UInt64) < u ps.length) = (4095 < ps.length) := u_lt' (a := 4095) (by omega) (by omega)
    simp only [c1, c2, c3, c4, c5] at hk
    repeat' split at hk
    all_goals first | exact absurd rfl hk | exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  replace F1 := F1 hN hd; replace F2 := fun hg => F2 hg hN hd
  generalize F36 x s f v t h (u i) (u ps.length) (bsize t) = q at hr
  obtain ⟨s2, f0, v2⟩ := q
  dsimp only at hr
  generalize F50 f0 (u d.npw) (u d.nslots) = f2 at hr
  replace F1 := F1 f2; replace F3 := F3 f2
  have F2 := fun hg y f3 m => F2 hg y f2 f3 m
  rw [h47 f2] at hr
  generalize tab0 t f2 ps.length d = T1 at hr F1 F2 F3
  generalize F42 b f2 0 (u d.nslots) = B1 at hr F1 F3
  generalize bset (bset (bset (bset a 1 0) 2 (u d.npw)) 6 (u d.nslots)) 12 (u i + 6) = A at hr F1 F3
  by_cases hg : (g0 &&& (F19 f2 0 (u d.nslots) ||| F4 x (u i + 6) 1) == 1) = true
  rotate_left
  · rw [ite_eq_right hg] at hr; subst hr; exact F1
  rw [ite_eq_left hg] at hr
  replace F3 := F3 (F8 bnew 6) (bset (bset (F40 bnew 16) 1 (u d.nslots)) 2 (u i + 6))
  generalize F17 x _ _ c T1 _ _ 0 = q at hr F3
  obtain ⟨a3, b3, c3, y, e1, q⟩ := q
  dsimp only at hr F3
  by_cases hq : q = 0
  · rw [ite_eq_left (beq_iff_eq.2 hq)] at hr
    rw [F3 hq] at hr; subst hr; exact F1
  rw [ite_eq_right (fun h => hq (beq_iff_eq.1 h))] at hr
  by_cases h1 : bget a3 1 = 1
  · rw [ite_eq_left (beq_iff_eq.2 h1)] at hr; subst hr; exact fun h => absurd h1 h
  rw [ite_eq_right (fun h => h1 (beq_iff_eq.1 h))] at hr
  subst hr; refine F2 (fun h => ?_) _ _ _
  rw [h, UInt64.zero_and] at hg; exact absurd hg (by decide)

theorem and_ne1 {q : UInt64} : ¬ q &&& 2 = (1 : UInt64) := fun h => by
  have := congrArg (fun r : UInt64 => r.toNat.testBit 0) h
  simp at this
theorem or_ne1 {q : UInt64} : ¬ (4096 : UInt64) ||| q = 1 := fun h => by
  have := congrArg (fun r : UInt64 => r.toNat.testBit 12) h
  simp [Nat.testBit_or, show Nat.testBit 4096 12 = true from rfl, show Nat.testBit 1 12 = false from rfl] at this

/-! ## the program -/
inductive ErasL : Nat → List DefA → List DefA → Prop
  | nil {k} : ErasL k [] []
  | cons {k d' d r' r} : Eras k d' d → ErasL (k + 1) r' r → ErasL k (d' :: r') (d :: r)

theorem w30_ok : ∀ (ds : List DefA) (n : Nat) (x z s f v a b c t h : Buf) (g : UInt64) (ids : List Bool) (ps rs : List (List Nat)) (i : Nat), VInv x ids ps rs a b c t i →
    x.drop i = ds.flatMap DefA.ser → i ≤ x.length → (∀ d ∈ ds, WFD d ∧ WA d.body) → z.length ≤ (ps.length + 1) * 2 ^ 40 → (w30 n x z s f v a b c t h g).2 = 1 →
    ∃ p' Ks, (w30 n x z s f v a b c t h g).1 = z ++ p'.flatMap DefA.ser ∧ progI ids ps rs Ks p' = true ∧ (∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) ∧ ErasL ps.length p' ds ∧ (g = 0 → p' = ds) ∧
      (w30 n x z s f v a b c t h g).1.length ≤ 4097 * 2 ^ 40
  | _, 0, x, z, s, f, v, a, b, c, t, h, g, ids, ps, rs, i, _, _, _, _, _, h1 => by rw [w30] at h1; exact absurd (show (0 : UInt64) = 1 from h1) (by decide)
  | [], n + 1, x, z, s, f, v, a, b, c, t, h, g, ids, ps, rs, i, hI, hx, hi, _, hz, h1 => by
    suffices H : (w30 (n + 1) x z s f v a b c t h g).1 = z from ⟨[], [], by rw [H]; simp, rfl, by simp, .nil, fun _ => rfl, by
      rw [H]; exact Nat.le_trans hz (Nat.mul_le_mul_right (2 ^ 40) (Nat.succ_le_succ hI.2.2.2.2.2.1))⟩
    have hl : i = x.length := by have := congrArg List.length hx; simp at this; omega
    have hx40 := hI.2.2.2.2.2.2.2.2.1
    rw [w30]
    generalize w29 = F29; revert F29; apply id; intro F29
    dsimp only
    have e1 : ¬ (bget a 1 == 1) = true := by rw [hI.2.2.2.1]; decide
    have e0 : ¬ bget a 0 < bsize x := by rw [hI.2.2.1, bsize_u, u_lt (by omega) (by omega)]; omega
    rw [ite_eq_right e1, ite_eq_right e0]
  | d :: ds, n + 1, x, z, s, f, v, a, b, c, t, h, g, ids, ps, rs, i, hI, hx, _, hw, hz, hh => by
    have hI' := hI
    obtain ⟨hl, -, h0, h1, -, hps, -, -, hx40, -⟩ := hI'
    have hx' : x.drop i = d.ser ++ ds.flatMap DefA.ser := by rw [hx]; simp
    have hxl := drop_len hx' (by rw [defSer_len]; omega)
    have hi : i < x.length := by rw [defSer_len] at hxl; omega
    have x0 : bget x (u i) = 20 := by
      rw [show i = i + 0 from rfl, xw hx' (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]
    have st := w29_ok (z := z) (s := s) (f := f) (v := v) (h := h) (g0 := g) hI hx' (hw d (by simp)).1 (hw d (by simp)).2 (by
      have := Nat.mul_le_mul_right (2 ^ 40) (show ps.length + 1 ≤ 4097 by omega); omega)
    rw [w30] at hh ⊢
    revert hh st
    generalize w29 = F29; revert F29; apply id; intro F29 hh st
    dsimp only at hh ⊢
    simp only [h0, h1, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false,
      bsize_u, u_lt' (show i < 2 ^ 64 by omega) (show x.length < 2 ^ 64 by omega), hi, ite_true, x0,
      show ((20 : UInt64) == 20) = true from rfl] at hh ⊢
    generalize F29 x z s f v a b c t h g = O at st hh ⊢
    obtain ⟨z1, s1, f1, v1, a1, b1, c1, t1⟩ := O
    dsimp only at st hh ⊢
    have hok : bget a1 1 ≠ 1 := by
      intro he; revert hh; rcases n with _ | n
      · rw [w30]; exact fun h => absurd (show (0 : UInt64) = 1 from h) (by decide)
      · rw [w30]; dsimp only; rw [ite_eq_left (beq_iff_eq.2 he)]
        exact fun h => absurd (show (4096 : UInt64) ||| bget a1 13 = 1 from h) or_ne1
    obtain ⟨d', K, R, e1, e2, e3, e4, e5, e6⟩ := st hok
    dsimp only at e5 e6
    have ld : d'.ser.length ≤ 2 ^ 40 := by
      rcases e1 with rfl | e1
      · omega
      · have := e1.2.2.2.2.2.1; omega
    obtain ⟨p', Ks, r1, r2, r3, r4, r5, r6⟩ := w30_ok ds n x z1 s1 f1 v1 a1 b1 c1 t1 h g _ _ _ _ e5
      (by rw [← List.drop_drop, hx', List.drop_left]) (by omega) (fun d' hd' => hw d' (by simp [hd'])) (by rw [e6]; simp; omega) hh
    refine ⟨d' :: p', K :: Ks, ?_, ?_, ?_, .cons e1 (by simpa using r4), fun hg => by rw [e2 hg, r5 hg], r6⟩
    · rw [r1, e6]; simp
    · simp only [progI, e3]; exact r2
    · intro K' hK'; simp at hK'; rcases hK' with rfl | hK'
      · exact e4
      · exact r3 K' hK'

theorem w31_run (x : Buf) : ∀ (n : Nat) (h : Buf) (g : UInt64) {z : Buf}, w31 n x h g = (z, 1) →
    ∃ h', w30 16777216 x (bpush bnew 2) (o40 64 bnew 16) bnew bnew (bset (o40 64 bnew 16) 0 1) bnew bnew (o40 8192 bnew 8192) h' g = (z, 1)
  | 0, _, _, _, e => by rw [w31] at e; exact absurd (show (0 : UInt64) = 1 from congrArg Prod.snd e) (by decide)
  | n + 1, h, g, z, e => by
    have ih := w31_run x n
    rw [w31] at e
    revert e ih; generalize w30 16777216 = F30; generalize w31 n = F31; generalize w43 16777216 = F43; revert F30 F31 F43; apply id; intro F30 F31 F43 e ih
    generalize hq : F30 x (bpush bnew 2) (o40 64 bnew 16) bnew bnew (bset (o40 64 bnew 16) 0 1) bnew bnew (o40 8192 bnew 8192) h g = q at e
    obtain ⟨z1, r⟩ := q
    dsimp only at e
    split at e
    · exact ⟨h, hq.trans e⟩
    · generalize (if (r == 0) = true then 0 else F43 _ _ _ _ _ _ _ _ _ _) = q at e
      split at e
      · exact absurd (show q &&& 2 = (1 : UInt64) from congrArg Prod.snd e) and_ne1
      · exact ih _ _ e

theorem w31_ok {p : List DefA} (hw : ∀ d ∈ p, WFD d ∧ WA d.body) (hl : (serialize p).length < 2 ^ 40) {h z : Buf} {g : UInt64} (e : w31 1000 (serialize p) h g = (z, 1)) :
    ∃ p' Ks, z = serialize p' ∧ progOk [] [] Ks p' = true ∧ (∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) ∧ ErasL 0 p' p ∧ (g = 0 → p' = p) ∧ z.length ≤ 4097 * 2 ^ 40 := by
  obtain ⟨h', e⟩ := w31_run _ _ _ _ e
  have := w30_ok p 16777216 (serialize p) (bpush bnew 2) (o40 64 bnew 16) bnew bnew (bset (o40 64 bnew 16) 0 1) bnew bnew (o40 8192 bnew 8192) h' g [] [] [] 1 ?_ (by simp [serialize])
    (by simp [serialize]) hw (by simp [bpush, bnew]) (congrArg Prod.snd e)
  · obtain ⟨p', Ks, r1, r2, r3, r4, r5, r6⟩ := this
    exact ⟨p', Ks, (congrArg Prod.fst e).symm.trans (by rw [r1]; simp [serialize, bpush, bnew]), r2, r3, r4, r5, by rw [e] at r6; exact r6⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, by simp, by simp [bnew], by simp [bnew], hl, ⟨rfl, by rw [t0_len]; omega, by rw [t0_len]; simp, fun c hc => by simp at hc, rfl⟩⟩
    all_goals rw [o40_16]; decide

/-- **the ownership stage**: if it says yes, its output is a program whose defs are the old ones or new ones that passed the eraser's check and that of the scopes, and which
passes the ownership rules -/
theorem o41_ok {p : List DefA} (hw : ∀ d ∈ p, WFD d ∧ WA d.body) (hl : (serialize p).length < 2 ^ 64) (h : o41 (serialize p) ≠ []) :
    ∃ p' Ks, o41 (serialize p) = serialize p' ∧ progOk [] [] Ks p' = true ∧ (∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) ∧ ErasL 0 p' p ∧ (p' = p ∨ (serialize p').length < 2 ^ 30) := by
  have hr := fun hl h z g => @w31_ok p hw hl h z g
  unfold o41 at h ⊢
  revert h hr; generalize w31 1000 = F31; revert F31; apply id; intro F31 h hr
  have h0 : bget (serialize p) 0 = 2 := rfl
  rw [h0] at h ⊢
  by_cases c : ((if ((2 : UInt64) == 2) = true then (if bsize (serialize p) < 1099511627776 then 1 else 0) else k0) == 1) = true
  rotate_left
  · rw [ite_eq_right c] at h; exact absurd rfl h
  rw [ite_eq_left c] at h ⊢
  have hl40 : (serialize p).length < 2 ^ 40 := by
    have c := (ite_yes (beq_iff_eq.1 c) k0_ne).2
    have c := (ite_yes c (by decide)).1
    rwa [bsize_u, lit 1099511627776, u_lt hl (by omega)] at c
  generalize hq0 : F31 (serialize p) bnew 0 = q0 at h ⊢
  generalize hq : F31 (serialize p) bnew 1 = q1 at h ⊢
  obtain ⟨y, q⟩ := q0
  obtain ⟨z, r⟩ := q1
  dsimp only at h ⊢
  by_cases c0 : (r == 0) = true
  · rw [ite_eq_left c0] at h; exact absurd rfl h
  rw [ite_eq_right c0] at h ⊢
  by_cases c1 : ((if (r == 1) = true then (if bsize z < 1073741824 then 1 else 0) else k0) == 1) = true
  · rw [ite_eq_left c1]
    obtain ⟨c2, c3⟩ := ite_yes (beq_iff_eq.1 c1) k0_ne
    have c3 := (ite_yes c3 (by decide)).1
    rw [beq_iff_eq.1 c2] at hq
    obtain ⟨p', Ks, e1, e2, e3, e4, -, e6⟩ := hr hl40 _ _ _ hq
    rw [bsize_u, lit 1073741824, u_lt (by omega) (by omega)] at c3
    exact ⟨p', Ks, e1, e2, e3, e4, .inr (e1 ▸ c3)⟩
  · rw [ite_eq_right c1] at h ⊢
    by_cases c2 : (q == 1) = true
    · rw [ite_eq_left c2]
      obtain ⟨p', Ks, e1, e2, e3, e4, e5, -⟩ := hr hl40 _ _ _ (hq0.trans (by rw [beq_iff_eq.1 c2]))
      exact ⟨p', Ks, e1, e2, e3, e4, .inl (e5 rfl)⟩
    · rw [ite_eq_right c2] at h; exact absurd rfl h
end NanoMain
