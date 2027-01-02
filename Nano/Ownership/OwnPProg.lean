/- Nano/Ownership/OwnPProg: the def level: buffer loops, the def table, `o42` and one verified def (`ver_ok`).  The program and the stage `o41`: Nano/SelfHost/Bridge/DropP, DropTop.
(parts [OwnP27] … [OwnP30]; each part has its own header comment, marked [OwnPn].) -/
import Nano.Ownership.OwnPBase
import Nano.Ownership.OwnSpec
import Nano.Ownership.OwnPRoot

/- [OwnP27] buffer loops of the def level: `o37` (append a range), `o40` (pad), `o22` mode 5 (clamp
kinds to ≤ 2). -/
namespace OwnP
open C OwnSpec ParSpec

/-- the word `o37` appends for `e` -/
def g37 (c e : UInt64) : UInt64 := if c == 1 then (if e == 3 then 1 else 0) else e

theorem o37_eq : ∀ (m : Nat) (t y : Buf) (j n : Nat) (c : UInt64), n < 2 ^ 64 → n - j ≤ m → j ≤ n →
    o37 m t y (u j) (u n) c = t ++ (List.range' j (n - j)).map fun q => g37 c (y.getD q 0)
  | 0, t, y, j, n, c, hn, hm, _ => by rw [show n - j = 0 by omega]; simp [o37]
  | m + 1, t, y, j, n, c, hn, hm, hjn => by
    rw [o37]
    by_cases hj : j < n
    · rw [ite_eq_left ((u_lt (by omega) hn).mpr hj), show u j + 1 = u (j + 1) from u_add j 1,
        o37_eq m _ y (j + 1) n c hn (by omega) (by omega)]
      rw [show n - j = (n - (j + 1)) + 1 by omega, List.range'_succ]
      simp only [bpush, bget_u y (show j < 2 ^ 64 by omega), g37, List.map_cons, List.append_assoc, List.singleton_append]
    · rw [ite_eq_right (fun h => hj ((u_lt (by omega) hn).mp h)), show n - j = 0 by omega]; simp

theorem o40_ge : ∀ (m : Nat) (b : Buf) (k : Nat), k < 2 ^ 64 → b.length < 2 ^ 64 → k - b.length ≤ m →
    k ≤ (o40 m b (u k)).length ∧ (o40 m b (u k)).length ≤ max b.length k ∧ ∀ q < b.length, (o40 m b (u k)).getD q 0 = b.getD q 0
  | 0, b, k, hk, hb, hm => by rw [o40]; exact ⟨by omega, by omega, fun _ _ => rfl⟩
  | m + 1, b, k, hk, hb, hm => by
    rw [o40]
    by_cases h : b.length < k
    · rw [ite_eq_left (by rw [bsize_u]; exact (u_lt hb hk).mpr h)]
      have ih := o40_ge m (bpush b 0) k hk (by simp [bpush]; omega) (by simp [bpush]; omega)
      simp only [bpush, List.length_append, List.length_singleton] at ih ⊢
      refine ⟨ih.1, by omega, fun q hq => ?_⟩
      rw [ih.2.2 q (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
    · rw [ite_eq_right (by rw [bsize_u]; exact fun e => h ((u_lt hb hk).mp e))]; exact ⟨by omega, by omega, fun _ _ => rfl⟩

/-- the clamp of `o22` mode 5 -/
def cl (x : UInt64) : UInt64 := if x < 2 then x else 2

theorem cl_le (x : UInt64) : (cl x).toNat ≤ 2 := by
  unfold cl; split
  · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega
  · exact Nat.le_refl _

/- [OwnP28] the def table across defs: `t[c]` = offset `a ≥ 8192` of `[npw, nres, U, P, R]`. -/
/-- the entries of the defs before (RT's last field, offsets past the 4096-word index and the 4096 identity flags) -/
def EntA (ids : List Bool) (ps rs : List (List Nat)) (t : Buf) : Prop :=
  ∀ c < ps.length, ∃ a, 8192 ≤ a ∧ t.getD c 0 = u a ∧ a + 2 + 2 * (ps.getD c []).length + (rs.getD c []).length ≤ t.length ∧
    (ps.getD c []).length < 2 ^ 20 ∧ (rs.getD c []).length < 2 ^ 20 ∧
    t.getD a 0 = u (ps.getD c []).length ∧ t.getD (a + 1) 0 = u (rs.getD c []).length ∧
    (∀ j < (ps.getD c []).length, t.getD (a + 2 + (ps.getD c []).length + j) 0 = u ((ps.getD c []).getD j 0)) ∧
    (∀ j < (rs.getD c []).length, t.getD (a + 2 + 2 * (ps.getD c []).length + j) 0 = u ((rs.getD c []).getD j 0)) ∧
    (∀ k ∈ ps.getD c [], k ≤ 2) ∧ (∀ k ∈ rs.getD c [], k ≤ 1) ∧ t.getD (4096 + c) 0 = u (b2n (ids.getD c false))

def TInv (ids : List Bool) (ps rs : List (List Nat)) (t : Buf) : Prop :=
  ps.length = rs.length ∧ 8192 ≤ t.length ∧ t.length ≤ 8192 + ps.length * 2 ^ 23 ∧ EntA ids ps rs t ∧ ids.length = ps.length

/-- a buffer that keeps `t[0, n)` except the two cells of def `d` -/
def Keeps (t t' : Buf) (d : Nat) : Prop := t.length ≤ t'.length ∧ ∀ k < t.length, k ≠ d → k ≠ 4096 + d → t'.getD k 0 = t.getD k 0

theorem entA_keep {ids : List Bool} {ps rs : List (List Nat)} {t t' : Buf} (h : EntA ids ps rs t) (hk : Keeps t t' ps.length)
    (hd : ps.length < 4096) : EntA ids ps rs t' := by
  intro c hc
  obtain ⟨a, ha, h0, hl, hp, hr, h1, h2, h3, h4, h5, h6, h7⟩ := h c hc
  obtain ⟨hk1, hk2⟩ := hk
  refine ⟨a, ha, by rw [hk2 c (by omega) (by omega) (by omega)]; exact h0, by omega, hp, hr, by rw [hk2 a (by omega) (by omega) (by omega)]; exact h1,
    by rw [hk2 (a + 1) (by omega) (by omega) (by omega)]; exact h2, fun j hj => ?_, fun j hj => ?_, h5, h6,
    by rw [hk2 (4096 + c) (by omega) (by omega) (by omega)]; exact h7⟩
  · rw [hk2 _ (by omega) (by omega) (by omega)]; exact h3 j hj
  · rw [hk2 _ (by omega) (by omega) (by omega)]; exact h4 j hj

theorem keeps_app (t m : Buf) (d : Nat) : Keeps t (t ++ m) d := ⟨by simp, fun k hk _ _ => BufL.getD_app_left _ _ _ hk⟩

theorem keeps_set (t : Buf) (d : Nat) (w g : UInt64) : Keeps t ((t.set d w).set (4096 + d) g) d :=
  ⟨by simp, fun k _ hkd hkg => by rw [BufL.getD_set, ite_eq_right (by omega), BufL.getD_set, ite_eq_right (by omega)]⟩

theorem keeps_trans {t t1 t2 : Buf} {d : Nat} (h1 : Keeps t t1 d) (h2 : Keeps t1 t2 d) : Keeps t t2 d :=
  ⟨by have := h1.1; have := h2.1; omega, fun k hk hkd hkg => by rw [h2.2 k (by have := h1.1; omega) hkd hkg, h1.2 k hk hkd hkg]⟩

theorem g37_0 (e : UInt64) : g37 (u 0) e = e := rfl

theorem getD_map_range' (y : Buf) {p j : Nat} (hj : j < p) :
    ((List.range' 0 p).map fun q => y.getD q 0).getD j 0 = y.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- the table during the verify walk of def `d = |ps|`: its offset and header set, its unused flags appended -/
theorem tab1 {ids : List Bool} {ps rs : List (List Nat)} {t : Buf} (h : TInv ids ps rs t) (hd : ps.length < 4096) {p r : Nat}
    (hp : p < 2 ^ 20) (f2 : Buf) (g : UInt64) :
    let t1 := o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) g) (u p)) (u r)) f2 (u 0) (u p) (u 1)
    t1 = (t.set ps.length (u t.length)).set (4096 + ps.length) g ++ [u p, u r] ++ ((List.range' 0 p).map fun q => g37 (u 1) (f2.getD q 0)) ∧
    EntA ids ps rs t1 ∧ t1.length = t.length + 2 + p := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have e : o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) g) (u p)) (u r)) f2 (u 0) (u p) (u 1) =
      (t.set ps.length (u t.length)).set (4096 + ps.length) g ++ [u p, u r] ++ ((List.range' 0 p).map fun q => g37 (u 1) (f2.getD q 0)) := by
    rw [o37_eq _ _ _ 0 p _ (by omega) (by omega) (by omega), bset_u t (by omega), show (4096 : UInt64) = u 4096 from rfl, u_add, bset_u _ (by omega)]; simp [bpush]
  refine ⟨e, ?_, by rw [e]; simp; omega⟩
  rw [e]
  have hk : Keeps t ((t.set ps.length (u t.length)).set (4096 + ps.length) g ++ [u p, u r] ++ ((List.range' 0 p).map fun q => g37 (u 1) (f2.getD q 0)))
      ps.length := by
    rw [List.append_assoc]; exact keeps_trans (keeps_set t _ _ _) (keeps_app _ _ _)
  exact entA_keep h4 hk hd

/-- after the verify walk: the entry `[p, r, U, P, R]` of def `|ps|` -/
theorem tab2 {ids : List Bool} {ps rs : List (List Nat)} {t : Buf} (h : TInv ids ps rs t) (hd : ps.length < 4096) {P R : List Nat}
    (hp : P.length < 2 ^ 20) (hr : R.length < 2 ^ 20) (hP2 : ∀ k ∈ P, k ≤ 2) (hR1 : ∀ k ∈ R, k ≤ 1) (f2 f3 v3 : Buf) (b : Bool)
    (hf3 : ∀ q < P.length, f3.getD q 0 = u (P.getD q 0)) (hv3 : ∀ j < R.length, v3.getD j 0 = u (R.getD j 0)) :
    TInv (ids ++ [b]) (ps ++ [P]) (rs ++ [R]) (o37 16777216 (o37 16777216
      (o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) (u (b2n b))) (u P.length)) (u R.length)) f2 (u 0) (u P.length) (u 1))
      f3 (u 0) (u P.length) (u 0)) v3 (u 0) (u R.length) (u 0)) := by
  obtain ⟨e1, h4, hl1⟩ := tab1 (r := R.length) h hd hp f2 (u (b2n b))
  have h1 := h.1
  have hil := h.2.2.2.2
  generalize o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) (u (b2n b))) (u P.length)) (u R.length)) f2 (u 0)
    (u P.length) (u 1) = t1 at e1 hl1 h4
  rw [o37_eq _ _ _ 0 _ _ (by omega) (by omega) (by omega), o37_eq _ _ _ 0 _ _ (by omega) (by omega) (by omega)]
  simp only [Nat.sub_zero, g37_0]
  generalize hP' : ((List.range' 0 P.length).map fun q => f3.getD q 0) = P' 
  generalize hR' : ((List.range' 0 R.length).map fun q => v3.getD q 0) = R'
  have lP : P'.length = P.length := by rw [← hP']; simp
  have lR : R'.length = R.length := by rw [← hR']; simp
  have hT := h.2.1
  have hk : Keeps t1 (t1 ++ P' ++ R') ps.length := by rw [List.append_assoc]; exact keeps_app _ _ _
  refine ⟨by simp [h1], by simp; omega, by simp; rw [hl1]; have := h.2.2.1; rw [Nat.add_mul]; omega, fun c hc => ?_, by simp [hil]⟩
  simp only [List.length_append, List.length_singleton] at hc
  by_cases hcd : c < ps.length
  · obtain ⟨a, ha, rest⟩ := entA_keep h4 hk hd c hcd
    have ep : (ps ++ [P]).getD c [] = ps.getD c [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hcd]
    have er : (rs ++ [R]).getD c [] = rs.getD c [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show c < rs.length by omega)]
    have ei : (ids ++ [b]).getD c false = ids.getD c false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show c < ids.length by omega)]
    rw [ep, er, ei]; exact ⟨a, ha, rest⟩
  · have hc' : c = ps.length := by omega
    subst hc'
    have ep : (ps ++ [P]).getD ps.length [] = P := by simp
    have er : (rs ++ [R]).getD ps.length [] = R := by rw [h1]; simp
    have ei : (ids ++ [b]).getD ps.length false = b := by rw [← hil]; simp
    rw [ep, er, ei]
    have g0 : t1.getD ps.length 0 = u t.length := by
      rw [e1, List.append_assoc, BufL.getD_app_left _ _ _ (by simp; omega), BufL.getD_set, ite_eq_right (by omega), BufL.getD_set, ite_eq_left ⟨rfl, by omega⟩]
    have gI : t1.getD (4096 + ps.length) 0 = u (b2n b) := by
      rw [e1, List.append_assoc, BufL.getD_app_left _ _ _ (by simp; omega), BufL.getD_set, ite_eq_left ⟨rfl, by simp; omega⟩]
    have gL : t1.getD t.length 0 = u P.length := by
      rw [e1, List.append_assoc]
      simp
    have gL1 : t1.getD (t.length + 1) 0 = u R.length := by
      rw [e1, List.append_assoc]
      simp
    refine ⟨t.length, h.2.1, ?_, by simp; omega, hp, hr, ?_, ?_, fun j hj => ?_, fun j hj => ?_, hP2, hR1,
      by rw [List.append_assoc, BufL.getD_app_left _ _ _ (by omega)]; exact gI⟩
    · rw [List.append_assoc, BufL.getD_app_left _ _ _ (by omega)]; exact g0
    · rw [List.append_assoc, BufL.getD_app_left _ _ _ (by omega)]; exact gL
    · rw [List.append_assoc, BufL.getD_app_left _ _ _ (by omega)]; exact gL1
    · rw [show t.length + 2 + P.length + j = t1.length + j by omega, List.append_assoc, BufL.getD_app_right _ _ _,
        BufL.getD_app_left _ _ _ (by omega), ← hP', getD_map_range' f3 hj]; exact hf3 j hj
    · rw [show t.length + 2 + 2 * P.length + j = (t1 ++ P').length + j by simp; omega, BufL.getD_app_right _ _ _, ← hR',
        getD_map_range' v3 hj]; exact hv3 j hj

end OwnP

/- [OwnP29] `o42` (the verify flags buffer: clamped kinds read from inference's f, then zero flags). -/
namespace OwnP
open C OwnSpec ParSpec

theorem o42_eq (f : Buf) : ∀ (m : Nat) (y : Buf) (j n : Nat), j ≤ y.length → y.length < 2 ^ 62 → 2 * n - j ≤ m →
    j ≤ 2 * n → n < 2 ^ 20 →
    (o42 m y f (u j) (u n)).length = max y.length (2 * n) ∧
    ∀ q, (o42 m y f (u j) (u n)).getD q 0 =
      if j ≤ q ∧ q < 2 * n then (if q < n then cl (f.getD q 0) else 0) else y.getD q 0 := by
  intro m; induction m with
  | zero => intro y j n hj hy hm hjn hn; rw [o42]; exact ⟨by omega, fun q => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    intro y j n hj hy hm hjn hn
    rw [o42]
    have e2 : (2 : UInt64) * u n = u (2 * n) := by rw [show (2 : UInt64) = u 2 from rfl, u_mul]
    rw [e2]
    by_cases h : j < 2 * n
    · rw [ite_eq_left ((u_lt (by omega) (by omega)).mpr h)]
      simp only [bget_u f (show j < 2 ^ 64 by omega), u_lt' (show j < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega),
        show u j + 1 = u (j + 1) from u_add j 1]
      generalize hw : (if j < n then (if f.getD j 0 < 2 then f.getD j 0 else 2) else (0 : UInt64)) = w
      have s0 := o0_step (b := y) hj hy w
      have := ih (o0 y (u j) w) (j + 1) n (by rw [s0.1]; omega) (by rw [s0.1]; omega) (by omega) (by omega) hn
      refine ⟨by rw [this.1, s0.1]; omega, fun q => ?_⟩
      rw [this.2, s0.2]
      by_cases hq : j + 1 ≤ q ∧ q < 2 * n
      · rw [ite_eq_left hq, ite_eq_left (show j ≤ q ∧ q < 2 * n by omega)]
      · rw [ite_eq_right hq]; by_cases hq2 : q = j
        · subst hq2; rw [ite_eq_left rfl, ite_eq_left (by omega), ← hw]; rfl
        · rw [ite_eq_right hq2, ite_eq_right (by omega)]
    · rw [ite_eq_right (fun e => h ((u_lt (by omega) (by omega)).mp e))]
      exact ⟨by omega, fun q => by rw [ite_eq_right (by omega)]⟩

end OwnP

namespace OwnP
open C OwnSpec ParSpec

/-- the verify side between defs: cursor `i`, defs done `|ps|`, table -/
def VInv (x : Buf) (ids : List Bool) (ps rs : List (List Nat)) (a b c t : Buf) (i : Nat) : Prop :=
  16 ≤ a.length ∧ a.length < 2 ^ 62 ∧ bget a 0 = u i ∧ bget a 1 = 0 ∧ bget a 13 = u ps.length ∧ ps.length ≤ 4096 ∧
  b.length < 2 ^ 62 ∧ c.length < 2 ^ 62 ∧ x.length < 2 ^ 40 ∧ TInv ids ps rs t

def WFD (d : DefA) : Prop := d.npw < 2 ^ 64 ∧ d.nslots < 2 ^ 64 ∧ d.nres < 2 ^ 64 ∧ WFB d.body

theorem defOk_eq (ids : List Bool) (ps rs : List (List Nat)) (K : List Nat) (d : DefA) (h1 : K.length = d.nslots) (h2 : d.npw ≤ d.nslots) :
    defOk ids ps rs K d = (rootR ⟨ps, rs, K, d.npw, none, ids⟩ (List.replicate d.nslots false) d.body).bind
      fun k => if k.length = d.nres then some k else none := by
  unfold defOk; rw [ite_eq_left ⟨h1, h2⟩]; simp only; congr 1

theorem rt_of' {x t : Buf} {ids : List Bool} {ps rs : List (List Nat)} {K : List Nat} {npw : Nat} (hi : ids.length ≤ ps.length) (h1 : ps.length = rs.length)
    (hd : ps.length < 4096) (hl : t.length < 2 ^ 40) (hE : EntA ids ps rs t) : RT ⟨x, t, ps, rs, K, npw, none, ids, hi⟩ :=
  ⟨h1, hd, hl, fun c hc => by obtain ⟨a, -, rest⟩ := hE c hc; exact ⟨a, rest⟩⟩

theorem xor_beq (a b : UInt64) : ((a ^^^ b) == 0) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toBitVec_inj]
  exact BitVec.xor_eq_zero_iff

theorem u_toNat_self (y : UInt64) : u y.toNat = y := UInt64.ofNat_toNat

-- was the `@[simp]` copy `OwnP.bset_len`: the ownership proofs below simplify with it
attribute [simp] BufL.length_bset

/-- the flag of def `d` in the table: its body is exactly its parameters -/
theorem id_flag {x : Buf} {i : Nat} {d : DefA} {rest : List UInt64} (hx : x.drop i = d.ser ++ rest) (wp : d.npw < 2 ^ 64)
    (wb : WFB d.body) (hx40 : x.length < 2 ^ 40) :
    (if (((bget x (u i + 6) ^^^ 2) ||| bget x (u i + 7)) ||| (bget x (u i + 8) ^^^ u d.npw)) == 0 then 1 else k0) = u (b2n (isId d)) := by
  have hxl := drop_len hx (by simp [DefA.ser])
  have hxb : x.drop (i + 6) = d.body.ser ++ ([21] ++ rest) := by
    have := drop_hdr (x := x) (i := i) (hdr := [20, d.id.toUInt64, d.npw.toUInt64, d.nslots.toUInt64, d.kind.toUInt64,
      d.nres.toUInt64]) (l := d.body.ser) (rest := [21] ++ rest) (by rw [hx]; simp [DefA.ser]) rfl
    simpa using this
  have hp := ser_pos d.body
  simp only [DefA.ser, List.length_append, List.length_cons] at hxl
  have e6 : bget x (u i + 6) = d.body.ser.getD 0 0 := by
    rw [show (6 : UInt64) = u 6 from rfl, u_add, show i + 6 = i + 6 + 0 from rfl, xw hxb hp (by omega)]
  cases hb : d.body with
  | loc s w =>
    rw [hb] at hxb e6 wb hxl
    have e7 : bget x (u i + 7) = u s := by
      rw [show (7 : UInt64) = u 7 from rfl, u_add, show i + 7 = i + 6 + 1 from rfl, xw hxb (by simp [Nd.ser]) (by omega)]; simp [Nd.ser]; rfl
    have e8 : bget x (u i + 8) = u w := by
      rw [show (8 : UInt64) = u 8 from rfl, u_add, show i + 8 = i + 6 + 2 from rfl, xw hxb (by simp [Nd.ser]) (by omega)]; simp [Nd.ser]; rfl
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
    have h1 : ((bget x (u i + 6) ^^^ 2) == 0) = false := by rw [e6]; simp only [Nd.ser, List.getD_cons_zero]; decide
    rw [or0, or0, h1]; unfold isId; rw [hb]; rfl

/-- what the walk that verifies a def finds at its start (`o35`'s arguments): the registers a, the table t with the def's own entry begun -/
structure VArg (d : DefA) (n i0 : Nat) (a b c : Buf) : Prop where
  l1 : 16 ≤ a.length
  l2 : a.length < 2 ^ 62
  g1 : bget a 1 = 0
  g2 : bget a 2 = u d.npw
  g6 : bget a 6 = u d.nslots
  g12 : bget a 12 = u i0
  g13 : bget a 13 = u n
  lb : b.length < 2 ^ 62
  lc : c.length < 2 ^ 62
/-- the numbers of a def that is verified -/
structure VNum (d : DefA) : Prop where
  p : d.npw ≤ d.nslots
  n : d.nslots < 2 ^ 20
  r : d.nres < 2 ^ 20
def tab0 (t fk : Buf) (n : Nat) (d : DefA) : Buf :=
  o37 16777216 (bpush (bpush (bset (bset t (u n) (bsize t)) (4096 + u n) (u (b2n (isId d)))) (u d.npw)) (u d.nres)) fk 0 (u d.npw) 1

/-- **one verified def**: the words of its body stand in x at i0; if the walk ends without an error and with the right number of results, `defOk` accepts the def, and the
table with the def's entry completed is right -/
theorem ver_ok {x t fk f2 a b c : Buf} {ids : List Bool} {ps rs : List (List Nat)} {i0 : Nat} {d : DefA} {rest : List UInt64} (hT : TInv ids ps rs t)
    (hd : ps.length < 4096) (hx40 : x.length < 2 ^ 40) (hxb : x.drop i0 = d.body.ser ++ rest) (wb : WFB d.body) (hN : VNum d) (hA : VArg d ps.length i0 a b c)
    (hq : bget (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t fk ps.length d) 0).1 1 ≠ 1) :
    16 ≤ (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t fk ps.length d) 0).1.length ∧
    (bget (o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t fk ps.length d) 0).1 7 = u d.nres → ∃ Q, o35 x a (o42 2097152 b f2 0 (u d.nslots)) c (tab0 t fk ps.length d) 0 = Q ∧ ∃ K R, defOk ids ps rs K d = some R ∧ (∀ k ∈ K, k ≤ 2) ∧
      16 ≤ Q.1.length ∧ Q.1.length < 2 ^ 62 ∧ bget Q.1 0 = u (i0 + d.body.ser.length) ∧ bget Q.1 1 = 0 ∧ bget Q.1 13 = u ps.length ∧ Q.2.1.length < 2 ^ 62 ∧
      Q.2.2.length < 2 ^ 62 ∧ TInv (ids ++ [isId d]) (ps ++ [K.take d.npw]) (rs ++ [R])
        (o37 16777216 (o37 16777216 (tab0 t fk ps.length d) Q.2.1 0 (u d.npw) 0) Q.2.2 0 (u d.nres) 0)) := by
  obtain ⟨hpn, hn20, hr20⟩ := hN
  obtain ⟨la1, la2, gA1, gA2, gA6, gA12, gA13, hb, hc⟩ := hA
  have hxl := drop_len hxb (ser_pos _)
  -- the kinds
  generalize hK : (List.range d.nslots).map (fun q => (cl (f2.getD q 0)).toNat) = K
  have hKl : K.length = d.nslots := by rw [← hK]; simp
  have hKv : ∀ q < d.nslots, K.getD q 0 = (cl (f2.getD q 0)).toNat := by
    intro q hq; rw [← hK]; simp [List.getD_eq_getElem?_getD, hq]
  have hK2 : ∀ k ∈ K, k ≤ 2 := by
    intro k hk; rw [← hK] at hk; simp at hk; obtain ⟨q, -, rfl⟩ := hk; exact cl_le _
  -- the table during verify
  obtain ⟨e1, hE1, hl1⟩ := tab1 hT hd (p := d.npw) (r := d.nres) (by omega) fk (u (b2n (isId d)))
  have hT1u : o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) (u (b2n (isId d)))) (u d.npw)) (u d.nres)) fk (u 0) (u d.npw) (u 1)
      = tab0 t fk ps.length d := rfl
  rw [hT1u] at e1 hE1 hl1
  have hTl := hT.2.2.1
  generalize tab0 t fk ps.length d = T1 at hq hT1u e1 hE1 hl1 ⊢
  -- the verify flags buffer
  have h42 := o42_eq f2 2097152 b 0 d.nslots (by omega) hb (by omega) (by omega) hn20
  generalize hB1 : o42 2097152 b f2 0 (u d.nslots) = B1 at hq ⊢
  have hB1u : o42 2097152 b f2 (u 0) (u d.nslots) = B1 := hB1
  rw [hB1u] at h42
  let W : WCx := ⟨x, T1, ps, rs, K, d.npw, none, ids, by have := hT.2.2.2.2; omega⟩
  have hPre : Pre W a B1 c i0 := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_, by simp [W, hKl]; omega, by simp [W, hKl]; omega,
      hK2, hx40, by omega⟩
    · exact gA1
    · exact gA2
    · show bget a 6 = u K.length; rw [hKl]; exact gA6
    · exact gA12
    · exact gA13
    · show 2 * K.length ≤ B1.length; rw [hKl, h42.1]; omega
    · rw [h42.1]; omega
    · intro q hq; change q < K.length at hq; change B1.getD q 0 = u (K.getD q 0); rw [hKl] at hq
      rw [h42.2, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hq, hKv q hq, u_toNat_self]
    · exact rt_of' _ hT.1 hd (by omega) hE1
  obtain ⟨ks, hroot, hpost⟩ := o35_ok (W := W) rfl hPre wb hxb hq
  refine ⟨hpost.1, fun hr => ⟨_, rfl, ?_⟩⟩
  revert hr hpost; generalize o35 x a B1 c T1 0 = Q; obtain ⟨s3, f3, v3⟩ := Q; intro hpost hr
  obtain ⟨p1, p2, p3, p4, p7, p13, pf, pK, pf2, pv, pvv, pkl, pk1⟩ := hpost
  dsimp only at hr p1 p2 p3 p4 p7 p13 pf pK pf2 pv pvv ⊢
  have hr : ks.length = d.nres := by rw [p7] at hr; exact (u_inj (by omega) (by omega)).1 hr
  have hroot' : rootR ⟨ps, rs, K, d.npw, none, ids⟩ (List.replicate d.nslots false) d.body = some ks := by
    have := hroot
    change rootR ⟨ps, rs, K, d.npw, none, ids⟩ (List.replicate K.length false) d.body = some ks at this
    rw [hKl] at this; exact this
  refine ⟨K, ks, ?_, hK2, p1, p2, p3, p4, p13, pf, pv, ?_⟩
  · rw [defOk_eq ids ps rs K d hKl (by omega), hroot']; simp [hr]
  have hPl : (K.take d.npw).length = d.npw := by simp; omega
  have h2 := tab2 hT hd (P := K.take d.npw) (R := ks) (by omega) (by omega)
    (fun k hk => hK2 k (List.mem_of_mem_take hk)) pk1 fk f3 v3 (isId d)
    (fun q hq => by
      rw [hPl] at hq
      have := pK q (by show q < K.length; omega)
      rw [this]; simp [List.getD_eq_getElem?_getD, hq]; rfl)
    pvv
  rw [hPl, hr, hT1u] at h2
  exact h2

end OwnP

namespace OwnP
open C

theorem o40_16 : o40 64 bnew 16 = List.replicate 16 0 := by decide

theorem t0_len : (o40 8192 bnew 8192).length = 8192 := by
  obtain ⟨h1, h2, -⟩ := o40_ge 8192 bnew 8192 (by omega) (by simp [bnew]) (by simp [bnew])
  simp only [bnew, List.length_nil] at h1 h2
  show (o40 8192 [] (u 8192)).length = 8192; omega

end OwnP
