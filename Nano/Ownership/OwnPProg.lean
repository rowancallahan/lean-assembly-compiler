/- Nano/Ownership/OwnPProg: the def level: buffer loops, the def table, `o42`, the program loop `o39` and the stage `o41` (`LinearK`).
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

/- The kernel re-checks a `dsimp` step by unfolding both sides, which runs the fuel of these functions (deep recursion;
checked on Lean 4.34.1, not re-checked on 4.35.0-rc3). `fuel_hide` replaces them by bound variables; `fuel_show` puts them back. -/
set_option hygiene false in
local macro "fuel_hide" : tactic => `(tactic| (generalize hFo35 : o35 = Fo35; generalize hFo36 : o36 = Fo36; generalize hFo37 : o37 = Fo37; generalize hFo42 : o42 = Fo42; generalize hFo22 : o22 = Fo22; revert Fo35 Fo36 Fo37 Fo42 Fo22; apply id; intro Fo35 hFo35 Fo36 hFo36 Fo37 hFo37 Fo42 hFo42 Fo22 hFo22))
set_option hygiene false in
local macro "fuel_show" : tactic => `(tactic| (subst hFo35 hFo36 hFo37 hFo42 hFo22))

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

theorem o38_ok {x s f v a b c t h : Buf} {ids : List Bool} {ps rs : List (List Nat)} {i : Nat} (hI : VInv x ids ps rs a b c t i) {d : DefA}
    {rest : List UInt64} (hx : x.drop i = d.ser ++ rest) (hw : WFD d)
    (hok : bget (o38 x s f v a b c t h).2.2.2.1 1 ≠ 1) :
    ∃ K R, defOk ids ps rs K d = some R ∧ (∀ k ∈ K, k ≤ 2) ∧
      VInv x (ids ++ [isId d]) (ps ++ [K.take d.npw]) (rs ++ [R]) (o38 x s f v a b c t h).2.2.2.1 (o38 x s f v a b c t h).2.2.2.2.1
        (o38 x s f v a b c t h).2.2.2.2.2.1 (o38 x s f v a b c t h).2.2.2.2.2.2 (i + d.ser.length) := by
  obtain ⟨hl, hl2, h0, h1, h13, hps, hb, hc, hx40, hT⟩ := hI
  obtain ⟨wp, wn, wr, wb⟩ := hw
  have hxl := drop_len hx (by simp [DefA.ser]); simp only [DefA.ser, List.length_append, List.length_cons] at hxl
  have x2 : bget x (u i + 2) = u d.npw := by
    rw [show (2 : UInt64) = u 2 from rfl, u_add, xw hx (k := 2) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have x3 : bget x (u i + 3) = u d.nslots := by
    rw [show (3 : UInt64) = u 3 from rfl, u_add, xw hx (k := 3) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have x5 : bget x (u i + 5) = u d.nres := by
    rw [show (5 : UInt64) = u 5 from rfl, u_add, xw hx (k := 5) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]; rfl
  have xg : (if (((bget x (u i + 6) ^^^ 2) ||| bget x (u i + 7)) ||| (bget x (u i + 8) ^^^ u d.npw)) == 0 then 1 else k0) = u (b2n (isId d)) :=
    id_flag hx wp wb hx40
  have e5 : ∀ {y : Buf}, 16 ≤ y.length → bget (o5 y) 1 = 1 := fun h => err_o5 (by omega)
  generalize hO : o38 x s f v a b c t h = O at hok ⊢
  unfold o38 at hO
  rw [h0] at hO
  revert hO; fuel_hide; intro hO; dsimp only at hO; fuel_show
  rw [x2, x3, x5, h13, xg] at hO
  have c1 : ((1048575 : UInt64) < u d.npw) = (1048575 < d.npw) := u_lt' (a := 1048575) (by omega) wp
  have c2 : ((1048575 : UInt64) < u d.nslots) = (1048575 < d.nslots) := u_lt' (a := 1048575) (by omega) wn
  have c3 : ((1048575 : UInt64) < u d.nres) = (1048575 < d.nres) := u_lt' (a := 1048575) (by omega) wr
  have c4 : (u d.nslots < u d.npw) = (d.nslots < d.npw) := u_lt' wn wp
  simp only [c1, c2, c3, c4] at hO
  by_cases k1 : 1048575 < d.npw
  · simp only [k1, ↓reduceIte, beq_self_eq_true] at hO; subst hO; exact absurd (e5 hl) hok
  by_cases k2 : 1048575 < d.nslots
  · simp only [k1, k2, ↓reduceIte, beq_self_eq_true] at hO; subst hO; exact absurd (e5 hl) hok
  by_cases k3 : 1048575 < d.nres
  · simp only [k1, k2, k3, ↓reduceIte, beq_self_eq_true] at hO; subst hO; exact absurd (e5 hl) hok
  by_cases k4 : d.nslots < d.npw
  · simp only [k1, k2, k3, k4, ↓reduceIte, beq_self_eq_true] at hO; subst hO; exact absurd (e5 hl) hok
  simp only [k1, k2, k3, k4, ↓reduceIte] at hO
  revert hO; split
  · rename_i h; exact absurd h (by decide)
  intro hO
  have c5 : (u ps.length < (4096 : UInt64)) = (ps.length < 4096) := u_lt' (b := 4096) (by omega) (by omega)
  simp only [c5] at hO
  have hd : ps.length < 4096 := by
    rcases Nat.lt_or_ge ps.length 4096 with hd | hd
    · exact hd
    · rw [ite_eq_right (show ¬ ps.length < 4096 by omega)] at hO; subst hO; exact absurd (e5 hl) hok
  rw [ite_eq_left hd] at hO
  generalize hZ : o36 1000 x (bset (bset (bset (bset (bset (bset s 1 0) 2 (u d.npw)) 3 (u d.nres)) 6 (u d.nslots)) 12
    (u i + 6)) 13 (u ps.length)) (o46 16777216 (o22 16777216 (o22 16777216 f 0 0 0 (2 * u d.nslots) 3) 0 0 0 (u d.npw) 4)
    h 0 (bsize t + 2 + u d.npw) (u d.npw)) v t = Z at hO
  obtain ⟨s2, f0, v2⟩ := Z
  revert hO; fuel_hide; intro hO; dsimp only at hO; fuel_show
  generalize o50 16777216 f0 (u d.npw) (u d.nslots) = f2 at hO
  generalize hT1 : o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (bsize t)) (4096 + u ps.length) (u (b2n (isId d)))) (u d.npw)) (u d.nres)) f2 0 (u d.npw) 1
    = T1 at hO
  generalize hB1 : o42 2097152 b f2 0 (u d.nslots) = B1 at hO
  generalize hA1 : bset (bset (bset (bset a 1 0) 2 (u d.npw)) 6 (u d.nslots)) 12 (u i + 6) = A1 at hO
  have hn20 : d.nslots < 2 ^ 20 := by omega
  -- the kinds
  generalize hK : (List.range d.nslots).map (fun q => (cl (f2.getD q 0)).toNat) = K
  have hKl : K.length = d.nslots := by rw [← hK]; simp
  have hKv : ∀ q < d.nslots, K.getD q 0 = (cl (f2.getD q 0)).toNat := by
    intro q hq; rw [← hK]; simp [List.getD_eq_getElem?_getD, hq]
  have hK2 : ∀ k ∈ K, k ≤ 2 := by
    intro k hk; rw [← hK] at hk; simp at hk; obtain ⟨q, -, rfl⟩ := hk; exact cl_le _
  -- the table during verify
  obtain ⟨e1, hE1, hl1⟩ := tab1 hT hd (p := d.npw) (r := d.nres) (by omega) f2 (u (b2n (isId d)))
  have hT1u : o37 16777216 (bpush (bpush (bset (bset t (u ps.length) (u t.length)) (4096 + u ps.length) (u (b2n (isId d)))) (u d.npw)) (u d.nres)) f2 (u 0) (u d.npw) (u 1)
      = T1 := hT1
  rw [hT1u] at e1 hE1 hl1
  have hTl := hT.2.2.1
  -- the verify flags buffer
  have h42 := o42_eq f2 2097152 b 0 d.nslots (by omega) hb (by omega) (by omega) hn20
  have hB1u : o42 2097152 b f2 (u 0) (u d.nslots) = B1 := hB1
  rw [hB1u] at h42
  have hA1l : A1.length = a.length := by rw [← hA1]; simp [bset]
  have la : 12 < a.length := by omega
  have gA1 : bget A1 1 = 0 := by rw [← hA1]; simp [BufL.bget_bset, la, h1]
  have gA2 : bget A1 2 = u d.npw := by rw [← hA1]; simp [BufL.bget_bset, la]; omega
  have gA6 : bget A1 6 = u d.nslots := by rw [← hA1]; simp [BufL.bget_bset, la]; omega
  have gA12 : bget A1 12 = u (i + 6) := by rw [← hA1, ← u_add]; simp [BufL.bget_bset, la]; rfl
  have gA13 : bget A1 13 = u ps.length := by rw [← hA1]; simp [BufL.bget_bset, h13]
  let W : WCx := ⟨x, T1, ps, rs, K, d.npw, none, ids, by have := hT.2.2.2.2; omega⟩
  have hPre : Pre W A1 B1 c (i + 6) := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_, by simp [W, hKl]; omega, by simp [W, hKl]; omega,
      hK2, hx40, by omega⟩
    · exact gA1
    · exact gA2
    · show bget A1 6 = u K.length; rw [hKl]; exact gA6
    · exact gA12
    · exact gA13
    · show 2 * K.length ≤ B1.length; rw [hKl, h42.1]; omega
    · rw [h42.1]; omega
    · intro q hq; change q < K.length at hq; change B1.getD q 0 = u (K.getD q 0); rw [hKl] at hq
      rw [h42.2, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hq, hKv q hq, u_toNat_self]
    · exact rt_of' _ hT.1 hd (by omega) hE1
  have hxb : x.drop (i + 6) = d.body.ser ++ ([21] ++ rest) := by
    have := drop_hdr (x := x) (i := i) (hdr := [20, d.id.toUInt64, d.npw.toUInt64, d.nslots.toUInt64, d.kind.toUInt64,
      d.nres.toUInt64]) (l := d.body.ser) (rest := [21] ++ rest) (by rw [hx]; simp [DefA.ser]) rfl
    simpa using this
  have hq : bget (o35 x A1 B1 c T1 0).1 1 ≠ 1 := by
    intro hq; rw [ite_eq_left (by rw [hq]; rfl)] at hO; subst hO; exact hok hq
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hq)] at hO
  obtain ⟨ks, hroot, hpost⟩ := o35_ok (W := W) rfl hPre wb hxb hq
  revert hO hpost; generalize o35 x A1 B1 c T1 0 = Q; obtain ⟨s3, f3, v3⟩ := Q; intro hO hpost
  obtain ⟨p1, p2, p3, p4, p7, p13, pf, pK, pf2, pv, pvv, pkl, pk1⟩ := hpost
  dsimp only at hO p1 p2 p3 p4 p7 p13 pf pK pf2 pv pvv
  have hj : bget x (u (i + 6 + d.body.ser.length)) = 21 := by
    rw [show i + 6 + d.body.ser.length = i + (6 + d.body.ser.length) by omega, xw hx (by simp [DefA.ser]; omega) (by omega)]
    simp only [DefA.ser, List.append_assoc]
    rw [show 6 + d.body.ser.length = [(20 : UInt64), d.id.toUInt64, d.npw.toUInt64, d.nslots.toUInt64, d.kind.toUInt64,
      d.nres.toUInt64].length + (d.body.ser.length + 0) from rfl, BufL.getD_app_right _ _ _, BufL.getD_app_right _ _ _]; rfl
  rw [p3, hj, ite_eq_left (by decide), p7, u_beq (by omega) wr] at hO
  have hr : ks.length = d.nres := by
    rcases Nat.lt_or_ge 0 1 with _ | _
    · by_cases hr : ks.length = d.nres
      · exact hr
      · rw [ite_eq_right (by simp [hr])] at hO; subst hO; exact absurd (e5 p1) hok
    · omega
  rw [ite_eq_left (by simp [hr])] at hO
  subst hO
  have hroot' : rootR ⟨ps, rs, K, d.npw, none, ids⟩ (List.replicate d.nslots false) d.body = some ks := by
    have := hroot
    change rootR ⟨ps, rs, K, d.npw, none, ids⟩ (List.replicate K.length false) d.body = some ks at this
    rw [hKl] at this; exact this
  refine ⟨K, ks, ?_, hK2, ?_⟩
  · rw [defOk_eq ids ps rs K d hKl (by omega), hroot']; simp [hr]
  have hPl : (K.take d.npw).length = d.npw := by simp; omega
  have h2 := tab2 hT hd (P := K.take d.npw) (R := ks) (by omega) (by omega)
    (fun k hk => hK2 k (List.mem_of_mem_take hk)) pk1 f2 f3 v3 (isId d)
    (fun q hq => by
      rw [hPl] at hq
      have := pK q (by show q < K.length; omega)
      rw [this]; simp [List.getD_eq_getElem?_getD, hq]; rfl)
    pvv
  rw [hPl, hr, hT1u] at h2
  dsimp only
  refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_, by simp; omega, pf, pv, hx40, h2⟩
  · rw [BufL.bget_bset, ite_eq_right (by simp), BufL.bget_bset, ite_eq_left ⟨rfl, by simp; omega⟩]
    show u (i + 6 + d.body.ser.length) + u 1 = _
    rw [u_add, show i + 6 + d.body.ser.length + 1 = i + d.ser.length by simp [DefA.ser]; omega]
  · rw [BufL.bget_bset, ite_eq_right (by simp), BufL.bget_bset, ite_eq_right (by simp)]; exact p4
  · rw [BufL.bget_bset, ite_eq_left ⟨rfl, by simp; omega⟩]
    show u ps.length + u 1 = _
    rw [u_add]; simp only [List.length_append, List.length_singleton]



end OwnP

/- [OwnP30] the program loop `o39` and the stage `o41`: an accepted AST of WF defs is `LinearK`. -/
namespace OwnP
open C OwnSpec ParSpec

theorem o39_ok (w : Buf) : ∀ (ds : List DefA) (n : Nat) (x s f v a b c t : Buf) (ids : List Bool) (ps rs : List (List Nat)) (i : Nat),
    VInv x ids ps rs a b c t i → x.drop i = ds.flatMap DefA.ser → (∀ d ∈ ds, WFD d) → o39 n x s f v a b c t w = 1 →
    ∃ Ks, progI ids ps rs Ks ds = true ∧ ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2
  | _, 0, x, s, f, v, a, b, c, t, ids, ps, rs, i, _, _, _, h => by simp [o39] at h
  | [], n + 1, x, s, f, v, a, b, c, t, ids, ps, rs, i, hI, hx, _, _ => ⟨[], by simp [progI], by simp⟩
  | d :: ds, n + 1, x, s, f, v, a, b, c, t, ids, ps, rs, i, hI, hx, hw, h => by
    have hI' := hI
    obtain ⟨hl, -, h0, h1, -, -, -, -, hx40, -⟩ := hI'
    have hx' : x.drop i = d.ser ++ ds.flatMap DefA.ser := by rw [hx]; simp
    have hxl := drop_len hx' (by simp [DefA.ser])
    have hi : i < x.length := by simp [DefA.ser] at hxl; omega
    have x0 : bget x (u i) = 20 := by
      rw [show i = i + 0 from rfl, xw hx' (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]
    rw [o39] at h
    simp only [h0, h1, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false,
      bsize_u, u_lt' (show i < 2 ^ 64 by omega) (show x.length < 2 ^ 64 by omega), hi, ite_true, x0,
      show ((20 : UInt64) == 20) = true from rfl] at h
    generalize hO : o38 x s f v a b c t w = O at h
    have hok : bget O.2.2.2.1 1 ≠ 1 := by
      intro he; revert h; rcases n with _ | n
      · simp [o39]
      · rw [o39]; simp only [he, beq_self_eq_true, ite_true]; split
        · decide
        · rename_i hk; exact fun e => hk (beq_iff_eq.2 e)
    obtain ⟨K, R, hd, hK, hI2⟩ := o38_ok (rest := ds.flatMap DefA.ser) hI hx' (hw d (by simp)) (by rw [hO]; exact hok)
    rw [hO] at hI2
    obtain ⟨Ks, hp, hk⟩ := o39_ok w ds n x O.1 O.2.1 O.2.2.1 O.2.2.2.1 O.2.2.2.2.1 O.2.2.2.2.2.1 O.2.2.2.2.2.2 _ _ _ _ hI2
      (by rw [← List.drop_drop, hx', List.drop_left]) (fun d' hd' => hw d' (by simp [hd'])) h
    refine ⟨K :: Ks, ?_, ?_⟩
    · simp only [progI, hd]; exact hp
    · intro K' hK'; simp at hK'; rcases hK' with rfl | hK'
      · exact hK
      · exact hk K' hK'

theorem o40_16 : o40 64 bnew 16 = List.replicate 16 0 := by decide

theorem t0_len : (o40 8192 bnew 8192).length = 8192 := by
  obtain ⟨h1, h2, -⟩ := o40_ge 8192 bnew 8192 (by omega) (by simp [bnew]) (by simp [bnew])
  simp only [bnew, List.length_nil] at h1 h2
  show (o40 8192 [] (u 8192)).length = 8192; omega

/-- the runs `o47`: accepted (1) means that one run accepted; when the fuel is used up, the answer is 0 (refused) -/
theorem o47_run (x : Buf) : ∀ (n : Nat) (h : Buf), o47 n x h = 1 → ∃ w, bget (o48 x w) 0 = 1
  | 0, _, e => absurd e (by simp [o47])
  | n + 1, h, e => by
    rw [o47] at e
    split at e
    · exact ⟨h, e⟩
    · exact o47_run x n _ e

/-- **soundness of the ownership stage**: an AST of WF defs that `o41` accepts is linear, with slot kinds ≤ 2 -/
theorem o41_sound (p : List DefA) (hw : ∀ d ∈ p, WFD d) (hlen : (serialize p).length < 2 ^ 64)
    (h : o41 (serialize p) ≠ []) :
    ∃ Ks, progOk [] [] Ks p = true ∧ ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2 := by
  unfold o41 at h
  generalize hr : (if bget (serialize p) 0 == 2 then (if bsize (serialize p) < 1099511627776 then
    o47 1000 (serialize p) bnew else 0) else 0) = r at h
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge 0 1 with _ | _
    · by_cases e : r = 1
      · exact e
      · exact absurd (by simp only [beq_iff_eq, e, ite_false]; rfl) h
    · omega
  subst hr1
  have hx0 : bget (serialize p) 0 = 2 := by simp [serialize, bget]
  rw [hx0] at hr; simp only [beq_self_eq_true, ite_true] at hr
  have c40 : (bsize (serialize p) < (1099511627776 : UInt64)) = ((serialize p).length < 2 ^ 40) := by
    rw [bsize_u]; exact u_lt' (b := 1099511627776) hlen (by omega)
  have hsz : (serialize p).length < 2 ^ 40 := by
    rcases Nat.lt_or_ge (serialize p).length (2 ^ 40) with e | e
    · exact e
    · simp only [c40, show ¬ (serialize p).length < 2 ^ 40 by omega, ↓reduceIte] at hr; exact absurd hr (by decide)
  simp only [c40, hsz, ↓reduceIte] at hr
  obtain ⟨w, hr⟩ := o47_run _ _ _ hr
  rw [o48, show ∀ k : UInt64, bget (bpush bnew k) 0 = k from fun _ => rfl] at hr
  refine o39_ok w p _ _ _ _ _ _ _ _ _ [] [] [] 1 ?_ (by simp [serialize]) hw hr
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp, by simp [bnew], by simp [bnew], hsz, ⟨rfl, by rw [t0_len]; omega, by rw [t0_len]; simp,
    fun c hc => by simp at hc, rfl⟩⟩
  all_goals rw [o40_16]; decide

end OwnP
