import Nano.Main.Prelude

/-! DEPFREE M4 groundwork: bignum `Nat` in nano's subset (Testing/notes/DEPFREE_NATBIG.md).

Representation: little-endian 32-bit limbs, one per `UInt64` word of a `Buf`; NOT normalized (high zero limbs
allowed), so `beq`/`ble` compare values, not buffers. `val` decodes; `Lim` is limb validity.
Every op takes fuel and returns a flag: 1 = done, anything else = give-up (`U`). Partial refinement only:
"flag = 1 → decoded result = the `Nat` op of the decoded inputs".

All loops run low limb → high limb, so each proof step is LINEAR in `val (a.drop k)` (lemma `val_drop`). -/

set_option linter.unusedVariables false

-- nk:begin
def n50 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, a, b, o, i, c, m, d => (o, 0)
  | n + 1, a, b, o, i, c, m, d =>
    if i < m then
      let t := bget a (i + d) + bget b i + c;
      n50 n a b (bpush o (t &&& 4294967295)) (i + 1) (t >>> 32) m d
    else (bpush o c, 1)

def n51 (a b : Buf) : Buf × UInt64 :=
  n50 4294967296 a b bnew 0 0 (if bsize a < bsize b then bsize b else bsize a) 0

def n52 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, a, b, o, i, c, m => (o, 2)
  | n + 1, a, b, o, i, c, m =>
    if i < m then
      let t := bget a i + 4294967296 - bget b i - c;
      let u := t >>> 32;
      n52 n a b (bpush o (t &&& 4294967295)) (i + 1) (1 - u) m
    else (o, c)

def n53 (a b : Buf) : Buf × UInt64 :=
  let (o, c) := n52 4294967296 a b bnew 0 0 (if bsize a < bsize b then bsize b else bsize a);
  if c == 0 then (o, 1) else if c == 1 then (bnew, 1) else (bnew, 0)

def n54 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, a, b, i, r, m => 3
  | n + 1, a, b, i, r, m =>
    if i < m then
      let x := bget a i;
      let y := bget b i;
      n54 n a b (i + 1) (if x < y then 0 else if y < x then 2 else r) m
    else r

def n55 (a b : Buf) : UInt64 :=
  let r := n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a);
  if r == 1 then 1 else if r == 3 then 2 else 0

def n56 (a b : Buf) : UInt64 :=
  let r := n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a);
  if r == 2 then 0 else if r == 3 then 2 else 1

def n57 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → Buf × UInt64
  | 0, a, y, o, i, c => (o, 0)
  | n + 1, a, y, o, i, c =>
    if i < bsize a then
      let t := bget a i * y + c;
      n57 n a y (bpush o (t &&& 4294967295)) (i + 1) (t >>> 32)
    else (bpush o c, 1)

def n58 : Nat → Buf → Buf → UInt64 → Buf × UInt64
  | 0, a, b, j => (bnew, 0)
  | n + 1, a, b, j =>
    if j < bsize b then
      let y := bget b j;
      let (p, f) := n58 n a b (j + 1);
      let (q, g) := n57 4294967296 a y bnew 0 0;
      let h := bget q 0;
      let m := (if bsize q < bsize p then bsize p else bsize q);
      if f == 1 then (if g == 1 then n50 4294967296 q p (bpush bnew h) 0 0 m 1 else (bnew, 0)) else (bnew, 0)
    else (bnew, 1)

def n61 (q : Buf) (k : UInt64) : Buf × UInt64 :=
  n50 4294967296 q q bnew 0 k (bsize q) 0

def n63 (b : Buf) : Buf :=
  let (d, e) := n51 b b;
  if e == 1 then d else bnew

def n62 (b q r : Buf) (f : UInt64) : Buf × Buf × UInt64 :=
  if f == 1 then
    (let k := n56 b r;
    if k == 2 then (bnew, bnew, 0)
    else
      (let (s, g) := n53 r b;
      let (t, h) := n61 q k;
      if k == 1 then (if g == 1 then (if h == 1 then (t, s, 1) else (bnew, bnew, 0)) else (bnew, bnew, 0))
      else (if h == 1 then (t, r, 1) else (bnew, bnew, 0))))
  else (bnew, bnew, 0)

def n59 : Nat → Buf → Buf → UInt64 → Buf × Buf × UInt64
  | 0, a, b, l => (bnew, bnew, 0)
  | n + 1, a, b, l =>
    if l == 0 then (bnew, a, 1)
    else if l == 1 then
      (let d := n63 b;
      let j := n56 d a;
      let (q, w) := n59 n a d j;
      let (r, f) := w;
      n62 b q r f)
    else (bnew, bnew, 0)

def n65 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, a, b, o, i, m, t => (o, 0)
  | n + 1, a, b, o, i, m, t =>
    if i < m then
      let x := bget a i;
      let y := bget b i;
      n65 n a b (bpush o (if t == 0 then x &&& y else if t == 1 then x ||| y else (x ||| y) &&& (4294967295 - (x &&& y)))) (i + 1) m t
    else (o, 1)

def n66 (a b : Buf) (t : UInt64) : Buf × UInt64 :=
  n65 4294967296 a b bnew 0 (if bsize a < bsize b then bsize b else bsize a) t
-- nk:end

namespace Depfree.NatBig

/-- the `Nat` a limb buffer encodes -/
def val : Buf → Nat
  | [] => 0
  | x :: xs => x.toNat + 4294967296 * val xs

/-- limb validity -/
def Lim (b : Buf) : Prop := ∀ x ∈ b, x.toNat < 4294967296

/-- limb `k`, as `bget` reads it (0 past the end) -/
def L (a : Buf) (k : Nat) : Nat := (a.getD k 0).toNat

theorem val_drop (a : Buf) (k : Nat) : val (a.drop k) = L a k + 4294967296 * val (a.drop (k + 1)) := by
  induction a generalizing k with
  | nil => simp [val, L]
  | cons x xs ih =>
    cases k with
    | zero => simp [val, L]
    | succ k => simpa [L] using ih k

theorem val_drop_ge {a : Buf} {k : Nat} (h : a.length ≤ k) : val (a.drop k) = 0 := by
  simp [List.drop_eq_nil_of_le h, val]

theorem L_lt {a : Buf} (h : Lim a) (k : Nat) : L a k < 4294967296 := by
  unfold L
  rw [List.getD_eq_getElem?_getD]
  cases h' : a[k]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? h')

theorem bgetL (a : Buf) (i : UInt64) : (bget a i).toNat = L a i.toNat := rfl

theorem Lim_nil : Lim [] := by intro x hx; simp at hx

theorem Lim_cons {x : UInt64} {r : Buf} (hx : x.toNat < 4294967296) (hr : Lim r) : Lim (x :: r) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hr y hy

theorem bsz {a : Buf} (h : a.length < 2 ^ 64) : (bsize a).toNat = a.length := by
  simp [bsize, Nat.mod_eq_of_lt h]

/-- `max` of the two sizes, as the wrappers compute it -/
theorem mx {a b : Buf} (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64) :
    a.length ≤ (if bsize a < bsize b then bsize b else bsize a).toNat ∧
    b.length ≤ (if bsize a < bsize b then bsize b else bsize a).toNat ∧
    (if bsize a < bsize b then bsize b else bsize a).toNat ≤ max a.length b.length := by
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, bsz ha, bsz hb] at h <;> simp [bsz ha, bsz hb] <;> omega

theorem hB : (4294967296 : UInt64).toNat = 4294967296 := rfl
theorem toNat_lo (t : UInt64) : (t &&& 4294967295).toNat = t.toNat % 4294967296 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
theorem toNat_hi (t : UInt64) : (t >>> 32).toNat = t.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 32
theorem toNat_succ {i m : UInt64} (h : i.toNat < m.toNat) : (i + 1).toNat = i.toNat + 1 := by
  have := m.toNat_lt; rw [UInt64.toNat_add]; simp; omega

/-! ## add -/

theorem n50_ok (a b : Buf) (m d : UInt64) (ha : Lim a) (hb : Lim b) (hd : d.toNat ≤ 1)
    (hla : a.length ≤ m.toNat + d.toNat) (hlb : b.length ≤ m.toNat) :
    ∀ (n : Nat) (o : Buf) (i c : UInt64) (z : Buf), c.toNat ≤ 1 → n50 n a b o i c m d = (z, 1) →
      ∃ r, z = o ++ r ∧ val r = c.toNat + val (a.drop (i.toNat + d.toNat)) + val (b.drop i.toNat) ∧ Lim r ∧
        r.length = m.toNat - i.toNat + 1 := by
  intro n
  induction n with
  | zero => intro o i c z hc h; simp [n50] at h
  | succ n ih =>
    intro o i c z hc h
    simp only [n50] at h
    split at h
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hm := m.toNat_lt
      have hx := L_lt ha (i.toNat + d.toNat)
      have hy := L_lt hb i.toNat
      have hid : (i + d).toNat = i.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
      have hi1 := toNat_succ hlt
      have hT : (bget a (i + d) + bget b i + c).toNat = L a (i.toNat + d.toNat) + L b i.toNat + c.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_add, bgetL, bgetL, hid]; omega
      obtain ⟨r, rfl, hv, hl, hn⟩ := ih _ _ _ _ (by rw [toNat_hi, hT]; omega) h
      rw [hi1, toNat_hi, hT] at hv
      rw [hi1] at hn
      have e : i.toNat + 1 + d.toNat = i.toNat + d.toNat + 1 := by omega
      rw [e] at hv
      refine ⟨((bget a (i + d) + bget b i + c) &&& 4294967295) :: r, by simp [bpush], ?_,
        Lim_cons (by rw [toNat_lo]; omega) hl, by simp; omega⟩
      rw [val_drop a, val_drop b]
      simp only [val]
      rw [hv, toNat_lo, hT]; omega
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [Prod.mk.injEq, and_true] at h
      subst h
      refine ⟨[c], rfl, ?_, Lim_cons (by omega) Lim_nil, by simp; omega⟩
      rw [val_drop_ge (by omega), val_drop_ge (by omega)]; simp [val]

/-- add: any non-give-up answer decodes to the sum, and is limb-valid -/
theorem add_ok {a b z : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n51 a b = (z, 1)) : val z = val a + val b ∧ Lim z ∧ z.length ≤ max a.length b.length + 1 := by
  obtain ⟨m1, m2, m3⟩ := mx sa sb
  obtain ⟨r, hz, hv, hl, hn⟩ :=
    n50_ok a b _ 0 ha hb (by decide) (Nat.le_trans m1 (Nat.le_add_right _ _)) m2 _ bnew 0 0 z (by decide) h
  have hz : z = r := hz
  subst hz
  have e0 : (0 : UInt64).toNat = 0 := rfl
  rw [e0] at hv hn
  simp only [Nat.zero_add, List.drop_zero] at hv
  exact ⟨hv, hl, by omega⟩

/-! ## sub (truncated) -/

theorem n52_ok (a b : Buf) (m : UInt64) (ha : Lim a) (hb : Lim b) (hla : a.length ≤ m.toNat) (hlb : b.length ≤ m.toNat) :
    ∀ (n : Nat) (o : Buf) (i c : UInt64) (z : Buf) (c' : UInt64), c.toNat ≤ 1 → n52 n a b o i c m = (z, c') → c' ≠ 2 →
      ∃ r, z = o ++ r ∧ Lim r ∧
        (c' = 0 → val r + c.toNat + val (b.drop i.toNat) = val (a.drop i.toNat)) ∧
        (c' = 1 → val (a.drop i.toNat) < c.toNat + val (b.drop i.toNat)) ∧ r.length = m.toNat - i.toNat := by
  intro n
  induction n with
  | zero => intro o i c z c' hc h hne; simp [n52] at h; exact absurd h.2.symm hne
  | succ n ih =>
    intro o i c z c' hc h hne
    simp only [n52] at h
    split at h
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hx := L_lt ha i.toNat
      have hy := L_lt hb i.toNat
      have hi1 := toNat_succ hlt
      have hT : (bget a i + 4294967296 - bget b i - c).toNat = L a i.toNat + 4294967296 - L b i.toNat - c.toNat := by
        rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_add, bgetL, bgetL, hB]; omega
      have hC : ((1 : UInt64) - ((bget a i + 4294967296 - bget b i - c) >>> 32)).toNat =
          1 - (L a i.toNat + 4294967296 - L b i.toNat - c.toNat) / 4294967296 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub, toNat_hi, hT, h1]; omega
      obtain ⟨r, rfl, hl, h0, h1, hn⟩ := ih _ _ _ _ _ (by rw [hC]; omega) h hne
      rw [hi1, hC] at h0 h1
      rw [hi1] at hn
      refine ⟨((bget a i + 4294967296 - bget b i - c) &&& 4294967295) :: r, by simp [bpush],
        Lim_cons (by rw [toNat_lo]; omega) hl, ?_, ?_, by simp; omega⟩
      · intro e0
        have := h0 e0
        rw [val_drop a, val_drop b]
        simp only [val]
        rw [toNat_lo, hT]; omega
      · intro e1
        have := h1 e1
        rw [val_drop a, val_drop b]; omega
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], by simp, Lim_nil, ?_, ?_, by simp; omega⟩
      · intro e0; rw [val_drop_ge (by omega), val_drop_ge (by omega), e0]; rfl
      · intro e1; rw [val_drop_ge (by omega), val_drop_ge (by omega), e1]; decide

/-- sub: any non-give-up answer decodes to the truncated difference -/
theorem sub_ok {a b z : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n53 a b = (z, 1)) : val z = val a - val b ∧ Lim z ∧ z.length ≤ max a.length b.length := by
  obtain ⟨m1, m2, m3⟩ := mx sa sb
  simp only [n53] at h
  generalize hq : n52 4294967296 a b bnew 0 0 _ = q at h
  obtain ⟨o, c'⟩ := q
  dsimp only at h
  have e0 : (0 : UInt64).toNat = 0 := rfl
  by_cases c0 : c' = 0
  · subst c0
    obtain ⟨r, hz, hl, h0, h1, hn⟩ := n52_ok a b _ ha hb m1 m2 _ bnew 0 0 o 0 (by decide) hq (by decide)
    have hz : o = r := hz
    subst hz
    have := h0 rfl
    rw [e0] at this
    simp only [List.drop_zero] at this
    simp at h; subst h
    rw [e0] at hn
    exact ⟨by omega, hl, by omega⟩
  · by_cases c1 : c' = 1
    · subst c1
      obtain ⟨r, hz, hl, h0, h1, hn⟩ := n52_ok a b _ ha hb m1 m2 _ bnew 0 0 o 1 (by decide) hq (by decide)
      have hz : o = r := hz
      subst hz
      have := h1 rfl
      rw [e0] at this
      simp only [List.drop_zero] at this
      simp at h; subst h
      exact ⟨by show (0 : Nat) = _; omega, Lim_nil, by simp [bnew]⟩
    · simp [c0, c1] at h

/-! ## compare -/

/-- three-way compare: 0 `<`, 2 `>`, `r` on equality -/
def cmp3 (u v : Nat) (r : UInt64) : UInt64 := if u < v then 0 else if v < u then 2 else r

theorem n54_ok (a b : Buf) (m : UInt64) (ha : Lim a) (hb : Lim b) (hla : a.length ≤ m.toNat) (hlb : b.length ≤ m.toNat) :
    ∀ (n : Nat) (i r : UInt64), n54 n a b i r m ≠ 3 →
      n54 n a b i r m = cmp3 (val (a.drop i.toNat)) (val (b.drop i.toNat)) r := by
  intro n
  induction n with
  | zero => intro i r h; simp [n54] at h
  | succ n ih =>
    intro i r h
    by_cases hlt : i < m
    · simp only [n54, hlt, ite_true] at h ⊢
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hx := L_lt ha i.toNat
      have hy := L_lt hb i.toNat
      rw [ih _ _ h, toNat_succ hlt, val_drop a i.toNat, val_drop b i.toNat]
      simp only [cmp3, UInt64.lt_iff_toNat_lt, bgetL]
      repeat' split
      all_goals first | rfl | omega
    · simp only [n54, hlt, ite_false]
      rw [UInt64.lt_iff_toNat_lt] at hlt
      rw [val_drop_ge (by omega), val_drop_ge (by omega)]; simp [cmp3]

theorem cmp_ok {a b : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a) ≠ 3) :
    n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a) = cmp3 (val a) (val b) 1 := by
  obtain ⟨m1, m2, m3⟩ := mx sa sb
  exact n54_ok a b _ ha hb m1 m2 _ 0 1 h

/-- beq: 1 = equal, 0 = different, 2 = give-up -/
theorem beq_ok {a b : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n55 a b ≠ 2) : n55 a b = if val a = val b then 1 else 0 := by
  simp only [n55] at h ⊢
  by_cases h3 : n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a) = 3
  · rw [h3] at h; exact absurd rfl h
  · rw [cmp_ok ha hb sa sb h3]; unfold cmp3
    repeat' split
    all_goals first | rfl | omega | (exfalso; simp_all; done) | (simp_all; omega)

/-- ble: 1 = `≤`, 0 = `>`, 2 = give-up -/
theorem ble_ok {a b : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n56 a b ≠ 2) : n56 a b = if val a ≤ val b then 1 else 0 := by
  simp only [n56] at h ⊢
  by_cases h3 : n54 4294967296 a b 0 1 (if bsize a < bsize b then bsize b else bsize a) = 3
  · rw [h3] at h; exact absurd rfl h
  · rw [cmp_ok ha hb sa sb h3]; unfold cmp3
    repeat' split
    all_goals first | rfl | omega | (exfalso; simp_all; done) | (simp_all; omega)

end Depfree.NatBig
