/- Nano/SelfHost/Bridge/EraseWord: the small functions of the eraser (Nano/Ownership/Erase) on the words of a tree: `w1`, `w2` read a node's header, `w3` skips
nodes and gives 0 for words that are no tree, `w11` is `fst`, `w28` compares, `w0` and `w27` write the table. -/
import Nano.Ownership.Erase
import Nano.Ownership.OwnPProg
import Nano.Parser.NumBase
import Nano.SelfHost.Bridge.EraseTree
namespace NanoMain
open C ParSpec OwnP
open NumP (kids hdr ser_hdr serL_append hdr_pos ser_len_kids kid_len)
open Templates (SerAt SerAt.app SerAt.cons)

theorem toU' (n : Nat) : n.toUInt64 = u n := rfl
theorem ofU (n : Nat) : UInt64.ofNat n = u n := rfl
theorem u_to (x : UInt64) : u x.toNat = x := UInt64.ofNat_toNat

/-- the numbers of the node's header fit, and a prim has its operands -/
def Hd : Nd → Prop
  | .loc s w => s < 2 ^ 64 ∧ w < 2 ^ 64
  | .bin op _ _ => op < 2 ^ 64
  | .ite c _ _ _ _ => c < 2 ^ 64
  | .letE s w _ _ => s < 2 ^ 20 ∧ w < 2 ^ 20
  | .pair cs => cs.length < 2 ^ 32
  | .call i as => i < 2 ^ 64 ∧ as.length < 2 ^ 32
  | .prim p as => p < 2 ^ 64 ∧ as.length = (o11 (u p)).toNat
  | _ => True
/-- the same for every node of the tree -/
inductive WA : Nd → Prop
  | mk {e} : Hd e → (∀ c ∈ kids e, WA c) → WA e
theorem WA.hd {e : Nd} (h : WA e) : Hd e := by cases h; assumption
theorem WA.kid {e : Nd} (h : WA e) : ∀ c ∈ kids e, WA c := by cases h; assumption

theorem or_lt {a b : UInt64} : (a ||| b) < 1048576 ↔ a.toNat < 2 ^ 20 ∧ b.toNat < 2 ^ 20 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_or]
  constructor
  · intro h; have h : a.toNat ||| b.toNat < 2 ^ 20 := h
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · exact fun h => Nat.or_lt_two_pow h.1 h.2

theorem o11_lt (p : UInt64) : (o11 p).toNat < 4 := by
  unfold o11; repeat' split
  all_goals decide
theorem kids_lt {e : Nd} (h : Hd e) : (kids e).length < 2 ^ 32 := by
  cases e <;> simp [kids, Hd] at * <;> try omega
  have := o11_lt (u ‹Nat›); omega

theorem sa_get {z : Buf} {y : Nat} {l : List UInt64} (h : SerAt z y l) {j : Nat} (hj : j < l.length) (hb : y + j < 2 ^ 64) : bget z (u (y + j)) = l.getD j 0 := by
  rw [bget_u z hb]; exact h j hj

/-- the header at a node -/
theorem hdr_at {z : Buf} {y : Nat} {e : Nd} (h : SerAt z y (hdr e)) (he : Hd e) (hb : y + 3 < 2 ^ 64) :
    w1 z (u y) = u (kids e).length ∧ w2 z (u y) = u (hdr e).length := by
  have g0 : bget z (u y) = (hdr e).getD 0 0 := sa_get h (hdr_pos e) (by omega)
  have g1 : 1 < (hdr e).length → bget z (u y + 1) = (hdr e).getD 1 0 := fun hl => by rw [lit 1, u_add]; exact sa_get h hl (by omega)
  have g2 : 2 < (hdr e).length → bget z (u y + 2) = (hdr e).getD 2 0 := fun hl => by rw [lit 2, u_add]; exact sa_get h hl (by omega)
  by_cases hl : ∃ s w v bd, e = .letE s w v bd
  · obtain ⟨s, w, v, bd, rfl⟩ := hl
    have h0 : bget z (u y) = 5 := g0
    have h1 : bget z (u y + 1) = u s := g1 (by simp [hdr])
    have h2 : bget z (u y + 2) = u w := g2 (by simp [hdr])
    have hc : (u s ||| u w) < 1048576 := or_lt.2 (by rw [u_toNat (Nat.lt_trans he.1 (by decide)), u_toNat (Nat.lt_trans he.2 (by decide))]; exact he)
    simp only [w1, w2, h0, h1, h2, hc]; exact ⟨rfl, rfl⟩
  cases e <;> simp only [hdr, List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ, Hd] at g0 g1 g2 he <;>
    simp only [w1, w2, g0, kids, hdr, List.length_cons, List.length_nil] <;>
    first
      | exact ⟨rfl, rfl⟩
      | (rw [g1 (by omega)]; exact ⟨rfl, rfl⟩)
      | (rw [g2 (by omega)]; exact ⟨rfl, rfl⟩)
      | exact absurd ⟨_, _, _, _, rfl⟩ hl
      | (rw [g1 (by omega)]; refine ⟨?_, rfl⟩; rw [he.2, u_to]; rfl)
theorem hdr_le (e : Nd) : (hdr e).length ≤ 3 := by cases e <;> simp [hdr]

theorem serL_pos : ∀ l : List Nd, l.length ≤ (serL l).length
  | [] => by simp [serL]
  | e :: l => by have := serL_pos l; have := ser_len_kids e; simp [serL]; omega

/-- a node's words are its header and its kids -/
theorem at_node {z : Buf} {y : Nat} {e : Nd} {l : List Nd} (h : SerAt z y (serL (e :: l))) :
    SerAt z y (hdr e) ∧ SerAt z (y + (hdr e).length) (serL (kids e ++ l)) := by
  simp only [serL, ser_hdr e, List.append_assoc] at h
  have a := h.app; rw [serL_append]; exact a

theorem tag_ok {z : Buf} {y : Nat} {e : Nd} (h : SerAt z y (hdr e)) (he : Hd e) (hb : y + 3 < 2 ^ 64) :
    (if bget z (u y) = 7 then 11 else if w1 z (u y) < 4294967296 then bget z (u y) - 1 else 11) < (11 : UInt64) := by
  have g0 : bget z (u y) = (hdr e).getD 0 0 := sa_get h (hdr_pos e) (by omega)
  have k := kids_lt he
  rw [(hdr_at h he hb).1, ite_eq_left (show u (kids e).length < 4294967296 by rw [lit 4294967296, u_lt (by omega) (by omega)]; omega), g0]
  cases e <;> simp [hdr] <;> decide

/-- `w3` skips a list of nodes -/
theorem w3_run {z : Buf} : ∀ (m : Nat) (l : List Nd) (y : Nat), SerAt z y (serL l) → (∀ c ∈ l, WA c) → (serL l).length < m → y + (serL l).length < 2 ^ 40 →
    w3 m z (u y) (u l.length) = u (y + (serL l).length)
  | 0, _, _, _, _, hm, _ => by omega
  | m + 1, [], y, _, _, _, _ => by
    simp only [w3, List.length_nil]; rw [ite_eq_left (show (u 0 == 0) = true from rfl)]; simp [serL]
  | m + 1, e :: l, y, h, hw, hm, hb => by
    obtain ⟨h1, h2⟩ := at_node h
    have he := (hw e (by simp)).hd
    have k := kids_lt he; have pl := serL_pos (e :: l); have hp := hdr_pos e; have h3 := hdr_le e
    simp only [List.length_cons] at pl
    have hx := hdr_at h1 he (by omega)
    have tl : (serL (e :: l)).length = (hdr e).length + (serL (kids e ++ l)).length := by
      simp only [serL, ser_hdr e, serL_append, List.length_append]; omega
    have ih := w3_run m (kids e ++ l) (y + (hdr e).length) h2
      (fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact (hw e (by simp)).kid c hc; exact hw c (by simp [hc])) (by omega) (by omega)
    have t := tag_ok h1 he (by omega)
    simp only [w3, beq_iff_eq]
    rw [ite_eq_right (by rw [lit 0, u_inj (by simp; omega) (by omega)]; simp), ite_eq_left t, hx.1, hx.2, lit 1, List.length_cons, u_sub (by omega) (by omega),
      u_add, u_add, show l.length + 1 - 1 + (kids e).length = (kids e ++ l).length by simp; omega, ih, tl]
    congr 1; omega

/-- words with a node's header, and its kids behind it, are a node -/
theorem mk_node {z : Buf} {y : Nat} (hy : y + 3 < 2 ^ 64) {ks : List Nd} (hk : u ks.length = w1 z (u y)) (hkl : ks.length < 2 ^ 32)
    (ht : (if bget z (u y) = 7 then 11 else if w1 z (u y) < 4294967296 then bget z (u y) - 1 else 11) < (11 : UInt64)) :
    ∃ e, kids e = ks ∧ Hd e ∧ SerAt z y (hdr e) := by
  have kl : ∀ n, n < 2 ^ 32 → w1 z (u y) = u n → ks.length = n := fun n hn e => (u_inj (by omega) (by omega)).1 (hk.trans e)
  have r : ∀ l : List UInt64, l.length ≤ 3 → (∀ j, j < l.length → bget z (u (y + j)) = l.getD j 0) → SerAt z y l := fun l hl h j hj => by
    have := h j hj; rwa [bget_u z (by omega)] at this
  have g1 : u y + 1 = u (y + 1) := by rw [lit 1, u_add]
  have g2 : u y + 2 = u (y + 2) := by rw [lit 2, u_add]
  have s2 : ∀ a c : UInt64, bget z (u y) = a → bget z (u (y + 1)) = c → SerAt z y [a, c] := fun a c h1 h2 => r _ (by simp) fun j hj => by
    simp at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simpa
  have s3 : ∀ a c d : UInt64, bget z (u y) = a → bget z (u (y + 1)) = c → bget z (u (y + 2)) = d → SerAt z y [a, c, d] := fun a c d h1 h2 h3 => r _ (by simp) fun j hj => by
    simp at hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simpa
  have s1 : ∀ a : UInt64, bget z (u y) = a → SerAt z y [a] := fun a h1 => r _ (by simp) fun j hj => by
    simp at hj; subst hj; simpa
  have tt := fun x : UInt64 => x.toNat_lt
  have c0 : bget z (u y) = 1 ∨ bget z (u y) = 2 ∨ bget z (u y) = 3 ∨ bget z (u y) = 4 ∨ bget z (u y) = 5 ∨ bget z (u y) = 6 ∨ bget z (u y) = 8 ∨ bget z (u y) = 9 ∨
      bget z (u y) = 10 ∨ bget z (u y) = 11 := by
    split at ht
    · exact absurd ht (by decide)
    · rename_i h7
      split at ht
      · generalize bget z (u y) = c at ht h7
        have : c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 3 ∨ c.toNat = 4 ∨ c.toNat = 5 ∨ c.toNat = 6 ∨ c.toNat = 8 ∨ c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 11 := by
          have h1 : (c - 1).toNat < 11 := UInt64.lt_iff_toNat_lt.1 ht
          rw [UInt64.toNat_sub] at h1
          have h2 : c.toNat ≠ 7 := fun e => h7 (UInt64.toNat_inj.1 e)
          have h3 := c.toNat_lt
          simp at h1; omega
        simp only [← UInt64.toNat_inj]; exact this
      · exact absurd ht (by decide)
  have w : ∀ c, bget z (u y) = c → w1 z (u y) = (if c < 3 then 0 else if c == 4 then 4 else if c == 6 then bget z (u (y + 1)) else if c == 8 then bget z (u (y + 2))
      else if c == 9 then o11 (bget z (u (y + 1))) else if c == 11 then 1
      else if c == 5 then (if (bget z (u (y + 1)) ||| bget z (u (y + 2))) < 1048576 then 2 else 4294967296) else 2) := fun c hc => by simp only [w1, hc, g1, g2]
  rcases c0 with h | h | h | h | h | h | h | h | h | h <;> have w := w _ h
  · have := kl 0 (by omega) w; obtain rfl := List.length_eq_zero_iff.1 this
    exact ⟨.const (bget z (u (y + 1))), rfl, trivial, s2 _ _ h rfl⟩
  · have := kl 0 (by omega) w; obtain rfl := List.length_eq_zero_iff.1 this
    exact ⟨.loc (bget z (u (y + 1))).toNat (bget z (u (y + 2))).toNat, rfl, ⟨tt _, tt _⟩, s3 _ _ _ h (u_to _).symm (u_to _).symm⟩
  · have := kl 2 (by omega) w
    match ks, this with
    | [a, c], _ => exact ⟨.bin (bget z (u (y + 1))).toNat a c, rfl, tt _, s2 _ _ h (u_to _).symm⟩
  · have := kl 4 (by omega) w
    match ks, this with
    | [a, c, t, e], _ => exact ⟨.ite (bget z (u (y + 1))).toNat a c t e, rfl, tt _, s2 _ _ h (u_to _).symm⟩
  · have w : w1 z (u y) = if (bget z (u (y + 1)) ||| bget z (u (y + 2))) < 1048576 then 2 else 4294967296 := w
    have hb : (bget z (u (y + 1)) ||| bget z (u (y + 2))) < 1048576 := Decidable.byContradiction fun hb => by
      rw [ite_eq_right hb, ← hk] at w; exact absurd ((u_inj (by omega) (by omega)).1 (w.trans (lit 4294967296))) (by omega)
    rw [ite_eq_left hb] at w
    have := kl 2 (by omega) w
    match ks, this with
    | [a, c], _ => exact ⟨.letE (bget z (u (y + 1))).toNat (bget z (u (y + 2))).toNat a c, rfl, or_lt.1 hb, s3 _ _ _ h (u_to _).symm (u_to _).symm⟩
  · exact ⟨.pair ks, rfl, hkl, s2 _ _ h (by rw [hk, w]; rfl)⟩
  · exact ⟨.call (bget z (u (y + 1))).toNat ks, rfl, ⟨tt _, hkl⟩, s3 _ _ _ h (u_to _).symm (by rw [hk, w]; rfl)⟩
  · refine ⟨.prim (bget z (u (y + 1))).toNat ks, rfl, ⟨tt _, ?_⟩, s2 _ _ h (u_to _).symm⟩
    rw [u_to]; have w' : w1 z (u y) = o11 (bget z (u (y + 1))) := w
    rw [← w', ← hk, u_toNat (by omega)]
  · have := kl 2 (by omega) w
    match ks, this with
    | [a, c], _ => exact ⟨.loop a c, rfl, trivial, s1 _ h⟩
  · have := kl 1 (by omega) w
    match ks, this with
    | [a], _ => exact ⟨.cont a, rfl, trivial, s1 _ h⟩

/-- **where `w3` does not give 0 the words are trees** -/
theorem w3_parse {z : Buf} : ∀ (m n y : Nat), w3 m z (u y) (u n) ≠ 0 → y + 3 * m < 2 ^ 62 → n + 2 ^ 32 * m < 2 ^ 62 →
    ∃ l : List Nd, l.length = n ∧ (∀ c ∈ l, WA c) ∧ SerAt z y (serL l) ∧ (serL l).length ≤ 3 * m
  | 0, _, _, h, _, _ => (h rfl).elim
  | m + 1, n, y, h, h1, h2 => by
    by_cases hn : n = 0
    · subst hn; exact ⟨[], rfl, fun _ h => (by cases h), fun j hj => (by simp [serL] at hj), (by simp [serL])⟩
    · simp only [w3, beq_iff_eq] at h
      rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; exact hn)] at h
      by_cases ht : (if bget z (u y) = 7 then 11 else if w1 z (u y) < 4294967296 then bget z (u y) - 1 else 11) < (11 : UInt64)
      · rw [ite_eq_left ht] at h
        have k32 : (w1 z (u y)).toNat < 2 ^ 32 := by
          by_cases c1 : bget z (u y) = 7
          · rw [ite_eq_left c1] at ht; exact absurd ht (by decide)
          · by_cases c2 : w1 z (u y) < 4294967296
            · exact UInt64.lt_iff_toNat_lt.1 c2
            · rw [ite_eq_right c1, ite_eq_right c2] at ht; exact absurd ht (by decide)
        generalize hk : (w1 z (u y)).toNat = k at k32
        have hk' : w1 z (u y) = u k := by rw [← hk, u_to]
        have w2e : w2 z (u y) = u (w2 z (u y)).toNat := (u_to _).symm
        have w23 : (w2 z (u y)).toNat ≤ 3 := by simp only [w2]; repeat' split
                                                all_goals decide
        rw [w2e, hk', lit 1, u_sub (by omega) (by omega), u_add, u_add] at h
        obtain ⟨l, l1, l2, l3, l4⟩ := w3_parse m (n - 1 + k) _ h (by omega) (by omega)
        obtain ⟨e, e1, e2, e3⟩ := mk_node (z := z) (y := y) (by omega) (ks := l.take k) (by rw [hk']; congr 1; simp; omega) (by simp; omega) ht
        have e4 := (hdr_at e3 e2 (by omega)).2
        have e5 : (w2 z (u y)).toNat = (hdr e).length := by rw [e4, u_toNat]; have := hdr_le e; omega
        rw [e5] at l3
        have sp : serL l = serL (kids e) ++ serL (l.drop k) := by rw [e1, ← serL_append, List.take_append_drop]
        rw [sp] at l3 l4
        refine ⟨e :: l.drop k, by simp; omega, fun c hc => ?_, ?_, ?_⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨e2, fun c hc => l2 c (List.mem_of_mem_take (e1 ▸ hc))⟩
          · exact l2 c (List.mem_of_mem_drop hc)
        · simp only [serL, ser_hdr e, List.append_assoc]
          intro j hj
          by_cases hj1 : j < (hdr e).length
          · rw [e3 j hj1]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
          · have := l3 (j - (hdr e).length) (by simp at hj ⊢; omega)
            rw [show y + (hdr e).length + (j - (hdr e).length) = y + j by omega] at this
            rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj1)]
        · have := hdr_le e; simp only [serL, ser_hdr e, List.length_append] at l4 ⊢; omega
      · rw [ite_eq_right ht] at h; exact absurd rfl h

theorem w28_eq {x z : Buf} {i y : Nat} : ∀ (m k : Nat), i + k < 2 ^ 63 → y + k < 2 ^ 63 → w28 m x z (u i) (u y) (u k) = 1 → ∀ j, j < k → x.getD (i + j) 0 = z.getD (y + j) 0
  | 0, _, _, _, h => by simp [w28] at h
  | m + 1, 0, _, _, _ => fun _ h => by omega
  | m + 1, k + 1, h1, h2, h => by
    simp only [w28, beq_iff_eq] at h
    rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; omega)] at h
    split at h
    · rename_i e
      rw [lit 1, u_add, u_add, u_sub (by omega) (by omega), u_sub (by omega) (by omega), bget_u _ (by omega), bget_u _ (by omega)] at e
      rw [lit 1, u_sub (by omega) (by omega)] at h
      intro j hj
      by_cases hc : j = k
      · subst hc; exact e
      · exact w28_eq m k (by omega) (by omega) h j (by omega)
    · exact absurd h (by decide)

/-! ## `w11` is `fst` -/
theorem fstL_append {q b : Nat} : ∀ (l r : List Nd) (y : Nat), fstL q b (l ++ r) y = if fstL q b l y = 0 then fstL q b r (y + (serL l).length) else fstL q b l y
  | [], r, y => by simp [fstL, serL]
  | e :: l, r, y => by
    simp only [List.cons_append, fstL, fstL_append l r, serL, List.length_append]
    by_cases h : fst q b e y = 0
    · simp only [h, ite_true, Nat.add_assoc]
    · simp only [h, ite_false]

theorem ser_two (v : Nd) (hv : Hd v) : ∃ a c r, v.ser = a :: c :: r ∧ ((a ^^^ 9 ||| c ^^^ 10) = 0 ↔ isF v = true) := by
  have no : ∀ (a c : UInt64), (a ^^^ 9) ≠ 0 → ¬ (a ^^^ 9 ||| c ^^^ 10) = 0 := fun a c h e => h (UInt64.or_eq_zero_iff.1 e).1
  have p1 : ∀ e : Nd, ∃ c r, e.ser = c :: r := fun e => by
    have := ser_len_kids e
    match h : e.ser with
    | [] => rw [h] at this; simp at this
    | c :: r => exact ⟨c, r, rfl⟩
  cases v with
  | const x => exact ⟨1, x, [], rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | loc s w => exact ⟨2, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | bin op a c => exact ⟨3, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | ite => exact ⟨4, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | letE => exact ⟨5, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | pair => exact ⟨6, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | call => exact ⟨8, _, _, rfl, by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | prim p as =>
    refine ⟨9, _, _, rfl, ?_⟩
    simp only [isF, beq_iff_eq, toU']
    constructor
    · intro h
      have h1 := UInt64.xor_eq_zero_iff.1 (UInt64.or_eq_zero_iff.1 h).2
      exact (u_inj hv.1 (by omega)).1 h1
    · rintro rfl; decide
  | loop a c =>
    obtain ⟨x, r, h⟩ := p1 a
    exact ⟨10, x, r ++ c.ser, by simp [Nd.ser, h], by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩
  | cont a =>
    obtain ⟨x, r, h⟩ := p1 a
    exact ⟨11, x, r, by simp [Nd.ser, h], by simp only [isF, Bool.false_eq_true, iff_false]; exact no _ _ (by decide)⟩

/-- the let node's value is a `free`, as the words say it -/
theorem w32_eq {z : Buf} {y s w : Nat} {v bd : Nd} (h : SerAt z y (Nd.letE s w v bd).ser) (hv : Hd v) (hb : y + 10 < 2 ^ 64) : w32 z (u y) = 0 ↔ isF v = true := by
  obtain ⟨a, c, r, e, hf⟩ := ser_two v hv
  have h3 : bget z (u (y + 3)) = a := by rw [sa_get h (by simp [Nd.ser, e]) (by omega)]; simp [Nd.ser, e]
  have h4 : bget z (u (y + 4)) = c := by rw [sa_get h (by simp [Nd.ser, e]) (by omega)]; simp [Nd.ser, e]
  simp only [w32]
  rw [show u y + 3 = u (y + 3) by rw [lit 3, u_add], show u y + 4 = u (y + 4) by rw [lit 4, u_add], h3, h4]; exact hf

/-- `fst` of a node from its kids, except where it does not go down -/
theorem fst_kids {q b : Nat} {e : Nd} (y : Nat) (h1 : ∀ c a d t f, e ≠ .ite c a d t f) (h2 : ∀ w, e ≠ .loc q w)
    (h3 : ∀ s w v bd, e = .letE s w v bd → b ≤ s ∧ isF v = false) : fst q b e y = fstL q b (kids e) (y + (hdr e).length) := by
  have z1 : ∀ n : Nat, (if n = 0 then 0 else n) = n := fun n => by split <;> omega
  cases e with
  | const => rfl
  | loc s w => simp only [fst, kids, fstL]; rw [ite_eq_right (fun h : s = q => h2 w (by rw [h]))]
  | ite => exact absurd rfl (h1 _ _ _ _ _)
  | letE s w v bd =>
    obtain ⟨a, c⟩ := h3 _ _ _ _ rfl
    simp only [fst, kids, hdr, fstL, List.length_cons, List.length_nil, z1, c]
    rw [ite_eq_right (by omega)]; simp
  | bin => simp only [fst, kids, hdr, fstL, List.length_cons, List.length_nil, z1]
  | loop => simp only [fst, kids, hdr, fstL, List.length_cons, List.length_nil, z1]
  | cont => simp only [fst, kids, hdr, fstL, List.length_cons, List.length_nil, z1]
  | pair => simp only [fst, kids, hdr, List.length_cons, List.length_nil]
  | call => simp only [fst, kids, hdr, List.length_cons, List.length_nil]
  | prim => simp only [fst, kids, hdr, List.length_cons, List.length_nil]

theorem w3_one {z : Buf} {y : Nat} {e : Nd} (h : SerAt z y e.ser) (hw : WA e) (hb : y + e.ser.length < 2 ^ 40) (hf : e.ser.length < 67108864) :
    w3 67108864 z (u y) 1 = u (y + e.ser.length) := by
  have := w3_run (z := z) 67108864 [e] y (by simpa [serL] using h) (by simpa using hw) (by simpa [serL] using hf) (by simpa [serL] using hb)
  simp only [serL, List.append_nil, List.length_singleton] at this; exact this

theorem k0_ne : ¬ k0 = 1 := by decide

theorem w11_run {z : Buf} {q b : Nat} (hq : q < 2 ^ 64) (hb0 : b < 2 ^ 64) : ∀ (m : Nat) (l : List Nd) (y : Nat), SerAt z y (serL l) → (∀ c ∈ l, WA c) → 0 < y →
    (serL l).length < m → (serL l).length < 67108864 → y + (serL l).length < 2 ^ 40 → w11 m z (u y) (u l.length) (u q) (u b) = u (fstL q b l y)
  | 0, _, _, _, _, _, hm, _, _ => by omega
  | m + 1, [], y, _, _, _, _, _, _ => by simp only [w11, List.length_nil]; rw [ite_eq_left (show (u 0 == 0) = true from rfl)]; rfl
  | m + 1, e :: l, y, h, hw, hy, hm, hf, hb => by
    obtain ⟨h1, h2⟩ := at_node h
    have hwe := hw e (by simp)
    have he := hwe.hd
    have k := kids_lt he; have pl := serL_pos (e :: l); have hp := hdr_pos e; have h3 := hdr_le e
    simp only [List.length_cons] at pl
    have hx := hdr_at h1 he (by omega)
    have tl : (serL (e :: l)).length = e.ser.length + (serL l).length := by simp [serL]
    have te : e.ser.length = (hdr e).length + (serL (kids e)).length := by rw [ser_hdr e, List.length_append]
    have hs : SerAt z y e.ser ∧ SerAt z (y + e.ser.length) (serL l) := by simp only [serL] at h; exact h.app
    have g0 : bget z (u y) = (hdr e).getD 0 0 := sa_get h1 (hdr_pos e) (by omega)
    have g1 : 1 < (hdr e).length → bget z (u y + 1) = (hdr e).getD 1 0 := fun hl => by rw [lit 1, u_add]; exact sa_get h1 hl (by omega)
    have n0 : ¬ u (e :: l).length = 0 := by rw [lit 0, u_inj (by simp; omega) (by omega)]; simp
    have n1 : u (e :: l).length - 1 = u l.length := by rw [lit 1, u_sub (by simp) (by simp; omega)]; simp
    have skip : fst q b e y = 0 → w11 m z (w3 67108864 z (u y) 1) (u (e :: l).length - 1) (u q) (u b) = u (fstL q b (e :: l) y) := fun h0 => by
      rw [n1, w3_one hs.1 hwe (by omega) (by omega), w11_run hq hb0 m l _ hs.2 (fun c hc => hw c (by simp [hc])) (by omega) (by omega) (by omega) (by omega)]
      simp only [fstL, h0, ite_true]
    have go : fst q b e y = fstL q b (kids e) (y + (hdr e).length) →
        w11 m z (u y + w2 z (u y)) (u (e :: l).length - 1 + w1 z (u y)) (u q) (u b) = u (fstL q b (e :: l) y) := fun h0 => by
      rw [n1, hx.1, hx.2, u_add, u_add, show l.length + (kids e).length = (kids e ++ l).length by simp; omega,
        w11_run hq hb0 m (kids e ++ l) _ h2 (fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact hwe.kid c hc; exact hw c (by simp [hc]))
          (by omega) (by rw [serL_append]; simp; omega) (by rw [serL_append]; simp; omega) (by rw [serL_append]; simp; omega)]
      rw [fstL_append]; simp only [fstL, h0]; rw [te, Nat.add_assoc]
    simp only [w11, beq_iff_eq]
    rw [ite_eq_right n0]
    cases e with
    | ite c a d t f =>
      rw [show bget z (u y) = 4 from g0]; exact skip rfl
    | loc s w =>
      rw [show bget z (u y) = 2 from g0, show bget z (u y + 1) = u s from g1 (by simp [hdr])]
      by_cases hs : s = q
      · subst hs
        have e1 : fst s b (.loc s w) y = y := by simp [fst]
        simp only [fstL, e1]; rw [ite_eq_right (show ¬ y = 0 by omega)]; simp [k0_ne]
      · have n2 : ¬ u s = u q := fun e => hs ((u_inj he.1 hq).1 e)
        simp only [n2, ite_false]
        exact go (fst_kids y (by simp) (by simpa using fun h => hs h) (by simp))
    | letE s w v bd =>
      rw [show bget z (u y) = 5 from g0, show bget z (u y + 1) = u s from g1 (by simp [hdr])]
      by_cases hsb : s < b
      · rw [ite_eq_left (by simp [u_lt (Nat.lt_trans he.1 (by decide)) hb0, hsb])]; exact skip (by simp [fst, hsb])
      · rw [ite_eq_right (by simp [u_lt (Nat.lt_trans he.1 (by decide)) hb0, hsb])]
        have hv := hwe.kid v (by simp [kids]); have hbd := hwe.kid bd (by simp [kids])
        have w5 := w32_eq hs.1 hv.hd (by omega)
        have l1 : (Nd.letE s w v bd).ser.length = 3 + v.ser.length + bd.ser.length := by simp [Nd.ser]; omega
        by_cases hF : isF v = true
        · rw [ite_eq_left (show (if (5 : UInt64) = 5 then w32 z (u y) else 1) = 0 by rw [ite_eq_left rfl]; exact w5.2 hF)]
          have h4 : SerAt z (y + 3) v.ser ∧ SerAt z (y + 3 + v.ser.length) (serL (bd :: l)) := by
            have : SerAt z (y + 3) (v.ser ++ serL (bd :: l)) := by simpa [kids, hdr, serL] using h2
            exact this.app
          rw [show u y + 3 = u (y + 3) by rw [lit 3, u_add], w3_one h4.1 hv (by omega) (by omega), show (Nd.letE s w v bd :: l).length = (bd :: l).length from rfl,
            w11_run hq hb0 m (bd :: l) _ h4.2 (fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exact hbd; exact hw c (by simp [hc])) (by omega)
              (by simp [serL]; omega) (by simp [serL]; omega) (by simp [serL]; omega)]
          simp only [fstL, fst, hsb, hF, ite_true, ite_false, l1]
          rw [show y + (3 + v.ser.length + bd.ser.length) = y + 3 + v.ser.length + bd.ser.length by omega]
        · rw [ite_eq_right (by simp only [ite_true]; exact fun h => hF (w5.1 h)), ite_eq_right (by simp [k0_ne])]
          exact go (fst_kids y (by simp) (by simp) (by rintro _ _ _ _ h; cases h; exact ⟨by omega, by simpa using hF⟩))
    | const x => rw [show bget z (u y) = 1 from g0]; exact go rfl
    | bin op a c => rw [show bget z (u y) = 3 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))
    | pair cs => rw [show bget z (u y) = 6 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))
    | call i as => rw [show bget z (u y) = 8 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))
    | prim p as => rw [show bget z (u y) = 9 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))
    | loop a c => rw [show bget z (u y) = 10 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))
    | cont a => rw [show bget z (u y) = 11 from g0]; exact go (fst_kids y (by simp) (by simp) (by simp))

/-! ## the table -/
theorem o40_eq : ∀ (m : Nat) (e : Buf) (k : Nat), k < 2 ^ 63 → e.length < 2 ^ 63 → k ≤ e.length + m → o40 m e (u k) = e ++ List.replicate (k - e.length) 0
  | 0, e, k, _, _, h => by simp [o40, show k - e.length = 0 by omega]
  | m + 1, e, k, hk, he, h => by
    simp only [o40, bsize_u, u_lt (show e.length < 2 ^ 64 by omega) (show k < 2 ^ 64 by omega)]
    split
    · rw [o40_eq m (bpush e 0) k hk (by simp [bpush]; omega) (by simp [bpush]; omega)]
      simp only [bpush, List.length_append, List.length_singleton, List.append_assoc]
      rw [show k - e.length = (k - (e.length + 1)) + 1 by omega, List.replicate_succ]; rfl
    · simp [show k - e.length = 0 by omega]
theorem w0_spec {e : Buf} {j : Nat} (a : UInt64) (h : j + 1 ≤ e.length + 16777216) (hj : j < 2 ^ 62) (he : e.length < 2 ^ 62) :
    (w0 e (u j) a).length = max e.length (j + 1) ∧ ∀ k, (w0 e (u j) a).getD k 0 = if k = j then a else e.getD k 0 := by
  have g : w0 e (u j) a = (e ++ List.replicate (j + 1 - e.length) 0).set j a := by
    unfold w0; rw [lit 1, u_add, o40_eq _ _ _ (by omega) (by omega) h, bset_u _ (by omega)]
  rw [g]
  refine ⟨by simp; omega, fun k => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_append, List.length_replicate]
  by_cases hk : j = k
  · subst hk; rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl]; rfl
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.symm)]
    by_cases h1 : k < e.length
    · rw [List.getElem?_append_left h1]
    · rw [List.getElem?_append_right (by omega), show e[k]? = none from List.getElem?_eq_none (by omega), List.getElem?_replicate]
      split <;> rfl

/-- `w27` marks the slots [q, q + w), which were free -/
theorem w27_spec : ∀ (m : Nat) {e e1 : Buf} {q w : Nat} {a r : UInt64}, w27 m e (u q) (u w) a = (e1, r) → r ≠ 0 → a ≠ 0 → q + w ≤ 2 ^ 21 → e.length < 2 ^ 42 →
    (w = 0 → a = 1) ∧ e.length ≤ e1.length ∧ e1.length ≤ max e.length (4 * (q + w)) ∧ (∀ t, t < w → e.getD (4 * (q + t)) 0 = 0) ∧
    ∀ k, e1.getD k 0 = if k = 4 * q ∧ 0 < w then a else if ∃ t, t < w ∧ k = 4 * (q + t) then 1 else e.getD k 0
  | 0, _, _, _, _, _, _, h, hr, _, _, _ => by simp only [w27, Prod.mk.injEq] at h; exact absurd h.2.symm hr
  | m + 1, e, e1, q, w, a, r, h, hr, ha, hq, he => by
    simp only [w27, beq_iff_eq] at h
    by_cases hw : w = 0
    · subst hw
      rw [ite_eq_left (show u 0 = 0 from rfl)] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      refine ⟨fun _ => ?_, Nat.le_refl _, by omega, fun t ht => by omega, fun k => ?_⟩
      · by_cases h1 : a = 1
        · exact h1
        · rw [ite_eq_right h1] at h; exact absurd h.symm hr
      · rw [ite_eq_right (by omega), ite_eq_right (by rintro ⟨t, h, -⟩; omega)]
    · rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; exact hw), lit 4, u_mul, bget_u e (by omega)] at h
      split at h
      · rename_i h0
        obtain ⟨g1, g2⟩ := w0_spec (e := e) (j := 4 * q) a (by omega) (by omega) (by omega)
        rw [lit 1, u_add, u_sub (by omega) (by omega)] at h
        obtain ⟨i0, i1, i2, i3, i4⟩ := w27_spec m h hr (by decide) (by omega) (by omega)
        have hu : ∀ t, t < w - 1 → e.getD (4 * (q + 1 + t)) 0 = 0 := fun t ht => by have := i3 t ht; rwa [g2, ite_eq_right (by omega)] at this
        refine ⟨fun h => absurd h hw, by omega, by omega, fun t ht => ?_, fun k => ?_⟩
        · by_cases h1 : t = 0
          · subst h1; exact h0
          · have := hu (t - 1) (by omega); rwa [show q + 1 + (t - 1) = q + t by omega] at this
        · rw [i4, g2]
          by_cases h1 : k = 4 * q
          · subst h1
            rw [ite_eq_right (by omega), ite_eq_right (by rintro ⟨t, h, h2⟩; omega), ite_eq_left rfl, ite_eq_left ⟨rfl, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (show ¬ (k = 4 * q ∧ 0 < w) from fun h => h1 h.1)]
            by_cases h2 : ∃ t, t < w ∧ k = 4 * (q + t)
            · obtain ⟨t, h3, h4⟩ := h2
              rw [ite_eq_left (show ∃ t, t < w ∧ k = 4 * (q + t) from ⟨t, h3, h4⟩)]
              split
              · rfl
              · rw [ite_eq_left ⟨t - 1, by omega, by omega⟩]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ⟨1, by omega, by omega⟩), ite_eq_right (by rintro ⟨t, h3, h4⟩; exact h2 ⟨t + 1, by omega, by omega⟩)]
      · simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hr
end NanoMain
