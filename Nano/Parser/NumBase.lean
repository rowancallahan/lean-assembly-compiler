/- Nano/Parser/NumBase: basics of the number rule's proof (Nano/Parser/NumSound.lean): buffers, reading and skipping the nodes of the
serialization, the task stack; and the rule about the type of `[]` (`NumSpec.nilOk`): `C.u96` is sound (`u96_body`). -/
import Nano.Parser.NumC
import Nano.Parser.NumSpec
import Nano.Ownership.OwnPBase
import Nano.Run.NdProgW
import Nano.Parser.NdSerLen
/-- zeta-reduce only, at a location -/
macro "zeta_at" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp (config := {iota := false, proj := false, etaStruct := .none, beta := false, eta := false}) only $(loc)?)
/-- reduce matches on constructors only -/
macro "iota_only" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only $(loc)?)
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

theorem toU (n : Nat) : n.toUInt64 = u n := rfl

theorem u20_eq (b : Buf) {j : Nat} (hj : j < 2 ^ 64) (hb : b.length < 2 ^ 64) (v : UInt64) : u20 b (u j) v = OwnP.wr b j v := by
  unfold u20 wr
  by_cases h : j < b.length
  · simp only [bsize_u, u_lt hj hb, h, ite_true, bset_u b hj]
  · simp only [bsize_u, u_lt hj hb, h, ite_false, bpush]

theorem wr_prefix {L b : Buf} (h : L <+: b) (v : UInt64) : L ++ [v] <+: OwnP.wr b L.length v := by
  obtain ⟨r, rfl⟩ := h
  unfold wr
  cases r with
  | nil => simp
  | cons a r => simp [List.set_append_right]

theorem wr_len_le (b : Buf) (j : Nat) (v : UInt64) : (OwnP.wr b j v).length ≤ max b.length (j + 1) := by
  unfold wr; split <;> simp <;> omega

theorem prefix_getD {L b : Buf} (h : L <+: b) {k : Nat} (hk : k < L.length) : b.getD k 0 = L.getD k 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem bget_pre {L b : Buf} (h : L <+: b) {k : Nat} (hk : k < L.length) (hk' : k < 2 ^ 64) : bget b (u k) = L.getD k 0 := by
  rw [bget_u b hk', prefix_getD h hk]

theorem drop_getD {x l r : Buf} {i : Nat} (h : x.drop i = l ++ r) (k : Nat) : x.getD (i + k) 0 = (l ++ r).getD k 0 := by
  rw [← h]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- read word k of `l` where `x.drop i = l ++ r` -/
theorem rd {x l r : Buf} {i : Nat} (h : x.drop i = l ++ r) {k : Nat} (hk : k < l.length) (hb : i + k < 2 ^ 64) :
    bget x (u (i + k)) = l.getD k 0 := by
  rw [bget_u x hb, drop_getD h k]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem drop_len {x l r : Buf} {i : Nat} (h : x.drop i = l ++ r) (hl : 0 < l.length) : i + l.length ≤ x.length := by
  have := congrArg List.length h; simp at this; omega

theorem drop_shift {x l1 l2 r : Buf} {i : Nat} (h : x.drop i = l1 ++ (l2 ++ r)) : x.drop (i + l1.length) = l2 ++ r := by
  rw [← List.drop_drop, h]; simp

def kids : Nd → List Nd
  | .bin _ a b => [a, b] | .ite _ a b t e => [a, b, t, e] | .letE _ _ v b => [v, b] | .pair cs => cs
  | .call _ as => as | .prim _ as => as | .loop z s => [z, s] | .cont e => [e] | _ => []

def hdr : Nd → List UInt64
  | .const v => [1, v] | .loc s w => [2, u s, u w] | .bin op _ _ => [3, u op] | .ite c _ _ _ _ => [4, u c]
  | .letE s w _ _ => [5, u s, u w] | .pair cs => [6, u cs.length] | .call i as => [8, u i, u as.length]
  | .prim p _ => [9, u p] | .loop _ _ => [10] | .cont _ => [11]

theorem serL_append : ∀ l1 l2 : List Nd, serL (l1 ++ l2) = serL l1 ++ serL l2
  | [], _ => rfl
  | c :: l, l2 => by simp [serL, serL_append l l2]

theorem ser_hdr (e : Nd) : e.ser = hdr e ++ serL (kids e) := by
  cases e <;> simp [Nd.ser, hdr, kids, serL, toU]

theorem hdr_pos (e : Nd) : 1 ≤ (hdr e).length := by cases e <;> simp [hdr]

theorem ser_len_kids (e : Nd) : (serL (kids e)).length + 1 ≤ e.ser.length := by
  rw [ser_hdr e]; have := hdr_pos e; simp; omega

theorem kid_len {e c : Nd} (h : c ∈ kids e) : c.ser.length < e.ser.length := by
  have := mem_serL_len h; have := ser_len_kids e; omega

theorem nbl_iff {np : Nat} : ∀ cs : List Nd, NBL np cs ↔ ∀ c ∈ cs, NB np c
  | [] => by simp [NBL]
  | c :: cs => by simp [NBL, nbl_iff cs]

theorem nb_kids {np : Nat} {e : Nd} (h : NB np e) : ∀ c ∈ kids e, NB np c := by
  cases e <;> simp only [NB, kids] at h ⊢ <;> simp_all [nbl_iff]

theorem u12_succ (n : Nat) (x : Buf) (i k : UInt64) : u12 (n + 1) x i k =
    if k == 0 then i
    else
      let t := bget x i;
      if t == 1 then u12 n x (i + 2) (k - 1)
      else if t == 2 then u12 n x (i + 3) (k - 1)
      else if t == 3 then u12 n x (i + 2) (k + 1)
      else if t == 4 then u12 n x (i + 2) (k + 3)
      else if t == 5 then u12 n x (i + 3) (k + 1)
      else if t == 6 then u12 n x (i + 2) (k - 1 + bget x (i + 1))
      else if t == 8 then u12 n x (i + 3) (k - 1 + bget x (i + 2))
      else if t == 9 then u12 n x (i + 2) (k - 1 + g33 (bget x (i + 1)))
      else if t == 10 then u12 n x (i + 1) (k + 1)
      else if t == 11 then u12 n x (i + 1) k
      else 0 := rfl

theorem u_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : (u a == u b) = false := by
  rw [u_beq ha hb]; simp [h]

/-- one node: skip its header, its children join the pending nodes -/
theorem u12_node {np : Nat} {x : Buf} {e : Nd} {r : Buf} {i k : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e)
    (hl : x.length < 2 ^ 64) (hk : k + 1 + (kids e).length < 2 ^ 64) (n : Nat) :
    u12 (n + 1) x (u i) (u (k + 1)) = u12 n x (u (i + (hdr e).length)) (u (k + (kids e).length)) := by
  have hil := drop_len hx (ser_pos e)
  have hk0 : (u (k + 1) == u 0) = false := u_ne (by omega) (by omega) (by omega)
  rw [u12_succ, show (0 : UInt64) = u 0 from rfl, hk0]
  simp only [Bool.false_eq_true, ite_false]
  rw [ser_hdr e, List.append_assoc] at hx
  have hil2 : i + (hdr e).length ≤ x.length := by
    have := drop_len hx (hdr_pos e); omega
  have r0 := rd hx (k := 0) (by have := hdr_pos e; omega) (by have := hdr_pos e; omega)
  rw [Nat.add_zero] at r0
  rw [r0]
  have hsub : u (k + 1) - 1 = u k := by rw [show (1 : UInt64) = u 1 from rfl, u_sub (by omega) (by omega)]; rfl
  have hsub' : u (k + 1) - u 1 = u k := hsub
  have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
  cases e with
  | const v => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | loc s w => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub']
  | bin op a b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]
  | ite c a b t el => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]
  | letE s w v b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]
  | pair cs =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1]; simp only [lit, u_add, hsub']
  | call id as =>
    have r2 := rd hx (k := 2) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r2
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 2, r2]; simp only [lit, u_add, hsub']
  | prim pn as =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    obtain ⟨hp, hpa, -⟩ := hnb
    have hg : g33 (u pn) = u as.length := by
      rw [hpa]; simp only [toU]; unfold u; simp
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1, hg]; simp only [lit, u_add, hsub']
  | loop z s => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]
  | cont e => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]

theorem u12_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 64) : ∀ (n : Nat) (es : List Nd) (r : Buf) (i : Nat),
    x.drop i = serL es ++ r → (∀ e ∈ es, NB np e) →
    u12 n x (u i) (u es.length) = 0 ∨ u12 n x (u i) (u es.length) = u (i + (serL es).length)
  | 0, _, _, _, _, _ => Or.inl rfl
  | n + 1, [], r, i, _, _ => Or.inr (by rw [u12_succ]; simp [serL, show u 0 = 0 from rfl])
  | n + 1, e :: es, r, i, hx, hnb => by
    have hx' : x.drop i = e.ser ++ (serL es ++ r) := by rw [hx]; simp [serL]
    have hil := drop_len hx (by simp [serL]; have := ser_pos e; omega)
    have h1 := len_le_serL (kids e ++ es)
    rw [serL_append] at h1
    have h2 := ser_len_kids e
    simp only [serL, List.length_append] at hil h1
    have hk : es.length + 1 + (kids e).length < 2 ^ 64 := by omega
    rw [List.length_cons, u12_node hx' (hnb e (by simp)) hl hk n]
    have hx2 : x.drop (i + (hdr e).length) = serL (kids e ++ es) ++ r := by
      rw [serL_append, List.append_assoc]; apply drop_shift; rw [hx', ser_hdr e]; simp
    have ih := u12_ok hl n (kids e ++ es) r _ hx2 (by
      intro c hc; rcases List.mem_append.1 hc with hc | hc
      · exact nb_kids (hnb e (by simp)) c hc
      · exact hnb c (by simp [hc]))
    rw [List.length_append, Nat.add_comm (kids e).length] at ih
    rcases ih with ih | ih
    · exact Or.inl ih
    · right; rw [ih]; congr 1; rw [serL_append]; simp [serL, ser_hdr e]; omega

/-- `u15`: the end of the node at i -/
theorem u15_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 64) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) : u15 x (u i) = 0 ∨ (u15 x (u i) = u (i + e.ser.length) ∧ i ≠ 0) := by
  unfold u15
  have hil := drop_len hx (ser_pos e)
  by_cases h0 : i = 0
  · subst h0; left; rfl
  · have : (u i == u 0) = false := u_ne (by omega) (by omega) h0
    rw [show (0 : UInt64) = u 0 from rfl, this]; simp only [Bool.false_eq_true, ite_false]
    have := u12_ok hl 16777216 [e] r i (by simpa [serL] using hx) (by simpa using hnb)
    simp only [List.length_singleton, serL, List.append_nil] at this
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h0⟩

/- [NumP1] the binding chain (environment) and the small loops of the `lw` machine. -/
def w2 (b : Bool) : UInt64 := if b then 1 else 0

theorem u0 : (0 : UInt64) = u 0 := rfl

theorem u1 : (1 : UInt64) = u 1 := rfl

theorem u2 : (2 : UInt64) = u 2 := rfl

theorem u3 : (3 : UInt64) = u 3 := rfl

theorem u20_push {vs v : Buf} (h : vs <+: v) (hl : v.length < 2 ^ 63) (w : UInt64) :
    vs ++ [w] <+: u20 v (u vs.length) w ∧ (u20 v (u vs.length) w).length ≤ max v.length (vs.length + 1) := by
  have := h.length_le
  rw [u20_eq v (by omega) (by omega)]
  exact ⟨wr_prefix h w, wr_len_le _ _ _⟩

abbrev T3 := UInt64 × UInt64 × UInt64

def encT (ts : List T3) : List UInt64 := ts.flatMap fun r => [r.1, r.2.1, r.2.2]

theorem encT_len (ts : List T3) : (encT ts).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons r ts ih => simp [encT] at *; omega

theorem encT_snoc (ts : List T3) (r : T3) : encT (ts ++ [r]) = encT ts ++ [r.1, r.2.1, r.2.2] := by simp [encT]

theorem u27_ok {ts : List T3} {t : Buf} (ht : encT ts <+: t) (htl : t.length < 2 ^ 61) (hl : ts.length < 2 ^ 59)
    (k a c : UInt64) : encT (ts ++ [(k, a, c)]) <+: u27 t (u ts.length) k a c ∧
      (u27 t (u ts.length) k a c).length ≤ max t.length (3 * ts.length + 3) := by
  unfold u27
  have h3 : (3 : UInt64) * u ts.length = u (encT ts).length := by rw [encT_len, u3, u_mul]
  rw [h3]
  obtain ⟨p1, l1⟩ := u20_push ht (by omega) k
  have e1 : u (encT ts).length + 1 = u (encT ts ++ [k]).length := by simp [u1, u_add]
  rw [e1]
  obtain ⟨p2, l2⟩ := u20_push p1 (by simp [encT_len] at l1 ⊢; omega) a
  have e2 : u (encT ts).length + 2 = u (encT ts ++ [k] ++ [a]).length := by simp [u2, u_add]
  rw [e2]
  obtain ⟨p3, l3⟩ := u20_push p2 (by simp [encT_len] at l1 l2 ⊢; omega) c
  refine ⟨by rw [encT_snoc]; simpa using p3, ?_⟩
  simp only [List.length_append, List.length_singleton, encT_len] at l1 l2 l3 ⊢
  omega

theorem top_rd {ts : List T3} {t : Buf} {k a c : UInt64} (ht : encT (ts ++ [(k, a, c)]) <+: t) (htl : t.length < 2 ^ 62) :
    bget t (3 * u (ts.length + 1) - 3) = k ∧ bget t (3 * u (ts.length + 1) - 2) = a ∧
    bget t (3 * u (ts.length + 1) - 1) = c := by
  have hl := ht.length_le
  rw [encT_snoc] at ht
  simp only [encT_len, List.length_append, List.length_singleton] at hl
  have hE := encT_len ts
  have e : ∀ j m, m = 3 - j → j < 3 → 3 * u (ts.length + 1) - u m = u ((encT ts).length + j) := by
    intro j m hm hj; subst hm; rw [u3, u_mul, u_sub (by omega) (by omega)]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 * u (ts.length + 1) - 3 : UInt64) = 3 * u (ts.length + 1) - u 3 from rfl, e 0 3 rfl (by omega),
      bget_pre ht (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega),
      BufL.getD_app_right]; rfl
  · rw [u2, e 1 2 rfl (by omega), bget_pre ht (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega),
      BufL.getD_app_right]; rfl
  · rw [u1, e 2 1 rfl (by omega), bget_pre ht (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega),
      BufL.getD_app_right]; rfl

/-- reading a header word of the node at c -/
theorem rdh {x : Buf} {e : Nd} {rest : Buf} {c : Nat} (h : x.drop c = e.ser ++ rest) (hl : x.length < 2 ^ 62) {k : Nat}
    (hk : k < (hdr e).length) : bget x (u (c + k)) = (hdr e).getD k 0 := by
  rw [ser_hdr, List.append_assoc] at h
  have := drop_len h (by omega)
  rw [rd h hk (by omega)]

/-- the node is a shift -/
def shN : Nd → Bool
  | .bin op _ _ => NumSpec.isShift op
  | _ => false

theorem tag_rd {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62) :
    bget x (u q) = (hdr e).getD 0 0 := by
  have := rdh hx hl (k := 0) (by have := hdr_pos e; omega); simpa using this

theorem tag1_rd {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62)
    (h : 1 < (hdr e).length) : bget x (u q + 1) = (hdr e).getD 1 0 := by
  rw [u1, u_add]; exact rdh hx hl h

theorem u34_ok {x : Buf} {np : Nat} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62)
    (hnb : NB np e) : u34 x (u q) = w2 (shN e) := by
  unfold u34
  rw [tag_rd hx hl]
  cases e with
  | bin op a b =>
    rw [tag1_rd hx hl (by simp [hdr])]
    simp only [hdr, List.getD_cons_zero, List.getD_cons_succ, show ((3 : UInt64) == 3) = true from rfl, ite_true, shN,
      NumSpec.isShift]
    obtain ⟨hop, -, -⟩ := hnb
    rw [show (6 : UInt64) = u 6 from rfl, show (7 : UInt64) = u 7 from rfl, u_beq (by omega) (by omega),
      u_beq (by omega) (by omega)]
    by_cases h6 : op = 6
    · subst h6; rfl
    · by_cases h7 : op = 7
      · subst h7; rfl
      · simp [h6, h7, w2]
  | _ => simp [hdr, shN, w2]

theorem kne {a b : UInt64} (h : (a == b) = false) : ¬ (a == b) = true := by simp [h]

theorem u15_zero' (x : Buf) : u15 x 0 = 0 := by
  unfold u15; rw [ite_eq_left (by decide)]

/- [NumP27] the late-slot check (`NumSpec.lateOk`): `u73` scans a body node by node (`u77`) in pre-order;
at a let it marks the slots (`u75`, `u76`: 1 late, 2 literal-only), at a shift it checks the left operand (`u84`); the
mark of a value is a scan of its operand-tree leaves (`u82`).  The arm rule: `u107` (`u109`–`u114`; node counts `u105`,
test shapes `u106`) keeps `NumSpec.armStep`'s state along the scan, `u108` is `NumSpec.lateC`. -/
theorem nodes_succ (k : Nat) (e : Nd) : NumSpec.nodes (k + 1) e = e :: (kids e).flatMap (NumSpec.nodes k) := by
  cases e <;> rfl

/-- one node: its header is skipped, its children join the pending nodes -/
theorem u77_node {np : Nat} {x : Buf} {e : Nd} {r : Buf} {i k : Nat} (hx : x.drop i = e.ser ++ r) (hnb : NB np e)
    (hl : x.length < 2 ^ 64) (hk : k + 1 + (kids e).length < 2 ^ 64) :
    u77 x (u i) (u (k + 1)) = (u (i + (hdr e).length), u (k + (kids e).length)) := by
  have hil := drop_len hx (ser_pos e)
  unfold u77
  rw [ser_hdr e, List.append_assoc] at hx
  have hil2 : i + (hdr e).length ≤ x.length := by
    have := drop_len hx (hdr_pos e); omega
  have r0 := rd hx (k := 0) (by have := hdr_pos e; omega) (by have := hdr_pos e; omega)
  rw [Nat.add_zero] at r0
  rw [r0]
  have hsub' : u (k + 1) - u 1 = u k := by rw [u_sub (by omega) (by omega)]; rfl
  have ha : ∀ m : Nat, u i + (OfNat.ofNat m : UInt64) = u (i + m) := fun m => by rw [lit, u_add]
  cases e with
  | const v => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub', and_self]
  | loc s w => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, hsub', and_self]
  | bin op a b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, and_self]
  | ite c a b t el => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, and_self]
  | letE s w v b => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, and_self]
  | pair cs =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1]; simp only [lit, u_add, hsub', and_self]
  | call id as =>
    have r2 := rd hx (k := 2) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r2
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 2, r2]; simp only [lit, u_add, hsub', and_self]
  | prim pn as =>
    have r1 := rd hx (k := 1) (by simp [hdr]) (by simp [hdr] at hil2; omega)
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at r1
    obtain ⟨hp, hpa, -⟩ := hnb
    have hg : g33 (u pn) = u as.length := by
      rw [hpa]; simp only [toU]; unfold u; simp
    simp only [hdr, kids, List.getD_cons_zero]; simp; rw [ha 1, r1, hg]; simp only [lit, u_add, hsub', and_self]
  | loop z s => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add, and_self]
  | cont e => simp only [hdr, kids, List.getD_cons_zero]; simp; simp only [lit, u_add]

/-- the facts about the pending nodes that a scan's step needs -/
theorem scan_step {np : Nat} {x : Buf} {e : Nd} {es : List Nd} {r : Buf} {i : Nat}
    (hx : x.drop i = serL (e :: es) ++ r) (hnb : ∀ c ∈ e :: es, NB np c) (hl : x.length < 2 ^ 23) :
    x.drop i = e.ser ++ (serL es ++ r) ∧ x.drop (i + (hdr e).length) = serL (kids e ++ es) ++ r ∧
      (∀ c ∈ kids e ++ es, NB np c) ∧ es.length + 1 + (kids e).length < 2 ^ 64 ∧ i + e.ser.length ≤ x.length := by
  have hx' : x.drop i = e.ser ++ (serL es ++ r) := by rw [hx]; simp [serL]
  have hil := drop_len hx (by simp [serL]; have := ser_pos e; omega)
  have h1 := len_le_serL (kids e ++ es)
  rw [serL_append] at h1
  have h2 := ser_len_kids e
  simp only [serL, List.length_append] at hil h1
  refine ⟨hx', ?_, ?_, by omega, by omega⟩
  · rw [serL_append, List.append_assoc]; apply drop_shift; rw [hx', ser_hdr e]; simp
  · intro c hc; rcases List.mem_append.1 hc with hc | hc
    · exact nb_kids (hnb e (by simp)) c hc
    · exact hnb c (by simp [hc])

theorem flat_kids (e : Nd) (k' : Nat) (es : List (Nd × Nat)) :
    (kids e).flatMap (NumSpec.nodes k') ++ es.flatMap (fun p => NumSpec.nodes p.2 p.1) =
      ((kids e).map (·, k') ++ es).flatMap (fun p => NumSpec.nodes p.2 p.1) := by
  rw [List.flatMap_append]; congr 1
  generalize kids e = ks
  induction ks with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- one step of a walk over pending nodes with their fuel -/
theorem wl_step {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {k : Nat} {es : List (Nd × Nat)} {r : Buf} {i : Nat}
    (hx : x.drop i = serL (((e, k) :: es).map Prod.fst) ++ r) (hnb : ∀ p ∈ (e, k) :: es, NB np p.1 ∧ p.1.ser.length ≤ p.2) :
    ∃ k', k = k' + 1 ∧ x.drop i = e.ser ++ (serL (es.map Prod.fst) ++ r) ∧ NB np e ∧
      u77 x (u i) (u (es.length + 1)) = (u (i + (hdr e).length), u (((kids e).map (·, k') ++ es).length)) ∧
      x.drop (i + (hdr e).length) = serL (((kids e).map (·, k') ++ es).map Prod.fst) ++ r ∧
      (∀ p ∈ (kids e).map (·, k') ++ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) ∧ (u (es.length + 1) == 0) = false ∧
      ((e, k) :: es).flatMap (fun p => NumSpec.nodes p.2 p.1) =
        e :: ((kids e).map (·, k') ++ es).flatMap (fun p => NumSpec.nodes p.2 p.1) ∧
      (hdr e).length + (serL (((kids e).map (·, k') ++ es).map Prod.fst)).length =
        (serL (((e, k) :: es).map Prod.fst)).length := by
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
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := ser_pos e; omega⟩
  have hes : ((kids e).map (·, k') ++ es).map Prod.fst = kids e ++ es.map Prod.fst := by
    simp [List.map_append, List.map_map, Function.comp_def]
  have hl2 : ((kids e).map (·, k') ++ es).length = es.length + (kids e).length := by simp; omega
  refine ⟨k', rfl, hx', hne, ?_, by rw [hes]; exact hx2, ?_, ?_, ?_, ?_⟩
  · rw [u77_node hx' hne (by omega) hkl, hl2]
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨c, hc, rfl⟩ | hp
    · have := kid_len hc
      exact ⟨nb_kids hne c hc, by simp only; omega⟩
    · exact hnb p (by simp [hp])
  · rw [u0, u_beq (by omega) (by omega)]; simp
  · rw [List.flatMap_cons, nodes_succ, List.cons_append, flat_kids]
  · rw [hes, serL_append]; simp only [List.map_cons, serL, List.length_append]; rw [ser_hdr e]; simp; omega

theorem let_pos {x : Buf} {s' wd : Nat} {v bd : Nd} {i : Nat} {r : Buf} (hx : x.drop i = (Nd.letE s' wd v bd).ser ++ r) :
    x.drop (i + 3) = v.ser ++ (bd.ser ++ r) ∧ (Nd.letE s' wd v bd).ser.length = 3 + v.ser.length + bd.ser.length := by
  have e : (Nd.letE s' wd v bd).ser = [5, u s', u wd] ++ (v.ser ++ bd.ser) := by
    rw [ser_hdr]; simp [hdr, kids, serL]
  refine ⟨?_, by rw [e]; simp; omega⟩
  have := drop_shift (l1 := [5, u s', u wd]) (l2 := v.ser ++ bd.ser) (r := r) (by rw [hx, e]; simp)
  simpa using this

/-! ## the type of `[]` -/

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

/-- `u97`: it answers 1 only at a `[]` node -/
theorem u97_nil {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (h : u97 x (u i) = 1) : NumSpec.isNil e = true := by
  have hcl := drop_len hx (ser_pos e)
  unfold u97 at h
  rw [tag_rd hx (by omega)] at h
  cases e with
  | prim pn as =>
    have h1 : bget x (u (i + 1)) = u pn := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    rw [show u i + 1 = u (i + 1) by rw [lit, u_add], h1] at h
    simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_true] at h
    have h5 : (u pn == u 5) = decide (pn = 5) := u_beq (by have := hnb.1; omega) (by omega)
    by_cases hp : pn = 5
    · subst hp; rfl
    · have e5 : (u pn == 5) = false := by rw [show (5 : UInt64) = u 5 from rfl, h5]; simp [hp]
      rw [ite_eq_right (kne e5)] at h; exact absurd h (by decide)
  | _ => simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_false] at h <;> exact absurd h (by decide)

/-- `u116`: it answers 1 only at a `bufAt` node -/
theorem u116_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i s : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (hs : s < 2 ^ 32) (h : u116 x (u i) (u s) = 1) : NumSpec.bufAt s e = true := by
  have hcl := drop_len hx (ser_pos e)
  have n01 : (0 : UInt64) ≠ 1 := by decide
  unfold u116 at h
  rw [tag_rd hx (by omega)] at h
  cases e with
  | prim pn as =>
    have h1 : bget x (u (i + 1)) = u pn := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    have hp32 := hnb.1
    rw [show u i + 1 = u (i + 1) by rw [lit, u_add], h1] at h
    simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_true] at h
    have c1 : ((5 : UInt64) < u pn) = (5 < pn) := u_lt' (a := 5) (by omega) (by omega)
    have c2 : (u pn < (10 : UInt64)) = (pn < 10) := u_lt' (b := 10) (by omega) (by omega)
    simp only [c1, c2] at h
    by_cases g1 : 5 < pn
    case neg => rw [ite_eq_right g1] at h; exact absurd h n01
    rw [ite_eq_left g1] at h
    by_cases g2 : pn < 10
    case neg => rw [ite_eq_right g2] at h; exact absurd h n01
    rw [ite_eq_left g2] at h
    have hal : as.length = (C.g33 (u pn)).toNat := hnb.2.1
    have hpos : 1 ≤ as.length := by
      rw [hal]
      have : pn = 6 ∨ pn = 7 ∨ pn = 8 ∨ pn = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    cases as with
    | nil => simp at hpos
    | cons a rest =>
      have hna : NB np a := nb_kids hnb a (by simp [kids])
      have hxa : x.drop (i + 2) = a.ser ++ (serL rest ++ r) := by
        have e0 : (Nd.prim pn (a :: rest)).ser = [9, u pn] ++ (a.ser ++ serL rest) := by
          rw [ser_hdr]; simp [hdr, kids, serL]
        have := drop_shift (l1 := [9, u pn]) (l2 := a.ser ++ serL rest) (r := r) (by rw [hx, e0]; simp)
        simpa using this
      have hca := drop_len hxa (ser_pos a)
      rw [show u i + 2 = u (i + 2) by rw [lit, u_add], show u i + 3 = u (i + 2 + 1) by rw [lit, u_add],
        tag_rd hxa (by omega)] at h
      cases a with
      | loc s' wd =>
        have h3 : bget x (u (i + 2 + 1)) = u s' := by
          have := rdh hxa (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
        rw [h3] at h
        simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_true] at h
        rw [u_beq (by have := hna.1; omega) (by omega)] at h
        by_cases g3 : s' = s
        · subst g3
          have : pn = 6 ∨ pn = 7 ∨ pn = 8 ∨ pn = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [NumSpec.bufAt]
        · rw [ite_eq_right (by simp [g3])] at h; exact absurd h n01
      | _ => simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_false] at h <;> exact absurd h n01
  | _ => simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_false] at h <;> exact absurd h n01

/-- `u115`: it answers 1 only if some pending node is `bufAt` -/
theorem u115_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) (s : Nat) (hs : s < 2 ^ 32) :
    ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) →
    u115 n x (u i) (u es.length) (u s) = 1 → (es.flatMap fun p => NumSpec.nodes p.2 p.1).any (NumSpec.bufAt s) = true
  | 0, _, _, _, _, _, h => by simp [u115] at h
  | n + 1, [], _, _, _, _, h => by simp [u115, show u 0 = 0 from rfl] at h
  | n + 1, (e, k) :: es, r, i, hx, hnb, h => by
    obtain ⟨k', rfl, hx', hne, h77, hx2, hnb2, hne0, hfl, hlen⟩ := wl_step hl hx hnb
    rw [List.length_cons] at h
    simp only [u115] at h
    rw [ite_eq_right (kne hne0), h77] at h
    dsimp only at h
    rw [hfl, List.any_cons]
    by_cases g : (u116 x (u i) (u s) == 1) = true
    · rw [u116_ok hl hx' hne hs (by simpa using g)]; rfl
    · rw [ite_eq_right g] at h
      rw [u115_ok hl s hs n _ r _ hx2 hnb2 h]; simp

/-- `u129`: what it says of a branch; an `if` is 0 -/
theorem u129_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) {e : Nd} {r : Buf} {i : Nat} (hx : x.drop i = e.ser ++ r)
    (hnb : NB np e) (h0 : u129 x (u i) ≠ 0) : (u129 x (u i) = 1 ∧ NumSpec.isNil e = true ∨ u129 x (u i) ≠ 1 ∧ NumSpec.known e = true) ∧
      ∀ k, NumSpec.br k e = [e] := by
  have hcl := drop_len hx (ser_pos e)
  unfold u129 at h0 ⊢
  rw [tag_rd hx (by omega)] at h0 ⊢
  cases e with
  | prim pn as =>
    have h1 : bget x (u (i + 1)) = u pn := by
      have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
    rw [show u i + 1 = u (i + 1) by rw [lit, u_add], h1]
    simp (config := {decide := true}) only [hdr, List.getD_cons_zero, ite_true]
    have h5 : (u pn == u 5) = decide (pn = 5) := u_beq (by have := hnb.1; omega) (by omega)
    refine ⟨?_, fun k => by cases k <;> rfl⟩
    by_cases hp : pn = 5
    · subst hp; exact .inl ⟨rfl, rfl⟩
    · rw [ite_eq_right (kne (by rw [show (5 : UInt64) = u 5 from rfl, h5]; simp [hp]))]
      exact .inr ⟨by decide, by simp [NumSpec.known, hp]⟩
  | loc _ _ => exact ⟨.inr ⟨by simp [hdr], rfl⟩, fun k => by cases k <;> rfl⟩
  | call _ _ => exact ⟨.inr ⟨by simp [hdr], rfl⟩, fun k => by cases k <;> rfl⟩
  | _ => simp [hdr] at h0

/-- `u130`: the branches of the pending nodes are `[]` or `known`, and one is `known` unless s is 1 -/
theorem u130_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) :
    ∀ (n : Nat) (es : List (Nd × Nat)) (r : Buf) (i : Nat) (s : UInt64),
    x.drop i = serL (es.map Prod.fst) ++ r → (∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2) → 0 < i →
    u130 n x (u i) (u es.length) s = 1 →
    (∀ l ∈ es.flatMap fun p => NumSpec.br p.2 p.1, (NumSpec.isNil l || NumSpec.known l) = true) ∧
      (s = 1 ∨ (es.flatMap fun p => NumSpec.br p.2 p.1).any NumSpec.known = true)
  | 0, _, _, _, _, _, _, _, h => by simp [u130] at h
  | n + 1, [], _, _, s, _, _, _, h => by
    simp only [u130, List.length_nil, show (u 0 == 0) = true from rfl, ite_true] at h; exact ⟨by simp, .inl h⟩
  | n + 1, (e, k) :: es, r, i, s, hx, hnb, hi, h => by
    obtain ⟨k', rfl, hx', hne, -, -, -, hne0, -, -⟩ := wl_step hl hx hnb
    have hk : e.ser.length ≤ k' + 1 := (hnb (e, k' + 1) (by simp)).2
    have hrest : ∀ p ∈ es, NB np p.1 ∧ p.1.ser.length ≤ p.2 := fun p hp => hnb p (by simp [hp])
    have hel : es.length < 2 ^ 23 := by
      have h1 : es.length ≤ (serL (es.map Prod.fst)).length := by
        clear hx hnb h hrest hne0 hx' ; induction es with
        | nil => simp
        | cons a l ih => have := ser_pos a.1; simp only [List.map_cons, serL, List.length_cons, List.length_append]; omega
      have := congrArg List.length hx'; simp only [List.length_drop, List.length_append] at this; omega
    have hcl := drop_len hx' (ser_pos e)
    have ha : ∀ (j m : Nat), u j + (OfNat.ofNat m : UInt64) = u (j + m) := fun j m => by rw [lit, u_add]
    rw [List.length_cons] at h
    simp only [u130] at h
    rw [ite_eq_right (kne hne0)] at h
    simp only [List.flatMap_cons]
    by_cases h4 : (bget x (u i) == 4) = true
    · rw [ite_eq_left h4] at h
      rw [tag_rd hx' (by omega)] at h4
      cases e with
      | ite c a b t el =>
        have h0 : x.drop i = [4, u c] ++ (a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ (serL (es.map Prod.fst) ++ r))))) := by
          rw [hx']; simp [Nd.ser, toU]
        have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ (t.ser ++ (el.ser ++ (serL (es.map Prod.fst) ++ r)))) := by
          simpa using drop_shift h0
        have hxb := drop_shift hxa
        have hxt := drop_shift hxb
        have hlen : (Nd.ite c a b t el).ser.length = 2 + a.ser.length + b.ser.length + t.ser.length + el.ser.length := by
          simp [Nd.ser]; omega
        rw [ha i 2] at h
        rcases u15_ok (by omega) hxa (nb_kids hne a (by simp [kids])) with h15 | ⟨h15, -⟩
        · rw [h15, u15_zero'] at h; simp at h
        rw [h15] at h
        rcases u15_ok (by omega) hxb (nb_kids hne b (by simp [kids])) with h15b | ⟨h15b, -⟩
        · rw [h15b] at h; simp at h
        rw [h15b] at h
        have hq : (u (i + 2 + a.ser.length + b.ser.length) == 0) = false := by
          rw [u0]; exact u_ne (by omega) (by omega) (by omega)
        simp only [hq, Bool.false_eq_true, ite_false] at h
        rw [ha (es.length + 1) 1] at h
        have ih := u130_ok hl n ((t, k') :: (el, k') :: es) r _ s (by rw [hxt]; simp [serL]) (by
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨nb_kids hne t (by simp [kids]), by simp only; omega⟩
            · exact ⟨nb_kids hne el (by simp [kids]), by simp only; omega⟩
            · exact hrest p hp) (by omega) h
        simpa only [NumSpec.br, List.flatMap_cons, List.append_assoc] using ih
      | _ => simp [hdr] at h4
    · rw [ite_eq_right h4] at h
      by_cases h0 : u129 x (u i) = 0
      · rw [ite_eq_left (by simp [h0])] at h; exact absurd h (by decide)
      rw [ite_eq_right (by simp [h0])] at h
      obtain ⟨hv, hbr⟩ := u129_ok hl hx' hne h0
      rcases u15_ok (by omega) hx' hne with h15 | ⟨h15, -⟩
      · rw [h15] at h; simp at h
      rw [h15] at h
      have hq : (u (i + e.ser.length) == 0) = false := by
        rw [u0]; exact u_ne (by omega) (by omega) (by omega)
      simp only [hq, Bool.false_eq_true, ite_false] at h
      rw [show u (es.length + 1) - 1 = u es.length by rw [show (1 : UInt64) = u 1 from rfl, u_sub (by omega) (by omega)]; rfl] at h
      obtain ⟨g1, g2⟩ := u130_ok hl n es r _ _ (drop_shift hx') hrest (by omega) h
      rw [hbr]
      constructor
      · intro l hl'
        rcases List.mem_cons.1 hl' with rfl | hl'
        · rcases hv with ⟨-, hv⟩ | ⟨-, hv⟩ <;> simp [hv]
        · exact g1 l hl'
      · rcases hv with ⟨e1, -⟩ | ⟨e1, hv⟩
        · rw [ite_eq_left (by simp [e1])] at g2
          exact g2.imp id fun g => by simp only [List.singleton_append, List.any_cons, g, Bool.or_true]
        · exact .inr (by simp [hv])

/-- `u117`: a let it passes is no nil let -/
theorem u117_ok {np : Nat} {x : Buf} (hl : x.length < 2 ^ 23) (f0 : Nat) {s w : Nat} {v b : Nd} {r : Buf} {i : Nat}
    (hx : x.drop i = (Nd.letE s w v b).ser ++ r) (hnb : NB np (.letE s w v b)) (hf : (Nd.letE s w v b).ser.length ≤ f0)
    (hi : 0 < i) (h : u117 x (u i) = 1) : NumSpec.nilN f0 (.letE s w v b) = true := by
  have hcl := drop_len hx (ser_pos _)
  obtain ⟨hxv, hlen⟩ := let_pos hx
  obtain ⟨hs32, _, hnv, hnbd⟩ := hnb
  have n01 : (0 : UInt64) ≠ 1 := by decide
  have h1 : bget x (u (i + 1)) = u s := by
    have := rdh hx (by omega : x.length < 2 ^ 62) (k := 1) (by simp [hdr]); simpa [hdr] using this
  unfold u117 at h
  rw [show u i + 3 = u (i + 3) by rw [lit, u_add], show u i + 1 = u (i + 1) by rw [lit, u_add], h1] at h
  simp only [NumSpec.nilN, Bool.or_eq_true]
  by_cases h95 : (u95 16777216 x (u (i + 3)) 1 == 0) = true
  · left; left
    have h95' : u95 16777216 x (u (i + 3)) (u [(v, f0)].length) = 0 := by
      rw [show u [(v, f0)].length = 1 from rfl]; simpa using h95
    have := u95_ok hl 16777216 [(v, f0)] _ (i + 3) (by simpa [serL] using hxv)
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnv, by simp only; omega⟩)
      (by omega) h95' (v, f0) (by simp)
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro l hl'; simpa using this l hl'
  · rw [ite_eq_right h95] at h
    by_cases h97 : (u97 x (u (i + 3)) == 1) = true
    case neg =>
      rw [ite_eq_right h97] at h
      obtain ⟨g1, g2⟩ := u130_ok hl 16777216 [(v, f0)] _ (i + 3) 0 (by simpa [serL] using hxv)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnv, by simp only; omega⟩) (by omega) h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at g1 g2
      right; simp only [NumSpec.nilIf, Bool.and_eq_true, List.all_eq_true]; exact ⟨g1, g2.resolve_left (by decide)⟩
    left; right
    rw [ite_eq_left h97] at h
    dsimp only at h
    have hnil := u97_nil hl hxv hnv (by simpa using h97)
    rcases u15_ok (by omega) hxv hnv with h15 | ⟨h15, _⟩
    · rw [h15, ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)] at h; exact absurd h n01
    · rw [h15] at h
      by_cases hq : (u (i + 3 + v.ser.length) == 0) = true
      case pos => rw [ite_eq_left hq] at h; exact absurd h n01
      rw [ite_eq_right hq] at h
      by_cases h115 : (u115 16777216 x (u (i + 3 + v.ser.length)) 1 (u s) == 1) = true
      case neg => rw [ite_eq_right h115] at h; exact absurd h n01
      have hxb : x.drop (i + 3 + v.ser.length) = b.ser ++ r := drop_shift hxv
      have := u115_ok hl s hs32 16777216 [(b, f0)] r (i + 3 + v.ser.length) (by simpa [serL] using hxb)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnbd, by simp only; omega⟩)
        (by rw [show u [(b, f0)].length = 1 from rfl]; simpa using h115)
      rw [hnil]; simpa using this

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
        by_cases h117 : (u117 x (u i) == 1) = true
        · rw [ite_eq_left h117] at h
          refine ⟨h, ?_⟩
          cases e with
          | letE s w v b => exact u117_ok hl f0 hx' hne hkf hi (by simpa using h117)
          | _ => simp [hdr] at h5
        · rw [ite_eq_right h117] at h; exact absurd h (by decide)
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
