-- SPDX-License-Identifier: GPL-2.0-only
import CallMeets
/-! # An answer of nano/next/call.lean can be read in one way only
So with the same answers of the others there is one end: what is wrong is refuted, see proofs/CallBites.lean. -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Brain (answer tell who exec want cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- a record, as four numbers of 4 bytes: a, b, c and what it is -/
abbrev Rec := UInt32 × UInt32 × UInt32 × UInt32
def b32 (a : UInt32) : Text := [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8]
def Rec.bytes (r : Rec) : Text := b32 r.1 ++ (b32 r.2.1 ++ (b32 r.2.2.1 ++ b32 r.2.2.2))
def enc (l : List Rec) : Text := l.flatMap Rec.bytes
theorem b32_inj {a b : UInt32} (h : b32 a = b32 b) : a = b := by
  have k : ∀ a : UInt32, a.toNat = a.toUInt8.toNat + 256 * (a >>> 8).toUInt8.toNat + 65536 * (a >>> 16).toUInt8.toNat + 16777216 * (a >>> 24).toUInt8.toNat := fun a => by
    have := a.toNat_lt; simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only [b32, List.cons.injEq, and_true] at h
  apply UInt32.toNat_inj.1; rw [k a, k b, h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem rec_inj {r s : Rec} {a b : Text} (h : r.bytes ++ a = s.bytes ++ b) : r = s ∧ a = b := by
  obtain ⟨r1, r2, r3, r4⟩ := r; obtain ⟨s1, s2, s3, s4⟩ := s
  simp only [Rec.bytes, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h rfl; obtain ⟨h2, h⟩ := List.append_inj h rfl; obtain ⟨h3, h⟩ := List.append_inj h rfl; obtain ⟨h4, h⟩ := List.append_inj h rfl
  rw [b32_inj h1, b32_inj h2, b32_inj h3, b32_inj h4]; exact ⟨rfl, h⟩
theorem enc_len (l : List Rec) : (enc l).length = 16 * l.length := by induction l with | nil => rfl | cons r l ih => simp [enc, Rec.bytes, b32] at *; omega
theorem enc_inj {l m : List Rec} (h : enc l = enc m) : l = m := by
  induction l generalizing m with
  | nil => cases m with | nil => rfl | cons s m => simp [enc, Rec.bytes, b32] at h
  | cons r l ih => cases m with
    | nil => simp [enc, Rec.bytes, b32] at h
    | cons s m => obtain ⟨h1, h2⟩ := rec_inj (show r.bytes ++ enc l = s.bytes ++ enc m by simpa [enc] using h); rw [h1, ih h2]
theorem enc_app (l m : List Rec) : enc (l ++ m) = enc l ++ enc m := by simp [enc]
theorem w4_32 (a : UInt64) (o : Text) : Brain.w4 a o = o ++ b32 a.toUInt32 := by
  have q8 : (a >>> 8).toUInt8 = (a.toUInt32 >>> 8).toUInt8 := by apply UInt8.toNat_inj.1; simp [UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  have q16 : (a >>> 16).toUInt8 = (a.toUInt32 >>> 16).toUInt8 := by apply UInt8.toNat_inj.1; simp [UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  have q24 : (a >>> 24).toUInt8 = (a.toUInt32 >>> 24).toUInt8 := by apply UInt8.toNat_inj.1; simp [UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only [Brain.w4, put_eq, b32, List.append_assoc, List.cons_append, List.nil_append]
  rw [q8, q16, q24]; simp
/-- so each record of its answer is one -/
theorem rcd_enc (l : List Rec) (k a b c : UInt64) : Brain.rcd k a b c (enc l) = enc (l ++ [(a.toUInt32, b.toUInt32, c.toUInt32, k.toUInt32)]) := by
  unfold Brain.rcd; rw [w4_32, w4_32, w4_32, w4_32, enc_app]; simp [enc, Rec.bytes]
def r4 (k a b c : UInt64) : Rec := (a.toUInt32, b.toUInt32, c.toUInt32, k.toUInt32)
def pk4 (a s : UInt64) : Rec := r4 2 a s (s >>> 32)
def ce4 (i s : UInt64) : Rec := pk4 (Brain.cEL + 8 * i) s
def nxt4 (f a n : UInt64) : List Rec := [ce4 4 f, r4 1 Brain.cEL 0 384, r4 1 a 384 n, r4 3 15 (384 + n) 0]
def tell4 (w k l n a v : UInt64) : List Rec := [ce4 41 w, ce4 40 a, ce4 45 v, pk4 Brain.eVT (k + l * 256 + n * 4294967296)] ++ nxt4 6 Brain.cEL 0
def more4 : What → List Rec
  | .much => tell4 53 0 0 0 rAW 0 | .next => tell4 54 4 0 0 rAW 0
  | .file n t => [ce4 12 n, ce4 14 t] ++ nxt4 22 pTH 256 | .run p n => [r4 3 p n 0] ++ nxt4 5 Brain.cEL 0
def self4 (b st : Text) : List Rec := [r4 1 (bODY + len b) sCA (len st), ce4 32 (len st), ce4 41 54, ce4 40 rAW, ce4 45 64]
theorem pk_enc (l : List Rec) (a s : UInt64) : Brain.pk a s (enc l) = enc (l ++ [pk4 a s]) := rcd_enc l 2 a s (s >>> 32)
theorem ce_enc (l : List Rec) (i s : UInt64) : Brain.ce i s (enc l) = enc (l ++ [ce4 i s]) := pk_enc l _ s
theorem cp_enc (l : List Rec) (a b n : UInt64) : cp a b n (enc l) = enc (l ++ [r4 1 a b n]) := rcd_enc l 1 a b n
theorem run_enc (l : List Rec) (k n : UInt64) : Brain.run k n (enc l) = enc (l ++ [r4 3 k n 0]) := rcd_enc l 3 k n 0
theorem nxt_enc (l : List Rec) (f a n : UInt64) : Brain.nxt f a n (enc l) = enc (l ++ nxt4 f a n) := by unfold Brain.nxt; rw [ce_enc, cp_enc, cp_enc, run_enc]; simp [nxt4]
theorem tell_enc (l : List Rec) (w k u n a v : UInt64) : tell w k u n a v (enc l) = enc (l ++ tell4 w k u n a v) := by unfold tell; rw [ce_enc, ce_enc, ce_enc, pk_enc, nxt_enc]; simp [tell4]
theorem more_enc (l : List Rec) (w : What) : w.more (enc l) = enc (l ++ more4 w) := by
  cases w with
  | next => exact tell_enc ..
  | much => exact tell_enc ..
  | file n t => show Brain.want n t (enc l) = _; unfold Brain.want; rw [ce_enc, ce_enc, nxt_enc]; simp [more4]
  | run p n => show exec p n (enc l) = _; unfold exec; rw [run_enc, nxt_enc]; simp [more4]
def copy4 (c : Copy) : Rec := r4 1 c.1 c.2.1 c.2.2
theorem recs_enc (l : List Copy) : recs l = enc (l.map copy4) := by
  have : ∀ (l : List Copy) (m : List Rec), l.foldl (fun o c => cp c.1 c.2.1 c.2.2 o) (enc m) = enc (m ++ l.map copy4) := by
    intro l; induction l with
    | nil => intro m; simp
    | cons c l ih => intro m; rw [List.foldl_cons, cp_enc, ih]; simp [copy4]
  exact this l []
theorem who_enc (l : List Rec) (b st : Text) : who 54 (len st) rAW 64 (cp (bODY + len b) sCA (len st) (enc l)) = enc (l ++ self4 b st) := by
  unfold who; rw [show (if (54 : UInt64) == 0 then (7 : UInt64) else if (54 : UInt64) == 53 then 8 else 32) = 32 from rfl, cp_enc, ce_enc, ce_enc, ce_enc, ce_enc]; simp [self4]
/-- all its records -/
def Ask.recs4 (a : Ask) : List Rec := a.l.map copy4 ++ (self4 a.b a.st ++ more4 a.w)
theorem ask_enc (a : Ask) : a.bytes = answer (enc a.recs4) (a.b ++ a.st) := by
  unfold Ask.bytes Ask.recs4; rw [recs_enc, who_enc, more_enc, List.append_assoc]
theorem more4_len (w : What) : (more4 w).length ≤ 8 := by cases w <;> simp [more4, tell4, nxt4]
theorem answer_eq {r b : Text} (hr : r.length ≤ 1008) (hb : b.length < 2 ^ 32) : answer r b = (UInt64.ofNat (r.length / 16)).toUInt8 :: 0 :: (r ++ (List.replicate (1022 - r.length) 0 ++ b)) := by
  have nu : ∀ (n : Nat) (k : UInt64) (o : Text), k.toNat ≤ n → Brain.nulls n k o = o ++ List.replicate k.toNat 0 := by
    intro n; induction n with
    | zero => intro k o h; rw [show k.toNat = 0 by omega]; simp [Brain.nulls]
    | succ n ih =>
      intro k o h; unfold Brain.nulls; split
      · rename_i z; rw [beq_iff_eq] at z; rw [z]; simp
      · rename_i z; rw [beq_iff_eq, ← UInt64.toNat_inj] at z; have z : k.toNat ≠ 0 := z
        have q : (k - 1).toNat = k.toNat - 1 := sub_nat (by show 1 ≤ _; omega)
        rw [ih _ _ (by omega), q, put_eq]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero z
        rw [hm, List.append_assoc]; rfl
  have l : (1022 - len r).toNat = 1022 - r.length := by rw [sub_nat (by rw [Parse.len_eq (by omega)]; show _ ≤ 1022; omega), Parse.len_eq (by omega)]; rfl
  unfold Brain.answer; rw [Script.app_all _ _ hb, nu _ _ _ (by omega), Script.app_all _ _ (by omega), l, show len r / 16 = UInt64.ofNat (r.length / 16) from UInt64.toNat_inj.1 (by rw [UInt64.toNat_div, Parse.len_eq (by omega), UInt64.toNat_ofNat']; show _ / 16 = _; omega)]
  simp [put_eq]
theorem answer_inj {r r' b b' : Text} (h : answer r b = answer r' b') (hr : r.length ≤ 1008) (hr' : r'.length ≤ 1008) (m : r.length % 16 = 0) (m' : r'.length % 16 = 0) (hb : b.length < 2 ^ 32) (hb' : b'.length < 2 ^ 32) : r = r' ∧ b = b' := by
  rw [answer_eq hr hb, answer_eq hr' hb'] at h
  simp only [List.cons.injEq, true_and] at h
  have e : r.length = r'.length := by
    have := congrArg UInt8.toNat h.1; simp at this; omega
  obtain ⟨h1, h2⟩ := List.append_inj h.2 e
  exact ⟨h1, (List.append_inj h2 (by simp [e])).2⟩
theorem pk4_inj {a b s s' : UInt64} (h : pk4 a s = pk4 b s') : s = s' := by
  simp only [pk4, r4, Prod.mk.injEq] at h
  have h1 := congrArg UInt32.toNat h.2.1; have h2 := congrArg UInt32.toNat h.2.2.1
  have := s.toNat_lt; have := s'.toNat_lt
  apply UInt64.toNat_inj.1; simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h1 h2; omega
theorem low_inj {a b : UInt64} (h : a.toUInt32 = b.toUInt32) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) : a = b := by
  have h := congrArg UInt32.toNat h; apply UInt64.toNat_inj.1; simp at h; omega
def phase : What → UInt64 | .much | .next => 6 | .file .. => 22 | .run .. => 5
theorem at_3 (l : List Rec) (w : What) : (l ++ more4 w).reverse[3]? = some (ce4 4 (phase w)) := by cases w <;> simp [more4, tell4, nxt4, phase]
theorem at_7 (l : List Rec) : (l ++ more4 .next).reverse[7]? = some (ce4 41 54) ∧ (l ++ more4 .much).reverse[7]? = some (ce4 41 53) := by constructor <;> simp [more4, tell4, nxt4]
theorem more4_inj {l l' : List Rec} {w w' : What} (h : l ++ more4 w = l' ++ more4 w') (g : ∀ p n, w = .run p n → n.toNat < 2 ^ 32 ∧ p.toNat < 2 ^ 32) (g' : ∀ p n, w' = .run p n → n.toNat < 2 ^ 32 ∧ p.toNat < 2 ^ 32) : l = l' ∧ w = w' := by
  have e := congrArg (fun z => z.reverse[3]?) h; rw [at_3, at_3] at e
  have e := pk4_inj (Option.some.inj e)
  have same : ∀ {v v' : What}, l ++ more4 v = l' ++ more4 v' → (more4 v).length = (more4 v').length → l = l' ∧ more4 v = more4 v' := fun h k => List.append_inj' h k
  cases w <;> cases w' <;> first | exact absurd e (show (6 : UInt64) ≠ 22 by decide) | exact absurd e (show (6 : UInt64) ≠ 5 by decide) | exact absurd e (show (22 : UInt64) ≠ 6 by decide) | exact absurd e (show (22 : UInt64) ≠ 5 by decide) | exact absurd e (show (5 : UInt64) ≠ 6 by decide) | exact absurd e (show (5 : UInt64) ≠ 22 by decide) | skip
  · exact ⟨(same h rfl).1, rfl⟩
  · have e := congrArg (fun z => z.reverse[7]?) h; rw [(at_7 l).1, (at_7 l').2] at e; exact absurd (pk4_inj (Option.some.inj e)) (by decide)
  · have e := congrArg (fun z => z.reverse[7]?) h; rw [(at_7 l).2, (at_7 l').1] at e; exact absurd (pk4_inj (Option.some.inj e)) (by decide)
  · exact ⟨(same h rfl).1, rfl⟩
  · obtain ⟨h1, h2⟩ := same h rfl
    simp only [more4, List.cons_append, List.nil_append, List.cons.injEq] at h2
    exact ⟨h1, by rw [pk4_inj h2.1, pk4_inj h2.2.1]⟩
  · obtain ⟨h1, h2⟩ := same h rfl
    simp only [more4, List.cons_append, List.nil_append, List.cons.injEq, r4, Prod.mk.injEq] at h2
    obtain ⟨a1, a2⟩ := g _ _ rfl; obtain ⟨b1, b2⟩ := g' _ _ rfl
    exact ⟨h1, by rw [low_inj h2.1.1 a2 b2, low_inj h2.1.2.1 a1 b1]⟩
theorem copies_inj : ∀ (l l' : List Copy), (∀ c ∈ l, Allowed c) → (∀ c ∈ l', Allowed c) → l.map copy4 = l'.map copy4 → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (c1, c2, c3) :: l, (d1, d2, d3) :: l', al, al', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have p := al _ (List.mem_cons_self ..); have q := al' _ (List.mem_cons_self ..); unfold Allowed at p q; dsimp only at p q
    have e := h.1; simp only [copy4, r4, Prod.mk.injEq] at e
    rw [low_inj e.1 (by omega) (by omega), low_inj e.2.1 (by omega) (by omega), low_inj e.2.2.1 (by omega) (by omega), copies_inj l l' (fun c h => al c (List.mem_cons_of_mem _ h)) (fun c h => al' c (List.mem_cons_of_mem _ h)) h.2]
/-- **an answer asks for one thing only** -/
theorem ask_inj {a a' : Ask} (g : a.Good) (g' : a'.Good) (h : a.bytes = a'.bytes) : a = a' := by
  have L : ∀ a : Ask, a.Good → (enc a.recs4).length ≤ 1008 ∧ (enc a.recs4).length % 16 = 0 ∧ (a.b ++ a.st).length < 2 ^ 32 := fun a g => by
    have := more4_len a.w; have := g.few; have := g.state; have := g.body
    have e : a.recs4.length ≤ 63 := by simp [Ask.recs4, self4]; omega
    exact ⟨by rw [enc_len]; omega, by rw [enc_len]; omega, by simp; omega⟩
  rw [ask_enc, ask_enc] at h
  obtain ⟨h1, h2⟩ := answer_inj h (L a g).1 (L a' g').1 (L a g).2.1 (L a' g').2.1 (L a g).2.2 (L a' g').2.2
  have h1 := enc_inj h1
  unfold Ask.recs4 at h1; rw [← List.append_assoc, ← List.append_assoc] at h1
  obtain ⟨h1, hw⟩ := more4_inj h1 (fun p n q => by have := g.run p n q; omega) (fun p n q => by have := g'.run p n q; omega)
  obtain ⟨h1, hs⟩ := List.append_inj' h1 rfl
  simp only [self4, List.cons.injEq] at hs
  have ls := pk4_inj hs.2.1
  have g3 := g.state; have g4 := g'.state
  have ls : a.st.length = a'.st.length := by rw [← Parse.len_eq (x := a.st) (by omega), ls, Parse.len_eq (by omega)]
  obtain ⟨hb, hst⟩ := List.append_inj' h2 ls
  have hl := copies_inj a.l a'.l g.allowed g'.allowed h1
  obtain ⟨l, b, st, w⟩ := a; obtain ⟨l', b', st', w'⟩ := a'; dsimp only at *; rw [hl, hb, hst, hw]
/-- the last answer, read back -/
def endBody (T : Text) (out : Nat) : Text := le4 out ++ (le4 T.length ++ T)
def end4 (T : Text) (st lf : UInt64) (out said : Nat) : List Rec := [r4 1 bODY rOW (len (endBody T out)), r4 1 mSG (rOW + len (endBody T out)) (UInt64.ofNat said)] ++ tell4 0 8 st lf rOW (len (endBody T out) + UInt64.ofNat said)
theorem end_enc (T : Text) (st lf : UInt64) (out said : Nat) : endBytes T st lf out said = answer (enc (end4 T st lf out said)) (endBody T out) := by
  show answer (tell 0 8 st lf rOW (len (endBody T out) + UInt64.ofNat said) (cp mSG (rOW + len (endBody T out)) (UInt64.ofNat said) (cp bODY rOW (len (endBody T out)) []))) (endBody T out) = _
  rw [show ([] : Text) = enc [] from rfl, cp_enc, cp_enc, tell_enc]; rfl
theorem end_len (T : Text) (st lf : UInt64) (out said : Nat) (hT : T.length ≤ 60000) : (enc (end4 T st lf out said)).length ≤ 1008 ∧ (enc (end4 T st lf out said)).length % 16 = 0 ∧ (endBody T out).length < 2 ^ 32 := by
  refine ⟨by rw [enc_len]; simp [end4, tell4, nxt4], by rw [enc_len]; omega, by simp [endBody, le4]; omega⟩
theorem end_inj {T : Text} (hT : T.length ≤ 60000) {st st' : UInt8} {lf lf' : UInt64} {o o' s s' : Nat} (h : endBytes T st.toUInt64 lf o s = endBytes T st'.toUInt64 lf' o' s') (h1 : lf.toNat < 2 ^ 32) (h2 : lf'.toNat < 2 ^ 32) (ho : o ≤ 900000) (ho' : o' ≤ 900000) (hs : s ≤ 900000) (hs' : s' ≤ 900000) :
    st = st' ∧ lf = lf' ∧ o = o' ∧ s = s' := by
  rw [end_enc, end_enc] at h
  obtain ⟨a1, a2, a3⟩ := end_len T st.toUInt64 lf o s hT; obtain ⟨b1, b2, b3⟩ := end_len T st'.toUInt64 lf' o' s' hT
  obtain ⟨c1, c2⟩ := answer_inj h a1 b1 a2 b2 a3 b3
  have c1 := enc_inj c1
  have oo := le4_inj (by omega) (by omega) (List.append_inj c2 rfl).1; subst oo
  simp only [end4, tell4, List.cons_append, List.nil_append, List.cons.injEq] at c1
  have e := pk4_inj c1.2.2.2.2.2.1
  have q : ∀ (st : UInt8) (lf : UInt64), lf.toNat < 2 ^ 32 → (8 + st.toUInt64 * 256 + lf * 4294967296).toNat = 8 + st.toNat * 256 + lf.toNat * 4294967296 := fun st lf hl => by
    have := st.toNat_lt; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul]; simp only [UInt8.toNat_toUInt64]; show ((8 + st.toNat * 256 % _) % _ + lf.toNat * 4294967296 % _) % _ = _; omega
  have e := congrArg UInt64.toNat e; rw [q _ _ h1, q _ _ h2] at e
  have := st.toNat_lt; have := st'.toNat_lt
  have s4 := c1.2.1; simp only [r4, Prod.mk.injEq] at s4
  have s4 := congrArg UInt64.toNat (low_inj s4.2.2.1 (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)); rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at s4
  exact ⟨UInt8.toNat_inj.1 (by omega), UInt64.toNat_inj.1 (by omega), rfl, by omega⟩
theorem end_not {a : Ask} (g : a.Good) {T : Text} (hT : T.length ≤ 60000) {st lf : UInt64} {o s : Nat} (h : a.bytes = endBytes T st lf o s) : False := by
  rw [end_enc, ask_enc] at h
  obtain ⟨a1, a2, a3⟩ := end_len T st lf o s hT
  have := more4_len a.w; have f1 := g.few; have f2 := g.state; have f3 := g.body
  have e : a.recs4.length ≤ 63 := by simp [Ask.recs4, self4]; omega
  obtain ⟨c1, -⟩ := answer_inj h (by rw [enc_len]; omega) a1 (by rw [enc_len]; omega) a2 (by simp; omega) a3
  have c1 := enc_inj c1; unfold Ask.recs4 at c1; rw [← List.append_assoc] at c1
  have k3 := congrArg (fun z => z.reverse[3]?) c1; rw [at_3] at k3
  have k7 := congrArg (fun z => z.reverse[7]?) c1
  have k3 := pk4_inj (Option.some.inj (k3.trans (show _ = some (ce4 4 6) by simp [end4, tell4, nxt4])))
  cases hw : a.w <;> rw [hw] at k3 k7
  · rw [(at_7 _).1] at k7; exact absurd (pk4_inj (Option.some.inj (k7.trans (show _ = some (ce4 41 0) by simp [end4, tell4, nxt4])))) (by decide)
  · rw [(at_7 _).2] at k7; exact absurd (pk4_inj (Option.some.inj (k7.trans (show _ = some (ce4 41 0) by simp [end4, tell4, nxt4])))) (by decide)
  · exact absurd k3 (show (22 : UInt64) ≠ 6 by decide)
  · exact absurd k3 (show (5 : UInt64) ≠ 6 by decide)
/-- **two theorems about the same start speak of the same end**: so if one of them is wrong, they contradict each other -/
theorem goes_both {D P T R R' g x M} (hT : T.length ≤ 60000) (h : Goes D P T R g x M) (h' : Goes D P T R' g x M) : ∃ g' E, R g' E ∧ R' g' E := by
  induction h with
  | much a h1 h2 h3 h4 =>
    cases h' with
    | much a' k1 k2 k3 k4 => exact ⟨_, _, h4, k4⟩
    | over st lf out said k1 => exact (end_not h3 hT (h1.symm.trans k1)).elim
    | step a' k1 k2 k3 _ => rw [ask_inj h3 k3 (h1.symm.trans k1)] at h2; exact absurd h2 k2
  | over st lf out said h1 h2 h3 h4 h5 h6 h7 =>
    cases h' with
    | much a' k1 k2 k3 => exact (end_not k3 hT (k1.symm.trans h1)).elim
    | over st' lf' out' said' k1 k2 k3 k4 k5 k6 k7 =>
      obtain ⟨rfl, rfl, e1, e2⟩ := end_inj hT (h1.symm.trans k1) h2 k2 h3 k3 h4 k4
      rw [← e1, h5] at k5; rw [← e2, h6] at k6; subst k5; subst k6; exact ⟨_, _, h7, k7⟩
    | step a' k1 k2 k3 _ => exact (end_not k3 hT (k1.symm.trans h1)).elim
  | step a h1 h2 h3 _ h4 h5 ih =>
    cases h' with
    | much a' k1 k2 k3 => rw [← ask_inj h3 k3 (h1.symm.trans k1)] at k2; exact absurd k2 h2
    | over st lf out said k1 => exact (end_not h3 hT (h1.symm.trans k1)).elim
    | step a' k1 k2 k3 _ k4 k5 =>
      cases ask_inj h3 k3 (h1.symm.trans k1)
      obtain ⟨ev, see, M', g', he⟩ := h4
      exact ih ev see M' g' he (k5 ev see M' g' he)
end Call
