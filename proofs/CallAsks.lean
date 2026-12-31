-- SPDX-License-Identifier: GPL-2.0-only
import CallSays
/-! # nano/next/call.lean: a file that it wants, and a program that it runs -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the path that is asked for: the name, and for `ls` a `/` behind it, for `find` two -/
def pathOf (w : Nat) (nm : Text) : Text := if w = 0 then nm else (if nm.getLast? = some 47 then nm else nm ++ [47]) ++ (if w = 2 then [47] else [])
/-- a name in the words, up to its 15; or none, at 0 -/
def Named (x : List UInt8) (e i : UInt64) (nm : Text) : Prop := (i = 0 ∧ nm = []) ∨ (64 ≤ i.toNat ∧ Big nm ∧ ∃ r, Seg x i e (nm ++ 15 :: r))
def endOf (x : List UInt8) (i : UInt64) : UInt64 := if i == 0 then 0 else past x i - 1
theorem Named.seg {x : List UInt8} {e i : UInt64} {nm : Text} (h : Named x e i nm) (hx : x.length < 2 ^ 32) : Seg x i (endOf x i) nm := by
  unfold endOf; rcases h with ⟨rfl, rfl⟩ | ⟨h0, hb, r, h⟩
  · exact Seg.none hx (Nat.zero_le _)
  · rw [if_neg (by rw [beq_iff_eq]; rintro rfl; exact absurd h0 (by decide))]; exact (past_eq h hb).1
/-- the words are at the same place each time -/
theorem shift {x x' : List UInt8} {e e' i : UInt64} {T r : Text} (h : Seg x wORDS e T) (h' : Seg x' wORDS e' T) (hr : Seg x i e r) (hi : 64 ≤ i.toNat) : Seg x' i e' r := by
  have l1 := h.le; have l2 := h'.le; have l3 := hr.le; have w : wORDS.toNat = 64 := rfl
  have k : (i - wORDS).toNat = i.toNat - 64 := by rw [sub_nat (by omega), w]
  have s1 := h.skip (i - wORDS) (by omega); have s2 := h'.skip (i - wORDS) (by omega)
  rw [show wORDS + (i - wORDS) = i from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, k]; omega)] at s1 s2
  rw [Seg.unique hr s1]; exact s2
theorem Named.shift {x x' : List UInt8} {e e' i : UInt64} {T nm : Text} (n : Named x e i nm) (h : Seg x wORDS e T) (h' : Seg x' wORDS e' T) : Named x' e' i nm := by
  rcases n with n | ⟨h0, hb, r, hr⟩
  · exact .inl n
  · exact .inr ⟨h0, hb, r, Call.shift h h' hr h0⟩
/-- a place for a file: 900000 bytes of `iNP`, `cOL` or `rES` -/
def Place (t : UInt64) : Prop := 0x300000 ≤ t.toNat ∧ t.toNat + 900000 ≤ 0x800000
theorem Fits.other {s : C} {T : Text} (f : Fits s T) {ph lf cu : UInt64} (o b : Text) (h1 : ph.toNat < 2 ^ 32) (h2 : lf.toNat < 2 ^ 32) (h3 : cu.toNat < 2 ^ 32) : Fits { s with ph := ph, lf := lf, cu := cu, o := o, b := b } T :=
  ⟨⟨h1, h2, f.small.a, f.small.ni, f.small.ne, f.small.ng, f.small.g0, h3, f.small.mi, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩
theorem ends47 {x : List UInt8} {i j : UInt64} {nm : Text} (h : Seg x i j nm) : (decide (i < j) && rd x (j - 1) == 47) = decide (nm.getLast? = some 47) := by
  rcases List.eq_nil_or_concat nm with rfl | ⟨a, b, rfl⟩
  · simp [Seg.nil h]
  · obtain ⟨h1, h2, -⟩ := Seg.snoc (h.of_eq (List.concat_eq_append ..)); rw [h2, Bool.eq_iff_iff]; simp [h1, eqn]
/-- the bytes that `file` writes: the path -/
theorem file_eq {x : List UInt8} {e i t : UInt64} {w : Fin 3} {h : UInt64} {s : C} {nm : Text} (hn : Named x e i nm) (hx : x.length < 2 ^ 32) :
    file x e i t (UInt64.ofNat w.val) h s = out x e 1 t (len (s.b ++ pathOf w.val nm) - len s.b) { s with ph := h, cu := i, o := Brain.path (bODY + len s.b) (len (s.b ++ pathOf w.val nm) - len s.b) s.o, b := s.b ++ pathOf w.val nm } := by
  have k := hn.seg hx; have q := ends47 k; have c := cut_at k s.b
  unfold file; dsimp only
  rw [show (if (i == 0) = true then 0 else past x i - 1) = endOf x i from rfl, c, q]
  have : (let b := if ((UInt64.ofNat w.val == 0) || decide (nm.getLast? = some 47)) = true then s.b ++ nm else put (s.b ++ nm) 47; if (UInt64.ofNat w.val == 2) = true then put b 47 else b) = s.b ++ pathOf w.val nm := by
    match w with
    | 0 => rfl
    | 1 => unfold pathOf; by_cases z : nm.getLast? = some 47 <;> simp [z, put_eq]
    | 2 => unfold pathOf; by_cases z : nm.getLast? = some 47 <;> simp [z, put_eq]
  dsimp only at this; rw [this]
theorem pathOf_len (w : Nat) (nm : Text) : (pathOf w nm).length ≤ nm.length + 2 := by
  unfold pathOf; split; omega; split <;> split <;> simp
/-- what `event` does with a file that came, or did not, before anything else: nothing, for these four -/
def Reads (h : UInt64) : Prop := h = 1 ∨ h = 3 ∨ h = 5 ∨ h = 7
def factor (h : UInt64) : Nat := if h = 7 then 8 else 9
theorem cost_no {h : UInt64} (hh : Reads h) {k : UInt64} (hk : k ≠ 1) (n v : UInt64) : cost h k n v = look := by
  rcases hh with rfl | rfl | rfl | rfl <;> unfold cost <;> simp [hk]
theorem cost_file {h : UInt64} (hh : Reads h) {n v : UInt64} (hn : n.toNat ≤ 900000) : (cost h 1 n v).toNat = Shell.look + factor h * n.toNat := by
  have a : (look + 9 * n).toNat = 65536 + 9 * n.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; show (65536 + (9 * _) % _) % _ = _; omega
  have b : (look + 8 * n).toNat = 65536 + 8 * n.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; show (65536 + (8 * _) % _) % _ = _; omega
  rcases hh with rfl | rfl | rfl | rfl
  · exact a
  · exact a
  · exact a
  · exact b
theorem le4_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le4 a = le4 b) : a = b := by
  simp only [le4, List.cons.injEq, and_true, ← UInt8.toNat_inj, Nat.toUInt8, UInt8.toNat_ofNat'] at h; omega
/-- what may come when a file was wanted -/
theorem file_only {D P N k b n' z M' g' n t} (h : Hears D P (.file n t) N (eventB k b n') z M' g') (hn : n' < 2 ^ 32) :
    (k = 1 ∧ g' = false ∧ ∃ f, D (slice N pTH.toNat n.toNat) = some f ∧ n.toNat ≤ 254 ∧ f.length ≤ 900000 ∧ Kept t.toNat f.length N M' ∧ slice M' t.toNat f.length = f ∧ b = lastOf f ∧ n' = f.length) ∨
    (k = 2 ∧ g' = false ∧ Kept t.toNat 900000 N M' ∧ (n.toNat ≤ 254 → D (slice N pTH.toNat n.toNat) = none)) ∨
    (k = 3 ∧ g' = false ∧ Kept t.toNat 900000 N M' ∧ n.toNat ≤ 254 ∧ ∃ f, D (slice N pTH.toNat n.toNat) = some f ∧ 900000 < f.length) ∨ (k = 6 ∧ g' = true ∧ Kept t.toNat 900000 N M') := by
  generalize he : eventB k b n' = ev at h
  cases h <;> simp only [eventB, List.cons.injEq, true_and] at he
  case file => exact .inl ⟨he.1, rfl, _, by assumption, by assumption, by assumption, by assumption, by assumption, he.2.1, le4_inj hn (by omega) he.2.2⟩
  case nofile => exact .inr (.inl ⟨he.1, rfl, by assumption, fun _ => by assumption⟩)
  case longname => exact .inr (.inl ⟨he.1, rfl, by assumption, fun _ => by omega⟩)
  case bigfile => exact .inr (.inr (.inl ⟨he.1, rfl, by assumption, by assumption, _, by assumption, by assumption⟩))
  case gone => exact .inr (.inr (.inr ⟨he.1, rfl, by assumption⟩))
theorem event_gone {x : List UInt8} {e n l h : UInt64} {g : Buf} {s : C} (h9 : s.ph ≠ 9) : event x e 6 n l h g s = after x e e (say x s.cu (endOf x s.cu) 10 { s with ne := 0, ng := 0, st := 2 }) := by
  unfold event; dsimp only; rw [if_neg (by simpa using h9), if_pos (by decide)]; rfl
theorem gone_event {D P T R g x M} {e n l h : UInt64} {b : Buf} (hx : Seg x wORDS e T) {s : C} {nm : Text} (hn : Named x e s.cu nm) (ln : nm.length ≤ 60000) (f : Fits s T) (h9 : s.ph ≠ 9) (ho : s.o = []) (hb : s.b = []) (hm : m x = event x e 6 n l h b s) (G : Gone R) (hg : g = true) : Goes D P T R g x M :=
  gone_ok hx (hn.seg hx.1) ln f ho hb (hm.trans (event_gone h9)) G hg
theorem none_eq_1 {k : UInt64} (h : k = 2 ∨ k = 3 ∨ k = 6) : k ≠ 1 := by rcases h with rfl | rfl | rfl <;> decide
/-- **a file is wanted**: it comes, or it is not there or too long; if its disk was taken out, `call` ends with this message alone. The work is paid -/
theorem file_ok {D P T R x M} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j N} (hM : Made j M s N) (hj : j ≤ 15) (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {i t h : UInt64} {nm : Text} (w : Fin 3) (hn : Named x e i nm) (hb : s.b.length ≤ 0x80000) (ht : Place t) (hh : Reads h)
    (hm : m x = file x e i t (UInt64.ofNat w.val) h s) (m1 : s.lf.toNat < Shell.look → R false .much) (m2 : ∀ f', D (pathOf w.val nm) = some f' → f'.length ≤ 900000 → s.lf.toNat < Shell.look + factor h * f'.length → R false .much)
    (got : ∀ x' e' M' f' lf z, D (pathOf w.val nm) = some f' → f'.length ≤ 900000 → Seg x' wORDS e' T → Seg x' (e' + l4 x' 60) (len x') z → lf.toNat + (Shell.look + factor h * f'.length) = s.lf.toNat → Kept t.toNat f'.length N M' → slice M' t.toNat f'.length = f' →
      m x' = event x' e' 1 (UInt64.ofNat f'.length) (lastOf f').toUInt64 h (about x' (wORDS + s.a) e') { s with ph := h, lf := lf, cu := i, o := [], b := [] } → Goes D P T R false x' M')
    (lack : ∀ x' e' M' (k : Fin 2) n l lf, (k = 0 → D (pathOf w.val nm) = none) → (k = 1 → ∃ f', D (pathOf w.val nm) = some f' ∧ 900000 < f'.length) → Seg x' wORDS e' T → lf.toNat + Shell.look = s.lf.toNat → Kept t.toNat 900000 N M' →
      m x' = event x' e' (UInt64.ofNat (k.val + 2)) n l h (about x' (wORDS + s.a) e') { s with ph := h, lf := lf, cu := i, o := [], b := [] } → Goes D P T R false x' M') : Goes D P T R false x M := by
  have lx := hx.le; have lT := f.words
  have ln : nm.length ≤ 60000 := by
    have k := (hn.seg hx.1).le
    rcases hn with ⟨rfl, rfl⟩ | ⟨h0, -, r, hr⟩
    · decide
    · have a := hr.le; have b : 64 + T.length = e.toNat := lx.1; simp only [List.length_append, List.length_cons] at a; omega
  have lp := pathOf_len w.val nm
  rw [file_eq hn hx.1] at hm
  generalize hp : pathOf w.val nm = p at *
  have cu : i.toNat < 2 ^ 32 := by have := (hn.seg hx.1).le; omega
  have ll : (s.b ++ p).length < 2 ^ 32 := by simp only [List.length_append]; omega
  have lb : (len (s.b ++ p) - len s.b).toNat = p.length := by
    rw [sub_nat (by rw [Parse.len_eq ll, Parse.len_eq (by omega)]; simp), Parse.len_eq ll, Parse.len_eq (by omega)]; simp
  have F : ∀ lf : UInt64, lf.toNat < 2 ^ 32 → ∀ o b, Fits { s with ph := h, lf := lf, cu := i, o := o, b := b } T := fun lf hl o b => f.other o b (by rcases hh with rfl | rfl | rfl | rfl <;> decide) hl cu
  have h9 : h ≠ 9 := by rcases hh with rfl | rfl | rfl | rfl <;> decide
  have W : what h 1 t (len (s.b ++ p) - len s.b) = .file (len (s.b ++ p) - len s.b) t := by unfold what; rw [if_neg (by simpa using h9)]; rfl
  let c : UInt64 := if len (s.b ++ p) - len s.b < 255 then len (s.b ++ p) - len s.b else 0
  have hc : c.toNat ≤ p.length ∧ c.toNat ≤ 254 ∧ (p.length ≤ 254 → c.toNat = p.length) := by
    show (if _ then _ else _ : UInt64).toNat ≤ _ ∧ (if _ then _ else _ : UInt64).toNat ≤ _ ∧ (_ → (if _ then _ else _ : UInt64).toNat = _)
    split
    · rename_i z; rw [UInt64.lt_iff_toNat_lt, lb] at z; have z : p.length < 255 := z; rw [lb]; omega
    · rename_i z; rw [UInt64.lt_iff_toNat_lt, lb] at z; have z : ¬ p.length < 255 := z; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => by omega⟩
  have G1 := hM.put pTH c p (s' := { s with ph := h, cu := i, o := Brain.path (bODY + len s.b) (len (s.b ++ p) - len s.b) s.o, b := s.b ++ p }) (by simp only [List.length_append]; omega) hc.1 rfl rfl (.inr (.inr (by show 0x1310000 ≤ 0x1310000 ∧ 0x1310000 + _ ≤ _; omega)))
  have KN : ∀ {t n M'}, Kept t n (write N pTH.toNat (p.take c.toNat)) M' → Kept t n N M' := fun k i a b z => by
    rw [k i a b z]; exact Base.write_off _ _ _ _ (by show ¬(0x1310000 ≤ i ∧ _); omega)
  have SL : p.length ≤ 254 → slice (write N pTH.toNat (p.take c.toNat)) pTH.toNat p.length = p := fun z => by
    rw [hc.2.2 z, List.take_length]; exact Base.slice_write _ _ _
  refine go_on hx (F s.lf f.small.lf _ _) G1 (by omega) (fun _ a => absurd rfl a) (fun _ => by have := ht.2; omega) (fun _ a => absurd rfl a) hm h9 ?_
  intro k' b n' z M' g' he hn' x' e' c1 c2 c3
  rw [W] at he
  have he := file_only he hn'; rw [lb] at he
  have P0 : ∀ q : UInt64, s.lf < q → m x' = event x' e' k'.toUInt64 (UInt64.ofNat n') b.toUInt64 h (about x' (wORDS + s.a) e') (pay q { s with ph := h, cu := i, o := [], b := [] }) → R g' .much → Goes D P T R (false || g') x' M' := fun q hq hm r => by
    rw [pay_much (by exact hq)] at hm
    exact too_much c1 (s := { s with ph := 9, lf := s.lf, cu := i, o := [], b := [] }) (f.other [] [] (by decide) f.small.lf cu) (Made.none M' _ rfl rfl) (by decide) (fun a => absurd rfl a) hm rfl (by rw [Bool.false_or]; exact r)
  have P1 : ∀ q : UInt64, ¬ s.lf < q → pay q { s with ph := h, cu := i, o := [], b := [] } = { s with ph := h, lf := s.lf - q, cu := i, o := [], b := [] } := fun q hq => pay_ok (by exact hq)
  have lk : look.toNat = Shell.look := rfl
  have N1 : k' = 2 ∨ k' = 3 ∨ k' = 6 → cost h k'.toUInt64 (UInt64.ofNat n') s.ni = look := fun q => cost_no hh (by rcases q with rfl | rfl | rfl <;> decide) _ _
  rcases he with ⟨rfl, rfl, f', h1, h2, h3, h4, h5, rfl, rfl⟩ | ⟨rfl, rfl, h4, h1⟩ | ⟨rfl, rfl, h4, h2, h1⟩ | ⟨rfl, rfl, h4⟩
  · rw [SL h2] at h1
    have co := cost_file hh (n := UInt64.ofNat f'.length) (v := s.ni) (by rw [UInt64.toNat_ofNat']; omega)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at co
    by_cases q : s.lf < cost h 1 (UInt64.ofNat f'.length) s.ni
    · exact P0 _ q c3 (m2 f' h1 h3 (by rw [UInt64.lt_iff_toNat_lt, co] at q; exact q))
    · have c3 := c3.trans (congrArg (event x' e' 1 (UInt64.ofNat f'.length) (lastOf f').toUInt64 h (about x' (wORDS + s.a) e')) (P1 _ q))
      rw [UInt64.lt_iff_toNat_lt, co] at q
      exact got x' e' M' f' (s.lf - cost h 1 (UInt64.ofNat f'.length) s.ni) z h1 h3 c1 c2 (by rw [sub_nat (by rw [co]; omega), co]; omega) (KN h4) h5 c3
  · rw [show cost _ _ _ _ = look from N1 (by decide)] at c3
    by_cases q : s.lf < look
    · exact P0 _ q c3 (m1 (by rw [UInt64.lt_iff_toNat_lt] at q; exact q))
    · have c3 := c3.trans (congrArg (event x' e' _ _ _ h (about x' (wORDS + s.a) e')) (P1 _ q))
      rw [UInt64.lt_iff_toNat_lt] at q
      have l1 : (s.lf - look).toNat + Shell.look = s.lf.toNat := by rw [sub_nat (by omega)]; omega
      exact lack x' e' M' 0 (UInt64.ofNat n') b.toUInt64 (s.lf - look) (fun _ => Decidable.byCases (fun z : p.length ≤ 254 => by have := h1 z; rwa [SL z] at this) fun z => short _ (by omega)) (fun a => absurd a (by decide)) c1 l1 (KN h4) c3
  · rw [show cost _ _ _ _ = look from N1 (by decide)] at c3
    by_cases q : s.lf < look
    · exact P0 _ q c3 (m1 (by rw [UInt64.lt_iff_toNat_lt] at q; exact q))
    · have c3 := c3.trans (congrArg (event x' e' _ _ _ h (about x' (wORDS + s.a) e')) (P1 _ q))
      rw [UInt64.lt_iff_toNat_lt] at q
      have l1 : (s.lf - look).toNat + Shell.look = s.lf.toNat := by rw [sub_nat (by omega)]; omega
      exact lack x' e' M' 1 (UInt64.ofNat n') b.toUInt64 (s.lf - look) (fun a => absurd a (by decide)) (fun _ => by rwa [SL h2] at h1) c1 l1 (KN h4) c3
  · rw [show cost _ _ _ _ = look from N1 (by decide)] at c3
    by_cases q : s.lf < look
    · exact P0 _ q c3 G.much
    · have c3 := c3.trans (congrArg (event x' e' _ _ _ h (about x' (wORDS + s.a) e')) (P1 _ q))
      rw [UInt64.lt_iff_toNat_lt] at q
      have l1 : (s.lf - look).toNat + Shell.look = s.lf.toNat := by rw [sub_nat (by omega)]; omega
      have c4 : m x' = event x' e' 6 (UInt64.ofNat n') b.toUInt64 h (about x' (wORDS + s.a) e') { s with ph := h, lf := s.lf - look, cu := i, o := [], b := [] } := c3
      exact gone_event c1 (hn.shift hx c1) ln (F (s.lf - look) (by have := f.small.lf; omega) [] []) h9 rfl rfl c4 G rfl
end Call
