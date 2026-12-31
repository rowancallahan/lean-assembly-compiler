-- SPDX-License-Identifier: GPL-2.0-only
import CallCounts
/-! # nano/next/call.lean: `wc` with files -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the row of a file whose name is at `p.1` -/
def rowOf (p : UInt64 × Text × Text) : Row := ⟨p.1, p.2.1, p.2.2.count 10, Tool.wc.wordsIn false p.2.2, p.2.2.length⟩
def totalOf (ps : List (UInt64 × Text × Text)) : Row := ⟨0, txt "total", (ps.map fun p => (rowOf p).a).sum, (ps.map fun p => (rowOf p).b).sum, (ps.map fun p => (rowOf p).c).sum⟩
theorem flat_congr {A B : Type} {l : List A} {f g : A → List B} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]
theorem words_le (t : Text) : ∀ b, Tool.wc.wordsIn b t ≤ t.length := by
  induction t with
  | nil => intro b; simp [Tool.wc.wordsIn]
  | cons c t ih => intro b; unfold Tool.wc.wordsIn; have := ih false; have := ih true; have := ih b; simp only [List.length_cons]; split; omega; split; split <;> omega; omega
theorem of_row (p : UInt64 × Text × Text) (c : UInt8) : (rowOf p).of c = Tool.wc.countOf p.2.2 c := rfl
theorem of_total (ps : List (UInt64 × Text × Text)) (c : UInt8) : (totalOf ps).of c = ((ps.map (·.2)).map fun (_, i) => Tool.wc.countOf i c).sum := by
  rw [List.map_map]; unfold Row.of totalOf Tool.wc.countOf
  by_cases h1 : c = 108
  · subst h1; rfl
  · by_cases h2 : c = 119
    · subst h2; rfl
    · rw [if_neg h1, if_neg h2]; refine congrArg List.sum (List.map_congr_left fun p _ => ?_); show p.2.2.length = if _ then _ else _; rw [if_neg h1, if_neg h2]
/-- **the lines are those of the specification** -/
theorem counts_eq {args opts : List Text} {l : List (UInt8 × Text)} (ho : options (txt "lwcm") [] [] opts = some (l, args)) (sev : Bool) (ps : List (UInt64 × Text × Text)) :
    Operands.counts opts sev (ps.map (·.2)) = (let w := if ¬ sev = true ∧ (asked l).length = 1 then 1 else (digits (ps.map (·.2.2.length)).sum).length
      ((ps.map rowOf ++ if sev = true then [totalOf ps] else []).flatMap (Row.text (chosen l) w))) := by
  unfold Operands.counts; rw [ho]; dsimp only [Option.map_some, Option.getD_some]
  have ma : (ps.map (·.2)).map (·.2.length) = ps.map (·.2.2.length) := by rw [List.map_map]; rfl
  rw [ma, List.flatMap_append]
  change (List.flatMap _ _ ++ _) = _
  have as : (if ((txt "lwmc").filter fun c => (valueOf c l).isSome) = [] then txt "lwc" else (txt "lwmc").filter fun c => (valueOf c l).isSome) = asked l := rfl
  rw [as]
  generalize (if ¬ sev = true ∧ (asked l).length = 1 then 1 else (digits (ps.map (·.2.2.length)).sum).length) = w
  have co := (columns l).1 w
  congr 1
  · rw [List.flatMap_map, List.flatMap_map]; refine flat_congr fun p _ => ?_
    rw [co, show ((asked l).map fun c => padded w ((rowOf p).of c)) = ((asked l).map (Tool.wc.countOf p.2.2)).map (padded w) by rw [List.map_map]; exact List.map_congr_left fun c _ => congrArg (padded w) (of_row p c)]; rfl
  · cases sev
    · rfl
    · simp only [if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [co, show ((asked l).map fun c => padded w ((totalOf ps).of c)) = ((asked l).map fun c => ((ps.map (·.2)).map fun (_, i) => Tool.wc.countOf i c).sum).map (padded w) by
        rw [List.map_map]; exact List.map_congr_left fun c _ => congrArg (padded w) (of_total ps c)]; rfl
theorem part_wc {x : List UInt8} {n q : UInt64} {g : Buf} {s : C} (kg : kIND g = 119) : part x n q g s = { s with th := s.th + 1, e := three x (q + 1) (w4 s.cu s.e) } := by unfold part; dsimp only; rw [kg]; rfl
/-- the files so far: where their names are, and their numbers -/
def Counted (T : Text) (l : List (Text × Text)) (s : C) : Prop := ∃ ps : List (UInt64 × Text × Text), ps.map (·.2) = l ∧ s.th.toNat = l.length ∧ s.e = (ps.map rowOf).flatMap Row.enc ∧ ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1.toNat < 2 ^ 32 ∧ p.2.2.length ≤ 900000 ∧ ∀ x e, Seg x wORDS e T → Named x e p.1 p.2.1
theorem counted_keeps (k : UInt64) (T : Text) : Keeps 5 k (fun l s _ => Counted T l s) :=
  ⟨fun {l s N s' N'} ⟨ps, a, b, c, d⟩ _ e2 _ _ e5 _ => ⟨ps, a, by rw [e2]; exact b, by rw [e5]; exact c, d⟩, fun _ => by show 0x400000 ≤ 0x400000 ∧ 0x400000 + 900000 ≤ 0x800000; omega⟩
theorem rows_len (q : List Row) : (q.flatMap Row.enc).length = 16 * q.length := by
  induction q with | nil => rfl | cons a q ih => rw [List.flatMap_cons, List.length_append, ih]; show 16 + _ = _; simp only [List.length_cons]; omega
/-- what `wc` gives without options -/
theorem wc_gives (f : Text) : Tool.wc.spec [] [] f = (0, padded 7 (f.count 10) ++ ([32] ++ (padded 7 (Tool.wc.wordsIn false f) ++ ([32] ++ (padded 7 f.length ++ [10]))))) := by
  simp [Tool.wc.spec, options, valueOf, Tool.wc.row, Tool.wc.countOf, List.intercalate]
theorem padded_len {n : Nat} (h : n ≤ 900000) : (padded 7 n).length = 7 := by
  have := digits_len 6 n (by omega); unfold padded; rw [List.length_append, List.length_replicate]; omega
/-- **a file has come: `wc` runs on it, and its three numbers are kept** -/
theorem came_wc {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (pl : placeOf J.n = 102) (hc : letter J.n = 119) {l : List (UInt8 × Text)} {ops fr names bk : List Text} (S' : Set' J l ops fr names bk) (nl : names.length ≤ 60000) (gv : ∀ i : Text, i.length ≤ 900000 → Gives J.n Tool.wc.spec (front 0 [] 0 ++ i) [] [] i)
    {lf0 : Nat} (lb : lf0 ≤ 120000000) : Came J D fr P R 5 names lf0 (fun l s _ => Counted J.T l s) := by
  intro ps nm rest f hn hD hf x e M s hx md hl ho hb hph hcu hI sl hm go
  have am := S'.args
  have am1 : J.args = (fr ++ ps) ++ nm :: (rest ++ bk) := by rw [am, hn]; simp
  have hT := md.same.fits.words
  have pg := prog_nat k.known
  obtain ⟨rs, i1, i2, i3, i4⟩ := hI
  have fn : (UInt64.ofNat f.length).toNat = f.length := by rw [UInt64.toNat_ofNat']; omega
  have le : posOf J (fr ++ (ps ++ [nm])) ≤ 60000 := by
    have := pos_le k (a := fr ++ (ps ++ [nm])) (b := rest ++ bk) (by rw [am, hn]; simp); have := k.ends.2; omega
  have lE : lf0 - (Shell.look + 9 * f.length) + (Shell.look + 9 * f.length) = lf0 := by omega
  have few : (thereOf (Prompt.file D) ps).length ≤ 2000 := by
    have a : ps.length * 65536 ≤ workOf (Prompt.file D) 9 ps := work_ge (Prompt.file D) 9 ps; have b := count_all (Prompt.file D) ps; have c := md.lf; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx md.same.at_
  rw [event_5 hph, g1, if_pos hc, g4] at hm
  have there := (there_ok hD ps).1
  have Gf := gv f hf
  obtain ⟨st, hr⟩ := coded pl Gf
  rw [wc_gives] at hr; dsimp only at hr
  have w1 := words_le f false; have c1 : f.count 10 ≤ f.length := List.count_le_length
  generalize hout : padded 7 (f.count 10) ++ ([32] ++ (padded 7 (Tool.wc.wordsIn false f) ++ ([32] ++ (padded 7 f.length ++ [10])))) = o at hr
  have ol : o.length = 24 := by rw [← hout]; simp only [List.length_append, List.length_cons, List.length_nil]; rw [padded_len (by omega), padded_len (by omega), padded_len hf]
  have ff : front 0 [] (UInt64.ofNat f.length).toNat ++ slice M cOL.toNat (UInt64.ofNat f.length).toNat = front 0 [] 0 ++ f := by
    rw [fn]; rw [show slice M cOL.toNat f.length = f from sl]; rfl
  refine runs_ok hx md.same.fits md.made (by have := md.few; omega) hP (ws := []) (Seg.none hx.1 (by have := g8.le; omega)) (fun _ h => by cases h) (Nat.zero_le _) (r := cOL) (by decide) (by omega) (by have := md.room; omega) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inr (.inl rfl))) hm ?_ ?_
  · rw [ff, pg, hr]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have mo := md.over (t := 0) (n := 0) (fun i a b _ => h4 i a b (.inr (Nat.zero_le _))) (.inr ⟨rfl, rfl⟩) k.small (ph := 6) (by decide)
    obtain ⟨a1, -⟩ := S'.know x' e' s.a h2 md.same.at_
    rw [List.take_of_length_le (by simp only [List.length_cons]; omega)] at h3
    have s3 := (Seg.cons h3).2.2.1; rw [← hout] at s3
    rw [(event_6 rfl).1, part_wc (a1.trans hc), three_is s3 (by omega) (by omega) (by omega), w4_eq] at h6
    have th1 : (s.th + 1).toNat = (thereOf (Prompt.file D) ps).length + 1 := by rw [UInt64.toNat_add, i2]; show (_ + 1) % _ = _; omega
    have en : (s.e ++ le4 s.cu.toNat) ++ (le4 (f.count 10) ++ (le4 (Tool.wc.wordsIn false f) ++ le4 f.length)) = ((rs ++ [(s.cu, nm, f)]).map rowOf).flatMap Row.enc := by rw [i3, List.map_append, List.flatMap_append]; simp [Row.enc, rowOf]
    have rl : rs.length = (thereOf (Prompt.file D) ps).length := by rw [← i1, List.length_map]
    have M1 := (mo.change (s' := { s with ph := 6, th := s.th + 1, e := (s.e ++ le4 s.cu.toNat) ++ (le4 (f.count 10) ++ (le4 (Tool.wc.wordsIn false f) ++ le4 f.length)), o := [], b := [] }) (N' := M') rfl rfl rfl rfl rfl rfl rfl rfl md.same.fits.small.ne (by show (s.th + 1).toNat < _; omega) md.same.fits.small.co md.same.fits.small.st
      (by show (s.e ++ le4 s.cu.toNat ++ _).length ≤ _; rw [en, rows_len]; simp; omega) (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (fun i hi => rfl) k.small).got hD le
    rw [lE] at M1
    refine go x' e' M' _ 0 M' h2 M1 ⟨rs ++ [(s.cu, nm, f)], by rw [List.map_append, i1]; rfl, by rw [List.length_append]; exact th1, en, fun p hp => ?_⟩ rfl h6
    rcases List.mem_append.1 hp with h | h
    · exact i4 p h
    · rw [List.mem_singleton.1 h]
      exact ⟨by intro q; dsimp only at q; rw [q] at hcu; exact absurd hcu (by show 0 ≠ _; omega), md.same.fits.small.cu, hf, fun x e h => (word_at k am1 h (u := s.cu) hcu).1⟩
  · rw [ff, pg, hr]; intro x' e' M' k' l' h1; simp only [List.length_cons] at h1; omega
theorem sum_all (j : UInt64) (hj : j = 4 ∨ j = 8 ∨ j = 12) (rs : List Row) (ok : ∀ r ∈ rs, r.a < 2 ^ 32 ∧ r.b < 2 ^ 32 ∧ r.c < 2 ^ 32) (hl : 16 * rs.length < 2 ^ 31) (hs : (rs.map fun r => r.nth j.toNat).sum < 2 ^ 64) :
    (sum (len' (rs.flatMap Row.enc)) (rs.flatMap Row.enc) j 0).toNat = (rs.map fun r => r.nth j.toNat).sum := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have := sum_ok j hj (r :: rs) (len' ((r :: rs).flatMap Row.enc)) [] j 0 ok (by simp) (by unfold len'; rw [rows_len]; simp only [List.length_cons]; omega) (by simpa using hl) (by simpa using hs)
    rw [List.nil_append] at this; rw [this]; simp
theorem lines_all {x : List UInt8} (hx : x.length < 2 ^ 32) (l w : UInt64) (hw : w.toNat ≤ 4096) (rs : List Row) (o : Text) (ok : ∀ r ∈ rs, r.Ok x) (hl : 16 * rs.length < 2 ^ 31) : lines (len' (rs.flatMap Row.enc)) x (rs.flatMap Row.enc) 0 l w o = o ++ rs.flatMap (Row.text l w.toNat) := by
  cases rs with
  | nil => simp [len', lines]
  | cons r rs =>
    have := lines_ok hx l w hw (r :: rs) (len' ((r :: rs).flatMap Row.enc)) [] 0 o ok rfl (by unfold len'; rw [rows_len]; simp only [List.length_cons]; omega) (by simpa using hl)
    rw [List.nil_append] at this; exact this
theorem text_len (l : UInt64) {w : Nat} (hw : w ≤ 11) (r : Row) (h : r.a < 10 ^ 10 ∧ r.b < 10 ^ 10 ∧ r.c < 10 ^ 10) : (r.text l w).length ≤ 50 + r.nm.length := by
  have c : ∀ f y v, v < 10 ^ 10 → (colT f y w v).length ≤ 12 := fun f y v h => by
    have := digits_len 10 v h; unfold colT padded; split; simp; split <;> simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] <;> omega
  have := c 0 (l &&& 4) _ h.1; have := c (l &&& 4) (l &&& 8) _ h.2.1; have := c (l &&& 12) (l &&& 16) _ h.2.2; have := c (l &&& 28) (l &&& 32) _ h.2.2
  unfold Row.text; simp only [List.length_append, List.length_cons, List.length_nil]; omega
theorem flat_len {A : Type} (f : A → Text) (g : A → Nat) (l : List A) (h : ∀ a ∈ l, (f a).length ≤ g a) : (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); omega
theorem sum_le {A : Type} (f g : A → Nat) (l : List A) (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); omega
theorem one_le {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with | nil => cases h | cons a l ih => rw [List.sum_cons]; rcases List.mem_cons.1 h with h | h; omega; have := ih h; omega
theorem fifty (ps : List (UInt64 × Text × Text)) : ((ps.map rowOf).map fun r => 50 + r.nm.length).sum = 50 * ps.length + (ps.map fun p => p.2.1.length).sum := by
  induction ps with | nil => rfl | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; show 50 + p.2.1.length + _ = _; omega
/-- **what `call` writes for `wc`** is what the specification says -/
theorem counts_ok {x : List UInt8} {e : UInt64} {T : Text} (hx : Seg x wORDS e T) {g : Buf} {s : C} {there : List (Text × Text)} (I : Counted T there s) {l : List (UInt8 × Text)} (lt : lET g = bits l 0) {many : Nat} (mn : mANY g = UInt64.ofNat many) (m1 : 1 ≤ many) (m2 : many ≤ 60000) {opts args : List Text} (ho : options (txt "lwcm") [] [] opts = some (l, args))
    (few : there.length ≤ 2000) (all : (there.map fun p => p.2.length).sum ≤ 20000000) (names : (there.map fun p => p.1.length).sum ≤ 60000) (hb : s.b.length ≤ 0x40000) :
    ∃ b', b' = s.b ++ Operands.counts opts (decide (1 < many)) there ∧ (Operands.counts opts (decide (1 < many)) there).length ≤ 200000 ∧ counts x e g s = ready x e { s with ne := len b' - len s.b, st := if s.mi = 0 then 0 else bAD g, e := [], o := cp (bODY + len s.b) rES (len b' - len s.b) s.o, b := b' } := by
  obtain ⟨ps, i1, i2, i3, i4⟩ := I
  subst i1
  rw [List.length_map] at few i2
  have al : (ps.map fun p => p.2.2.length).sum ≤ 20000000 := by rw [List.map_map] at all; exact all
  have nn : (ps.map fun p => p.2.1.length).sum ≤ 60000 := by rw [List.map_map] at names; exact names
  have one : ∀ p ∈ ps, (rowOf p).a ≤ p.2.2.length ∧ (rowOf p).b ≤ p.2.2.length ∧ (rowOf p).c ≤ p.2.2.length := fun p _ => ⟨List.count_le_length, words_le _ _, Nat.le_refl _⟩
  have each : ∀ p ∈ ps, p.2.2.length ≤ 20000000 := fun p hp => Nat.le_trans (one_le (List.mem_map.2 ⟨p, hp, rfl⟩)) al
  have ok3 : ∀ r ∈ ps.map rowOf, r.a < 2 ^ 32 ∧ r.b < 2 ^ 32 ∧ r.c < 2 ^ 32 := fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr; have := one p hp; have := each p hp; omega
  have sa := Nat.le_trans (sum_le (fun p => (rowOf p).a) (fun p => p.2.2.length) ps fun p hp => (one p hp).1) al
  have sb := Nat.le_trans (sum_le (fun p => (rowOf p).b) (fun p => p.2.2.length) ps fun p hp => (one p hp).2.1) al
  have sc := Nat.le_trans (sum_le (fun p => (rowOf p).c) (fun p => p.2.2.length) ps fun p hp => (one p hp).2.2) al
  have t4 : (sum (len' s.e) s.e 4 0).toNat = (ps.map fun p => (rowOf p).a).sum := by
    rw [i3, sum_all 4 (.inl rfl) _ ok3 (by simp; omega) (by rw [List.map_map]; exact Nat.lt_of_le_of_lt sa (by decide)), List.map_map]; rfl
  have t8 : (sum (len' s.e) s.e 8 0).toNat = (ps.map fun p => (rowOf p).b).sum := by
    rw [i3, sum_all 8 (.inr (.inl rfl)) _ ok3 (by simp; omega) (by rw [List.map_map]; exact Nat.lt_of_le_of_lt sb (by decide)), List.map_map]; rfl
  have t12 : (sum (len' s.e) s.e 12 0).toNat = (ps.map fun p => (rowOf p).c).sum := by
    rw [i3, sum_all 12 (.inr (.inr rfl)) _ ok3 (by simp; omega) (by rw [List.map_map]; exact Nat.lt_of_le_of_lt sc (by decide)), List.map_map]; rfl
  have few1 : mANY g < 2 ↔ ¬ (decide (1 < many) = true) := by rw [mn, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]; show many < 2 ↔ _; omega
  rw [counts_eq ho]; dsimp only
  have t12' : (sum (len' s.e) s.e 12 0).toNat = (ps.map (·.2.2.length)).sum := t12
  have dg : (digits (ps.map (·.2.2.length)).sum).length ≤ 11 := digits_len 10 _ (Nat.lt_of_le_of_lt al (by decide))
  have W : (if (decide (mANY g < 2) && (chosen l == 4 || chosen l == 8 || chosen l == 16 || chosen l == 32)) = true then 1 else digitCount 20 (sum (len' s.e) s.e 12 0)).toNat = if ¬ decide (1 < many) = true ∧ (asked l).length = 1 then 1 else (digits (ps.map (·.2.2.length)).sum).length := by
    have : ((decide (mANY g < 2) && (chosen l == 4 || chosen l == 8 || chosen l == 16 || chosen l == 32)) = true) ↔ (¬ decide (1 < many) = true ∧ (asked l).length = 1) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, few1, (columns l).2]; simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
    by_cases q : ¬ decide (1 < many) = true ∧ (asked l).length = 1
    · rw [if_pos (this.2 q), if_pos q]; rfl
    · rw [if_neg (fun z => q (this.1 z)), if_neg q, digitCount_eq 20 _ (by rw [t12']; exact Nat.lt_of_le_of_lt al (by decide)) (by decide) (by decide), t12']
  have W11 : (if ¬ decide (1 < many) = true ∧ (asked l).length = 1 then 1 else (digits (ps.map (·.2.2.length)).sum).length) ≤ 11 := by split; decide; exact dg
  have U : (if mANY g < 2 then s.e else w4 (sum (len' s.e) s.e 12 0) (w4 (sum (len' s.e) s.e 8 0) (w4 (sum (len' s.e) s.e 4 0) (w4 0 s.e)))) = (ps.map rowOf ++ if decide (1 < many) = true then [totalOf ps] else []).flatMap Row.enc := by
    by_cases q : decide (1 < many) = true
    · rw [if_neg (fun z => few1.1 z q), if_pos q, w4_eq, w4_eq, w4_eq, w4_eq, t4, t8, t12, i3, List.flatMap_append]; simp [Row.enc, totalOf]
    · rw [if_pos (few1.2 q), if_neg q, List.append_nil, i3]
  have cl : (if (bits l 0 &&& 60 == 0) = true then 44 else bits l 0 &&& 60) = chosen l := by unfold chosen; simp only [beq_iff_eq]
  have okx : ∀ r ∈ ps.map rowOf ++ (if decide (1 < many) = true then [totalOf ps] else []), r.Ok x := fun r hr => by
    rcases List.mem_append.1 hr with h | h
    · have o3 := ok3 r h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨j1, j2, j3, j4⟩ := i4 p hp
      refine ⟨⟨j2, o3⟩, fun q => absurd q j1, fun q => ?_⟩
      have := (j4 x e hx).seg hx.1; unfold endOf at this; rw [if_neg (by simpa using j1)] at this; exact this
    · split at h
      · rw [List.mem_singleton.1 h]; exact ⟨⟨by show 0 < _; decide, Nat.lt_of_le_of_lt sa (by decide), Nat.lt_of_le_of_lt sb (by decide), Nat.lt_of_le_of_lt sc (by decide)⟩, fun _ => rfl, fun q => absurd rfl q⟩
      · cases h
  have lr : (ps.map rowOf ++ (if decide (1 < many) = true then [totalOf ps] else [])).length ≤ 2001 := by rw [List.length_append, List.length_map]; split <;> simp <;> omega
  have tl : ((ps.map rowOf ++ if decide (1 < many) = true then [totalOf ps] else []).flatMap (Row.text (chosen l) (if ¬ decide (1 < many) = true ∧ (asked l).length = 1 then 1 else (digits (ps.map (·.2.2.length)).sum).length))).length ≤ 200000 := by
    refine Nat.le_trans (flat_len _ (fun r => 50 + r.nm.length) _ fun r hr => text_len _ W11 r ?_) ?_
    · rcases List.mem_append.1 hr with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; have := one p hp; have := each p hp; omega
      · split at h
        · rw [List.mem_singleton.1 h]; exact ⟨Nat.lt_of_le_of_lt sa (by decide), Nat.lt_of_le_of_lt sb (by decide), Nat.lt_of_le_of_lt sc (by decide)⟩
        · cases h
    · rw [List.map_append, List.sum_append]
      have a : ((ps.map rowOf).map fun r => 50 + r.nm.length).sum = 50 * ps.length + (ps.map fun p => p.2.1.length).sum := fifty ps
      have b : ((if decide (1 < many) = true then [totalOf ps] else []).map fun r => 50 + r.nm.length).sum ≤ 55 := by split; exact Nat.le_of_eq rfl; exact Nat.zero_le _
      omega
  refine ⟨_, rfl, tl, ?_⟩
  unfold counts; dsimp only
  rw [lt, cl, U, lines_all hx.1 _ _ (by rw [W]; omega) _ _ okx (by omega), W]
  simp only [beq_iff_eq]
theorem bytes_work (fl : Text → Except Text Text) (ps : List Text) : 9 * ((thereOf fl ps).map fun p => p.2.length).sum ≤ workOf fl 9 ps := by
  unfold workOf; generalize thereOf fl ps = l
  have : ∀ l : List (Text × Text), 9 * (l.map fun p => p.2.length).sum ≤ (l.map fun p => Shell.look + 9 * p.2.length).sum := by
    intro l; induction l with | nil => simp | cons p l ih => simp only [List.map_cons, List.sum_cons]; omega
  have := this l; omega
theorem names_size (fl : Text → Except Text Text) (ps : List Text) : ((thereOf fl ps).map fun p => p.1.length).sum ≤ Shell.size ps := by
  induction ps with
  | nil => simp [thereOf]
  | cons n ps ih =>
    have s : Shell.size (n :: ps) = n.length + 1 + Shell.size ps := by simp [Shell.size]
    unfold thereOf at *; rw [List.filterMap_cons]; cases h : fl n <;> dsimp only
    · omega
    · simp only [List.map_cons, List.sum_cons]; omega
/-- the specification for it -/
def wcGave (t : Tool) (bad : UInt8) (fl : Text → Except Text Text) (opts names : List Text) (inp : Option Text) : Gave :=
  if 250 < opts.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if names = [] then (match inp with | some i => Operands.ofPair (t opts [] i) 0 | none => Operands.no "an input is wanted: a file, or |") else
  if (t opts [] []).1 ≠ 0 ∨ 900000 < (t opts [] []).2.length then Operands.ofPair (t opts [] []) 0 else
  ⟨if missingOf fl names = [] then 0 else bad, Operands.counts opts (decide (1 < names.length)) (thereOf fl names), (missingOf fl names).flatten, workOf fl 9 names⟩
theorem wc_eq {n : Text} {t : Tool} {k : Takes} {c : UInt64} (hc : UInt64.ofNat (letterOf k).toNat = c) (h : c = 119) (ha : k.all = false) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (inp : Option Text) :
    Operands.gave n t k fl args inp = wcGave t k.bad fl (if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) ops inp := by
  unfold Operands.gave wcGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at ha; subst ha
  cases how with
  | counted => dsimp only [How.gets]; simp only [show (How.counted = How.one) = False from eq_false (by decide), false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
  | named g b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | given b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | two b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | _ => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
/-- **`wc` does what the specification says** -/
theorem wc_tool' {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {tk : Takes} (F : Filed n Tool.wc.spec tk) (O : Only n Tool.wc.spec) (hc : letter n = 119) (pl : placeOf n = 102) (al : tk.all = false) (fl : flagsOf n = txt "lwcm" ∧ valuesOf n = []) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have pk : Plain (letter J.n) := by unfold Plain; rw [hc]; decide
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => pk.no.2.2.2.2.2.2.2.2.2.2.2 (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q)
  rw [if_neg nc] at t1
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => O.gives J.args [] h k.big (size_args k hT) (by decide) (fun _ => rfl)) (fun h => absurd h nc) (.inl pl) hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, wc_eq t1.symm hc al _ ho, ← t2, ← t3, ← t4] at W
    change Wants D P R J (lim J.n (wcGave Tool.wc.spec (kindOf J.n).2.1 (Prompt.file D) (optsOf J.n J.args ops) ops J.inp)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [if_neg (fun q => q.elim pk.no.2.2.2.2.2.1 pk.no.2.2.2.2.2.2.1), if_neg pk.no.2.2.2.2.2.2.2.2.1]
    rw [nn] at S'
    have gets : tk.how.gets = false := plain_gets tk (by rw [← t1]; exact pk)
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx S.same.at_
    unfold wcGave at W
    have suf := options_suffix _ _ _ _ _ _ ho
    have fv : flagsOf J.n = txt "lwcm" ∧ valuesOf J.n = [] := fl
    have ot : optsOf J.n J.args ops = J.args.take (J.args.length - ops.length) := if_neg (fun q => absurd (fv.1.symm.trans q.1) (by decide))
    have own : options (txt "lwcm") [] [] (optsOf J.n J.args ops) = some (l, []) := by
      obtain ⟨p, hp⟩ := suf
      rw [ot]; refine options_own _ _ _ J.args l ops (by have h := ho; rw [← t3, ← t4, fv.1, fv.2] at h; exact h) _ ?_
      rw [← hp]; simp
    have gv0 : ∀ i : Text, i.length ≤ 900000 → Gives J.n Tool.wc.spec (front 0 [] 0 ++ i) [] [] i := fun i li => by
      have := O.gives [] i (by decide) (fun _ h => by cases h) (Nat.zero_le _) li (fun q => absurd (pl.symm.trans q) (by decide)); rw [pl] at this; exact this
    have ol := opts_big k ops
    have os := opts_size k hT ops
    simp only [Bool.false_eq_true, if_false] at hm
    by_cases c1 : 250 < (optsOf J.n J.args ops).length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed ops
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    rw [reads_plain (by rw [g1]; exact pk), g7] at hm
    have nl : ops.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    have gv : ∀ i : Text, i.length ≤ 900000 → Gives J.n Tool.wc.spec (front 0 (optsOf J.n J.args ops) 0 ++ i) (optsOf J.n J.args ops) [] i := fun i li => by
      have := O.gives (optsOf J.n J.args ops) i (by omega) ol os li (fun q => absurd (pl.symm.trans q) (by decide)); rw [pl] at this; exact this
    by_cases c3 : ops = []
    · rw [if_pos c3] at W; rw [if_pos (by rw [c3]; rfl), input_plain (by rw [g1]; exact pk), g1, g4] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm
        have li := k.small i hi
        have ni : (s.ni - 1).toNat = i.length := by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl
        dsimp only at W
        rw [if_neg (show letter J.n ≠ 115 by rw [hc]; decide)] at hm
        exact run_4 hP k ⟨pk.no.1, pk.no.2.1⟩ (.inl pl) hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g9 ol os (r := iNP) (by decide) ni (by omega) I.2 (w := 0) (gv i li) 0 hm (W.free (by rw [lim_work]; rfl))
    rw [if_neg c3] at W
    have m0 : UInt64.ofNat ops.length ≠ 0 := fun q => c3 (List.length_eq_zero_iff.1 (by have := congrArg UInt64.toNat q; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this))
    rw [if_neg m0] at hm
    have five : one (letter J.n) = 5 := by rw [hc]; decide
    refine trial_ok hP k pk pl S' hx S nl (gv [] (by decide)) hm (fun q => ?_) (fun q q1 q2 => ?_) (fun q q2 => ?_)
    · rw [if_pos q] at W; exact W.free (by rw [lim_work]; rfl)
    · exact absurd q1 (by rw [hc]; decide)
    · rw [if_neg q] at W
      intro x e M s' hx S2 e1 _ _ _ _ _ hm
      rw [five] at hm
      obtain ⟨f1, f2, f3, f4, f5⟩ := S2.fresh
      obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c3
      have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
      unfold Wants at W; rw [lim_work] at W; dsimp only at W
      have md : Mid J (Prompt.file D) 9 fr [] s.lf.toNat M s' 0 M := by rw [← e1]; exact S2.mid k S'.args f1 _ 9
      refine loop_ok G short k S'.args (.inr rfl) (counted_keeps _ J.T) (fun x e a hx ha => ?_) W.1 (came_wc hP k pl hc S' nl gv0 lb) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx md ⟨[], rfl, by rw [f2]; rfl, f4, fun _ h => by cases h⟩ ?_ hm
      · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c3).2.1⟩
      · obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := S'.know x e s.a hx md.same.at_
        have ml := md.lf
        have K := W.2 (by omega)
        have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
        have w : (if s.mi = 0 then 0 else (kindOf J.n).2.1.toUInt64) = (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64 := by
          by_cases q : s.mi = 0
          · rw [if_pos q, if_pos (mi0.1 q)]; rfl
          · rw [if_neg q, if_neg (fun z => q (mi0.2 z))]
        have pot : Pot (J.said ++ (missingOf (Prompt.file D) ops).flatten).length s.lf.toNat J.y := by
          have a := md.pot; have b := pos_le k (a := fr ++ ops) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
          exact a.mono (by omega) (Nat.le_refl _) (by omega)
        have few : (thereOf (Prompt.file D) ops).length ≤ 2000 := by
          have a : ops.length * 65536 ≤ workOf (Prompt.file D) 9 ops := work_ge (Prompt.file D) 9 ops; have b := count_all (Prompt.file D) ops; omega
        obtain ⟨b', h1, h2, h3⟩ := counts_ok hx hI g6 (many := ops.length) g7 (by have := congrArg List.length hr; simp at this; omega) nl own few (by have := bytes_work (Prompt.file D) ops; omega) (by have := names_size (Prompt.file D) ops; have := size_app (fr ++ ops) bk; have := size_app fr ops; have := size_args k hT; rw [S'.args, ← List.append_assoc] at this; omega) md.room
        rw [show finish x e s.ni 5 (about x (wORDS + s.a) e) s = counts x e (about x (wORDS + s.a) e) s by unfold finish; rw [if_neg (by decide), if_pos (by rw [g1, hc]; rfl)], h3, g2, w] at hm
        generalize Operands.counts (optsOf J.n J.args ops) (decide (1 < ops.length)) (thereOf (Prompt.file D) ops) = o at *
        have rm := md.room
        have nl' : (len b' - len s.b).toNat = o.length := by
          have a := Parse.len_eq (x := b') (by rw [h1]; simp; omega); have b := Parse.len_eq (x := s.b) (by omega); rw [h1] at a
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1, a, b]; simp)), h1, a, b]; simp
        have fs := (md.same.status (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1)).fits
        have G := md.made.put' rES o (s' := { s with ne := len b' - len s.b, st := (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64, e := [], o := cp (bODY + len s.b) rES (len b' - len s.b) s.o, b := b' }) (by simp; omega) rfl h1 (.inr (.inl (by show 0x300000 ≤ 0x600000 ∧ 0x600000 + _ ≤ _; omega)))
        refine K x e M { s with ne := len b' - len s.b, st := (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64, e := [], o := cp (bODY + len s.b) rES (len b' - len s.b) s.o, b := b' } _ _ hx hm (by dsimp only; omega) (exit_acc (s := { s with ne := len b' - len s.b, st := (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64, e := [], o := cp (bODY + len s.b) rES (len b' - len s.b) s.o, b := b' }) ⟨⟨⟨fs.small.ph, fs.small.lf, fs.small.a, fs.small.ni, by show (len b' - len s.b).toNat < _; omega, fs.small.ng, fs.small.g0, fs.small.cu, fs.small.mi, fs.small.th, fs.small.co, fs.small.st⟩, fs.words, Nat.zero_le _⟩, md.same.at_, md.same.ends, md.same.g0, md.same.low⟩ G (by have := md.few; omega) (by show b'.length ≤ _; rw [h1, List.length_append]; omega)
          (said_low md.said rfl fun i hi => Base.write_off _ _ _ _ (by show ¬ (0x600000 ≤ i ∧ i < 0x600000 + _); omega)) pot rfl (.inl ⟨by omega, nl', Base.slice_write _ _ _⟩) _)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e s'.a hx S2.same.at_; rw [List.append_nil]; exact (a2 c3).1
theorem wc_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ToolOk D P (txt "wc") :=
  wc_tool' hP short (tk := { flags := txt "lwcm", how := .counted }) ⟨only_wc.tool, rfl, by decide +kernel⟩ only_wc (by decide +kernel) (by decide +kernel) rfl ⟨rfl, rfl⟩
end Call
