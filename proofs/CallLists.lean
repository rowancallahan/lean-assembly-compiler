-- SPDX-License-Identifier: GPL-2.0-only
import CallGrep
/-! # nano/next/call.lean: `ls`, `find` and `du`: the lists of directories, one behind the other -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the list of the directory `a` -/
def listed (D : Disk) (w : Nat) (a : Text) : Except Text Text := Prompt.file D (pathOf w a)
def allOf (fl : Text → Except Text Text) (ps : List Text) : Text := ((thereOf fl ps).map (·.2)).flatten
theorem lists_eq (D : Disk) (w : Fin 3) (hw : w ≠ 0) (args : List Text) : Prompt.lists D (if w = 2 then [47] else []) args = (let ns := if args = [] then [[]] else args
    (⟨if missingOf (listed D w) ns = [] then 0 else 2, allOf (listed D w) ns, (missingOf (listed D w) ns).flatten, workOf (listed D w) 8 ns⟩ : Gave)) := by
  have p : ∀ a : Text, (if a.getLast? = some 47 then a else a ++ [47]) ++ (if w = 2 then [47] else []) = pathOf w a := fun a => by
    match w, hw with | 1, _ => rfl | 2, _ => rfl
  unfold Prompt.lists; dsimp only; simp only [p]
  generalize (if args = [] then [[]] else args : List Text) = ns
  have a1 : ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok t => some t | .error _ => none) = (thereOf (listed D w) ns).map (·.2) := by
    unfold thereOf listed; rw [List.filterMap_map, List.map_filterMap]; congr 1; funext a; dsimp only [Function.comp]; cases Prompt.file D (pathOf w a) <;> rfl
  have a2 : ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok _ => none | .error why => some (x.1 ++ why ++ [10])) = missingOf (listed D w) ns := by
    unfold missingOf listed; rw [List.filterMap_map]; congr 1
  change (⟨if ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok _ => none | .error why => some (x.1 ++ why ++ [10])) = [] then 0 else 2, ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok t => some t | .error _ => none).flatten, ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok _ => none | .error why => some (x.1 ++ why ++ [10])).flatten, (((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok t => some t | .error _ => none).map Shell.reading).sum + ((ns.map fun a => (a, Prompt.file D (pathOf w a))).filterMap fun x => match x.2 with | .ok _ => none | .error why => some (x.1 ++ why ++ [10])).length * Shell.look⟩ : Gave) = _
  rw [a1, a2]; unfold allOf workOf; rw [List.map_map]; rfl
/-- `ps`: the directories so far; `p`: so far the words are read -/
structure Mid7 (J : Job) (fl : Text → Except Text Text) (ps : List Text) (p lf0 : Nat) (M : Mem) (s : C) (j : Nat) (N : Mem) : Prop where
  same : Same J.T J.n J.pre.length J.y J.said s
  made : Made j M s N
  few : j ≤ 6
  room : s.b.length ≤ 0x40000
  lf : s.lf.toNat + workOf fl 8 ps = lf0
  mi : s.mi.toNat = (missingOf fl ps).length
  said : Said N s (J.said ++ (missingOf fl ps).flatten)
  pot : Pot ((J.said ++ (missingOf fl ps).flatten).length + 80) s.lf.toNat p
  ne : s.ne.toNat = (allOf fl ps).length
  at_ : (allOf fl ps).length ≤ 900000 → slice N rES.toNat (allOf fl ps).length = allOf fl ps
theorem all_work (fl ps) : 8 * (allOf fl ps).length ≤ workOf fl 8 ps := by
  unfold allOf workOf
  have : ∀ l : List (Text × Text), 8 * (l.map (·.2)).flatten.length ≤ (l.map fun p => Shell.look + 8 * p.2.length).sum := fun l => by
    induction l with | nil => simp | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]; omega
  have := this (thereOf fl ps); omega
def goal7 (s : C) : UInt64 := rES + (if 900000 < s.ne then 0 else s.ne)
theorem goal_at (s : C) : (goal7 s).toNat = 0x600000 + if 900000 < s.ne.toNat then 0 else s.ne.toNat := by
  unfold goal7; rw [UInt64.toNat_add]; show (0x600000 + _) % _ = _
  by_cases q : 900000 < s.ne.toNat
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_pos q]; rfl
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_neg q]; omega
theorem event_7 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (hs : s.ph = 7) : event x e 1 n l 7 g s = follow x e s.ni 7 g { s with ne := s.ne + n } ∧ ∀ k : Fin 2, event x e (UInt64.ofNat (k.val + 2)) n l 7 g s = follow x e s.ni 7 g (lacks x (UInt64.ofNat (k.val + 2)) s) := by
  refine ⟨?_, fun k => ?_⟩
  · unfold event; dsimp only; rw [hs]; rfl
  · unfold event; dsimp only; rw [hs]; match k with | 0 => rfl | 1 => rfl
/-- **one directory is asked for**: its list comes behind the others, or there is a message -/
theorem ask_7 {D P R} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {J : Job} (w : Fin 3) {ns ps rest : List Text} {nm : Text} (hns : ns = ps ++ nm :: rest) (few : ns.length ≤ 60000) {p p' lf0 : Nat} (le : p + nm.length ≤ p' ∧ p' ≤ 60000) (mu : lf0 < workOf (listed D w) 8 ns → R false .much) (lb : lf0 ≤ 120000000)
    {x e i M} {s : C} {j N} (hx : Seg x wORDS e J.T) (hn : Named x e i nm) (hi : i.toNat < 2 ^ 32) (md : Mid7 J (listed D w) ps p lf0 M s j N) (hm : m x = file x e i (goal7 s) (UInt64.ofNat w.val) 7 s)
    (cont : ∀ x' e' M' (s' : C) j N, Seg x' wORDS e' J.T → Mid7 J (listed D w) (ps ++ [nm]) p' lf0 M' s' j N → s'.cu = i → s'.a = s.a → m x' = follow x' e' s'.ni 7 (about x' (wORDS + s'.a) e') s' → Goes D P J.T R false x' M') : Goes D P J.T R false x M := by
  have T6 := md.same.fits.words
  have fs := md.same.fits
  have aw := all_work (listed D w) ps
  have l0 := md.lf; have ne := md.ne
  have tg := goal_at s; have r6 : rES.toNat = 0x600000 := rfl
  have pl1 : 0x600000 ≤ (goal7 s).toNat := by omega
  have pl2 : (goal7 s).toNat + 900000 ≤ 0x800000 := by rw [tg]; split <;> omega
  have hf := file_reads D (pathOf w nm)
  have lk : Shell.look = 65536 := rfl
  have pp := md.pot
  have wn : ∀ {c}, workOf (listed D w) 8 (ps ++ [nm]) = workOf (listed D w) 8 ps + c → s.lf.toNat < c → R false .much := fun {c} q z => by
    refine mu ?_; rw [show ns = (ps ++ [nm]) ++ rest by rw [hns]; simp, work_app, q]; omega
  have S1 : ∀ lf ne : UInt64, lf.toNat ≤ s.lf.toNat → ne.toNat < 2 ^ 32 → Same J.T J.n J.pre.length J.y J.said { s with ph := 7, lf := lf, cu := i, o := [], b := [], ne := ne } := fun lf ne hl hn =>
    ⟨⟨⟨(show (7 : UInt64).toNat < 2 ^ 32 by decide), by have := fs.small.lf; show lf.toNat < _; omega, fs.small.a, fs.small.ni, hn, fs.small.ng, fs.small.g0, hi, fs.small.mi, fs.small.th, fs.small.co, fs.small.st⟩, fs.words, fs.own⟩, md.same.at_, md.same.ends, md.same.g0, ⟨by have := md.same.low.1; show _ + 80 * lf.toNat ≤ _; omega, md.same.low.2⟩⟩
  have sd : ∀ {n M'} {s' : C}, Kept (goal7 s).toNat n N M' → n ≤ 900000 → s'.ng = s.ng → Said M' s' (J.said ++ (missingOf (listed D w) ps).flatten) := fun K' q hs => md.said.kept K' (by have := pp.1; have := pp.2; omega) (.inr (by omega)) hs
  -- the lists before it stay
  have old : ∀ {n M'}, Kept (goal7 s).toNat n N M' → (allOf (listed D w) ps).length ≤ 900000 → slice M' rES.toNat (allOf (listed D w) ps).length = allOf (listed D w) ps := fun K' q => by
    rw [Base.slice_congr (a := rES.toNat) (w := N) fun i i1 i2 => K' i (by omega) (by omega) (.inl (by rw [tg, if_neg (by omega), ne]; omega))]; exact md.at_ q
  refine file_ok hx fs md.made (by have := md.few; omega) G short w hn (by have := md.room; omega) ⟨by omega, pl2⟩ (.inr (.inr (.inr rfl))) hm ?_ ?_ ?_ ?_
  · intro q
    cases hD : listed D w nm with
    | ok f => exact wn (work_ok hD ps) (by omega)
    | error w => exact wn (work_no hD ps) q
  · intro f h1 h2 q; exact wn (work_ok (fl := listed D w) (hf.2.1 f h1 h2) ps) q
  · intro x' e' M' f lf z h1 h2 a1 a2 a3 a4 a5 a6
    have a3 : lf.toNat + (Shell.look + 8 * f.length) = s.lf.toNat := a3
    have hD : listed D w nm = .ok f := hf.2.1 f h1 h2
    have fn : (UInt64.ofNat f.length).toNat = f.length := by rw [UInt64.toNat_ofNat']; omega
    have A : allOf (listed D w) (ps ++ [nm]) = allOf (listed D w) ps ++ f := by unfold allOf; rw [(there_ok hD ps).1]; simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have en : (s.ne + UInt64.ofNat f.length).toNat = (allOf (listed D w) ps ++ f).length := by rw [UInt64.toNat_add, fn, List.length_append]; omega
    refine cont x' e' M' { s with ph := 7, lf := lf, cu := i, o := [], b := [], ne := s.ne + UInt64.ofNat f.length } 0 M' a1 ⟨S1 lf _ (by omega) (by rw [en, List.length_append]; omega), Made.none M' _ rfl rfl, by decide, by show 0 ≤ _; omega, by show lf.toNat + _ = _; rw [work_ok hD]; omega, by rw [(there_ok hD ps).2]; exact md.mi, by rw [(there_ok hD ps).2]; exact sd a4 h2 rfl, ?_, by rw [A]; exact en, fun q => ?_⟩ rfl rfl (a6.trans ((event_7 (s := { s with ph := 7, lf := lf, cu := i, o := [], b := [] }) rfl).1))
    · rw [(there_ok hD ps).2]; exact pp.mono (by omega) (by show lf.toNat ≤ _; omega) le.2
    · rw [A] at q ⊢; rw [List.length_append] at q ⊢
      rw [Base.slice_append, old a4 (by omega)]
      have t2 : (goal7 s).toNat = rES.toNat + (allOf (listed D w) ps).length := by rw [tg, if_neg (by omega), ne, r6]
      rw [← t2, a5]
  · intro x' e' M' k' n l lf h1 h2 a1 a3 a4 a6
    obtain ⟨why, w1, w2⟩ := why_ok D (pathOf w nm) nm k' h1 h2
    have w1 : listed D w nm = .error why := w1
    simp only [List.length_append] at pp
    have := pp.1; have := pp.2; have mi := md.mi
    have mc := count_all (listed D w) ps
    have psz : ps.length ≤ 60000 := by rw [hns] at few; simp at few; omega
    have hn' := hn.shift hx a1
    obtain ⟨u, o, b, N', e1, e2, e3, e4, e5, e6⟩ := lacks_ok (S1 lf s.ne (by omega) fs.small.ne) rfl rfl (sd a4 (Nat.le_refl _) rfl) (hn'.seg a1.1) (by omega) (by show s.mi.toNat + 1 < _; rw [mi]; omega) (by omega) k'
    have no := there_no w1 ps
    have A : allOf (listed D w) (ps ++ [nm]) = allOf (listed D w) ps := by unfold allOf; rw [no.1]
    have L := sayT_len (Fin.castLE (by decide) k' : Fin 11); have L : (sayT k'.val).length ≤ 70 := L
    refine cont x' e' M' _ 1 N' a1 ⟨e5, e3, by decide, by show b.length ≤ _; omega, ?_, ?_, ?_, ?_, by rw [A]; exact ne, fun q => ?_⟩ rfl rfl ((a6.trans ((event_7 (s := { s with ph := 7, lf := lf, cu := i, o := [], b := [] }) rfl).2 k')).trans (by rw [e1]))
    · show lf.toNat + _ = _; rw [work_no w1]; omega
    · show (s.mi + 1).toNat = _; rw [no.2, List.length_append, UInt64.toNat_add, mi]; show (_ + 1) % _ = _ + 1; omega
    · rw [no.2, List.flatten_append, show [nm ++ why ++ [10]].flatten = nm ++ why ++ [10] by simp, w2]; exact e4
    · rw [no.2, List.flatten_append, show [nm ++ why ++ [10]].flatten = nm ++ why ++ [10] by simp, w2]
      refine ⟨?_, by omega⟩
      show 65536 * _ + 80 * lf.toNat ≤ _; simp only [List.length_append] at *; omega
    · rw [A] at q ⊢; rw [Base.slice_congr (a := rES.toNat) (w := M') fun i i1 i2 => e6 i (by omega)]; exact old a4 q
/-- what is left to do when all directories were asked for -/
def close7 (x : List UInt8) (e : UInt64) (g : Buf) (s : C) : List UInt8 :=
  if s.mi ≠ 0 then (if kIND g = 68 then none' x e 2 s else ready x e { s with st := 2 }) else
  if kIND g = 68 ∧ s.ne < 900001 then runs x e 21 e e rES s.ne 34 0 { s with st := 0 } else ready x e { s with st := 0 }
theorem follow_7 {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} : follow x e v 7 g s = if s.cu ≠ 0 ∧ past x s.cu < tO g then file x e (past x s.cu) (goal7 s) (if kIND g = 76 then 1 else 2) 7 s else close7 x e g s := by
  unfold follow close7 goal7; dsimp only; rw [if_pos (by decide)]
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq]
theorem to_at {J : Job} (k : J.Ok) {x : List UInt8} {e a : UInt64} (hx : Seg x wORDS e J.T) (ha : a.toNat = J.pre.length) : (tO (about x (wORDS + a) e)).toNat = 64 + posOf J J.args ∧ (fROM (about x (wORDS + a) e)).toNat = 64 + posOf J [] := by
  have A := k.knows hx ha
  have r1 := A.rest.le; have r2 := hx.le; have r3 := A.words.le; have w : wORDS.toNat = 64 := rfl
  have tl : J.T.length = posOf J J.args + J.r.length := by rw [k.tape]; simp [codeW_len, posOf]; omega
  have p0 : posOf J J.args = posOf J [] + Shell.size J.args := by rw [← pos_app]; rfl
  rw [codeW_len] at r3; omega
/-- **the loop over the directories that are named** -/
theorem loop_7 {D P R} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {J : Job} (k : J.Ok) (hT : J.T.length ≤ 60000) (w : Fin 3) (lw : (if letter J.n = 76 then 1 else 2 : UInt64) = UInt64.ofNat w.val) {lf0 : Nat} (mu : lf0 < workOf (listed D w) 8 J.args → R false .much) (lb : lf0 ≤ 120000000)
    (fin : ∀ x e M (s : C) j N, Seg x wORDS e J.T → Mid7 J (listed D w) J.args (posOf J J.args) lf0 M s j N → m x = close7 x e (about x (wORDS + s.a) e) s → Goes D P J.T R false x M) :
    ∀ (rest ps : List Text) (nm : Text), J.args = ps ++ nm :: rest → ∀ {x e i M} {s : C} {j N}, Seg x wORDS e J.T → Mid7 J (listed D w) ps (posOf J ps) lf0 M s j N → i.toNat = 64 + posOf J ps → m x = file x e i (goal7 s) (UInt64.ofNat w.val) 7 s → Goes D P J.T R false x M := by
  have y6 := k.ends
  have few : J.args.length ≤ 60000 := by have := size_ge J.args; have := size_args k hT; omega
  have step : ∀ (rest ps : List Text) (nm : Text), J.args = ps ++ nm :: rest → ∀ {x e i M} {s : C} {j N}, Seg x wORDS e J.T → Mid7 J (listed D w) ps (posOf J ps) lf0 M s j N → i.toNat = 64 + posOf J ps → m x = file x e i (goal7 s) (UInt64.ofNat w.val) 7 s →
      (∀ x' e' M' (s' : C) j N, Seg x' wORDS e' J.T → Mid7 J (listed D w) (ps ++ [nm]) (posOf J (ps ++ [nm])) lf0 M' s' j N → s'.cu ≠ 0 → (past x' s'.cu).toNat = 64 + posOf J (ps ++ [nm]) → m x' = follow x' e' s'.ni 7 (about x' (wORDS + s'.a) e') s' → Goes D P J.T R false x' M') → Goes D P J.T R false x M := by
    intro rest ps nm hn x e i M s j N hx md hi hm go
    have ple := pos_le k (a := ps ++ [nm]) (b := rest) (by rw [hn]; simp)
    have pnm : posOf J (ps ++ [nm]) = posOf J ps + (nm.length + 1) := by rw [pos_app]; simp [Shell.size]
    refine ask_7 (p := posOf J ps) (p' := posOf J (ps ++ [nm])) G short w hn few ⟨by omega, by omega⟩ mu lb hx (word_at k hn hx hi).1 (by omega) md hm ?_
    intro x' e' M' s' j' N' hx' md' hc _ hm'
    exact go x' e' M' s' j' N' hx' md' (fun q => by rw [hc] at q; rw [q] at hi; exact absurd hi (by show ¬ 0 = _; omega)) (word_at k hn hx' (by rw [hc]; exact hi)).2 hm'
  intro rest; induction rest with
  | nil =>
    intro ps nm hn x e i M s j N hx md hi hm
    refine step [] ps nm hn hx md hi hm ?_
    intro x' e' M' s' j' N' hx' md' _ q hm'
    rw [follow_7, if_neg (fun h => by have := UInt64.lt_iff_toNat_lt.1 h.2; rw [q, (to_at k hx' md'.same.at_).1, hn] at this; exact Nat.lt_irrefl _ this)] at hm'
    exact fin x' e' M' s' j' N' hx' (by rw [hn]; exact md') hm'
  | cons nm' rest ih =>
    intro ps nm hn x e i M s j N hx md hi hm
    refine step (nm' :: rest) ps nm hn hx md hi hm ?_
    intro x' e' M' s' j' N' hx' md' cu q hm'
    have lt : past x' s'.cu < tO (about x' (wORDS + s'.a) e') := by
      rw [UInt64.lt_iff_toNat_lt, q, (to_at k hx' md'.same.at_).1, hn, show ps ++ nm :: nm' :: rest = (ps ++ [nm]) ++ (nm' :: rest) by simp, pos_app J (ps ++ [nm])]; simp [Shell.size]; omega
    rw [follow_7, if_pos ⟨cu, lt⟩, (k.knows hx' md'.same.at_).kind, lw] at hm'
    exact ih (ps ++ [nm]) nm' (by rw [hn]; simp) hx' md' q hm'
theorem start_7 {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (ne : s.ne = 0) : (kIND g = 76 ∨ kIND g = 70 → start x e v g s = file x e (if fROM g < tO g then fROM g else 0) (goal7 s) (if kIND g = 76 then 1 else 2) 7 s) ∧
    (kIND g = 68 → start x e v g s = if fROM g < tO g ∨ v = 0 then file x e (if fROM g < tO g then fROM g else 0) (goal7 s) (if kIND g = 76 then 1 else 2) 7 s else runs x e 21 (fROM g) (fROM g) iNP (v - 1) 4 0 s) := by
  have g0 : goal7 s = rES := by unfold goal7; rw [ne]; rfl
  rw [g0]
  constructor
  · intro h; unfold start; dsimp only; rw [if_pos (by rcases h with h | h <;> simp [h])]; simp only [beq_iff_eq]
  · intro h; unfold start; dsimp only
    by_cases q : fROM g < tO g ∨ v = 0
    · rw [if_pos q, if_pos (by simp [h, q])]; simp only [beq_iff_eq]
    · rw [if_neg q, if_neg (by simp only [not_or] at q; simp [h, q.1, q.2]), if_pos (by simp [h])]
/-- **the lists of all directories come**, or messages; `fin`: then. `ns`: without a word, the first one -/
theorem gather {D P R} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {J : Job} (k : J.Ok) (w : Fin 3) (lw : (if letter J.n = 76 then 1 else 2 : UInt64) = UInt64.ofNat w.val) {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s)
    (hm : m x = file x e (if fROM (about x (wORDS + s.a) e) < tO (about x (wORDS + s.a) e) then fROM (about x (wORDS + s.a) e) else 0) (goal7 s) (if letter J.n = 76 then 1 else 2) 7 s) (mu : s.lf.toNat < workOf (listed D w) 8 (if J.args = [] then [[]] else J.args) → R false .much)
    (fin : ∀ x e M (s' : C) j N, Seg x wORDS e J.T → Mid7 J (listed D w) (if J.args = [] then [[]] else J.args) J.y s.lf.toNat M s' j N → m x = close7 x e (about x (wORDS + s'.a) e) s' → Goes D P J.T R false x M) : Goes D P J.T R false x M := by
  have hT := S.same.fits.words
  have y6 := k.ends
  obtain ⟨f1, f2, f3, f4, f5⟩ := S.fresh
  have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
  obtain ⟨t1, t2⟩ := to_at k hx S.same.at_
  have p0 : posOf J J.args = posOf J [] + Shell.size J.args := by rw [← pos_app]; rfl
  have e0 : (missingOf (listed D w) []).flatten = [] := rfl
  have l1 := S.same.low
  have M0 : Mid7 J (listed D w) [] (posOf J []) s.lf.toNat M s 0 M := ⟨S.same, Made.none M s S.o S.b, by decide, by rw [S.b]; exact Nat.zero_le _, by simp [workOf, thereOf, missingOf], by rw [f1]; rfl, by rw [e0, List.append_nil]; exact S.said, by rw [e0, List.append_nil]; exact l1.mono (by unfold posOf; omega) (Nat.le_refl _) (by unfold posOf at *; omega), by rw [f5]; rfl, fun _ => rfl⟩
  rw [lw] at hm
  by_cases a : J.args = []
  · rw [if_pos a] at mu fin
    rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, t1, t2, a]; exact Nat.lt_irrefl _)] at hm
    have y1 := y6.1; rw [a] at y1
    refine ask_7 (p := posOf J []) G short w (ns := [[]]) (ps := []) (rest := []) rfl (by decide) (p' := J.y) ⟨by unfold posOf; simp; omega, by omega⟩ mu lb hx (.inl ⟨rfl, rfl⟩) (by decide) M0 hm ?_
    intro x' e' M' s' j' N' hx' md' hc _ hm'
    rw [follow_7, if_neg (fun h => h.1 hc)] at hm'
    exact fin x' e' M' s' j' N' hx' md' hm'
  · rw [if_neg a] at mu fin
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil a
    rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, t1, t2, p0, hr]; simp [Shell.size]; omega)] at hm
    refine loop_7 G short k hT w lw mu lb (fun x e M s' j N hx md hm => fin x e M s' j N hx ⟨md.same, md.made, md.few, md.room, md.lf, md.mi, md.said, ?_, md.ne, md.at_⟩ hm) rest [] nm hr hx M0 t2 hm
    exact md.pot.mono (by have : posOf J J.args ≤ J.y := y6.1; omega) (Nat.le_refl _) (by omega)
/-- **`ls` and `find`** -/
theorem list_tool {D : Disk} {P : Nat → Text → Option Text} (short : ∀ p, 254 < p.length → D p = none) {n : Text} (hn : n = txt "ls" ∨ n = txt "find") : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  obtain ⟨w, w0, lw, l2, tq⟩ : ∃ w : Fin 3, w ≠ 0 ∧ (if letter J.n = 76 then 1 else 2 : UInt64) = UInt64.ofNat w.val ∧ (letter J.n = 76 ∨ letter J.n = 70) ∧ Prompt.tool D helpText (J.n :: J.args) J.inp = lim J.n (Prompt.lists D (if w = 2 then [47] else []) J.args) := by
    rcases hn with h | h
    · refine ⟨1, by decide, by rw [h]; decide +kernel, .inl (by rw [h]; decide +kernel), ?_⟩
      unfold Prompt.tool; dsimp only [List.headD_cons, List.tail_cons]; rw [if_pos h]; rfl
    · refine ⟨2, by decide, by rw [h]; decide +kernel, .inr (by rw [h]; decide +kernel), ?_⟩
      unfold Prompt.tool; dsimp only [List.headD_cons, List.tail_cons]; rw [if_neg (show ¬ J.n = txt "ls" by rw [h]; decide), if_pos h]; rfl
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  rw [tq, lists_eq D w w0] at W; dsimp only at W
  unfold Wants at W; rw [lim_work] at W; dsimp only at W
  have A := k.knows hx S.same.at_
  rw [(start_7 S.fresh.2.2.2.2).1 (by rw [A.kind]; exact l2), A.kind] at hm
  refine gather G short k w lw hx S hm W.1 fun x e M s' j N hx md hm => ?_
  generalize (if J.args = [] then [[]] else J.args : List Text) = ns at W md
  have A := k.knows hx md.same.at_
  have ml := md.lf
  have K := W.2 (by omega); rw [show s.lf.toNat - workOf (listed D w) 8 ns = s'.lf.toNat by omega] at K
  have mi0 : s'.mi = 0 ↔ missingOf (listed D w) ns = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
  have ac : Acc s' N (allOf (listed D w) ns) := by
    have := md.ne
    by_cases q : (allOf (listed D w) ns).length ≤ 900000
    · exact .inl ⟨q, this, md.at_ q⟩
    · exact .inr ⟨by omega, by omega⟩
  have pot : Pot (J.said ++ (missingOf (listed D w) ns).flatten).length s'.lf.toNat J.y := md.pot.mono (by omega) (Nat.le_refl _) md.pot.2
  have n68 : kIND (about x (wORDS + s'.a) e) ≠ 68 := by rw [A.kind]; rcases l2 with h | h <;> rw [h] <;> decide
  have E := fun st : UInt8 => exit_acc (s := { s' with st := st.toUInt64 }) (md.same.status st) (md.made.same rfl rfl) (by have := md.few; omega) (by have := md.room; show s'.b.length ≤ _; omega) ⟨md.said.ng, md.said.at_⟩ pot (st := st) rfl (ac.same rfl fun _ _ _ => rfl) (workOf (listed D w) 8 ns)
  unfold close7 at hm
  by_cases q : missingOf (listed D w) ns = []
  · rw [if_neg (not_not_intro (mi0.2 q)), if_neg (fun h => n68 h.1)] at hm; rw [if_pos q] at K
    exact K x e M _ j N hx hm rfl (E 0)
  · rw [if_pos (fun h => q (mi0.1 h)), if_neg n68] at hm; rw [if_neg q] at K
    exact K x e M _ j N hx hm rfl (E 2)
theorem only_du : Only (txt "du") Du.spec := only_of (keys_are 20 _ (spot 19 "du" 102 21 20 rfl).2 rfl) (p := 21) (spot 19 "du" 102 21 20 rfl).1 rfl fun a i h => Tool.du.du_correct a [] i rfl h
/-- what `du` gives for the directories `ns` -/
def duGave (D : Disk) (w : Fin 3) (ns : List Text) : Gave :=
  if missingOf (listed D w) ns ≠ [] then ⟨2, [], (missingOf (listed D w) ns).flatten, workOf (listed D w) 8 ns⟩ else
  if 900000 < (allOf (listed D w) ns).length then ⟨0, allOf (listed D w) ns, [], workOf (listed D w) 8 ns⟩ else ⟨0, (Du.spec [] [] (allOf (listed D w) ns)).2, [], workOf (listed D w) 8 ns⟩
theorem du_gave (D : Disk) (w : Fin 3) (ns : List Text) : (if (if missingOf (listed D w) ns = [] then (0 : UInt8) else 2) ≠ 0 then (⟨if missingOf (listed D w) ns = [] then 0 else 2, [], (missingOf (listed D w) ns).flatten, workOf (listed D w) 8 ns⟩ : Gave) else if 900000 < (allOf (listed D w) ns).length then ⟨if missingOf (listed D w) ns = [] then 0 else 2, allOf (listed D w) ns, (missingOf (listed D w) ns).flatten, workOf (listed D w) 8 ns⟩ else ⟨0, (Du.spec [] [] (allOf (listed D w) ns)).2, [], workOf (listed D w) 8 ns⟩) = duGave D w ns := by
  unfold duGave; by_cases q : missingOf (listed D w) ns = []
  · rw [if_pos q, if_neg (by decide), if_neg (not_not_intro q), q]; rfl
  · rw [if_neg q, if_pos (by decide), if_pos q]
/-- **`du`**: of the directories that are named, or of a list that comes in; else of all -/
theorem du_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ToolOk D P (txt "du") := by
  intro R J x e M s k q G hx S hm Kw Ke
  have O := only_du
  have ld : letter J.n = 68 := by rw [q]; decide +kernel
  have pl : placeOf J.n = 102 ∧ progOf J.n = 21 := by rw [q]; exact (spot 19 "du" 102 21 20 rfl).1
  have ngo : letter J.n ≠ 76 ∧ letter J.n ≠ 70 := by rw [ld]; decide
  have tq : Prompt.tool D helpText (J.n :: J.args) J.inp = lim J.n (if J.args = [] ∧ J.inp.isSome then Operands.ofPair (Du.spec [] [] (J.inp.getD [])) 0 else
      let g := Prompt.lists D [47] J.args
      if g.status ≠ 0 then { g with output := [] } else if 900000 < g.output.length then g else ⟨0, (Du.spec [] [] g.output).2, [], g.work⟩) := by
    unfold Prompt.tool; dsimp only [List.headD_cons, List.tail_cons]; rw [if_neg (show ¬ J.n = txt "ls" by rw [q]; decide), if_neg (show ¬ J.n = txt "find" by rw [q]; decide), if_pos q]; rfl
  have O : Only J.n Du.spec := by rw [q]; exact O
  have hT := S.same.fits.words
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  rw [tq] at W
  have A := k.knows hx S.same.at_
  have a0 : fROM (about x (wORDS + s.a) e) < tO (about x (wORDS + s.a) e) ↔ J.args ≠ [] := by
    obtain ⟨t1, t2⟩ := to_at k hx S.same.at_
    have p0 : posOf J J.args = posOf J [] + Shell.size J.args := by rw [← pos_app]; rfl
    have := size_ge J.args
    rw [UInt64.lt_iff_toNat_lt, t1, t2, p0]
    constructor
    · intro h z; rw [z] at h; exact absurd h (by simp [Shell.size])
    · intro h; have := List.length_pos_iff.2 h; omega
  have v0 : s.ni = 0 ↔ J.inp = none := by
    have I := S.inp; unfold Inp at I; cases hi : J.inp with
    | none => rw [hi] at I; simp [I]
    | some i => rw [hi] at I; simp only [reduceCtorEq, iff_false]; intro z; rw [z] at I; exact absurd I.1 (by simp)
  rw [(start_7 S.fresh.2.2.2.2).2 (A.kind.trans ld)] at hm
  by_cases c : J.args = [] ∧ J.inp.isSome
  · -- the list comes in
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 c.2
    have I := S.inp; unfold Inp at I; rw [hi] at I W; dsimp only at I
    rw [if_neg (by rw [a0, v0, hi]; simp [c.1])] at hm
    rw [if_pos ⟨c.1, rfl⟩] at W
    have li := k.small i hi
    have gi := O.gives [] i (by decide) (by simp) (by decide) li (fun h => absurd (pl.1.symm.trans h) (by decide))
    rw [pl.1] at gi
    have fr := A.words.le; have hl := hx.le; have fr2 := A.rest.le
    exact run_4 hP k ngo (.inl pl.1) hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said (i := fROM (about x (wORDS + s.a) e)) (v := s.ni - 1) (ws := []) (Seg.none hx.1 (by omega)) (by simp) (by decide) (r := iNP) (by decide) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) (by omega) I.2 (w := 0) (by have g := gi; unfold Gives at g; rw [pl.1] at g; rw [pl.1]; exact g) 0 (by rw [pl.2]; exact hm) (W.free (by rw [lim_work]; rfl))
  rw [if_neg c, show ([47] : Text) = (if (2 : Fin 3) = 2 then [47] else []) from rfl, lists_eq D 2 (by decide)] at W; dsimp only at W
  rw [if_pos (by rw [a0, v0]; exact (Classical.em (J.args = [])).elim (fun a => .inr (Classical.byContradiction fun z => c ⟨a, Option.isSome_iff_ne_none.2 z⟩)) .inl)] at hm
  rw [du_gave] at W
  have wk : ∀ ns, (duGave D 2 ns).work = workOf (listed D (2 : Fin 3)) 8 ns := fun ns => by unfold duGave; split; rfl; split <;> rfl
  unfold Wants at W; rw [lim_work, wk] at W
  have hm : m x = file x e (if fROM (about x (wORDS + s.a) e) < tO (about x (wORDS + s.a) e) then fROM (about x (wORDS + s.a) e) else 0) (goal7 s) (if letter J.n = 76 then 1 else 2) 7 s := by rw [hm, A.kind]
  refine gather G short k 2 (by rw [ld]; rfl) hx S hm W.1 fun x e M s' j N hx md hm => ?_
  generalize (if J.args = [] then [[]] else J.args : List Text) = ns at W md
  have A := k.knows hx md.same.at_
  have ml := md.lf
  have ml : s'.lf.toNat + workOf (listed D (2 : Fin 3)) 8 ns = s.lf.toNat := ml
  have K := W.2 (by omega); rw [show s.lf.toNat - workOf (listed D (2 : Fin 3)) 8 ns = s'.lf.toNat by omega] at K; unfold duGave at K
  have mi0 : s'.mi = 0 ↔ missingOf (listed D (2 : Fin 3)) ns = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
  have pot : Pot (J.said ++ (missingOf (listed D (2 : Fin 3)) ns).flatten).length s'.lf.toNat J.y := md.pot.mono (by omega) (Nat.le_refl _) md.pot.2
  have kk := A.kind.trans ld
  unfold close7 at hm
  by_cases q0 : missingOf (listed D (2 : Fin 3)) ns = []
  · rw [if_neg (not_not_intro (mi0.2 q0))] at hm; rw [if_neg (not_not_intro q0)] at K
    have ne : s'.ne.toNat = (allOf (listed D (2 : Fin 3)) ns).length := md.ne
    have sd : Said N s' (J.said ++ (missingOf (listed D (2 : Fin 3)) ns).flatten) := md.said
    have lt : (s'.ne < 900001) ↔ ¬ 900000 < (allOf (listed D (2 : Fin 3)) ns).length := by rw [UInt64.lt_iff_toNat_lt, ne]; show _ < 900001 ↔ _; omega
    by_cases c5 : 900000 < (allOf (listed D (2 : Fin 3)) ns).length
    · rw [if_neg (fun h => (lt.1 h.2) c5)] at hm; rw [if_pos c5] at K
      rw [q0, List.flatten_nil, List.append_nil] at sd pot
      refine K x e M _ j N hx hm rfl ?_
      exact exit_acc (s := { s' with st := (0 : UInt8).toUInt64 }) (md.same.status 0) (md.made.same rfl rfl) (by have := md.few; omega) (by have := md.room; show s'.b.length ≤ _; omega) (ms := []) (by rw [List.append_nil]; exact ⟨sd.ng, sd.at_⟩) (by rw [List.append_nil]; exact pot) (st := 0) rfl (.inr ⟨c5, by show 900000 < s'.ne.toNat; omega⟩) (workOf (listed D (2 : Fin 3)) 8 ns)
    · rw [if_pos ⟨kk, lt.2 c5⟩] at hm; rw [if_neg c5] at K
      have gi := O.gives [] (allOf (listed D (2 : Fin 3)) ns) (by decide) (by simp) (by decide) (by omega) (fun h => absurd (pl.1.symm.trans h) (by decide))
      rw [pl.1] at gi
      rw [q0, List.flatten_nil] at sd pot
      exact run_34 hP k ngo (.inl pl.1) (by rw [pl.1]; decide) hx md.same md.made md.few md.room (ms := []) sd pot (i := e) (ws := []) (Seg.none hx.1 (by have := hx.le; omega)) (by simp) (by decide) (r := rES) (by decide) ne (by omega) (md.at_ (by show (allOf (listed D (2 : Fin 3)) ns).length ≤ _; omega)) gi (st := 0) _ (by rw [pl.2]; exact hm) K
  · rw [if_pos (fun h => q0 (mi0.1 h)), if_pos kk] at hm; rw [if_pos q0, lim_nil] at K
    exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot 2 _)
end Call
