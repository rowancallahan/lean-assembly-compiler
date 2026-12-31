-- SPDX-License-Identifier: GPL-2.0-only
import CallBites
/-! # nano/next/call.lean: the files of a tool, one after the other -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-! ## What the specification says of a list of names; `fl`: what is there -/
def thereOf (fl : Text → Except Text Text) (ps : List Text) : List (Text × Text) := ps.filterMap fun n => match fl n with | .ok i => some (n, i) | .error _ => none
def missingOf (fl : Text → Except Text Text) (ps : List Text) : List Text := ps.filterMap fun n => match fl n with | .ok _ => none | .error why => some (n ++ why ++ [10])
/-- the work of the files: `c` for each byte, 9 or 8 -/
def workOf (fl : Text → Except Text Text) (c : Nat) (ps : List Text) : Nat := ((thereOf fl ps).map fun p => Shell.look + c * p.2.length).sum + (missingOf fl ps).length * Shell.look
theorem there_ok {fl n i} (h : fl n = .ok i) (ps) : thereOf fl (ps ++ [n]) = thereOf fl ps ++ [(n, i)] ∧ missingOf fl (ps ++ [n]) = missingOf fl ps := by simp [thereOf, missingOf, h]
theorem there_no {fl n why} (h : fl n = .error why) (ps) : thereOf fl (ps ++ [n]) = thereOf fl ps ∧ missingOf fl (ps ++ [n]) = missingOf fl ps ++ [n ++ why ++ [10]] := by simp [thereOf, missingOf, h]
theorem work_ok {fl n i c} (h : fl n = .ok i) (ps) : workOf fl c (ps ++ [n]) = workOf fl c ps + (Shell.look + c * i.length) := by unfold workOf; rw [(there_ok h ps).1, (there_ok h ps).2]; simp; omega
theorem work_no {fl n why c} (h : fl n = .error why) (ps) : workOf fl c (ps ++ [n]) = workOf fl c ps + Shell.look := by unfold workOf; rw [(there_no h ps).1, (there_no h ps).2]; simp [Nat.add_mul]; omega
theorem work_app {fl c} (ps qs) : workOf fl c (ps ++ qs) = workOf fl c ps + workOf fl c qs := by unfold workOf thereOf missingOf; simp [Nat.add_mul]; omega
theorem count_all (fl ps) : (thereOf fl ps).length + (missingOf fl ps).length = ps.length := by
  induction ps with | nil => rfl | cons n ps ih => unfold thereOf missingOf at *; cases h : fl n <;> simp only [List.filterMap_cons, h, List.length_cons] <;> omega
/-- for each name there was at least `look` -/
theorem work_ge (fl c ps) : ps.length * Shell.look ≤ workOf fl c ps := by
  induction ps with
  | nil => simp
  | cons n ps ih =>
    rw [show n :: ps = [n] ++ ps from rfl, work_app]
    have : Shell.look ≤ workOf fl c [n] := by cases h : fl n <;> simp [workOf, thereOf, missingOf, h]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul]; omega
/-! ## The loop -/
/-- the words of a tool: `fr`, then the names, then `bk` -/
structure Among (J : Job) (fr names bk : List Text) : Prop where
  args : J.args = fr ++ (names ++ bk)
/-- where a word stands in the words of the pipeline, if `ws` are before it, the name of the tool among them -/
def posOf (J : Job) (ws : List Text) : Nat := J.pre.length + 1 + Shell.size (J.n :: ws)
theorem size_app (a b : List Text) : Shell.size (a ++ b) = Shell.size a + Shell.size b := by simp [Shell.size]
/-- `call` has asked for the names `ps`; `M`: the memory before this answer, `N`: when its records are done -/
structure Mid (J : Job) (fl : Text → Except Text Text) (c : Nat) (fr ps : List Text) (lf0 : Nat) (M : Mem) (s : C) (j : Nat) (N : Mem) : Prop where
  same : Same J.T J.n J.pre.length J.y J.said s
  made : Made j M s N
  few : j ≤ 6
  room : s.b.length ≤ 0x40000
  inp : Inp J.inp N s.ni
  lf : s.lf.toNat + workOf fl c ps = lf0
  mi : s.mi.toNat = (missingOf fl ps).length
  said : Said N s (J.said ++ (missingOf fl ps).flatten)
  pot : Pot ((J.said ++ (missingOf fl ps).flatten).length + 80) s.lf.toNat (posOf J (fr ++ ps))
theorem Pot.mono {a b lf lf' p q : Nat} (h : Pot a lf p) (h1 : b + p ≤ a + q) (h2 : lf' ≤ lf) (h3 : q ≤ 60000) : Pot b lf' q := by obtain ⟨a1, a2⟩ := h; exact ⟨by omega, h3⟩
theorem pos_app (J : Job) (a b : List Text) : posOf J (a ++ b) = posOf J a + Shell.size b := by unfold posOf; rw [show J.n :: (a ++ b) = (J.n :: a) ++ b from rfl, size_app]; omega
theorem pos_le {J : Job} (k : J.Ok) {a b : List Text} (h : J.args = a ++ b) : posOf J a + Shell.size b ≤ J.y := by
  rw [← pos_app, ← h]; exact k.ends.1
/-- the words from a place on -/
theorem tape_at {J : Job} (k : J.Ok) {a b : List Text} (h : J.args = a ++ b) {x : List UInt8} {e u : UInt64} (hx : Seg x wORDS e J.T) (hu : u.toNat = 64 + posOf J a) : Seg x u e (codeW b ++ J.r) := by
  have w : wORDS.toNat = 64 := rfl
  have q : (u - wORDS).toNat = posOf J a := by rw [sub_nat (by omega), w]; omega
  have T : J.T = (J.pre ++ 21 :: codeW (J.n :: a)) ++ (codeW b ++ J.r) := by rw [k.tape, h, show J.n :: (a ++ b) = (J.n :: a) ++ b from rfl, codeW_app]; simp
  have L : (J.pre ++ 21 :: codeW (J.n :: a)).length = posOf J a := by simp [codeW_len, posOf]; omega
  have s := hx.skip (u - wORDS) (by rw [q, T, ← L]; simp)
  rw [q, T, ← L, List.drop_left, show wORDS + (u - wORDS) = u from UInt64.toNat_inj.1 (by have := u.toNat_lt; rw [UInt64.toNat_add, ← L] at *; omega)] at s
  exact s
/-- the word at a place, and where the next one begins -/
theorem word_at {J : Job} (k : J.Ok) {a b : List Text} {w : Text} (h : J.args = a ++ w :: b) {x : List UInt8} {e u : UInt64} (hx : Seg x wORDS e J.T) (hu : u.toNat = 64 + posOf J a) : Named x e u w ∧ (past x u).toNat = 64 + posOf J (a ++ [w]) := by
  have s := tape_at k h hx hu; rw [codeW_cons, List.append_assoc, List.cons_append] at s
  have bw : Big w := k.big w (by rw [h]; simp)
  refine ⟨.inr ⟨by omega, bw, _, s⟩, ?_⟩
  have := (past_word s bw).le; rw [pos_app]; simp [Shell.size] at *; omega
/-- one file more came: its work is paid -/
theorem Mid.got {J fl c fr ps lf0 M s j N} {nm f : Text} (m : Mid J fl c fr ps lf0 M s j N) (h : fl nm = .ok f) (le : posOf J (fr ++ (ps ++ [nm])) ≤ 60000) : Mid J fl c fr (ps ++ [nm]) (lf0 + (Shell.look + c * f.length)) M s j N := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := m
  refine ⟨a1, a2, a3, a4, a5, by rw [work_ok h]; omega, by rw [(there_ok h ps).2]; exact a7, by rw [(there_ok h ps).2]; exact a8, by rw [(there_ok h ps).2]; exact a9.mono (by rw [← List.append_assoc, pos_app J (fr ++ ps)]; omega) (Nat.le_refl _) le⟩
/-- where the next file goes -/
def target (h k : UInt64) (s : C) : UInt64 := if h == 5 then cOL else place k s.co s.th
/-- what is left to do when all files were asked for -/
def finish (x : List UInt8) (e v h : UInt64) (g : Buf) (s : C) : List UInt8 := if h == 3 then collected x e v g s else if kIND g == 119 then counts x e g s else ready x e { s with st := if s.mi == 0 then 0 else bAD g }
theorem follow_next {h : UInt64} (hh : h = 3 ∨ h = 5) {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} : (past x s.cu < lST g → follow x e v h g s = file x e (past x s.cu) (target h (kIND g) s) 0 h s) ∧ (¬ past x s.cu < lST g → follow x e v h g s = finish x e v h g s) := by
  constructor <;> (intro q; unfold follow; dsimp only; rw [if_neg (by rcases hh with rfl | rfl <;> decide)]; simp only [q, if_true, if_false]; rfl)
theorem event_35 {h : UInt64} (hh : h = 3 ∨ h = 5) {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (hs : s.ph = h) (k : Fin 2) : event x e (UInt64.ofNat (k.val + 2)) n l h g s = follow x e s.ni h g (lacks x (UInt64.ofNat (k.val + 2)) s) := by
  unfold event; dsimp only; rw [hs]; rcases hh with rfl | rfl <;> (match k with | 0 => rfl | 1 => rfl)
end Call
