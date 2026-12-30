-- SPDX-License-Identifier: GPL-2.0-only
import ShellSkip
/-! # nano/next/shell.lean: one sign of the tape
`Pos` is where a script can stand when the program has to ask, or goes on: in front of commands (`run`), in a row of words, at one with a `*` (`word`), in front of a pipeline (`pipe`), or stopped. `mean` says what comes of it, for every world; no step of the program changes that. -/
namespace Script
open Shell (Word Piece State World Cmd Simple End)
open Parse (Ok OkW FineC FineS)
/-- what a row of words is for: a pipeline of `n` tools, or a `for` -/
inductive Aim where | pipe (n : Nat) | each (at_ : Nat) (y : Text) (a : Cmd)
def codeA : Aim → List K → Text
  | .pipe _, k => 22 :: codeKs k
  | .each _ _ a, k => 31 :: (a.code ++ 20 :: codeKs k)
/-- the pipeline runs -/
def runs (W : World) (o : List Out) (n : Nat) (k : List K) (σ : State) : End := do
  let g := Shell.result W σ.ran.length (back o)
  let σ ← Shell.pay σ g.work
  runK W k { σ with status := g.status, ran := σ.ran ++ [⟨back o, g.status, g.output, g.said⟩], tools := σ.tools + n }
/-- the words are ready -/
def after (W : World) (A : Aim) (k : List K) (o : List Out) (σ : State) : End := match A with
  | .pipe n => do let σ ← Shell.pay σ (codeOs o).length; runs W o n k σ
  | .each i y a => do
    let σ ← Shell.pay σ (Shell.small + (codeOs o).length)
    if texts o = [] then runK W k { σ with status := 0 } else
    if Shell.room < σ.held + (codeOs o).length + 9 then .error (Shell.many, σ) else
    runK W (.again i y a (texts o) ((codeOs o).length + 9) :: k) { σ with held := σ.held + (codeOs o).length + 9 }
inductive Pos where
  | run (k : List K) (σ : State)
  | word (A : Aim) (o : List Out) (w : Word) (l : List In) (k : List K) (σ : State)
  | pipe (o : List Out) (n : Nat) (k : List K) (σ : State)
  | stop (why : Text) (σ : State)
def Pos.state : Pos → State | .run _ σ => σ | .word _ _ _ _ _ σ => σ | .pipe _ _ _ σ => σ | .stop _ σ => σ
/-- since `σ` no pipeline ran, and some work may have come -/
def Since (σ : State) (P : Pos) : Prop := P.state.ran = σ.ran ∧ P.state.tools = σ.tools ∧ σ.work ≤ P.state.work
def mean (W : World) : Pos → End
  | .run k σ => runK W k σ
  | .word A o w l k σ => do let (o, σ) ← fill W σ o (.word w :: l); after W A k o σ
  | .pipe o n k σ => runs W o n k σ
  | .stop why σ => .error (why, σ)
def reason : UInt64 → Text := fun k => if k = 4 then txt "more than 1000 tools for one script" else if k = 5 then Shell.many else if k = 6 then txt "too much in the variables" else
  if k = 7 then txt "a directory is too large for * and ?" else if k = 8 then txt "a name that begins with - was found; write /* for *" else txt "too much work for one script"
/-- what always holds between the program's numbers and the state of the specification: `m` tools more are counted already -/
structure Same (t e l : UInt64) (k : List K) (s : S) (σ : State) (m : Nat) : Prop where
  st : s.st = σ.status.toUInt64
  tl : s.tl.toNat = σ.tools + m
  tm : σ.tools + m ≤ 1000
  wk : s.wk.toNat = σ.work
  wm : σ.work ≤ 67108864
  hd : s.hd.toNat = heldK k
  he : σ.held = heldK k
  hm : heldK k ≤ 60000
  v : s.v = codeV σ.vars
  ok : OkV σ.vars
  vm : (codeV σ.vars).length ≤ 60000
  s : s.s = stackK k
  l : l.toNat = σ.long
  lm : σ.long ≤ 60000
  te : t.toNat ≤ e.toNat
def Aim.signs : Aim → Bool | .pipe _ => true | .each .. => false
def OkA (x : List UInt8) (t e : UInt64) (s : S) (m : Nat) (k : List K) : Aim → Prop
  | .pipe n => m = n ∧ 1 ≤ n
  | .each i y a => m = 0 ∧ s.c.toNat = t.toNat + i ∧ ∀ ws n, (∀ w ∈ ws, ∀ b ∈ w, big b) → Shell.size ws + 9 ≤ n → OkK x t e (.again i y a ws n :: k)
/-- so stands the program there -/
def Stands (x : List UInt8) (t e l : UInt64) (s : S) : Pos → Prop
  | .run k σ => s.ex = 0 ∧ Same t e l k s σ 0 ∧ OkK x t e k ∧ Seg x s.p e (codeKs k) ∧ t.toNat ≤ s.p.toNat
  | .word A o w l' k σ => s.ex = 2 ∧ (∃ m, Same t e l k s σ m ∧ OkA x t e s m k A) ∧ OkK x t e k ∧ Seg x s.p e (l'.flatMap codeI ++ codeA A k) ∧ s.q = len (codeOs o) ∧ s.r = codeOs o ++ (Shell.value σ w).map codeP ∧
      Shell.noStar w = false ∧ (OkW w ∧ Cmd.starOk.ok w = true) ∧ (∀ i ∈ l', OkI A.signs i) ∧ (∀ i ∈ o, OkO A.signs i) ∧ (codeOs o).length + (Shell.value σ w).length + 1 ≤ 60000 ∧ t.toNat ≤ s.p.toNat
  | .pipe o n k σ => s.ex = 3 ∧ Same t e l k s σ n ∧ OkK x t e k ∧ Seg x s.p e (codeKs k) ∧ s.r = codeOs o ∧ (codeOs o).length ≤ 60000 ∧ (∀ i ∈ o, OkO true i) ∧ 1 ≤ n ∧ t.toNat ≤ s.p.toNat
  | .stop why σ => (s.ex = 4 ∨ s.ex = 5 ∨ s.ex = 6 ∨ s.ex = 9) ∧ why = reason s.ex ∧ s.v = codeV σ.vars ∧ OkV σ.vars ∧ (codeV σ.vars).length ≤ 60000
/-! ## Work and variables -/
theorem pay_eq {s : S} {σ : State} (h : s.wk.toNat = σ.work) (hm : σ.work ≤ 67108864) (k : UInt64) (n : Nat) (hk : k.toNat = n) (hn : n < 2 ^ 40) :
    (¬ most < s.wk + k ∧ pay k s = { s with wk := s.wk + k } ∧ (s.wk + k).toNat = σ.work + n ∧ σ.work + n ≤ 67108864 ∧ Shell.pay σ n = .ok { σ with work := σ.work + n }) ∨ (most < s.wk + k ∧ pay k s = { s with ex := 9 } ∧ Shell.pay σ n = .error (reason 9, σ)) := by
  have a : (s.wk + k).toNat = σ.work + n := by rw [UInt64.toNat_add, h, hk]; exact Nat.mod_eq_of_lt (by omega)
  have b : (most < s.wk + k) ↔ 67108864 < σ.work + n := by rw [UInt64.lt_iff_toNat_lt, a]; exact Iff.rfl
  unfold pay Shell.pay
  by_cases q : 67108864 < σ.work + n
  · rw [if_pos (b.2 q), if_pos (show Shell.mostWork < _ from q)]; exact .inr ⟨b.2 q, rfl, rfl⟩
  · rw [if_neg (fun z => q (b.1 z)), if_neg (show ¬ Shell.mostWork < _ from q)]; exact .inl ⟨fun z => q (b.1 z), rfl, a, by omega, rfl⟩
theorem okV_new {v : Vars} (h : OkV v) {y w : Text} (hy : Shell.isName y = true) (hw : ∀ b ∈ w, big b) : OkV ((y, w) :: v.filter (·.1 ≠ y)) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha; exact hy; exact h.name a (List.mem_filter.1 ha).1
  · rcases List.mem_cons.1 ha with rfl | ha; exact hw; exact h.value a (List.mem_filter.1 ha).1
  · rw [List.map_cons, List.nodup_cons]; refine ⟨fun z => ?_, h.once.sublist (List.filter_sublist.map _)⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 z; exact absurd e (by simpa using (List.mem_filter.1 hp).2)
theorem filter_len (v : Vars) (p : Text × Text → Bool) : (codeV (v.filter p)).length ≤ (codeV v).length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih => rw [List.filter_cons, show codeV (a :: v) = codeV [a] ++ codeV v from codeV_app [a] v, List.length_append]; split
                   · rw [show codeV (a :: v.filter p) = codeV [a] ++ codeV (v.filter p) from codeV_app [a] _, List.length_append]; omega
                   · omega
theorem assign_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {i e : UInt64} {y r w : Text} (h : Seg x i e (y ++ 4 :: r)) (hy : Shell.isName y = true) (hw : ∀ b ∈ w, big b) (wl : w.length ≤ 60000) {s : S} {σ : State} (hs : s.wk.toNat = σ.work) (hm : σ.work ≤ 67108864)
    (hv : s.v = codeV σ.vars) (ok : OkV σ.vars) (vm : (codeV σ.vars).length ≤ 60000) (z : UInt64) (n : Nat) (hz : z.toNat = n) (hn : n < 2 ^ 32) :
    (∃ v k, assign x i z w s = { s with wk := k, v := codeV v } ∧ k.toNat = σ.work + (1000 + (codeV v).length + n) ∧ σ.work + (1000 + (codeV v).length + n) ≤ 67108864 ∧ OkV v ∧ (codeV v).length ≤ 60000 ∧
      Shell.set σ y w n = .ok { σ with vars := v, work := σ.work + (1000 + (codeV v).length + n) }) ∨
    (∃ c, (c = 6 ∨ c = 9) ∧ assign x i z w s = { s with ex := c } ∧ Shell.set σ y w n = .error (reason c, σ)) := by
  have a4 : 4 ∉ y := big_not (name_big hy) 4 (by simp [big])
  have new := okV_new ok hy hw
  have le : (codeV ((y, w) :: σ.vars.filter (·.1 ≠ y))).length < 2 ^ 29 := by
    have g := h.fuel; have l1 := filter_len σ.vars (·.1 ≠ y); unfold len' at g
    rw [codeV_cons]; simp only [List.length_append, List.length_cons] at g ⊢; omega
  unfold assign Shell.set; dsimp only
  rw [hv, store_eq h a4 ok (by omega) (by omega)]
  generalize (y, w) :: σ.vars.filter (·.1 ≠ y) = v at *
  rw [← codeV_len]
  by_cases q : 60000 < (codeV v).length
  · rw [if_pos ((room_iff _ (by omega) _ (Parse.len_eq (by omega))).2 q), if_pos (show Shell.room < _ from q)]; exact .inr ⟨6, by simp, rfl, rfl⟩
  · rw [if_neg (fun z => q ((room_iff _ (by omega) _ (Parse.len_eq (by omega))).1 z)), if_neg (show ¬ Shell.room < _ from q)]
    have k1 : (1000 + len (codeV v) + z).toNat = 1000 + (codeV v).length + n := by
      rw [UInt64.toNat_add, UInt64.toNat_add, Parse.len_eq (by omega), hz]; simp; omega
    rcases pay_eq (s := s) hs hm _ _ k1 (by omega) with ⟨g0, g1, g2, g3, g4⟩ | ⟨g0, g1, g2⟩
    · rw [if_neg g0, show Shell.small = 1000 from rfl, g4]; exact .inl ⟨v, _, rfl, g2, g3, new, by omega, rfl⟩
    · rw [if_pos g0, show Shell.small = 1000 from rfl, g2]; exact .inr ⟨9, by simp, rfl, rfl⟩
/-! ## The rounds of a `for` -/
/-- how far it is from the end: a round of a `for` is work, all else goes on along the tape -/
def far (e : UInt64) (s : S) : Nat := 7 * (67108864 - s.wk.toNat) + (e.toNat - s.p.toNat)
theorem size_code (ws : List Text) : (codeW ws).length = Shell.size ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [codeW, List.flatMap_cons, List.length_append] at ih ⊢; rw [ih]; simp [Shell.size]
theorem stack_len {x t e} (k : List K) (h : OkK x t e k) : (stackK k).length ≤ heldK k := by
  induction k with
  | nil => exact Nat.le_refl _
  | cons i k ih =>
    cases i with
    | again i y a ws n => simp only [stackK, heldK, List.length_append, List.length_cons, size_code, le4, List.length_nil]; have := ih h.2; have := h.1.2.2.2.1; omega
    | cmd c => exact ih h.2
    | ifok c => exact ih h.2
    | ifnot c => exact ih h.2
    | cond a b => exact ih h.2.2
    | other c => exact ih h.2
    | close => exact ih h
theorem seg0 (b : Text) (h : b.length < 2 ^ 32) {l m : Text} (e : b = l ++ m) : ∃ j, Seg b 0 j l ∧ Seg b j (len b) m ∧ j.toNat = l.length := by
  obtain ⟨j, h1, h2⟩ := ((Seg.all b h).of_eq e).append; exact ⟨j, h1, h2, by have := h1.le; simpa using this.1.symm⟩
theorem seg_len {b i m} (h : Seg b i (len b) m) {j : UInt64} {l r : Text} (e : m = l ++ r) (hj : j.toNat = i.toNat + l.length) : Seg b j (len b) r := by
  obtain ⟨k, h1, h2⟩ := (h.of_eq e).append; have : j = k := UInt64.toNat_inj.1 (by rw [hj, h1.le.1]); rw [this]; exact h2
theorem again_nil {x : List UInt8} {t l : UInt64} {s : S} {i n : Nat} {y : Text} {a : Cmd} {k : List K} (hs : s.s = stackK (.again i y a [] n :: k)) (hn : n < 2 ^ 32) (kl : (stackK k).length < 2 ^ 31) :
    ∃ h, round x t l s = { s with hd := s.hd - h, p := s.p + 1, s := stackK k } ∧ h.toNat = n := by
  have q1 : s.s = [14] ++ (le4 i ++ (le4 n ++ stackK k)) := by rw [hs]; simp [stackK, codeW]
  have ql : s.s.length < 2 ^ 32 := by rw [q1]; simp [le4]; omega
  have a0 := (Seg.all s.s ql).of_eq q1
  have a5 : Seg s.s 5 (len s.s) (le4 n ++ stackK k) := seg_len a0 (l := [14] ++ le4 i) (by simp) (by simp [le4])
  obtain ⟨b1, b2⟩ := b4_eq a5 hn
  obtain ⟨-, a1, -, -⟩ := Seg.cons a0
  refine ⟨b4 s.s 5, ?_, b1⟩
  unfold round; dsimp only; rw [a1, if_pos (by rfl), app_eq _ _ [] (show Seg s.s 9 _ _ from b2) (Seg.fuel b2)]; rfl
/-- one round: the variable gets the next word, and the commands of the `for` are in front -/
theorem again_cons {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} {s : S} {i n : Nat} {y w : Text} {a : Cmd} {ws : List Text} {k : List K} {σ : State} (ex : s.ex = 0)
    (h : Same t e l (.again i y a (w :: ws) n :: k) s σ 0) (ok : OkK x t e (.again i y a (w :: ws) n :: k)) (te : e.toNat - t.toNat < 7 * (1000 + l.toNat)) :
    ∃ P, Stands x t e l (round x t l s) P ∧ (∀ W, mean W P = runK W (.again i y a (w :: ws) n :: k) σ) ∧ (∀ k' σ', P = .run k' σ' → far e (round x t l s) < 7 * (67108864 - s.wk.toNat)) ∧ Since σ P := by
  obtain ⟨⟨hy, ha, hw, hn, ls, j, hl, hj, sj⟩, okk⟩ := ok
  have hw1 := hw w List.mem_cons_self
  have sl := stack_len k okk
  have hh := h.hm; simp only [heldK] at hh
  have sz : Shell.size (w :: ws) = w.length + 1 + Shell.size ws := by simp [Shell.size]
  have q1 : s.s = codeW (w :: ws) ++ (14 :: (le4 i ++ (le4 n ++ stackK k))) := by rw [h.s]; simp [stackK]
  have q2 : s.s = w ++ 15 :: (codeW ws ++ (14 :: (le4 i ++ (le4 n ++ stackK k)))) := by rw [q1]; simp [codeW]
  have ql : s.s.length < 2 ^ 31 := by rw [q1]; simp [size_code, le4]; omega
  have a0 := Seg.all s.s (by omega)
  have w15 : 15 ∉ w := big_not hw1 15 (by simp [big])
  have w14 : 14 ∉ codeW (w :: ws) := by
    simp only [codeW, List.mem_flatMap, List.mem_append, List.mem_singleton, not_exists, not_and, not_or]
    exact fun u hu => ⟨big_not (hw u hu) 14 (by simp [big]), by decide⟩
  have f := (Seg.fuel a0); have fl : s.s.length = len' s.s := rfl
  obtain ⟨b1, b2, -⟩ := find_eq 15 w (len' s.s) (a0.of_eq q2) w15 (by rw [← fl, q2]; simp)
  obtain ⟨c1, c2, -⟩ := find_eq 14 (codeW (w :: ws)) (len' s.s) (a0.of_eq q1) w14 (by rw [← fl, q1]; simp)
  rw [show (15 : UInt8).toUInt64 = 15 from rfl] at b1 b2; rw [show (14 : UInt8).toUInt64 = 14 from rfl] at c2
  have r0 : (rd s.s 0 == 14) = false := by
    have : ∃ b r, s.s = b :: r ∧ b ≠ 14 := by
      rw [q2]; cases w with
      | nil => exact ⟨15, _, rfl, by decide⟩
      | cons b w => exact ⟨b, _, rfl, fun z => w14 (by rw [z]; simp [codeW])⟩
    obtain ⟨b, r, z, bn⟩ := this; obtain ⟨-, a1, -, -⟩ := Seg.cons (a0.of_eq z)
    rw [a1, beq_eq_false_iff_ne]; exact fun z => bn ((u8c b 14).mp z)
  have i32 : i < 2 ^ 32 := by have := sj.le; omega
  obtain ⟨d1, -⟩ := b4_eq c2 i32
  have tj : t + b4 s.s (find (len' s.s) s.s 0 14 + 1) = j := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; have := sj.le; erw [d1]; omega)
  obtain ⟨-, -, s1, s2⟩ := Seg.cons sj
  have y4 : 31 ∉ (30 :: y ++ 4 :: ls.flatMap Shell.wordCode) := by
    have g1 := Parse.name_not hy 31 (by decide); have g2 := Parse.words_not (fun w hw => (hl w hw).1) 31 (by decide) (by decide) (by decide)
    simp_all
  obtain ⟨u1, u2, -⟩ := upto_eq 31 _ (len' x) (sj.of_eq (show _ = (30 :: y ++ 4 :: ls.flatMap Shell.wordCode) ++ 31 :: (a.code ++ 20 :: codeKs k) by simp)) y4 (by have := sj.fuel; simp at this ⊢; omega)
  rw [show (31 : UInt8).toUInt64 = 31 from rfl] at u1 u2
  have lh : (l + s.hd).toNat = σ.long + σ.held := by rw [UInt64.toNat_add, h.l, h.hd, h.he]; have := h.lm; simp only [heldK]; omega
  have hd1 := h.lm; have hd2 := h.he; simp only [heldK] at hd2
  have as := assign_eq hx s1 hy hw1 (by omega) (s := { s with p := upto (len' x) x j 31 + 1, s := Brain.app (len' s.s) s.s (find (len' s.s) s.s 0 15 + 1) (len s.s) [] }) h.wk h.wm h.v h.ok h.vm (l + s.hd) (σ.long + σ.held) lh (by omega)
  have e1 : round x t l s = assign x (j + 1) (l + s.hd) w { s with p := upto (len' x) x j 31 + 1, s := Brain.app (len' s.s) s.s (find (len' s.s) s.s 0 15 + 1) (len s.s) [] } := by
    unfold round; dsimp only; rw [r0, if_neg (by decide), tj, app_eq _ _ [] b1 b1.fuel]; rfl
  have m1 : ∀ W, runK W (.again i y a (w :: ws) n :: k) σ = (Shell.set σ y w (σ.long + σ.held) >>= fun σ => runK W (.cmd a :: .again i y a ws n :: k) σ) := fun W => by
    simp only [runK, rounds, List.foldlM_cons, bind_ok]
  rw [e1]
  rcases as with ⟨v, wk, g1, g2, g3, g4, g5, g6⟩ | ⟨c, hc, g1, g2⟩
  · refine ⟨.run (.cmd a :: .again i y a ws n :: k) { σ with vars := v, work := σ.work + (1000 + (codeV v).length + (σ.long + σ.held)) }, ?_, fun W => by rw [m1, g6]; rfl, fun k' σ' z => ?_, rfl, rfl, Nat.le_add_right _ _⟩
    · rw [g1]
      refine ⟨ex, ⟨h.st, h.tl, h.tm, g2, g3, h.hd, h.he, h.hm, rfl, g4, g5, ?_, h.l, h.lm, h.te⟩, ⟨ha, ⟨hy, ha, fun u hu => hw u (by simp [hu]), by omega, ls, j, hl, hj, sj⟩, okk⟩, ?_⟩
      · dsimp only; rw [app_eq _ _ [] b2 b2.fuel]; simp [stackK]
      · refine ⟨u2.of_eq (by simp [codeKs, codeK]), ?_⟩
        have p1 := u1.le; have p2 := u2.le; have p3 := sj.le; show t.toNat ≤ (upto (len' x) x j 31 + 1).toNat; simp only [List.length_cons, List.length_append] at p1 p2 p3; omega
    · rw [g1]; unfold far; dsimp only; rw [g2, h.wk]
      have := u2.le; have p1 := u1.le; have p2 : (upto (len' x) x j 31 + 1).toNat = (upto (len' x) x j 31).toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have := p1.2; simp; omega)
      rw [h.l] at te; omega
  · refine ⟨.stop (reason c) σ, ?_, fun W => by rw [m1, g2]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
    rw [g1]; exact ⟨by rcases hc with rfl | rfl <;> simp, rfl, h.v, h.ok, h.vm⟩
end Script
