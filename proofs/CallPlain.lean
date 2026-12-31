-- SPDX-License-Identifier: GPL-2.0-only
import CallOnly
/-! # nano/next/call.lean: a tool from its start to its end, if it takes no files -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- **a tool of a pipeline**: `T`: the words of the pipeline, `pre`: those before it, `n` its name, `args` its words, `r` what comes behind them, `y` where the next tool begins, `said` the messages so far, `inp` its input -/
structure Job where
  T : Text
  pre : Text
  n : Text
  args : List Text
  r : Text
  y : Nat
  said : Text
  inp : Option Text
structure Job.Ok (J : Job) : Prop where
  tape : J.T = J.pre ++ 21 :: (codeW (J.n :: J.args) ++ J.r)
  stops : Stops J.r
  known : J.n ∈ Prompt.toolNames []
  big : ∀ w ∈ J.args, Big w
  ends : J.pre.length + 1 + Shell.size (J.n :: J.args) ≤ J.y ∧ J.y ≤ J.T.length
  small : ∀ i, J.inp = some i → i.length ≤ 900000
/-- its input is in its place -/
def Inp (inp : Option Text) (M : Mem) (ni : UInt64) : Prop := match inp with | none => ni = 0 | some i => ni.toNat = i.length + 1 ∧ slice M iNP.toNat i.length = i
/-- `call` is about to start it -/
structure Start (J : Job) (M : Mem) (s : C) : Prop where
  same : Same J.T J.n J.pre.length J.y J.said s
  o : s.o = []
  b : s.b = []
  said : Said M s J.said
  inp : Inp J.inp M s.ni
  fresh : s.mi = 0 ∧ s.th = 0 ∧ s.co = 0 ∧ s.e = [] ∧ s.ne = 0
/-- **what is wanted of it**: `ready` is called, with what the specification says of the tool; then all goes well -/
def Ends (D : Disk) (P : Nat → Text → Option Text) (R : Bool → End → Prop) (J : Job) (g : Gave) (lf : Nat) : Prop :=
  ∀ x e M (s : C) j N, Seg x wORDS e J.T → m x = ready x e s → s.lf.toNat = lf → Exit J.T J.n J.pre.length J.y J.said g M s j N → Goes D P J.T R false x M
theorem Job.Ok.knows {J : Job} (k : J.Ok) {x : List UInt8} {e : UInt64} (hx : Seg x wORDS e J.T) {a : UInt64} (ha : a.toNat = J.pre.length) : Knows x (about x (wORDS + a) e) J.n J.args J.r e := by
  have q := hx.skip a (by rw [ha, k.tape]; simp)
  rw [ha, k.tape, List.drop_left] at q
  exact about_eq k.known k.big q k.stops
/-- its program is named in the words -/
theorem Job.Ok.own {J : Job} (k : J.Ok) : Own J.T (progOf J.n) := ⟨J.pre, J.n, codeW J.args ++ J.r, by rw [k.tape, codeW_cons, List.append_assoc, List.cons_append], k.known, rfl⟩
theorem Same.other {T n : Text} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) {ph cu : UInt64} (o b : Text) (h1 : ph.toNat < 2 ^ 32) (h2 : cu.toNat < 2 ^ 32) : Same T n a y said { s with ph := ph, cu := cu, o := o, b := b } :=
  ⟨⟨⟨h1, S.fits.small.lf, S.fits.small.a, S.fits.small.ni, S.fits.small.ne, S.fits.small.ng, S.fits.small.g0, h2, S.fits.small.mi, S.fits.small.th, S.fits.small.co, S.fits.small.st⟩, S.fits.words, S.fits.own⟩, S.at_, S.ends, S.g0, S.low⟩
theorem pot_of {J : Job} {s : C} (S : Same J.T J.n J.pre.length J.y J.said s) : Pot J.said.length s.lf.toNat J.y := by
  have := S.low.1; have := S.ends; have := S.fits.words; exact ⟨by omega, by omega⟩
theorem size_args {J : Job} (k : J.Ok) (h : J.T.length ≤ 60000) : Shell.size J.args ≤ 60000 := by
  have := k.ends; simp [Shell.size] at *; omega
theorem prog_nat {n : Text} (h : n ∈ Prompt.toolNames []) : (UInt64.ofNat (progOf n)).toNat = progOf n := by rw [UInt64.toNat_ofNat']; have := prog_small n h; omega
/-- **a tool runs on its words, and on the first `v` bytes of its input or on nothing** -/
theorem plain_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s) (kg : letter J.n ≠ 76 ∧ letter J.n ≠ 70) (pl : Place3 (placeOf J.n)) {t : Tool} {i : Text} {v : UInt64} (hv : v.toNat = i.length) (li : i.length ≤ 900000) (si : slice M iNP.toNat i.length = i)
    (G : Gives J.n t (front (placeOf J.n).toUInt64 J.args 0 ++ i) J.args [] i) (hm : m x = runs x e (pROG (about x (wORDS + s.a) e)) (fROM (about x (wORDS + s.a) e)) (tO (about x (wORDS + s.a) e)) iNP v 4 (pLACE (about x (wORDS + s.a) e)) s)
    (K : Ends D P R J (lim J.n (Operands.ofPair (t J.args [] i) 0)) s.lf.toNat) : Goes D P J.T R false x M := by
  have A := k.knows hx S.same.at_
  have ff : front (placeOf J.n).toUInt64 J.args v.toNat = front (placeOf J.n).toUInt64 J.args 0 := by
    unfold front; rcases pl with h | h | h <;> rw [h] <;> rfl
  have pg := prog_nat k.known
  rw [A.prog, A.place] at hm
  have S4 := S.same.other (ph := 4) (cu := s.cu) [] [] (by decide) S.same.fits.small.cu
  have Q : front (placeOf J.n).toUInt64 J.args v.toNat ++ slice M iNP.toNat v.toNat = front (placeOf J.n).toUInt64 J.args 0 ++ i := by rw [ff, hv, si]
  have L := size_args k S.same.fits.words
  refine runs_ok hx S.same.fits (Made.none M s S.o S.b) (by decide) hP A.words k.big L (by decide) (by omega) (by rw [S.b]; decide) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inl rfl)) hm ?_ ?_
  · rw [Q, pg]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have A' := k.knows h2 S.same.at_
    obtain ⟨s', N, e1, e2, e3⟩ := gives_4 S4 rfl rfl rfl (S.said.kept (s' := { s with ph := 4, o := [], b := [] }) h4 (by have := S.same.low; unfold Pot at this; omega) (.inr (by decide)) rfl) (pot_of S4) pl (by rw [A'.kind]; exact kg) A'.place G.1 h1 h5 h3 0
    rw [G.2] at e3
    exact K x' e' M' s' _ N h2 (h6.trans e1) (by rw [e2]) e3
  · rw [Q, pg]; intro x' e' M' k' l h1 h2 h3 h4
    obtain ⟨s', N, e1, e2, e3⟩ := big_4 (e := e') (k := k') (l := l) (b := about x' (wORDS + s.a) e') (x := x') S4 rfl rfl rfl (S.said.kept (s' := { s with ph := 4, o := [], b := [] }) h3 (by have := S.same.low; unfold Pot at this; omega) (.inr (by decide)) rfl) (g := Operands.ofPair (t J.args [] i) 0) (by
      rw [← G.2]; show 900000 < (decode _ _).2.length; rw [decode_len pl G.1]; split <;> omega)
    exact K x' e' M' s' _ N h2 (h4.trans e1) (by rw [e2]) e3
/-- `start`, if no file is looked for: a tool that takes none, or whose options are wrong -/
theorem start_plain {J : Job} (k : J.Ok) (hT : J.T.length ≤ 60000) {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (A : Knows x g J.n J.args J.r e) (h : letter J.n = 87 ∨ (letter J.n = 73 ∧ v ≠ 0) ∨ (letter J.n ≠ 76 ∧ letter J.n ≠ 70 ∧ letter J.n ≠ 68 ∧ letter J.n ≠ 73 ∧ oPS g = 0)) :
    start x e v g s = if 250 < J.args.length then no x e 2 s else if J.n = txt "printf" ∧ 1000 < Shell.size J.args then no x e 8 s else if letter J.n = 99 then none' x e 1 s else runs x e (pROG g) (fROM g) (tO g) iNP (if letter J.n = 73 then v - 1 else 0) 4 (pLACE g) s := by
  have h76 : letter J.n ≠ 76 ∧ letter J.n ≠ 70 ∧ letter J.n ≠ 68 := by
    rcases h with h | ⟨h, -⟩ | ⟨a, b, c, -⟩
    · rw [h]; decide
    · rw [h]; decide
    · exact ⟨a, b, c⟩
  have h1 : (letter J.n == 73 && v == 0) = false := by
    rcases h with h | ⟨h, w⟩ | ⟨-, -, -, w, -⟩
    · rw [h]; rfl
    · simp [w]
    · simp [w]
  have h2 : (letter J.n == 87 || letter J.n == 73 || oPS g == 0) = true := by
    rcases h with h | ⟨h, w⟩ | ⟨-, -, -, -, w⟩
    · simp [h]
    · simp [h]
    · simp [w]
  have c1 := count_nat A.words k.big
  have c2 : (250 < count (len' x) x (fROM g) (tO g) 0) = (250 < J.args.length) := by rw [UInt64.lt_iff_toNat_lt, c1]; rfl
  have l := A.words.size; rw [codeW_len] at l
  have c3 : (pROG g == 47 && decide (1000 < tO g - fROM g)) = decide (J.n = txt "printf" ∧ 1000 < Shell.size J.args) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, l, A.prog]
    rw [← prog_printf _ k.known, ← UInt64.toNat_inj, prog_nat k.known]; exact Iff.rfl
  unfold start; dsimp only
  rw [A.kind, if_neg (by simp [h76.1, h76.2.1, h76.2.2]), if_neg (by simp [h76.2.2]), h1, h2, c3]
  simp only [Bool.false_eq_true, if_false, if_true, c2, decide_eq_true_eq, beq_iff_eq]
theorem no_is (k : Fin 11) (m : String) (h : txt m ++ [10] = sayT k.val) : Operands.no m = ⟨2, [], sayT k.val, 0⟩ := by unfold Operands.no; rw [h]
/-- it gives only the message `k` -/
theorem no_ok {D P R} {J : Job} {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s) (k : Fin 11) (hm : m x = no x e (UInt64.ofNat k.val) s) {g : Gave} (hg : g = lim J.n ⟨2, [], sayT k.val, 0⟩) (K : Ends D P R J g s.lf.toNat) : Goes D P J.T R false x M := by
  obtain ⟨s', N, e1, e2, e3⟩ := exit_no (e := e) S.same S.o S.b S.said k 0 hx.1
  exact K x e M s' _ N hx (hm.trans e1) (by rw [e2]) (by rw [hg]; unfold lim; rw [if_pos (by exact Nat.zero_le _)]; exact e3)
/-- what the specification says of a tool that takes no files -/
theorem tool_eq {D : Disk} {n : Text} (h : n ≠ txt "ls" ∧ n ≠ txt "find" ∧ n ≠ txt "du") {t : Tool} (ht : toolFor n = some t) (hk : Operands.takes.lookup n = none) (args : List Text) (inp : Option Text) :
    Prompt.tool D helpText (n :: args) inp = lim n (if n = txt "printf" ∧ args.length ≤ 250 ∧ 1000 < Shell.size args then Operands.no "printf: more than 1000 bytes of words" else
      if n ∈ Prompt.onlyInput then (match inp with | some i => Operands.gets args (t args [] i) | none => Operands.no "an input is wanted: < FILE, or |") else Operands.gets args (t args [] [])) := by
  unfold toolFor at ht; unfold Prompt.tool; dsimp only [List.headD_cons, List.tail_cons]; rw [if_neg h.1, if_neg h.2.1, if_neg h.2.2, ht, hk]; rfl
/-- **the tools that take only words, or only an input** -/
theorem only_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s) {t : Tool} (O : Only J.n t) (hl : letter J.n = 87 ∨ letter J.n = 73)
    (hm : m x = start x e s.ni (about x (wORDS + s.a) e) s) (K : Ends D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat) : Goes D P J.T R false x M := by
  have A := k.knows hx S.same.at_
  have hT := S.same.fits.words
  obtain ⟨l1, l2, l3, l4, l6⟩ := letters_no _ k.known hl
  have l5 : letter J.n ≠ 76 ∧ letter J.n ≠ 70 := by rcases hl with h | h <;> rw [h] <;> decide
  have pl : Place3 (placeOf J.n) := O.place.elim .inl fun h => .inr (.inr h)
  rw [tool_eq l1 O.tool l2] at K
  by_cases c : letter J.n = 73 ∧ s.ni = 0
  · -- no input
    have i0 : J.inp = none := by have := S.inp; unfold Inp at this; split at this; assumption; rw [c.2] at this; exact absurd this.1 (by simp)
    have np : J.n ≠ txt "printf" := fun q => by have := l4 q; rw [c.1] at this; exact absurd this (by decide)
    rw [if_neg (fun q => np q.1), if_pos (l3.2 c.1), i0] at K
    refine no_ok hx S 9 (hm.trans ?_) (by dsimp only; rw [no_is 9 _ (by decide +kernel)]) K
    unfold start; dsimp only; rw [A.kind, c.1, c.2]; rfl
  · have hs := start_plain k hT (v := s.ni) (s := s) A (by rcases hl with h | h; exact .inl h; exact .inr (.inl ⟨h, fun q => c ⟨h, q⟩⟩))
    rw [hs] at hm
    by_cases c1 : 250 < J.args.length
    · rw [if_pos c1] at hm
      rw [if_neg (by omega)] at K
      have too : ∀ r, Operands.gets J.args r = ⟨2, [], sayT 2, 0⟩ := fun r => by unfold Operands.gets; rw [if_pos (by exact c1)]; exact no_is 2 _ (by decide +kernel)
      refine no_ok hx S 2 hm ?_ K
      split
      · rename_i h; have : s.ni ≠ 0 := fun q => c ⟨l3.1 h, q⟩
        have w := S.inp; unfold Inp at w
        cases hq : J.inp with
        | none => rw [hq] at w; exact absurd w this
        | some i => dsimp only; rw [too]; rfl
      · rw [too]; rfl
    · rw [if_neg c1] at hm
      have ge : ∀ r, Operands.gets J.args r = Operands.ofPair r 0 := fun r => by unfold Operands.gets; rw [if_neg (by exact c1)]
      by_cases c2 : J.n = txt "printf" ∧ 1000 < Shell.size J.args
      · rw [if_pos c2] at hm; rw [if_pos ⟨c2.1, by omega, c2.2⟩] at K
        exact no_ok hx S 8 hm (by rw [no_is 8 _ (by decide +kernel)]) K
      · rw [if_neg c2, if_neg (show letter J.n ≠ 99 by rcases hl with h | h <;> rw [h] <;> decide)] at hm; rw [if_neg (fun q => c2 ⟨q.1, q.2.2⟩)] at K
        have L := size_args k hT
        by_cases c3 : letter J.n = 73
        · rw [if_pos (l3.2 c3)] at K; rw [if_pos c3] at hm
          have ni : s.ni ≠ 0 := fun q => c ⟨c3, q⟩
          have I := S.inp; unfold Inp at I; split at I
          · contradiction
          · rename_i i q; rw [q] at K; dsimp only at K; rw [ge] at K
            have li := k.small i q
            exact plain_ok hP k hx S l5 pl (i := i) (v := s.ni - 1) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) li I.2 (O.gives J.args i (by omega) k.big L li (fun q => absurd q (l6 c3))) hm K
        · rw [if_neg (fun q => c3 (l3.1 q)), ge] at K; rw [if_neg c3] at hm
          exact plain_ok hP k hx S l5 pl (i := []) (v := 0) rfl (by decide) rfl (O.gives J.args [] (by omega) k.big L (by decide) (fun _ => rfl)) hm K
/-- **these 13 tools are so**; what `Only` asks of each was proved with the tool -/
theorem only_tools : ∀ n ∈ onlyWords ++ Prompt.onlyInput, ∃ t, Only n t := by
  intro n h; simp only [onlyWords, Prompt.onlyInput, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, only_basename⟩
  · exact ⟨_, only_cal⟩
  · exact ⟨_, only_dirname⟩
  · exact ⟨_, only_echo⟩
  · exact ⟨_, only_expr⟩
  · exact ⟨_, only_false⟩
  · exact ⟨_, only_help⟩
  · exact ⟨_, only_printf⟩
  · exact ⟨_, only_test⟩
  · exact ⟨_, only_true⟩
  · exact ⟨_, only_dd⟩
  · exact ⟨_, only_tr⟩
  · exact ⟨_, only_tsort⟩
/-- they are all that have the letter W or I -/
theorem only_are : ∀ n ∈ Prompt.toolNames [], (letter n = 87 ∨ letter n = 73) ↔ n ∈ onlyWords ++ Prompt.onlyInput := by decide +kernel
end Call
