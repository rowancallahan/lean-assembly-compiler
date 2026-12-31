-- SPDX-License-Identifier: GPL-2.0-only
import CallPlain
/-! # nano/next/call.lean: a pipeline -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the words of a pipeline as `shell` hands them over: 21 begins a tool, 11 a file behind `<` -/
def fileCode : Option Text → Text | none => [] | some f => 11 :: (f ++ [15])
def code (l : List (List Text × Option Text)) : Text := l.flatMap fun (ws, f) => 21 :: (codeW ws ++ fileCode f)
theorem code_cons (ws f l) : code ((ws, f) :: l) = 21 :: (codeW ws ++ (fileCode f ++ code l)) := by simp [code]
theorem code_stops (l) : Stops (code l) := by cases l with | nil => exact .inl rfl | cons t l => obtain ⟨ws, f⟩ := t; rw [code_cons]; exact .inr ⟨_, _, rfl, .inr rfl⟩
theorem file_stops (f l) : Stops (fileCode f ++ code l) := by cases f with | none => exact code_stops l | some f => exact .inr ⟨_, _, rfl, .inl rfl⟩
/-- a tool that `Shell.read` lets pass, and words without the signs -/
def OkT (t : List Text × Option Text) : Prop := (∃ n args, t.1 = n :: args ∧ n ∈ Prompt.toolNames [] ∧ ∀ w ∈ args, Big w) ∧ ∀ f, t.2 = some f → Big f
/-- **a tool is run as the specification says**, whatever comes before and behind it -/
def ToolOk (D : Disk) (P : Nat → Text → Option Text) (n : Text) : Prop := ∀ (R : Bool → End → Prop) (J : Job) (x : List UInt8) (e : UInt64) (M : Mem) (s : C), J.Ok → J.n = n → Gone R → Seg x wORDS e J.T → Start J M s → m x = start x e s.ni (about x (wORDS + s.a) e) s →
  (s.lf.toNat < (Prompt.tool D helpText (J.n :: J.args) J.inp).work → R false .much) → ((Prompt.tool D helpText (J.n :: J.args) J.inp).work ≤ s.lf.toNat → Ends D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) (s.lf.toNat - (Prompt.tool D helpText (J.n :: J.args) J.inp).work)) → Goes D P J.T R false x M
/-- where the next tool begins -/
theorem next_eq {x : List UInt8} {a e : UInt64} {n : Text} {args : List Text} {f : Option Text} {l} (hn : Big n) (ha : ∀ w ∈ args, Big w) (hf : ∀ g, f = some g → Big g) (h : Seg x a e (21 :: (codeW (n :: args) ++ (fileCode f ++ code l)))) :
    Seg x (last (len' x) x (past x a) e) e (fileCode f ++ code l) ∧ Seg x (next x a e) e (code l) := by
  obtain ⟨-, h1, -⟩ := past_any (w := 21 :: n) (r := codeW args ++ (fileCode f ++ code l)) (h.of_eq (by rw [codeW_cons]; simp)) (by simpa using hn.not15)
  obtain ⟨-, h3⟩ := last_eq h1 ha (file_stops f l)
  refine ⟨h3, ?_⟩
  unfold next; dsimp only
  generalize last (len' x) x (past x a) e = z at *
  cases f with
  | none =>
    have : (decide (z < e) && rd x z == 11) = false := by
      cases l with
      | nil => rw [Bool.and_eq_false_iff]; left; simpa using Seg.nil h3
      | cons t l => obtain ⟨ws, f⟩ := t; rw [show fileCode none ++ code ((ws, f) :: l) = _ from code_cons ws f l] at h3; obtain ⟨-, q, -, -⟩ := Seg.cons h3; rw [q]; simp
    rw [this]; exact h3
  | some g =>
    have h4 : Seg x z e (11 :: (g ++ 15 :: code l)) := h3.of_eq (by simp [fileCode])
    obtain ⟨p, q, -, -⟩ := Seg.cons h4
    rw [if_pos (by rw [q]; simp [p])]
    exact (past_any (w := 11 :: g) (r := code l) h4 (by simpa using (hf g rfl).not15)).2.1
/-- the first tool of a pipeline: what it gives, and what the file behind `<` counts -/
def first (W : Shell.World) (inp : Option Text) (ws : List Text) (f : Option Text) : Gave × Nat := match f with
  | none => (W.tool ws inp, 0)
  | some f => match W.file f with
    | .ok i => (W.tool ws (some i), Shell.reading i + i.length)
    | .error why => (⟨1, [], f ++ why ++ [10], 0⟩, Shell.look)
theorem pipe_cons (W : Shell.World) (inp : Option Text) (ws f l) : Shell.pipe W inp ((ws, f) :: l) = (let p := first W inp ws f; let k := Shell.look + (inp.getD []).length + p.2 + p.1.work + p.1.output.length
    if l.isEmpty then { p.1 with work := k } else let r := Shell.pipe W (some p.1.output) l; ⟨r.status, r.output, p.1.said ++ r.said, k + r.work⟩) := by
  cases f with
  | none => rfl
  | some f => show _ = _; rw [Shell.pipe.eq_def]; unfold first; dsimp only; cases W.file f <;> rfl
theorem pipe_work (W : Shell.World) (inp : Option Text) {l} (h : l ≠ []) : Shell.look + (inp.getD []).length ≤ (Shell.pipe W inp l).work := by
  cases l with
  | nil => exact absurd rfl h
  | cons t l => obtain ⟨ws, f⟩ := t; rw [pipe_cons]; dsimp only; split <;> dsimp only <;> omega
/-- a file, as the specification reads it -/
theorem file_reads (D : Disk) (p : Text) : (D p = none → Prompt.file D p = .error sayFile) ∧ (∀ f, D p = some f → f.length ≤ 900000 → Prompt.file D p = .ok f) ∧ (∀ f, D p = some f → 900000 < f.length → Prompt.file D p = .error Operands.sayBig) := by
  refine ⟨fun h => by unfold Prompt.file; rw [h], fun f h l => by unfold Prompt.file; rw [h]; exact if_pos l, fun f h l => by unfold Prompt.file; rw [h]; exact if_neg (Nat.not_le.2 l)⟩
theorem why_ok (D : Disk) (p m : Text) (k : Fin 2) (h1 : k = 0 → D p = none) (h2 : k = 1 → ∃ f, D p = some f ∧ 900000 < f.length) : ∃ why, Prompt.file D p = .error why ∧ m ++ why ++ [10] = m ++ sayT k.val := by
  match k with
  | 0 => exact ⟨sayFile, (file_reads D p).1 (h1 rfl), by rw [List.append_assoc]; rfl⟩
  | 1 => obtain ⟨f, q1, q2⟩ := h2 rfl; exact ⟨Operands.sayBig, (file_reads D p).2.2 f q1 q2, by rw [List.append_assoc]; rfl⟩
/-- the message for a file that did not come, `k` is 2 or 3 -/
theorem lacks_eq {x : List UInt8} (k : Fin 2) (s : C) : lacks x (UInt64.ofNat (k.val + 2)) s = say x s.cu (endOf x s.cu) (UInt64.ofNat (Fin.castLE (by decide) k : Fin 11).val) { s with mi := s.mi + 1 } := by
  match k with | 0 => rfl | 1 => rfl
/-- **a tool has ended, and the pipeline goes on**: `go`: the tools behind it -/
theorem ready_ok {D P T R x M} {e : UInt64} (hx : Seg x wORDS e T) {n : Text} {args : List Text} {f : Option Text} {l} {pre : Text} (hn : Big n) (ha : ∀ w ∈ args, Big w) (hf : ∀ g, f = some g → Big g) (tp : T = pre ++ code ((n :: args, f) :: l)) {s : C} {y : Nat} {said : Text} {g : Gave} {j N} (hy : y + (code l).length = T.length)
    (hm : m x = ready x e s) (E : Exit T n pre.length y said g M s j N)
    (fin : l = [] → (g.output.length ≤ s.lf.toNat → R false (.done g.status (s.lf.toNat - g.output.length) g.output (said ++ g.said))) ∧ (s.lf.toNat < g.output.length → R false .much))
    (much : l ≠ [] → s.lf.toNat < g.output.length + (Shell.look + g.output.length) → R false .much)
    (go : l ≠ [] → ∀ x' e' M' (s' : C), Seg x' wORDS e' T → m x' = tool x' e' s' → Fits s' T → s'.o = [] → s'.b = [] → g.output.length + (Shell.look + g.output.length) ≤ s.lf.toNat → s'.lf.toNat = s.lf.toNat - (g.output.length + (Shell.look + g.output.length)) → s'.a.toNat = y → s'.ni.toNat = g.output.length + 1 → slice M' iNP.toNat g.output.length = g.output → Said M' s' (said ++ g.said) → Pot ((said ++ g.said).length + 80) s'.lf.toNat y → Goes D P T R false x' M') : Goes D P T R false x M := by
  have q := hx.skip s.a (by rw [E.at_, tp]; simp)
  rw [E.at_, tp, List.drop_left, code_cons] at q
  obtain ⟨s', N', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := cap_ok hx E (r := codeW args ++ (fileCode f ++ code l)) (q.of_eq (by rw [codeW_cons]; simp)) hn
  obtain ⟨-, q2⟩ := next_eq hn ha hf q
  unfold ready at hm; rw [e1] at hm
  have l1 := q2.le; have l2 := hx.le; have w : wORDS.toNat = 64 := rfl
  have yn : (next x (wORDS + s.a) e - wORDS).toNat = y := by rw [sub_nat (by omega)]; omega
  have sl : (said ++ g.said).length ≤ 900000 := by have := e11.1; have := e11.2; omega
  have w2 := e4.words
  by_cases hl : l = []
  · subst hl
    obtain ⟨a, b⟩ := fin rfl
    exact last_ok hx (Seg.nil q2) e4 e5 (by decide) hm e9 (by omega) e6 e7 e8 e10 sl (by rw [e2]; exact a) (by rw [e2]; exact b)
  · refine more_ok hx (q2.pos (by cases l with | nil => exact absurd rfl hl | cons t l => obtain ⟨ws, f⟩ := t; rw [code_cons]; simp)) e4 e5 (by decide) hm (by omega) e6 e7 e8 e10 sl (by rw [e2]; exact much hl) ?_
    intro x' e' M' s'' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    rw [e2] at a6 a7
    refine go hl x' e' M' s'' a1 a2 a3 a4 a5 a6 a7 (by rw [a8]; exact yn) a9 a10 a11 ⟨?_, e11.2⟩
    have := e11.1; have lk : Shell.look = 65536 := rfl; omega
/-- a tool that gives nothing, with status `st`, and the messages that this answer has already -/
theorem exit_said {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) {M : Mem} {j N} (h : Made j M s N) (hj : j ≤ 10) (hb : s.b.length ≤ 0x80000) (hs : Said N s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) (st : UInt8) (work : Nat) :
    Exit T n a y said ⟨st, [], ms, work⟩ M { s with ne := 0, st := st.toUInt64 } j N := by
  have f := S.fits
  exact ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, f.words, f.own⟩, h.same rfl rfl, hj,
    hb, S.at_, S.ends, S.g0, S.low, .inl ⟨rfl, by show 0 ≤ _; omega, rfl, rfl, ⟨hs.ng, hs.at_⟩, pot⟩⟩
/-- **a message for a file that did not come**, `k` is 2 or 3 -/
theorem lacks_ok {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) (ho : s.o = []) (hb : s.b = []) {M : Mem} (hs : Said M s (said ++ ms)) {x : List UInt8} {nm : Text} (nx : Seg x s.cu (endOf x s.cu) nm) (ln : nm.length ≤ 60000) (hm : s.mi.toNat + 1 < 2 ^ 32) (lm : said.length + ms.length + nm.length + 70 ≤ 900000) (k : Fin 2) :
    ∃ l o b N, lacks x (UInt64.ofNat (k.val + 2)) s = { s with mi := s.mi + 1, ng := l, o := o, b := b } ∧ b.length ≤ 60070 ∧ Made 1 M { s with mi := s.mi + 1, ng := l, o := o, b := b } N ∧ Said N { s with mi := s.mi + 1, ng := l, o := o, b := b } (said ++ (ms ++ (nm ++ sayT k.val))) ∧
      Same T n a y said { s with mi := s.mi + 1, ng := l, o := o, b := b } ∧ ∀ i < 0x800000, N i = M i := by
  have f := S.fits; have L := sayT_len (Fin.castLE (by decide) k : Fin 11); have L : (sayT k.val).length ≤ 70 := L
  obtain ⟨l, o, b, e1, e2, e3, e4, e5⟩ := say_ok nx (Fin.castLE (by decide) k : Fin 11) (s := { s with mi := s.mi + 1 }) ((Made.none M s ho hb).same rfl rfl) (by show s.b.length + _ + _ ≤ _; rw [hb]; show 0 + _ + _ ≤ _; omega) ⟨hs.ng, hs.at_⟩ (by rw [List.length_append]; omega)
  have e2 : b.length = s.b.length + (nm ++ sayT k.val).length := e2
  have e3 : l.toNat = (said ++ ms).length + (nm ++ sayT k.val).length := e3
  rw [hb] at e2; simp only [List.length_append, List.length_nil] at e2 e3
  refine ⟨l, o, b, _, by rw [lacks_eq]; exact e1, by omega, e4, by rw [List.append_assoc] at e5; exact e5, ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, f.small.ne, by show l.toNat < _; omega, f.small.g0, f.small.cu, by show (s.mi + 1).toNat < _; rw [UInt64.toNat_add]; show (_ + 1) % _ < _; omega, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩, S.at_, S.ends, S.g0, S.low⟩,
    fun i hi => Base.write_off _ _ _ _ (by omega)⟩
theorem event_1 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 1) : event x e 1 n l 1 g s = start x e (n + 1) g { s with ni := n + 1 } ∧ ∀ k : Fin 2, event x e (UInt64.ofNat (k.val + 2)) n l 1 g s = none' x e 1 (lacks x (UInt64.ofNat (k.val + 2)) s) := by
  refine ⟨?_, fun k => ?_⟩
  · unfold event; dsimp only; rw [h]; rfl
  · unfold event; dsimp only; rw [h]; match k with | 0 => rfl | 1 => rfl
theorem code_len (ws : List Text) (f l) : (code ((ws, f) :: l)).length = 1 + Shell.size ws + (fileCode f).length + (code l).length := by rw [code_cons]; simp [codeW_len]; omega
/-- **a pipeline**: `call` begins with the tool at `pre`, after its first work is paid -/
theorem pipe_ok {D : Disk} {P : Nat → Text → Option Text} {R : Bool → End → Prop} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) (T : Text) (l : List (List Text × Option Text)) : ∀ (pre : Text) (inp : Option Text) (said : Text) {x M} {e : UInt64} {s : C}, l ≠ [] → (∀ t ∈ l, OkT t) → (∀ t ∈ l, ∀ n, t.1.head? = some n → ToolOk D P n) → T = pre ++ code l →
    Seg x wORDS e T → m x = tool x e s → Fits s T → s.o = [] → s.b = [] → s.a.toNat = pre.length → Inp inp M s.ni → (∀ i, inp = some i → i.length ≤ 900000) → Said M s said → Pot (said.length + 80) s.lf.toNat pre.length →
    Meets R (Shell.pipe (Prompt.world D helpText) inp l) (s.lf.toNat + (Shell.look + (inp.getD []).length)) said → Goes D P T R false x M := by
  induction l with
  | nil => intro _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons t l ih =>
    intro pre inp said x M e s _ ok tools tp hx hm f so sb sa si sm hs pot mt
    obtain ⟨ws, fl⟩ := t
    obtain ⟨⟨n, args, hw, kn, big⟩, bf⟩ := ok _ (List.mem_cons_self ..)
    dsimp only at hw bf; subst hw
    have tk := tools _ (List.mem_cons_self ..) n rfl
    have hn : Big n := fun b hb => .inl ((lines_are n kn).big b hb)
    have ok' : ∀ t ∈ l, OkT t := fun t h => ok t (List.mem_cons_of_mem _ h)
    have tools' : ∀ t ∈ l, ∀ n, t.1.head? = some n → ToolOk D P n := fun t h => tools t (List.mem_cons_of_mem _ h)
    have tl : T.length = pre.length + (1 + Shell.size (n :: args) + (fileCode fl).length + (code l).length) := by rw [tp, List.length_append, code_len]
    have q := hx.skip s.a (by rw [sa, tp]; simp)
    rw [sa, tp, List.drop_left, code_cons] at q
    -- what follows when the tool, with input `inp'` and what its file counts, gives `g`
    have cont : ∀ (g : Gave) (i lf : Nat), first (Prompt.world D helpText) inp (n :: args) fl = (g, i) → lf + i + g.work = s.lf.toNat →
        ∀ x' e' M' s' j N, Seg x' wORDS e' T → m x' = ready x' e' s' → s'.lf.toNat = lf → Exit T n pre.length (pre.length + (1 + Shell.size (n :: args) + (fileCode fl).length)) said g M' s' j N → Goes D P T R false x' M' := by
      intro g i lf hg hl x' e' M' s' j N hx' hm' hlf E
      rw [pipe_cons, hg] at mt; dsimp only at mt
      refine ready_ok hx' hn big bf tp (by omega) hm' E ?_ ?_ ?_
      · intro hl'; subst hl'; rw [show List.isEmpty ([] : List (List Text × Option Text)) = true from rfl, if_pos rfl] at mt
        have a := mt.done; have b := mt.much; dsimp only at a b
        exact ⟨fun z => by have := a (by omega); rwa [show s.lf.toNat + (Shell.look + (inp.getD []).length) - (Shell.look + (inp.getD []).length + i + g.work + g.output.length) = s'.lf.toNat - g.output.length by omega] at this, fun z => b (by omega)⟩
      · intro hl' z; have w := pipe_work (Prompt.world D helpText) (some g.output) hl'
        rw [if_neg (by simpa using hl')] at mt; exact mt.much (by show _ < _ + _; simp only [Option.getD_some] at w; omega)
      · intro hl' x'' e'' M'' s'' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
        have w := pipe_work (Prompt.world D helpText) (some g.output) hl'
        rw [if_neg (by simpa using hl')] at mt
        have L : (pre ++ 21 :: (codeW (n :: args) ++ fileCode fl)).length = pre.length + (1 + Shell.size (n :: args) + (fileCode fl).length) := by simp [codeW_len]; omega
        refine ih (pre ++ 21 :: (codeW (n :: args) ++ fileCode fl)) (some g.output) (said ++ g.said) hl' ok' tools' (by rw [tp, code_cons]; simp) a1 a2 a3 a4 a5 (a8.trans L.symm) ⟨a9, a10⟩ (fun i hi => ?_) a11 (by rw [L]; exact a12) ?_
        · cases hi; rcases E.got with h | h; exact h.2.1; rw [h.2.2.1]; decide
        · simp only [Option.getD_some] at w ⊢
          have a := mt.done; have b := mt.much; dsimp only at a b
          exact ⟨fun z => by
            have := a (by omega)
            rw [show s.lf.toNat + (Shell.look + (inp.getD []).length) - (Shell.look + (inp.getD []).length + i + g.work + g.output.length + (Shell.pipe (Prompt.world D helpText) (some g.output) l).work) = s''.lf.toNat + (Shell.look + g.output.length) - (Shell.pipe (Prompt.world D helpText) (some g.output) l).work by omega] at this
            rwa [List.append_assoc], fun z => b (by omega)⟩
    have zz := (next_eq hn big bf q).1
    let s0 : C := { s with ne := 0, g0 := s.ng, mi := 0, th := 0, co := 0, st := 0, e := [] }
    have F0 : Fits s0 T := ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), f.small.ng, f.small.ng, f.small.cu, (show (0 : UInt64).toNat < 2 ^ 32 by decide), (show (0 : UInt64).toNat < 2 ^ 32 by decide), (show (0 : UInt64).toNat < 2 ^ 32 by decide), (show (0 : UInt64).toNat < 2 ^ 32 by decide)⟩, f.words, by show 0 ≤ _; omega⟩
    have sz : Shell.size (n :: args) = n.length + 1 + Shell.size args := by simp [Shell.size]
    have S0 : Same T n pre.length (pre.length + (1 + Shell.size (n :: args) + (fileCode fl).length)) said s0 := ⟨F0, sa, ⟨by omega, by omega⟩, hs.ng, pot⟩
    unfold tool at hm; dsimp only at hm
    cases fl with
    | none =>
      have : (decide (last (len' x) x (past x (wORDS + s.a)) e < e) && rd x (last (len' x) x (past x (wORDS + s.a)) e) == 11) = false := by
        cases l with
        | nil => rw [Bool.and_eq_false_iff]; left; simpa using Seg.nil zz
        | cons t l => obtain ⟨ws, f⟩ := t; rw [show fileCode none ++ code ((ws, f) :: l) = _ from code_cons ws f l] at zz; obtain ⟨-, q, -, -⟩ := Seg.cons zz; rw [q]; simp
      rw [this] at hm
      have JO : Job.Ok ⟨T, pre, n, args, fileCode none ++ code l, pre.length + (1 + Shell.size (n :: args) + (fileCode none).length), said, inp⟩ :=
        ⟨by rw [tp, code_cons], file_stops none l, kn, big, ⟨by show pre.length + 1 + Shell.size (n :: args) ≤ pre.length + (1 + Shell.size (n :: args) + (fileCode none).length); omega, by show pre.length + (1 + Shell.size (n :: args) + (fileCode none).length) ≤ T.length; omega⟩, sm⟩
      have hg : first (Prompt.world D helpText) inp (n :: args) none = (Prompt.tool D helpText (n :: args) inp, 0) := rfl
      refine tk R _ x e M s0 JO rfl G hx ⟨S0, so, sb, ⟨hs.ng, hs.at_⟩, si, rfl, rfl, rfl, rfl, rfl⟩ hm ?_ ?_
      · intro z; refine mt.much ?_; rw [pipe_cons, hg]; have z : s.lf.toNat < (Prompt.tool D helpText (n :: args) inp).work := z; dsimp only; split <;> dsimp only <;> omega
      · intro z x' e' M' s' j N a1 a2 a3 a4
        have z : (Prompt.tool D helpText (n :: args) inp).work ≤ s.lf.toNat := z
        exact cont _ 0 (s.lf.toNat - (Prompt.tool D helpText (n :: args) inp).work) hg (by omega) x' e' M' s' j N a1 a2 a3 a4
    | some fn =>
      have bfn := bf fn rfl
      have lfn : (fileCode (some fn)).length = fn.length + 2 := by simp [fileCode]
      have z4 : Seg x (last (len' x) x (past x (wORDS + s.a)) e) e (11 :: (fn ++ 15 :: code l)) := zz.of_eq (by simp [fileCode])
      obtain ⟨c1, c2, c3, c4⟩ := Seg.cons z4
      rw [if_pos (by rw [c2]; simp [c1])] at hm
      generalize last (len' x) x (past x (wORDS + s.a)) e = z at *
      have l1 := c3.le; have l2 := hx.le; have w64 : wORDS.toNat = 64 := rfl
      have nmd : Named x e (z + 1) fn := .inr ⟨by simp only [List.length_append, List.length_cons] at l1; omega, bfn, _, c3⟩
      have J0 : ∀ i : Text, i.length ≤ 900000 → Job.Ok ⟨T, pre, n, args, fileCode (some fn) ++ code l, pre.length + (1 + Shell.size (n :: args) + (fileCode (some fn)).length), said, some i⟩ := fun i hi =>
        ⟨by rw [tp, code_cons], file_stops (some fn) l, kn, big, ⟨by show pre.length + 1 + Shell.size (n :: args) ≤ pre.length + (1 + Shell.size (n :: args) + _); omega, by show pre.length + (1 + Shell.size (n :: args) + (fileCode (some fn)).length) ≤ T.length; omega⟩, fun j hj => by cases hj; exact hi⟩
      have pf : pathOf (0 : Fin 3).val fn = fn := rfl
      have hf := file_reads D fn
      have wk : ∀ g i, first (Prompt.world D helpText) inp (n :: args) (some fn) = (g, i) → s.lf.toNat < i + g.work → R false .much := fun g i hg q => by
        refine mt.much ?_; rw [pipe_cons, hg]; dsimp only; split <;> dsimp only <;> omega
      have g1 : ∀ f', D fn = some f' → f'.length ≤ 900000 → first (Prompt.world D helpText) inp (n :: args) (some fn) = (Prompt.tool D helpText (n :: args) (some f'), Shell.reading f' + f'.length) := fun f' h h' => by
        unfold first; dsimp only [Prompt.world]; rw [hf.2.1 f' h h']
      have g2 : ∀ why, Prompt.file D fn = .error why → first (Prompt.world D helpText) inp (n :: args) (some fn) = (⟨1, [], fn ++ why ++ [10], 0⟩, Shell.look) := fun why h => by
        unfold first; dsimp only [Prompt.world]; rw [h]
      have rd1 : factor 1 = 9 := rfl
      have s0' : Said M s0 said := ⟨hs.ng, hs.at_⟩
      have sl : said.length ≤ 60000 + 80 * 1024 := by have := pot.1; have := pot.2; omega
      refine file_ok hx F0 (Made.none M s0 so sb) (by decide) G short (i := z + 1) (t := iNP) (h := 1) (0 : Fin 3) nmd (by show s.b.length ≤ _; rw [sb]; decide) ⟨by decide, by decide⟩ (.inl rfl) hm ?_ ?_ ?_ ?_
      · intro q
        cases h : D fn with
        | none => exact wk _ _ (g2 _ (hf.1 h)) (Nat.lt_of_lt_of_le q (Nat.le_add_right _ _))
        | some f' =>
          by_cases h' : f'.length ≤ 900000
          · refine wk _ _ (g1 f' h h') (Nat.lt_of_lt_of_le q ?_); unfold Shell.reading; omega
          · exact wk _ _ (g2 _ (hf.2.2 f' h (by omega))) (Nat.lt_of_lt_of_le q (Nat.le_add_right _ _))
      · intro f' h h' q; rw [pf] at h
        refine wk _ _ (g1 f' h h') (Nat.lt_of_lt_of_le q ?_); rw [rd1]; unfold Shell.reading; omega
      · intro x' e' M' f' lf z' h h' a1 a2 a3 a4 a5 a6
        rw [pf] at h; rw [rd1] at a3
        have n1 : (UInt64.ofNat f'.length + 1).toNat = f'.length + 1 := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; show (_ % _ + 1) % _ = _; omega
        have lf0 : lf.toNat + (Shell.look + 9 * f'.length) = s.lf.toNat := a3
        have a7 := a6.trans (event_1 (x := x') rfl).1
        have F1 : Fits { s0 with ph := 1, lf := lf, cu := z + 1, o := [], b := [], ni := UInt64.ofNat f'.length + 1 } T := by
          have F := F0.other (ph := 1) (lf := lf) (cu := z + 1) [] [] (by decide) (by have := f.small.lf; omega) (by omega)
          exact ⟨⟨F.small.ph, F.small.lf, F.small.a, by show (UInt64.ofNat f'.length + 1).toNat < _; omega, F.small.ne, F.small.ng, F.small.g0, F.small.cu, F.small.mi, F.small.th, F.small.co, F.small.st⟩, F.words, F.own⟩
        have S1 : Same T n pre.length (pre.length + (1 + Shell.size (n :: args) + (fileCode (some fn)).length)) said { s0 with ph := 1, lf := lf, cu := z + 1, o := [], b := [], ni := UInt64.ofNat f'.length + 1 } :=
          ⟨F1, S0.at_, S0.ends, S0.g0, ⟨by have := pot.1; show _ + 80 * lf.toNat ≤ _; omega, pot.2⟩⟩
        refine tk R _ x' e' M' _ (J0 f' h') rfl G a1 ⟨S1, rfl, rfl, s0'.kept a4 (by omega) (.inr (by show 0x300000 + _ ≤ 0x800000; omega)) rfl, ⟨n1, a5⟩, rfl, rfl, rfl, rfl, rfl⟩ a7 ?_ ?_
        · intro q; have q : lf.toNat < (Prompt.tool D helpText (n :: args) (some f')).work := q
          refine wk _ _ (g1 f' h h') ?_; unfold Shell.reading; omega
        · intro q x'' e'' M'' s'' j N b1 b2 b3 b4
          have q : (Prompt.tool D helpText (n :: args) (some f')).work ≤ lf.toNat := q
          exact cont _ _ (lf.toNat - (Prompt.tool D helpText (n :: args) (some f')).work) (g1 f' h h') (by unfold Shell.reading; omega) x'' e'' M'' s'' j N b1 b2 b3 b4
      · intro x' e' M' k n' l' lf h1 h2 a1 a3 a4 a6
        rw [pf] at h1 h2; have a3 : lf.toNat + Shell.look = s.lf.toNat := a3; have lk : Shell.look = 65536 := rfl
        have a6 := a6.trans ((event_1 (x := x') rfl).2 k)
        have F := F0.other (ph := 1) (lf := lf) (cu := z + 1) [] [] (by decide) (by have := f.small.lf; omega) (by omega)
        have nx := (nmd.shift hx a1).seg a1.1
        have lfk := l1; simp only [List.length_append, List.length_cons] at lfk
        have lT := f.words
        have S1 : Same T n pre.length (pre.length + (1 + Shell.size (n :: args) + (fileCode (some fn)).length)) said { s0 with ph := 1, lf := lf, cu := z + 1, o := [], b := [] } := ⟨F, S0.at_, S0.ends, S0.g0, ⟨by have := pot.1; show _ + 80 * lf.toNat ≤ _; omega, pot.2⟩⟩
        obtain ⟨u, o, b, N, e1, e2, e3, e4, e5, -⟩ := lacks_ok S1 rfl rfl (ms := []) (by rw [List.append_nil]; exact s0'.kept a4 (by omega) (.inr (by decide)) rfl) nx (by omega) (by show (0 : UInt64).toNat + 1 < _; decide) (by rw [List.length_nil]; omega) k
        have po : Pot (said ++ ([] ++ (fn ++ sayT k.val))).length lf.toNat (pre.length + (1 + Shell.size (n :: args) + (fileCode (some fn)).length)) := by
          have L := sayT_len (Fin.castLE (by decide) k : Fin 11); have L : (sayT k.val).length ≤ 70 := L
          simp only [List.length_append, List.length_nil]; have := pot.1; exact ⟨by omega, by omega⟩
        obtain ⟨why, w1, w2⟩ := why_ok D fn fn k h1 h2
        have E := exit_said e5 e3 (by decide) (Nat.le_trans e2 (by decide)) e4 po 1 0
        rw [List.nil_append, ← w2] at E
        unfold none' at a6; rw [e1] at a6
        exact cont _ _ lf.toNat (g2 why w1) (by show _ + _ + 0 = _; exact a3) x' e' M' _ 1 _ a1 a6 rfl E
end Call
