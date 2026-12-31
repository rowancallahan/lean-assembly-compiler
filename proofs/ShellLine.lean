-- SPDX-License-Identifier: GPL-2.0-only
import ShellMeets
/-! # nano/next/shell.lean: a line is typed. The whole, as `Shell.step` says it -/
namespace Script
open Shell (Word Piece State World Cmd Ran Gave Tok Res)
open Parse (Ok OkW FineC GoodT toks Typed ToolOk)
open Brain (answer tell who exec want cp ce pk bODY rAW cOL pTH)
/-- what `Shell.read` accepts: words are words, and its tape is at most 6 times as long as the text -/
theorem read_fit {tools old : List Text} {l : Text} (hl : Typed l) (ll : l.length < 2 ^ 28) {c : Cmd} (h : Shell.read tools old l = .ok c) : Fit c ∧ c.code.length ≤ 6 * l.length + 2 := by
  unfold Shell.read at h
  obtain ⟨ts, h1, h⟩ := Parse.ok_bind h
  obtain ⟨g1, g2⟩ := Parse.lex_good _ .plain none l ts hl (fun z => absurd rfl z) Parse.good_nil h1
  dsimp only at h
  split at h
  · cases h; exact ⟨trivial, by simp [Cmd.code]⟩
  obtain ⟨⟨c', r⟩, h2, h⟩ := Parse.ok_bind h
  have len := (Parse.list_len _).2.2.2.2 _ _ _ h2
  simp only [Parse.opn, Option.getD_none, List.length_nil] at g2
  have G := (Parse.go_eq (t := toks ts) Shell.deep).2.2.2.2 ts 0 [] ⟨by omega, by simp, by simp⟩ g1
  rw [h2] at G; have G : FineC c' := G.2.2.2
  have no : ∀ {b : Bool} {why : String} {F : Res Cmd}, (if ¬ b = true then (Shell.said why : Res Cmd) else F) = .ok c → b = true ∧ F = .ok c := fun {b why F} h => by
    split at h; cases h; next q => exact ⟨by simpa using q, h⟩
  dsimp only at h
  split at h; · cases h
  obtain ⟨-, h⟩ := no h; obtain ⟨-, h⟩ := no h; obtain ⟨h3, h⟩ := no h
  cases h
  exact ⟨fit_of G h3, by unfold Parse.L at len; omega⟩
theorem lit_len (n : Nat) : ∀ (x : List UInt8) (s : UInt64) (o : List UInt8), (Parse.lit n x s o).length ≤ o.length + n := by
  induction n with
  | zero => intro x s o; exact Nat.le_refl _
  | succ n ih => intro x s o; rw [Parse.lit]; split; omega; have := ih x (s >>> 8) (put o (s &&& 255)); have : (put o (s &&& 255)).length = o.length + 1 := (by simp [put_eq]); omega
theorem text_len (c : UInt64) : (Parse.text c).length ≤ 100 := by
  by_cases h : c.toNat < 256
  · have a : ∀ k < 256, (Parse.text (UInt64.ofNat k)).length ≤ 100 := by decide +kernel
    have := a c.toNat h; rwa [UInt64.ofNat_toNat] at this
  · have ne : ∀ k : UInt64, k.toNat < 256 → ¬ (c == k) = true := fun k hk z => h (by rw [beq_iff_eq.1 z]; exact hk)
    have big : 255 < c := by rw [UInt64.lt_iff_toNat_lt]; show 255 < _; omega
    unfold Parse.text Parse.say
    repeat rw [if_neg (ne _ (by decide))]
    rw [if_pos big]
    have l := lit_len 8 []
    have l1 := l 0x272e2e27 (Parse.lit 8 [] 0x20666f2065646973 (Parse.lit 8 [] 0x6e6920796c6e6f20 (put [] (c >>> 8))))
    have l2 := l 0x20666f2065646973 (Parse.lit 8 [] 0x6e6920796c6e6f20 (put [] (c >>> 8)))
    have l3 := l 0x6e6920796c6e6f20 (put [] (c >>> 8))
    have l4 : (put [] (c >>> 8)).length = 1 := rfl
    omega
theorem lit_some (n : Nat) (x : List UInt8) (s : UInt64) {o : List UInt8} (h : 0 < o.length) : 0 < (Parse.lit n x s o).length := by
  induction n generalizing s o with
  | zero => exact h
  | succ n ih => rw [Parse.lit]; split; exact h; exact ih _ (by simp [put_eq])
theorem text_some (c : UInt64) : Parse.text c ≠ [] := by
  by_cases h : c.toNat < 256
  · have a : ∀ k < 256, Parse.text (UInt64.ofNat k) ≠ [] := by decide +kernel
    have := a c.toNat h; rwa [UInt64.ofNat_toNat] at this
  · have ne : ∀ k : UInt64, k.toNat < 256 → ¬ (c == k) = true := fun k hk z => h (by rw [beq_iff_eq.1 z]; exact hk)
    have big : 255 < c := by rw [UInt64.lt_iff_toNat_lt]; show 255 < _; omega
    unfold Parse.text Parse.say
    repeat rw [if_neg (ne _ (by decide))]
    rw [if_pos big]
    exact List.length_pos_iff.1 (lit_some _ _ _ (lit_some _ _ _ (lit_some _ _ _ (by simp [put_eq]))))
/-- a reason says something, and is short -/
def Says (w : Text) : Prop := w ≠ [] ∧ w.length ≤ 100
theorem text_says (c : UInt64) : Says (Parse.text c) := ⟨text_some c, text_len c⟩
theorem read_no {tools old : List Text} {l : Text} (hl : Typed l) (ll : l.length < 2 ^ 28) {why : Text} (h : Shell.read tools old l = .no why) : Says why := by
  have R : Parse.Rest l 0 l := ⟨by omega, by simp, by simp⟩
  have LX := Parse.lex_eq (len' l + 1) (l.length + 1) .plain none l l 0 [] R hl (Nat.lt_succ_self _) (Nat.lt_succ_self _) (fun z => absurd rfl z)
  unfold Shell.read at h
  cases hs : Shell.lex (l.length + 1) .plain none l with
  | more => rw [hs] at h; cases h
  | no w => rw [hs] at h LX; have LX : Parse.Why _ w := LX; cases h; rw [← LX.2.2]; exact text_says _
  | ok ts =>
    rw [hs] at h; replace h : (if Shell.lines ts = [] then _ else _) = _ := h
    split at h; · cases h
    obtain ⟨g1, g2⟩ := Parse.lex_good _ .plain none l ts hl (fun z => absurd rfl z) Parse.good_nil hs
    simp only [Parse.opn, Option.getD_none, List.length_nil] at g2
    have G := (Parse.go_eq (t := toks ts) Shell.deep).2.2.2.2 ts 0 [] ⟨by omega, by simp, by simp⟩ g1
    cases h2 : Shell.list Shell.deep ts with
    | more => rw [h2] at h; cases h
    | no w => rw [h2] at h G; have G : Parse.Why _ w := G; cases h; rw [← G.2.2]; exact text_says _
    | ok c =>
      rw [h2] at h; obtain ⟨c, r⟩ := c
      have no : ∀ {p : Prop} [Decidable p] {w : String} {F : Res Cmd}, Says (txt w) → (if p then (Shell.said w : Res Cmd) else F) = .no why → Says why ∨ F = .no why := fun {p _ w F} hw h => by
        split at h; · cases h; exact .inl hw
        exact .inr h
      replace h : (if r ≠ [] then _ else _) = _ := h
      rcases no (by unfold Says; decide +kernel) h with h | h; exact h
      rcases no (by unfold Says; decide +kernel) h with h | h; exact h
      rcases no (by unfold Says; decide +kernel) h with h | h; exact h
      rcases no (by unfold Says; decide +kernel) h with h | h; exact h
      cases h
theorem names_short (v : Vars) : (Parse.names (v.map (·.1))).length ≤ (codeV v).length + 1 := by
  induction v with
  | nil => simp [Parse.names]
  | cons a v ih => rw [show a = (a.1, a.2) from rfl, codeV_cons]; simp only [Parse.names, List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
theorem named_eq (v : Vars) : ∀ (n : Nat) {b : Text} {i : UInt64} (o : Text), OkV v → Seg b i (len b) (codeV v) → v.length ≤ n → named n b i o = o ++ Parse.names (v.map (·.1)) := by
  induction v with
  | nil => intro n b i o _ h hn; have : named n b i o = put o 0 := by cases n with | zero => rfl | succ n => rw [named, if_neg h.nil]
           rw [this]; simp [Parse.names, put_eq]
  | cons a v ih =>
    intro n b i o ok h hn; obtain ⟨y, w⟩ := a; obtain ⟨n, rfl⟩ := fuel' hn (by simp)
    rw [codeV_cons] at h
    have y4 : 4 ∉ y := big_not (name_big (ok.name _ List.mem_cons_self)) 4 (by simp [big])
    have y15 : 15 ∉ y ++ 4 :: w := by
      have := big_not (name_big (ok.name _ List.mem_cons_self)) 15 (by simp [big]); have := big_not (ok.value _ List.mem_cons_self) 15 (by simp [big]); simp_all
    obtain ⟨-, k2, -⟩ := find_eq 15 (y ++ 4 :: w) (r := codeV v) (len' b) (h.of_eq (by simp)) y15 (by have := h.fuel; simp at this ⊢; omega)
    rw [show (15 : UInt8).toUInt64 = 15 from rfl] at k2
    have v1 := value_eq 4 y (len' b) (r := w ++ 15 :: codeV v) o h y4 (by have := h.fuel; simp at this; omega)
    rw [show (4 : UInt8).toUInt64 = 4 from rfl] at v1
    rw [named, if_pos (h.pos (by simp)), v1, ih n _ ⟨fun a h => ok.name a (by simp [h]), fun a h => ok.value a (by simp [h]), (List.nodup_cons.1 ok.once).2⟩ k2 (by simpa using hn)]
    simp [Parse.names, put_eq]
theorem nil0_eq (l : Text) : ∀ (n : Nat) {b : Text} {i : UInt64} (o : Text), Seg b i (len b) l → l.length ≤ n → nil0 n b i o = o ++ l.map (fun c => if c = 32 then 0 else c) ++ [0] := by
  induction l with
  | nil => intro n b i o h hn; have : nil0 n b i o = put o 0 := by cases n with | zero => rfl | succ n => rw [nil0, if_neg h.nil]
           rw [this]; simp [put_eq]
  | cons c l ih =>
    intro n b i o h hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
    have a : ∀ c : UInt8, (if c.toUInt64 == 32 then 0 else c.toUInt64).toUInt8 = if c = 32 then 0 else c := allBytes (by decide +kernel)
    rw [nil0, if_pos h1, h2, ih n _ h3 (by simpa using hn), put_eq, a]; simp
/-- the tools that this shell knows -/
def ourTools : List Text := (ours.splitOn 32).dropLast
theorem ours_names (o : Text) : nil0 (len' ours) ours 0 o = o ++ Parse.names ourTools := by
  rw [nil0_eq ours (len' ours) o (Seg.all ours (by decide +kernel)) (Nat.le_refl _), List.append_assoc]
  congr 1
/-- the state with one byte more to come -/
theorem state_more {x : List UInt8} {h l t i e : UInt64} {T : Text} (c : UInt8) (sp : Seg x i e T) (s : S) (hv : s.v.length < 2 ^ 32) (hs : s.s.length < 2 ^ 32) (hr : s.r.length < 2 ^ 32) (hT : T.length < 2 ^ 31) : put (state x h l t i e 1 s) c.toUInt64 = stateB h l t s (T ++ [c]) := by
  have n : (e - i + 1).toNat = (T ++ [c]).length := by
    have := sp.le; have k : (e - i).toNat = T.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    rw [UInt64.toNat_add, k]; simp; omega
  unfold state; dsimp only
  rw [app_all _ _ hv, app_all _ _ hs, app_all _ _ hr, cut_eq _ _ _ sp sp.fuel, put_eq, u8]; unfold nums; simp only [w4_eq, n, Parse.len_eq hv, Parse.len_eq hs, Parse.len_eq hr]
  simp [stateB, numsB]
/-- what the state of the specification is when a script has ended so -/
def fin : Shell.End → State
  | .ok σ => σ
  | .error (why, σ) => { σ with status := 2, stopped := some why }
/-- what is asked of `parse` -/
def question (vars : Vars) (l : Text) : Text := Parse.names ourTools ++ Parse.names (vars.map (·.1)) ++ l
theorem act_line (x : Text) (n l t e : UInt64) (s : S) : act x (5 : UInt8).toUInt64 n 0 l t e s = line x t s := by unfold act; rw [if_pos (by decide), if_pos (by decide)]
theorem Idle.len {vars status lines st} (h : Idle vars status lines st) : st.length = 52 + (codeV vars).length + lines.length := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6, rfl⟩ := h; simp [stateB, numsB, le4, h1, h4, h5]; omega
/-- **a line is typed**, `new`, behind the lines `old` that wait: it is too long, or `parse` is asked -/
theorem line_eq {vars : Vars} {status : UInt8} {old new st : Text} (id : Idle vars status old st) (hv : OkV vars) (vm : (codeV vars).length ≤ 60000) (b : UInt8) (n : Nat) (hn : n < 2 ^ 32) (hl : (old ++ new).length < 2 ^ 20) :
    (Shell.room < (old ++ new ++ [10]).length → ∃ st', m (eventB 5 b n ++ (st ++ new)) = (Ask.over st' (txt "too long")).bytes ∧ Idle vars 2 [] st') ∧
    (¬ Shell.room < (old ++ new ++ [10]).length → ∃ st' s, m (eventB 5 b n ++ (st ++ new)) = (Ask.parse st' (question vars (old ++ new ++ [10]))).bytes ∧
      s.v = codeV vars ∧ s.st = status.toUInt64 ∧ s.hd = 0 ∧ s.s = [] ∧ s.r = [] ∧ s.tl = 0 ∧ s.wk = 0 ∧ ∃ l t, l.toNat = (old ++ new ++ [10]).length ∧ Small 1 l t s (old ++ new ++ [10]) ∧ st' = stateB 1 l t s (old ++ new ++ [10])) := by
  have sl := id.len
  obtain ⟨s, h1, h2, h3, h4, h5, h6, rfl⟩ := id
  simp only [List.length_append] at hl
  have xl : (eventB 5 b n ++ (stateB 0 0 0 s old ++ new)).length < 2 ^ 28 := by simp [eventB, le4]; omega
  obtain ⟨t', e', g1, g2, g3, -⟩ := load_eq (k := 5) (b := b) (z := new) h6 hn (by omega)
  generalize eventB 5 b n ++ (stateB 0 0 0 s old ++ new) = x at *
  have seg := g2.join g3
  have lx := seg.le; have lx' := Parse.len_eq (x := x) (by omega)
  have ln : (len x - t' + 1).toNat = (old ++ new ++ [10]).length := by
    have k : (len x - t').toNat = (old ++ new).length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    rw [UInt64.toNat_add, k]; simp; omega
  rw [g1, act_line]
  constructor
  · intro q
    obtain ⟨st', e1, e2, -⟩ := ends_eq (x := x) (by omega) (k := 10) (by simp) (s := { s with p := t' + (s.p - 0), c := t' + (s.c - 0), ex := 0 }) h1 vm (status := status) (fun z => absurd z (by decide))
    exact ⟨st', by unfold line; dsimp only; rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, ln]; exact q)]; exact e1, e2⟩
  · intro q
    have q' : ¬ 60000 < (old ++ new ++ [10]).length := q
    let s1 : S := { s with p := t' + (s.p - 0), c := t' + (s.c - 0), ex := 0, tl := 0, wk := 0 }
    have e1 := state_more (h := 1) (l := len x - t' + 1) (t := t') 10 seg s1 (by show s.v.length < _; rw [h1]; omega) (by show s.s.length < _; rw [h4]; decide) (by show s.r.length < _; rw [h5]; decide) (by simp; omega)
    refine ⟨stateB 1 (len x - t' + 1) t' s1 (old ++ new ++ [10]), tidy t' s1, ?_, h1, ?_, ?_, h4, h5, rfl, rfl, len x - t' + 1, t', ln, tidy_small t' s1 _ (by decide) (by rw [ln]; omega), (tidy_eq _ _ _ _ _).symm⟩
    · unfold line; dsimp only; rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, ln]; exact q)]
      have e2 : ∀ o, cut (len' x) x t' (len x) (named (len' s.v) s.v 0 (nil0 (len' ours) ours 0 o)) = o ++ (Parse.names ourTools ++ Parse.names (vars.map (·.1)) ++ (old ++ new)) := fun o => by
        rw [ours_names, h1, named_eq vars (len' (codeV vars)) _ hv (Seg.all _ (by omega)) (vars_short (Nat.le_refl _)), cut_eq _ _ _ seg seg.fuel]; simp
      rw [show put (state x 1 (len x - t' + 1) t' t' (len x) 1 s1) 10 = _ from e1]
      rw [e2, put_eq]
      generalize hS : stateB 1 (len x - t' + 1) t' s1 (old ++ new ++ [10]) = sb
      have sbl : sb.length < 2 ^ 21 := by rw [← hS]; simp [stateB, numsB, le4, s1, h1, h4, h5]; omega
      have nmv : (Parse.names (vars.map (·.1))).length ≤ 60001 := by have := names_short vars; omega
      have nmo : (Parse.names ourTools).length ≤ 1000 := by decide +kernel
      rw [show sb ++ (Parse.names ourTools ++ Parse.names (vars.map (·.1)) ++ (old ++ new)) ++ [(10 : UInt64).toUInt8] = sb ++ question vars (old ++ new ++ [10]) by simp [question]]
      have ql : (question vars (old ++ new ++ [10])).length < 2 ^ 22 := by unfold question; simp only [List.length_append] at q' ⊢; omega
      rw [show len (sb ++ question vars (old ++ new ++ [10])) - len sb = num (question vars (old ++ new ++ [10])) from mid_len sb.length _ _ (by omega) (by simp) (by omega)]; rfl
    · show low s.st = _; rw [h2, low_eq]; have := status.toNat_lt; simp; omega
    · show low s.hd = _; rw [h3]; rfl
theorem act_more (x : Text) (n l t e : UInt64) (s : S) (h : rd x e = 2) : act x (1 : UInt8).toUInt64 n 1 l t e s = more x t e s := by unfold act; rw [h]; rfl
theorem act_refused (x : Text) (n l t e : UInt64) (s : S) (h : rd x e = 1) : act x (1 : UInt8).toUInt64 n 1 l t e s = refused x (e + 1) (e + n) s := by unfold act; rw [h]; rfl
theorem act_goes (x : Text) (n l t e : UInt64) (s : S) (h : rd x e = 0) : act x (1 : UInt8).toUInt64 n 1 l t e s = goes x (e + 1) (e + n) l { s with p := e + 1, c := e + 1 } := by unfold act; rw [h]; rfl
/-- **What `shell` does with a line.** `Shell.step`, the specification, says `none`: a line more is wanted, and the text is kept. Or it says how it ends: whatever comes as an answer, `shell` ends, with these variables, this status, this reason, and these pipelines ran, in this order -/
theorem shell_eq {D : Disk} {W : World} (fair : Fair D W) {vars : Vars} {status : UInt8} {old new st : Text} (id : Idle vars status old st) (hv : OkV vars) (vm : (codeV vars).length ≤ 60000) (b : UInt8) (n : Nat) (hn : n < 2 ^ 32)
    (ty : Typed (old ++ new ++ [10])) (hl : (old ++ new).length < 2 ^ 20) :
    let x := eventB 5 b n ++ (st ++ new); let l := old ++ new ++ [10]; let s0 : State := { vars := vars, status := status, ran := [] }
    (∃ st' σ, m x = (Ask.over st' (σ.stopped.getD [])).bytes ∧ Shell.step W ourTools s0 l = some σ ∧ σ.ran = [] ∧ Idle σ.vars σ.status [] st') ∨
    ∃ st', m x = (Ask.parse st' (question vars l)).bytes ∧ ∀ μ x2 μ' r, Hears D W 0 (.parse st' (question vars l)) μ x2 μ' r → r = [] ∧
      match Shell.step W ourTools s0 l with
      | none => ∃ st2, m x2 = (Ask.more st2).bytes ∧ Idle vars status l st2
      | some σ => ∃ a E, m x2 = Ask.bytes a ∧ Leads D W a μ' [] E ∧ fin E = σ := by
  intro x l s0
  obtain ⟨L1, L2⟩ := line_eq id hv vm b n hn hl
  have ll : l.length < 2 ^ 21 := by show (old ++ new ++ [10]).length < _; rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
  by_cases q : Shell.room < l.length
  · obtain ⟨st', e1, e2⟩ := L1 q
    refine .inl ⟨st', { s0 with tools := 0, work := 0, held := 0, long := l.length, stopped := some (txt "too long"), status := 2 }, e1, ?_, rfl, e2⟩
    unfold Shell.step; dsimp only; rw [if_pos q]
  right
  obtain ⟨st', s, e1, h1, h2, h3, h4, h5, h6, h7, lu, t0, l1, sm, rfl⟩ := L2 q
  refine ⟨_, e1, fun μ x2 μ' r h => ?_⟩
  have q' : ¬ 60000 < l.length := q
  have q2 : (old ++ new ++ [10]).length ≤ 60000 := Nat.le_of_not_lt q'
  have sb : (stateB 1 lu t0 s l).length < 2 ^ 21 := by simp only [stateB, numsB, le4, h1, h4, h5, List.length_append, List.length_cons, List.length_nil]; omega
  have nmv := names_short vars
  have nmo : (Parse.names ourTools).length ≤ 1000 := by decide +kernel
  have tok1 : ∀ a ∈ ourTools, a ≠ [] ∧ a.all Shell.letter = true := by decide +kernel
  have tok : ∀ a ∈ ourTools, ToolOk a := fun a ha => ⟨(tok1 a ha).1, List.all_eq_true.1 (tok1 a ha).2⟩
  have P := Parse.parse_eq ourTools (vars.map (·.1)) l tok
    (fun a ha => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact hv.name p hp) ty (by simp only [List.length_append]; omega)
  have e0 : Shell.step W ourTools s0 l = match Shell.read ourTools (vars.map (·.1)) l with
      | .ok c => some (fin (Shell.run W c { s0 with tools := 0, work := 0, held := 0, long := l.length, stopped := none }))
      | .no why => some { s0 with tools := 0, work := 0, held := 0, long := l.length, status := 2, stopped := some why }
      | .more => none := by
    unfold Shell.step; dsimp only; rw [if_neg q]
    cases Shell.read ourTools (vars.map (·.1)) l with
    | more => rfl
    | no why => rfl
    | ok c => dsimp only; cases Shell.run W c { s0 with tools := 0, work := 0, held := 0, long := l.length, stopped := none } <;> rfl
  rw [e0]
  cases h with
  | parse b' =>
    refine ⟨rfl, ?_⟩
    rw [show Parse.m (question vars l) = _ from P]
    have small : (Shell.read ourTools (vars.map (·.1)) l).code.length ≤ 360003 := by
      cases hr : Shell.read ourTools (vars.map (·.1)) l with
      | more => simp [Res.code]
      | no why => have := (read_no ty (by omega) hr).2; simp [Res.code]; omega
      | ok c => have := (read_fit ty (by omega) hr).2; simp [Res.code]; omega
    rw [List.take_of_length_le small]
    generalize hC : (Shell.read ourTools (vars.map (·.1)) l).code = C at small ⊢
    have x2l : (eventB 1 b' C.length ++ (stateB 1 lu t0 s l ++ C)).length < 2 ^ 28 := by simp only [List.length_append, eventB, le4, List.length_cons, List.length_nil]; omega
    obtain ⟨t', e', g1, g2, g3, -⟩ := load_eq (k := 1) (b := b') (n := C.length) (z := C) sm (by omega) (Nat.lt_trans x2l (by decide))
    generalize eventB 1 b' C.length ++ (stateB 1 lu t0 s l ++ C) = x2 at *
    rw [g1]
    have lx := g3.le; have lx' := Parse.len_eq (x := x2) (by omega)
    have en : e' + UInt64.ofNat C.length = len x2 := seg_all_end g3 (by omega) rfl
    cases hr : Shell.read ourTools (vars.map (·.1)) l with
    | more =>
      rw [hr] at hC; rw [← hC] at g3
      have rb : rd x2 e' = 2 := one_byte g3
      rw [act_more _ _ _ _ _ _ rb]
      let s2 : S := { s with p := t' + (s.p - t0), c := t' + (s.c - t0), ex := 0 }
      have e3 := state_eq (h := 0) (l := 0) (t := t') g2 s2 (by show s.v.length < _; rw [h1]; omega) (by show s.s.length < _; rw [h4]; decide) (by show s.r.length < _; rw [h5]; decide)
      refine ⟨stateB 0 0 t' s2 l, by show more x2 t' e' s2 = _; unfold more; dsimp only; rw [e3]; rfl, ?_⟩
      rw [show stateB 0 0 t' s2 l = stateB 0 0 0 { s2 with p := s2.p - t', c := s2.c - t' } l by simp only [stateB, numsB, UInt64.sub_zero]]
      exact idle_eq _ h1 h2 h3 h4 h5
    | no why =>
      rw [hr] at hC; rw [← hC] at g3
      obtain ⟨-, rb, g4, -⟩ := Seg.cons (b := 1) (l := why) g3
      rw [act_refused _ _ _ _ _ _ rb, en]
      have wl := (read_no ty (by omega) hr).2
      let s2 : S := { s with p := t' + (s.p - t0), c := t' + (s.c - t0), ex := 0, st := 2 }
      have e3 := state_eq (h := 0) (l := 0) (t := 0) (Seg.none (x := x2) (i := 0) (by omega) (by simp)) s2 (by show s.v.length < _; rw [h1]; omega) (by show s.s.length < _; rw [h4]; decide) (by show s.r.length < _; rw [h5]; decide)
      have I : Idle vars 2 [] (stateB 0 0 0 s2 []) := idle_eq s2 h1 rfl h3 h4 h5
      have il := I.len; simp only [List.length_nil] at il
      refine ⟨.over (stateB 0 0 0 s2 []) why, .error (why, { s0 with tools := 0, work := 0, held := 0, long := l.length, stopped := none }), ?_, .over (by omega) ⟨rfl, rfl, I, hv, vm⟩, rfl⟩
      show refused x2 (e' + 1) (len x2) s2 = _
      unfold refused; dsimp only; rw [e3, cut_eq _ _ _ g4 g4.fuel]
      have k : len x2 - (e' + 1) = num why := UInt64.toNat_inj.1 (by
        have := g4.le; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), show (num why).toNat = why.length from Parse.len_eq (by omega)]; omega)
      rw [k]; rfl
    | ok c =>
      rw [hr] at hC; rw [← hC] at g3
      obtain ⟨-, rb, g4, -⟩ := Seg.cons (b := 0) (l := c.code) g3
      obtain ⟨f1, f2⟩ := read_fit ty (by omega) hr
      have f2 : c.code.length ≤ 6 * l.length + 2 := f2
      rw [act_goes _ _ _ _ _ _ rb, en]
      have lm : lu.toNat ≤ 60000 := by rw [l1]; omega
      let σ0 : State := { s0 with tools := 0, work := 0, held := 0, long := l.length, stopped := none }
      obtain ⟨a, r1, r2⟩ := goes_leads (below fair (left σ0 + 1)) (x := x2) (l := lu) (s := { s with p := e' + 1, c := e' + 1, ex := 0 }) (P := .run [.cmd c] σ0) (μ.1, C) (ran := []) (by omega) g4 (by rw [l1]; exact Nat.lt_of_le_of_lt f2 (by show _ < 7 * (1000 + l.length); omega)) lm
        ⟨rfl, ⟨h2, by show s.tl.toNat = 0; rw [h6]; rfl, by show 0 + 0 ≤ 1000; omega, by show s.wk.toNat = 0; rw [h7]; rfl, by show 0 ≤ _; omega, by show s.hd.toNat = 0; rw [h3]; rfl, rfl, by show 0 ≤ _; omega, h1, hv, vm, h4, l1, by show l.length ≤ _; omega, by have := g4.le; omega⟩,
          ⟨f1, trivial⟩, g4.of_eq (by simp [codeKs, codeK]), Nat.le_refl _⟩ (Nat.lt_succ_self _) rfl
      refine ⟨a, Shell.run W c σ0, r1, ?_, rfl⟩
      have : mean W (.run [.cmd c] σ0) = Shell.run W c σ0 := by show (Shell.run W c σ0 >>= fun σ => .ok σ) = _; cases Shell.run W c σ0 <;> rfl
      rw [← this]; exact r2
end Script
