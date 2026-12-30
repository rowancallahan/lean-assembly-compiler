-- SPDX-License-Identifier: GPL-2.0-only
import ShellSign
/-! # nano/next/shell.lean: along the tape, until something from outside is wanted -/
namespace Script
open Shell (Word Piece State World Cmd Simple End)
open Parse (Ok OkW FineC FineS)
/-- what a step leads to: the same meaning, and nearer to the end, if it goes on -/
def Next (x : List UInt8) (t e l : UInt64) (σ : State) (m : World → End) (f : Nat) (s : S) : Prop := ∃ P, Stands x t e l s P ∧ (∀ W, mean W P = m W) ∧ (∀ k σ, P = .run k σ → far e s < f) ∧ Since σ P
theorem Next.weak {x t e l σ m f g s} (h : Next x t e l σ m f s) (q : f ≤ g) : Next x t e l σ m g s := by obtain ⟨P, h1, h2, h3, h4⟩ := h; exact ⟨P, h1, h2, fun k σ z => Nat.lt_of_lt_of_le (h3 k σ z) q, h4⟩
theorem Next.eq {x t e l σ m m' f s} (h : Next x t e l σ m f s) (q : ∀ W, m W = m' W) : Next x t e l σ m' f s := by obtain ⟨P, h1, h2, h3⟩ := h; exact ⟨P, h1, fun W => by rw [h2, q], h3⟩
theorem Same.move {t e l k s σ m} (h : Same t e l k s σ m) (p q c ex : UInt64) (r : Text) : Same t e l k { s with p := p, q := q, c := c, ex := ex, r := r } σ m := ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩
theorem Seg.lt {x p q e : _} {a r : List UInt8} (h : Seg x p e (a ++ r)) (h' : Seg x q e r) (ha : 0 < a.length) : p.toNat < q.toNat ∧ q.toNat ≤ e.toNat := by have := h.le; have := h'.le; simp at this; simp only [List.length_append] at *; omega
theorem size_texts {o : List Out} (h : ∀ i ∈ o, OkO false i) : codeOs o = codeW (texts o) ∧ (∀ w ∈ texts o, ∀ b ∈ w, big b) := by
  induction o with
  | nil => exact ⟨rfl, by simp [texts]⟩
  | cons i o ih =>
    obtain ⟨a, b⟩ := ih fun j hj => h j (by simp [hj]); have hi := h i (by simp)
    cases i with
    | sign c => exact absurd hi.1 (by decide)
    | text w => exact ⟨by rw [show codeOs (.text w :: o) = (w ++ [15]) ++ codeOs o from rfl, a]; rfl, by intro u hu; rcases List.mem_cons.1 hu with rfl | hu; exact hi; exact b u hu⟩
/-- the words of a `for` are ready -/
theorem loop_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} {s : S} {i : Nat} {y : Text} {a : Cmd} {k : List K} {o : List Out} {σ : State} (ex : s.ex = 0)
    (h : Same t e l k s σ 0) (okk : OkK x t e k) (ok : OkA x t e s 0 k (.each i y a)) (sp : Seg x s.p e (codeA (.each i y a) k)) (hr : s.r = codeOs o) (ol : (codeOs o).length ≤ 60000) (oo : ∀ i ∈ o, OkO false i)
    (tp : t.toNat ≤ s.p.toNat) (te : e.toNat - t.toNat < 7 * (1000 + l.toNat)) : Next x t e l σ (fun W => after W (.each i y a) k o σ) (far e s) (loop x t l s) := by
  obtain ⟨o1, o2⟩ := size_texts oo
  have fa : FineC a := (ok.2.2 [] 9 (by simp) (by simp [Shell.size])).1.2.1.fine
  have k1 : (1000 + len s.r).toNat = Shell.small + (codeOs o).length := by rw [UInt64.toNat_add, hr, Parse.len_eq (by omega)]; simp [Shell.small]; omega
  have lr : (len s.r).toNat = (codeOs o).length := by rw [hr, Parse.len_eq (by omega)]
  obtain ⟨-, -, s1, -⟩ := Seg.cons sp
  unfold loop; dsimp only [after]
  rcases pay_eq (s := s) h.wk h.wm _ _ k1 (by simp [Shell.small]; omega) with ⟨-, g1, g2, g3, g4⟩ | ⟨-, g1, g2⟩
  · rw [g1]; dsimp only; rw [if_neg (by rw [ex]; decide)]
    simp only [g4]
    by_cases q : texts o = []
    · have z : codeOs o = [] := by rw [o1, q]; rfl
      rw [if_pos (by rw [hr, z]; rfl)]
      have f := skip_end fa (z := 20) (by simp) s1 0
      refine ⟨.run k { σ with work := σ.work + (Shell.small + (codeOs o).length), status := 0 }, ⟨ex, ?_, okk, f, Nat.le_of_lt (Nat.lt_of_le_of_lt tp (Seg.lt (a := 31 :: (a.code ++ [20])) (sp.of_eq (by simp [codeA])) f (by simp)).1)⟩, fun W => ?_, fun _ _ _ => ?_, rfl, rfl, Nat.le_add_right _ _⟩
      · exact ⟨rfl, h.tl, h.tm, g2, g3, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩
      · simp only [bind, Except.bind]; rw [if_pos q]; rfl
      · have := Seg.lt (a := 31 :: (a.code ++ [20])) (sp.of_eq (by simp [codeA])) f (by simp); unfold far; dsimp only; rw [g2, h.wk]; omega
    · have z : codeOs o ≠ [] := by
        rw [o1]; obtain ⟨w, u, z⟩ := List.exists_cons_of_ne_nil q; rw [z]; simp [codeW]
      have p1 := List.length_pos_iff.2 z
      rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, lr]; simp; omega)]
      have h2 : (s.hd + (len s.r + 9)).toNat = σ.held + (codeOs o).length + 9 := by rw [UInt64.toNat_add, UInt64.toNat_add, h.hd, lr, h.he]; have := h.hm; simp; omega
      have hb : (room < s.hd + (len s.r + 9)) ↔ Shell.room < σ.held + (codeOs o).length + 9 := by rw [UInt64.lt_iff_toNat_lt, h2]; exact Iff.rfl
      by_cases q2 : Shell.room < σ.held + (codeOs o).length + 9
      · rw [if_pos (hb.2 q2)]
        exact ⟨.stop Shell.many { σ with work := σ.work + (Shell.small + (codeOs o).length) }, ⟨by simp, rfl, h.v, h.ok, h.vm⟩, fun W => by simp only [bind, Except.bind]; rw [if_neg q, if_pos q2]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_add_right _ _⟩
      · rw [if_neg (fun z => q2 (hb.1 z))]
        have ql : ¬ 60000 < σ.held + (codeOs o).length + 9 := q2
        obtain ⟨w, ws, ho⟩ := List.exists_cons_of_ne_nil q
        have sz : Shell.size (texts o) + 9 = (codeOs o).length + 9 := by rw [o1, size_code]
        have okk' := ok.2.2 (texts o) ((codeOs o).length + 9) o2 (by omega)
        have cs := ok.2.1
        have c1 : (s.c - t).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
        have c2 : (len s.r + 9).toNat = (codeOs o).length + 9 := by rw [UInt64.toNat_add, lr]; simp; omega
        have he := h.he
        have sm : Same t e l (.again i y a (texts o) ((codeOs o).length + 9) :: k)
            { s with wk := s.wk + (1000 + len s.r), hd := s.hd + (len s.r + 9), s := Brain.app (len' s.s) s.s 0 (len s.s) (Brain.w4 (len s.r + 9) (Brain.w4 (s.c - t) (put s.r 14))), r := [] }
            { σ with work := σ.work + (Shell.small + (codeOs o).length), held := σ.held + (codeOs o).length + 9 } 0 := by
          refine ⟨h.st, h.tl, h.tm, g2, g3, ?_, ?_, ?_, h.v, h.ok, h.vm, ?_, h.l, h.lm, h.te⟩
          · dsimp only [heldK]; rw [h2]; omega
          · dsimp only [heldK]; omega
          · dsimp only [heldK]; omega
          · dsimp only; rw [app_all _ _ (by rw [h.s]; have := stack_len k okk; have := h.hm; omega), w4_eq, w4_eq, c1, c2, hr, h.s, put_eq, o1]; simp [stackK]
        rw [ho] at sm okk'
        obtain ⟨P, u1, u2, u3, u4, u4', u5⟩ := again_cons hx (s := { s with wk := s.wk + (1000 + len s.r), hd := s.hd + (len s.r + 9), s := Brain.app (len' s.s) s.s 0 (len s.s) (Brain.w4 (len s.r + 9) (Brain.w4 (s.c - t) (put s.r 14))), r := [] }) ex sm okk' te
        refine ⟨P, u1, fun W => ?_, fun k' σ' z => ?_, u4, u4', Nat.le_trans (Nat.le_add_right _ _) u5⟩
        · rw [u2, ← ho]; simp only [bind, Except.bind]; rw [if_neg q, if_neg q2]
        · refine Nat.lt_of_lt_of_le (u3 k' σ' z) ?_; unfold far; dsimp only; rw [g2, h.wk]; omega
  · rw [g1]; dsimp only; rw [if_pos (by decide)]
    exact ⟨.stop (reason 9) σ, ⟨by simp, rfl, h.v, h.ok, h.vm⟩, fun W => by simp only [g2]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
/-- a row of words is read as far as it goes -/
theorem rowed_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} {s s' : S} {A : Aim} {k : List K} {o : List Out} {li : List In} {σ : State} {c : UInt8} {r : Text} {m : Nat} {f : Nat} (cr : c :: r = codeA A k)
    (h : Same t e l k s σ m) (okk : OkK x t e k) (ok : OkA x t e s m k A) (sp : Seg x s.p e (li.flatMap codeI ++ c :: r)) (tp : t.toNat ≤ s.p.toNat) (te : e.toNat - t.toNat < 7 * (1000 + l.toNat))
    (F : Filled A.signs x e σ s o li c r s') (hf : far e s ≤ f) : Next x t e l σ (fun W => do let (o, σ) ← fill W σ o li; after W A k o σ) f (rowed x t l s') := by
  unfold rowed
  rcases F with ⟨o', p, rfl, sp', ol, oo, F⟩ | ⟨e5, v5, F⟩ | ⟨w, l', o', p, rfl, np, sp', ns, okw, ok', oo, sz, F⟩
  · refine Next.eq (m := fun W => after W A k o' σ) ?_ (fun W => by rw [F]; rfl)
    dsimp only; rw [if_neg (by decide)]
    have np : s.p.toNat ≤ p.toNat := by have := sp.le; have := sp'.le; simp only [List.length_append] at *; omega
    have near : far e { s with ex := 0, p := p, r := codeOs o' } ≤ far e s := by unfold far; dsimp only; omega
    cases A with
    | each i y a =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj cr; obtain ⟨-, d, -, -⟩ := Seg.cons sp'; obtain rfl := ok.1
      rw [d, if_pos (by rfl)]
      exact (loop_eq hx (s := { s with ex := 0, p := p, r := codeOs o' }) rfl (h.move p s.q s.c 0 _) okk ⟨rfl, ok.2.1, ok.2.2⟩ sp' rfl ol oo (Nat.le_trans tp np) te).weak (Nat.le_trans near hf)
    | pipe n =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj cr; obtain ⟨-, d, d2, -⟩ := Seg.cons sp'; obtain ⟨rfl, n1⟩ := ok
      rw [d, if_neg (by decide)]
      rcases pay_eq (s := { s with ex := 0, p := p + 1, r := codeOs o' }) h.wk h.wm (len (codeOs o')) _ (Parse.len_eq (by omega)) (by omega) with ⟨-, g1, g2, g3, g4⟩ | ⟨-, g1, g2⟩
      · rw [g1]; dsimp only; rw [if_neg (by decide)]
        exact ⟨.pipe o' m k { σ with work := σ.work + (codeOs o').length }, ⟨rfl, ⟨h.st, h.tl, h.tm, g2, g3, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩, okk, d2, rfl, ol, oo, n1, by have := d2.le; have := sp'.le; simp only [List.length_cons] at *; show t.toNat ≤ (p + 1).toNat; omega⟩, fun W => by simp only [after, g4]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_add_right _ _⟩
      · rw [g1]; dsimp only; rw [if_pos (by decide)]
        exact ⟨.stop (reason 9) σ, ⟨by simp, rfl, h.v, h.ok, h.vm⟩, fun W => by simp only [after, g2]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
  · rw [e5, if_pos (by decide)]
    exact ⟨.stop Shell.many σ, ⟨by simp [e5], by rw [e5]; rfl, by rw [v5, h.v], h.ok, h.vm⟩, fun W => by simp only [F]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
  · dsimp only; rw [if_pos (by decide)]
    exact ⟨.word A o' w l' k σ, ⟨rfl, ⟨m, h.move p _ s.c 2 _, by cases A <;> exact ok⟩, okk, by rw [← cr]; exact sp', rfl, rfl, ns, okw, ok', oo, sz, Nat.le_trans tp np⟩, fun W => by simp only [mean, F], fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
/-! ## One sign -/
theorem length_le_flat {A} (l : List A) {f : A → Text} (h : ∀ a, 1 ≤ (f a).length) : l.length ≤ (l.flatMap f).length := by
  induction l with | nil => simp | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- a word in which `*` and `?` are letters -/
def quoted (w : Word) : Word := w.map fun | .lit b _ => .lit b true | p => p
theorem quoted_eq (σ : State) (w : Word) : Shell.wordCode (quoted w) = Shell.flatCode w ∧ Shell.flat σ (quoted w) = Shell.flat σ w ∧ (Shell.value σ (quoted w)).any star = false ∧ (OkW w → OkW (quoted w)) := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | cons p w ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have q : ∀ p w, Shell.flat σ (p :: w) = Shell.flat σ [p] ++ Shell.flat σ w := fun p w => by simp [Shell.flat, value_cons σ p w]
    have okc : OkW (p :: w) → OkW w := fun h i hi => h i (by simp [hi])
    simp only [Shell.wordCode, Shell.flatCode, List.cons.injEq, List.append_cancel_right_eq, true_and, quoted] at a
    have ho : ∀ p', (Ok p → Ok p') → OkW (p :: w) → OkW (p' :: quoted w) := fun p' g h i hi => by
      rcases List.mem_cons.1 hi with rfl | hi; exact g (h p (by simp)); exact d (okc h) i hi
    cases p with
    | lit z f =>
      refine ⟨by simp only [quoted, List.map_cons, Shell.wordCode, Shell.flatCode, List.flatMap_cons, a]; rfl, ?_, ?_, ho _ fun g => ?_⟩
      · rw [show quoted (.lit z f :: w) = .lit z true :: quoted w from rfl, q, b, q (.lit z f)]; rfl
      · rw [show quoted (.lit z f :: w) = .lit z true :: quoted w from rfl, value_cons, List.any_append, c]; rfl
      · cases f with | true => exact g | false => exact .inl (Parse.plain1 z g)
    | quote => exact ⟨by simp only [quoted, List.map_cons, Shell.wordCode, Shell.flatCode, List.flatMap_cons, a], by rw [show quoted (.quote :: w) = .quote :: quoted w from rfl, q, b, ← q], by rw [show quoted (.quote :: w) = .quote :: quoted w from rfl, value_cons, List.any_append, c]; rfl, ho _ fun g => g⟩
    | var y => exact ⟨by simp only [quoted, List.map_cons, Shell.wordCode, Shell.flatCode, List.flatMap_cons, a], by rw [show quoted (.var y :: w) = .var y :: quoted w from rfl, q, b, ← q], by rw [show quoted (.var y :: w) = .var y :: quoted w from rfl, value_cons, List.any_append, c]; simp [Shell.value, star], ho _ fun g => g⟩
    | status => exact ⟨by simp only [quoted, List.map_cons, Shell.wordCode, Shell.flatCode, List.flatMap_cons, a], by rw [show quoted (.status :: w) = .status :: quoted w from rfl, q, b, ← q], by rw [show quoted (.status :: w) = .status :: quoted w from rfl, value_cons, List.any_append, c]; simp [Shell.value, star], ho _ fun g => g⟩
theorem st0 {t e l k s σ m} (h : Same t e l k s σ m) : (s.st == 0) = decide (σ.status = 0) := by
  rw [h.st, Bool.eq_iff_iff, beq_iff_eq, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, u8c]; simp
/-- the spec's pipeline is a row of words, then the tools -/
theorem pipe_mean (W : World) (li : List Simple) (hf : ∀ c ∈ li, ∀ f, c.file = some f → Shell.noStar f = true) (k : List K) (σ : State) (q : ¬ Shell.mostTools < σ.tools + li.length) :
    (do let (o, σ) ← fill W σ [] (li.flatMap ins); after W (.pipe li.length) k o σ) = runK W (.cmd (.pipe li) :: k) σ := by
  rw [allWords_fill W li hf]; simp only [runK, Shell.run]; rw [if_neg q, show (codeOs []).length = 0 from rfl]
  cases z : Shell.allWords W σ 0 li with
  | error e => rfl
  | ok a =>
    obtain ⟨a, σ'⟩ := a; have al := allWords_length W li σ 0 a σ' z
    simp only [bind, Except.bind, List.nil_append, after, runs]; rw [size_all, back_eq, al]
    cases Shell.pay σ' (Shell.sizeAll a) with
    | error e => rfl
    | ok σ' => simp only [bind, Except.bind]; cases Shell.pay σ' (Shell.result W σ'.ran.length a).work <;> rfl
theorem pay_held {σ σ' : State} {n : Nat} (h : Shell.pay σ n = .ok σ') : σ'.held = σ.held := by unfold Shell.pay at h; split at h; cases h; cases h; rfl
theorem expand_held {W : World} {σ σ' : State} {n : Nat} {w : Word} {a : List Text} (h : Shell.expand W σ n w = .ok (a, σ')) : σ'.held = σ.held := by
  unfold Shell.expand at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h; rfl
  split at h; · cases h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  next z =>
  have := pay_held z
  split at h; · cases h; exact this
  split at h; · cases h
  split at h; · cases h
  cases h; exact this
theorem words_held (W : World) (l : List Word) : ∀ (σ : State) (n : Nat) (a σ'), Shell.words W σ n l = .ok (a, σ') → σ'.held = σ.held := by
  induction l with
  | nil => intro σ n a σ' h; cases h; rfl
  | cons w l ih =>
    intro σ n a σ' h; rw [Shell.words] at h; simp only [bind, Except.bind] at h
    split at h; · cases h
    next z => split at h; · cases h
              next z' => cases h; exact (ih _ _ _ _ z').trans (expand_held z)
theorem each_mean (W : World) (y : Text) (ls : List Word) (a : Cmd) (k : List K) (σ : State) (i : Nat) (hh : σ.held = heldK k) :
    (do let (o, σ) ← fill W σ [] (ls.map .word); after W (.each i y a) k o σ) = runK W (.cmd (.each y ls a) :: k) σ := by
  rw [words_fill]; simp only [runK, Shell.run]; rw [show (codeOs []).length = 0 from rfl]
  cases z : Shell.words W σ 0 ls with
  | error e => rfl
  | ok a' =>
    obtain ⟨ws, σ'⟩ := a'; have h' := words_held W ls σ 0 ws σ' z
    simp only [bind, Except.bind, List.nil_append, after]; rw [size_text, texts_eq]
    cases p : Shell.pay σ' (Shell.small + Shell.size ws) with
    | error e => rfl
    | ok σ'' =>
      have h2 := pay_held p
      dsimp only
      by_cases q : ws = []
      · rw [if_pos q, if_pos q]
      rw [if_neg q, if_neg q]
      by_cases q : Shell.room < σ''.held + Shell.size ws + 9
      · rw [if_pos q, if_pos q]
      rw [if_neg q, if_neg q]; simp only [runK, rounds, bind, Except.bind]
      split <;> simp_all
theorem code_pos (i : In) : 1 ≤ (codeI i).length := by cases i <;> simp [codeI, Shell.wordCode]
theorem ins_code (li : List Simple) (h : ∀ c ∈ li, FineS c ∧ ∀ w ∈ c.words, Cmd.starOk.ok w = true) : (li.flatMap ins).flatMap codeI = li.flatMap Simple.code ∧ ∀ i ∈ li.flatMap ins, OkI true i := by
  induction li with
  | nil => simp
  | cons c li ih =>
    obtain ⟨a, b⟩ := ih fun c hc => h c (by simp [hc]); have hc := h c (by simp)
    have w : ∀ l : List Word, (l.map In.word).flatMap codeI = l.flatMap Shell.wordCode := fun l => by simp [List.flatMap_map, codeI]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [List.flatMap_cons, List.flatMap_append, a, List.flatMap_cons]; congr 1
      rw [ins, List.flatMap_cons, List.flatMap_append, w, Simple.code]; cases c.file <;> simp [codeI]
    · rw [List.flatMap_cons] at hi; rcases List.mem_append.1 hi with hi | hi
      · rw [ins] at hi; rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨rfl, by simp⟩
        rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi; exact ⟨hc.1.1 u hu, hc.2 u hu⟩
        · cases hf : c.file with
          | none => rw [hf] at hi; cases hi
          | some f => rw [hf] at hi; rcases List.mem_cons.1 hi with rfl | hi; exact ⟨rfl, by simp⟩; rw [List.mem_singleton.1 hi]; exact ⟨(hc.1.2.2 f hf).1, star_ok (hc.1.2.2 f hf).2⟩
      · exact b i hi
theorem sign_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} {s : S} {h : K} {k : List K} {σ : State} (hd : Head h) (st : Stands x t e l s (.run (h :: k) σ)) (te : e.toNat - t.toNat < 7 * (1000 + l.toNat)) :
    Next x t e l σ (fun W => runK W (h :: k) σ) (far e s) (sign x t l s) := by
  obtain ⟨ex, sm, ok, sp, tp⟩ := st
  -- on along the tape
  have on : ∀ (k' : List K) (σ' : State) (s' : S) (a : Text), a ≠ [] → codeKs (h :: k) = a ++ codeKs k' → s'.ex = 0 → Same t e l k' s' σ' 0 → OkK x t e k' → Seg x s'.p e (codeKs k') → s'.wk = s.wk → (∀ W, runK W k' σ' = runK W (h :: k) σ) → σ'.ran = σ.ran → σ'.tools = σ.tools → σ'.work = σ.work →
      Next x t e l σ (fun W => runK W (h :: k) σ) (far e s) s' := fun k' σ' s' a ha hc h1 h2 h3 h4 h5 h6 h7 h7' h8 =>
    ⟨.run k' σ', ⟨h1, h2, h3, h4, by have := Seg.lt (sp.of_eq hc) h4 (List.length_pos_iff.2 ha); omega⟩, h6, fun _ _ _ => by have := Seg.lt (sp.of_eq hc) h4 (List.length_pos_iff.2 ha); unfold far; rw [h5]; omega, h7, h7', Nat.le_of_eq h8.symm⟩
  have st0 := st0 sm
  cases h with
  | ifok b =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 24) (l := b.code ++ 27 :: codeKs k) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = (if s.st == 0 then { s with p := s.p + 1 } else { s with p := skip (len' x) x (s.p + 1) 0 0 }) := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1, st0]
    by_cases q : σ.status = 0
    · rw [if_pos (by simpa using q)]
      exact on (.cmd b :: .close :: k) σ _ [24] (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok (d2.of_eq (by simp [codeKs, codeK])) rfl (fun W => by simp only [runK, q, if_true]) rfl rfl rfl
    · rw [if_neg (by simpa using q)]
      exact on k σ _ (24 :: (b.code ++ [27])) (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok.2 (skip_end ok.1.fine (by simp) d2 0) rfl (fun W => by simp only [runK, q, if_false]; rfl) rfl rfl rfl
  | ifnot b =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 25) (l := b.code ++ 27 :: codeKs k) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = (if s.st == 0 then { s with p := skip (len' x) x (s.p + 1) 0 0 } else { s with p := s.p + 1 }) := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1, st0]
    by_cases q : σ.status = 0
    · rw [if_pos (by simpa using q)]
      exact on k σ _ (25 :: (b.code ++ [27])) (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok.2 (skip_end ok.1.fine (by simp) d2 0) rfl (fun W => by simp only [runK, q, if_true]; rfl) rfl rfl rfl
    · rw [if_neg (by simpa using q)]
      exact on (.cmd b :: .close :: k) σ _ [25] (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok (d2.of_eq (by simp [codeKs, codeK])) rfl (fun W => by simp only [runK, q, if_false]) rfl rfl rfl
  | cond a b =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 26) (l := a.code ++ 28 :: (b.code ++ 27 :: codeKs k)) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = (if s.st == 0 then { s with p := s.p + 1 } else { s with p := skip (len' x) x (s.p + 1) 0 1 }) := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1, st0]
    by_cases q : σ.status = 0
    · rw [if_pos (by simpa using q)]
      exact on (.cmd a :: .other b :: k) σ _ [26] (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok (d2.of_eq (by simp [codeKs, codeK])) rfl (fun W => by simp only [runK, q, if_true]) rfl rfl rfl
    · rw [if_neg (by simpa using q)]
      exact on (.cmd b :: .close :: k) σ _ (26 :: (a.code ++ [28])) (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ⟨ok.2.1, ok.2.2⟩ ((skip_then ok.1.fine d2).of_eq (by simp [codeKs, codeK])) rfl (fun W => by simp only [runK, q, if_false]) rfl rfl rfl
  | other b =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 28) (l := b.code ++ 27 :: codeKs k) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = { s with p := skip (len' x) x (s.p + 1) 0 0 } := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1]
    exact on k σ _ (28 :: (b.code ++ [27])) (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok.2 (skip_end ok.1.fine (by simp) d2 0) rfl (fun W => rfl) rfl rfl rfl
  | close =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 27) (l := codeKs k) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = { s with p := s.p + 1 } := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1]
    exact on k σ _ [27] (by simp) (by simp [codeKs, codeK]) ex (sm.move _ s.q s.c s.ex s.r |> fun h => ⟨h.st, h.tl, h.tm, h.wk, h.wm, h.hd, h.he, h.hm, h.v, h.ok, h.vm, h.s, h.l, h.lm, h.te⟩) ok d2 rfl (fun W => rfl) rfl rfl rfl
  | again i y a ws n =>
    obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 20) (l := codeKs k) (sp.of_eq (by simp [codeKs, codeK]))
    have e1 : sign x t l s = round x t l s := by unfold sign; dsimp only; rw [d]; rfl
    rw [e1]
    cases ws with
    | nil =>
      have hm := sm.hm; simp only [heldK] at hm; have hh := sm.hd; simp only [heldK] at hh
      obtain ⟨g, g1, g2⟩ := again_nil (x := x) (t := t) (l := l) sm.s (by omega) (by have := stack_len k ok.2; omega)
      rw [g1]
      refine on k { σ with held := heldK k } _ [20] (by simp) (by simp [codeKs, codeK]) ex ⟨sm.st, sm.tl, sm.tm, sm.wk, sm.wm, ?_, rfl, by show heldK k ≤ _; omega, sm.v, sm.ok, sm.vm, rfl, sm.l, sm.lm, sm.te⟩ ok.2 d2 rfl (fun W => rfl) rfl rfl rfl
      dsimp only; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    | cons w ws =>
      obtain ⟨P, u1, u2, u3, u4⟩ := again_cons hx ex sm ok te
      exact ⟨P, u1, u2, fun k' σ' z => Nat.lt_of_lt_of_le (u3 k' σ' z) (by unfold far; omega), u4⟩
  | cmd c =>
    cases c with
    | then' a b => exact hd.elim
    | and a b => exact hd.elim
    | or a b => exact hd.elim
    | cond c a b => exact hd.elim
    | blank => exact hd.elim
    | nothing =>
      obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 29) (l := codeKs k) (sp.of_eq (by simp [codeKs, codeK, Cmd.code]))
      have e1 : sign x t l s = { s with st := 0, p := s.p + 1 } := by unfold sign; dsimp only; rw [d]; rfl
      rw [e1]
      exact on k { σ with status := 0 } _ [29] (by simp) (by simp [codeKs, codeK, Cmd.code]) ex ⟨rfl, sm.tl, sm.tm, sm.wk, sm.wm, sm.hd, sm.he, sm.hm, sm.v, sm.ok, sm.vm, sm.s, sm.l, sm.lm, sm.te⟩ ok.2 d2 rfl (fun W => rfl) rfl rfl rfl
    | set y w =>
      obtain ⟨hy, hw⟩ := ok.1
      obtain ⟨qc, qf, qs, qo⟩ := quoted_eq σ w
      have y4 : 4 ∉ y := big_not (name_big hy) 4 (by simp [big])
      obtain ⟨-, d, d2, -⟩ := Seg.cons (b := 23) (l := y ++ 4 :: (Shell.wordCode (quoted w) ++ codeKs k)) (sp.of_eq (by simp [codeKs, codeK, Cmd.code, qc]))
      obtain ⟨-, u2, -⟩ := upto_eq 4 y (len' x) d2 y4 (by have := d2.fuel; simp at this ⊢; omega)
      rw [show (4 : UInt8).toUInt64 = 4 from rfl] at u2
      obtain ⟨-, -, u3, -⟩ := Seg.cons (b := 12) (l := (quoted w).flatMap Piece.code ++ 15 :: codeKs k) (u2.of_eq (by simp [Shell.wordCode]))
      rw [show upto (len' x) x (s.p + 1) 4 + 1 + 1 = upto (len' x) x (s.p + 1) 4 + 2 by rw [UInt64.add_assoc]; rfl] at u3
      have g := word_eq sm.ok sm.vm (quoted w) (qo hw) (len' x) _ 0 [] _ u3 (by have := u3.fuel; simp at this ⊢; omega) (by simp)
      have e1 : sign x t l s = (let w := word (len' x) x (upto (len' x) x (s.p + 1) 4 + 2) s.st s.v 0 []; if room < len w.o then { s with ex := 6 } else assign x (s.p + 1) 0 w.o { s with st := 0, p := w.i }) := by unfold sign; dsimp only; rw [d]; rfl
      rw [e1, sm.st, sm.v]; dsimp only at g ⊢
      generalize word (len' x) x (upto (len' x) x (s.p + 1) 4 + 2) σ.status.toUInt64 (codeV σ.vars) 0 [] = z at *
      rw [List.nil_append, star_flat qs, show (Shell.value σ (quoted w)).map (·.1) = Shell.flat σ w from qf] at g
      have m1 : ∀ W, runK W (.cmd (.set y w) :: k) σ = (Shell.set σ y (Shell.flat σ w) 0 >>= fun σ => runK W k { σ with status := 0 }) := fun W => by simp only [runK, Shell.run, bind_ok]; rfl
      by_cases long : (Shell.flat σ w).length ≤ 60000
      · rw [if_pos long] at g; obtain ⟨g1, g2, -⟩ := g
        rw [if_neg (by rw [g1, room_iff _ (by omega) _ (Parse.len_eq (by omega))]; exact Nat.not_lt.2 long), g1]
        rcases assign_eq hx d2 hy (flat_big sm.ok hw) long (s := { s with st := 0, p := z.i }) sm.wk sm.wm sm.v sm.ok sm.vm 0 0 rfl (by decide) with ⟨v, wk, a1, a2, a3, a4, a5, a6⟩ | ⟨c, hc, a1, a2⟩
        · rw [sm.v] at a1; rw [a1]
          refine ⟨.run k { σ with vars := v, work := σ.work + (1000 + (codeV v).length + 0), status := 0 }, ⟨ex, ⟨rfl, sm.tl, sm.tm, a2, a3, sm.hd, sm.he, sm.hm, rfl, a4, a5, sm.s, sm.l, sm.lm, sm.te⟩, ok.2, g2, Nat.le_of_lt (Nat.lt_of_le_of_lt tp (Seg.lt (a := 23 :: (y ++ 4 :: Shell.wordCode (quoted w))) (sp.of_eq (by simp [codeKs, codeK, Cmd.code, qc])) g2 (by simp)).1)⟩, fun W => ((m1 W).trans (by rw [a6]; rfl)).symm, fun _ _ _ => ?_, rfl, rfl, Nat.le_add_right _ _⟩
          have := Seg.lt (a := 23 :: (y ++ 4 :: Shell.wordCode (quoted w))) (sp.of_eq (by simp [codeKs, codeK, Cmd.code, qc])) g2 (by simp)
          unfold far; dsimp only; rw [a2, sm.wk]; omega
        · rw [sm.v] at a1; rw [a1]
          exact ⟨.stop (reason c) σ, ⟨by rcases hc with rfl | rfl <;> simp, rfl, rfl, sm.ok, sm.vm⟩, fun W => ((m1 W).trans (by rw [a2]; rfl)).symm, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
      · rw [if_neg long] at g
        rw [if_pos (by rw [room_iff _ (by omega) _ (Parse.len_eq (by omega))]; exact g.1)]
        refine ⟨.stop (reason 6) σ, ⟨by simp, rfl, rfl, sm.ok, sm.vm⟩, fun W => ((m1 W).trans ?_).symm, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
        rw [Shell.set, if_pos (by rw [← codeV_len, codeV_cons]; show 60000 < _; simp; omega)]; rfl
    | pipe li =>
      obtain ⟨ne, hl⟩ := ok.1
      obtain ⟨ic, io⟩ := ins_code li hl
      obtain ⟨c0, c1⟩ := simples_count li fun c hc => (hl c hc).1
      have sp' : Seg x s.p e (li.flatMap Simple.code ++ 22 :: codeKs k) := sp.of_eq (by simp [codeKs, codeK, Cmd.code])
      have d : rd x s.p = 21 := by
        obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil ne
        obtain ⟨-, d, -, -⟩ := Seg.cons (b := 21) (sp'.of_eq (by simp only [List.flatMap_cons, Simple.code, List.cons_append]; rfl)); exact d
      have f : (li.flatMap Simple.code).length < x.length := by
        have := sp'.fuel; rw [List.length_append, List.length_cons] at this; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) this
      have cn := tools_eq _ c0 (len' x) s.p 0 _ sp' f (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
      have c2 : li.length ≤ (li.flatMap Simple.code).length := by rw [← c1]; exact List.count_le_length
      have tl : (s.tl + tools (len' x) x s.p 0).toNat = σ.tools + li.length := by rw [UInt64.toNat_add, cn, c1, sm.tl]; have := sm.tm; simp; omega
      have e1 : sign x t l s = (if 1000 < s.tl + tools (len' x) x s.p 0 then { s with ex := 4 } else rowed x t l (row (len' x) x { s with tl := s.tl + tools (len' x) x s.p 0, r := [] })) := by unfold sign; dsimp only; rw [d]; rfl
      have t1 : (1000 < s.tl + tools (len' x) x s.p 0) ↔ Shell.mostTools < σ.tools + li.length := by rw [UInt64.lt_iff_toNat_lt, tl]; exact Iff.rfl
      rw [e1]
      by_cases q : Shell.mostTools < σ.tools + li.length
      · rw [if_pos (t1.2 q)]
        exact ⟨.stop (reason 4) σ, ⟨by simp, rfl, sm.v, sm.ok, sm.vm⟩, fun W => by simp only [runK, Shell.run]; rw [if_pos q]; rfl, fun _ _ z => (by cases z), rfl, rfl, Nat.le_refl _⟩
      rw [if_neg (fun z => q (t1.1 z))]
      have sm' : Same t e l k { s with tl := s.tl + tools (len' x) x s.p 0, r := [] } σ li.length := ⟨sm.st, tl, Nat.le_of_not_lt q, sm.wk, sm.wm, sm.hd, sm.he, sm.hm, sm.v, sm.ok, sm.vm, sm.s, sm.l, sm.lm, sm.te⟩
      have lin : (li.flatMap ins).length ≤ (li.flatMap Simple.code).length := by
        rw [← ic]; exact length_le_flat _ code_pos
      have R := row_eq (sg := true) sm.ok sm.vm (.inl rfl) (codeKs k) (li.flatMap ins) (len' x) { s with tl := s.tl + tools (len' x) x s.p 0, r := [] } [] io (by simp) sm.v sm.st rfl (by simp [codeOs]) (by rw [ic]; exact sp') (Nat.lt_of_le_of_lt lin f)
      exact (rowed_eq hx (A := .pipe li.length) rfl sm' ok.2 ⟨rfl, List.length_pos_iff.2 ne⟩ (by rw [ic]; exact sp') tp te R (Nat.le_refl _)).eq fun W => pipe_mean W li (fun c hc f hf => ((hl c hc).1.2.2 f hf).2) k σ q
    | each y ls a =>
      obtain ⟨hy, hl, ha⟩ := ok.1
      have y4 : 4 ∉ y := big_not (name_big hy) 4 (by simp [big])
      have sp' : Seg x s.p e (30 :: (y ++ 4 :: (ls.flatMap Shell.wordCode ++ 31 :: (a.code ++ 20 :: codeKs k)))) := sp.of_eq (by simp [codeKs, codeK, Cmd.code])
      obtain ⟨-, d, d2, -⟩ := Seg.cons sp'
      obtain ⟨u1, u2, -⟩ := upto_eq 4 y (len' x) d2 y4 (by have := d2.fuel; simp at this ⊢; omega)
      rw [show (4 : UInt8).toUInt64 = 4 from rfl] at u1 u2
      have ic : (ls.map In.word).flatMap codeI = ls.flatMap Shell.wordCode := by simp [List.flatMap_map, codeI]
      have e1 : sign x t l s = rowed x t l (row (len' x) x { s with p := upto (len' x) x (s.p + 1) 4 + 1, c := s.p, r := [] }) := by unfold sign; dsimp only; rw [d]; rfl
      rw [e1]
      have f := u2.fuel; simp only [List.length_append, List.length_cons] at f
      have lin : (ls.map In.word).length ≤ (ls.flatMap Shell.wordCode).length := by
        rw [← ic]; exact length_le_flat _ code_pos
      have sm' : Same t e l k { s with p := upto (len' x) x (s.p + 1) 4 + 1, c := s.p, r := [] } σ 0 := ⟨sm.st, sm.tl, sm.tm, sm.wk, sm.wm, sm.hd, sm.he, sm.hm, sm.v, sm.ok, sm.vm, sm.s, sm.l, sm.lm, sm.te⟩
      have R := row_eq (sg := false) sm.ok sm.vm (.inr rfl) (a.code ++ 20 :: codeKs k) (ls.map .word) (len' x) { s with p := upto (len' x) x (s.p + 1) 4 + 1, c := s.p, r := [] } []
        (by intro i hi; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi; exact hl u hu) (by simp) sm.v sm.st rfl (by simp [codeOs]) (by rw [ic]; exact u2) (by omega)
      have near := Seg.lt (a := 30 :: (y ++ [4])) (sp'.of_eq (by simp)) u2 (by simp)
      refine (rowed_eq hx (A := .each (s.p.toNat - t.toNat) y a) rfl sm' ok.2 ⟨rfl, ?_, fun ws n hw hn => ⟨⟨hy, ha, hw, hn, ls, s.p, hl, ?_, sp'⟩, ok.2⟩⟩ (by rw [ic]; exact u2) (by show t.toNat ≤ (upto (len' x) x (s.p + 1) 4 + 1).toNat; omega) te R (by unfold far; dsimp only; omega)).eq fun W => each_mean W y ls a k σ _ sm.he
      all_goals show s.p.toNat = _; omega
/-! ## Along the tape -/
/-- where `go` ends: at the end of the script, or where something is wanted, or it stops -/
def Rests (x : List UInt8) (t e l : UInt64) (s : S) (P : Pos) : Prop := (∃ σ, P = .run [] σ ∧ s.ex = 1 ∧ Same t e l [] s σ 0) ∨ (Stands x t e l s P ∧ ∀ k σ, P ≠ .run k σ)
theorem go_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} (te : e.toNat - t.toNat < 7 * (1000 + l.toNat)) (n : Nat) : ∀ (s : S) (P : Pos), Stands x t e l s P → (∀ k σ, P = .run k σ → far e s + 1 < n) →
    ∃ P', Rests x t e l (go n x t e l s) P' ∧ (∀ W, mean W P' = mean W P) ∧ Since P.state P' := by
  have stay : ∀ (n : Nat) (s : S) (P : Pos), Stands x t e l s P → (∀ k σ, P ≠ .run k σ) → ∃ P', Rests x t e l (go n x t e l s) P' ∧ (∀ W, mean W P' = mean W P) ∧ Since P.state P' := fun n s P h h' => by
    have ex : (s.ex != 0) = true := by
      cases P with
      | run k σ => exact absurd rfl (h' k σ)
      | word => rw [h.1]; rfl
      | pipe => rw [h.1]; rfl
      | stop => rcases h.1 with z | z | z | z <;> rw [z] <;> rfl
    have : go n x t e l s = s := by cases n with | zero => rfl | succ n => rw [go, if_pos ex]
    rw [this]; exact ⟨P, .inr ⟨h, h'⟩, fun _ => rfl, rfl, rfl, Nat.le_refl _⟩
  induction n with
  | zero =>
    intro s P h hf; cases P with
    | run k σ => exact absurd (hf k σ rfl) (by omega)
    | word => exact stay _ _ _ h (by simp)
    | pipe => exact stay _ _ _ h (by simp)
    | stop => exact stay _ _ _ h (by simp)
  | succ n ih =>
    intro s P h hf; cases P with
    | word => exact stay _ _ _ h (by simp)
    | pipe => exact stay _ _ _ h (by simp)
    | stop => exact stay _ _ _ h (by simp)
    | run k σ =>
      obtain ⟨ex, sm, ok, sp, tp⟩ := h
      obtain ⟨k', o1, o2, o3, o4, o5, o6⟩ := heads x t e k ok
      have sm' : Same t e l k' s σ 0 := ⟨sm.st, sm.tl, sm.tm, sm.wk, sm.wm, by rw [o3]; exact sm.hd, by rw [o3]; exact sm.he, by rw [o3]; exact sm.hm, sm.v, sm.ok, sm.vm, by rw [o4]; exact sm.s, sm.l, sm.lm, sm.te⟩
      rw [← o2] at sp
      rw [go, if_neg (by rw [ex]; decide)]
      rcases o6 with rfl | ⟨h, r, rfl, hh⟩
      · rw [if_pos (by rw [Seg.nil_eq sp]; exact UInt64.le_refl _)]
        refine ⟨.run [] σ, .inl ⟨σ, rfl, rfl, sm'.st, sm'.tl, sm'.tm, sm'.wk, sm'.wm, sm'.hd, sm'.he, sm'.hm, sm'.v, sm'.ok, sm'.vm, sm'.s, sm'.l, sm'.lm, sm'.te⟩, fun W => o5 W σ, rfl, rfl, Nat.le_refl _⟩
      · have ne : ¬ e ≤ s.p := by
          have := sp.le; have cp : 1 ≤ (codeKs (h :: r)).length := by
            rw [show codeKs (h :: r) = codeK h ++ codeKs r from rfl, List.length_append]
            have : 1 ≤ (codeK h).length := by cases h with
              | cmd c => cases c <;> first | exact hh.elim | simp [codeK, Cmd.code]
              | _ => simp [codeK]
            omega
          rw [UInt64.le_iff_toNat_le]; omega
        rw [if_neg ne]
        obtain ⟨P, u1, u2, u3, u4, u4', u5⟩ := sign_eq hx hh ⟨ex, sm', o1, sp, tp⟩ te
        obtain ⟨P', w1, w2, w3, w3', w4⟩ := ih _ P u1 (fun k σ z => by have := u3 k σ z; have := hf _ _ rfl; omega)
        exact ⟨P', w1, fun W => by rw [w2, u2]; exact o5 W σ, w3.trans u4, w3'.trans u4', Nat.le_trans u5 w4⟩
/-- 536870912 steps are always enough -/
theorem goes_eq {x : List UInt8} (hx : x.length < 2 ^ 28) {t e l : UInt64} (te : e.toNat - t.toNat < 7 * (1000 + l.toNat)) (lm : l.toNat ≤ 60000) {s : S} {P : Pos} (h : Stands x t e l s P) :
    ∃ P', Rests x t e l (go 536870912 x t e l s) P' ∧ (∀ W, mean W P' = mean W P) ∧ Since P.state P' :=
  go_eq hx te _ s P h fun k σ z => by subst z; obtain ⟨-, -, -, -, tp⟩ := h; unfold far; omega
end Script
