-- SPDX-License-Identifier: GPL-2.0-only
import ParseTape
import ParseSize
/-! # A file never runs (for the draft spec/Shell.lean)
Whatever is on the disks and whatever the tools give: each tool that runs is one of ours, and its name stands in the typed text, letter next to letter, if the quotes are left out. -/
namespace Shell
/-- a text without its quotes -/
def noQuotes (t : Text) : Text := t.filter fun b => b ≠ 34 ∧ b ≠ 39
/-- the letters of a word; and does it consist of letters alone? -/
def lits (w : Word) : Text := noQuotes (w.filterMap fun | .lit b _ => some b | _ => none)
def clean (w : Word) : Prop := ∀ p ∈ w, p = .quote ∨ ∃ b q, p = .lit b q
theorem noQuotes_app (a b) : noQuotes (a ++ b) = noQuotes a ++ noQuotes b := List.filter_append ..
theorem lits_app (a b) : lits (a ++ b) = lits a ++ lits b := by simp [lits, noQuotes]
theorem infix_suffix {a b c : Text} (h : a <:+: b) (h' : b <:+ c) : a <:+: c := h.trans h'.isInfix
theorem suffix_noQuotes {a b : Text} (h : a <:+ b) : noQuotes a <:+ noQuotes b := h.filter _
/-- where the letters of a word come from: from the text that is still to be read, or from the open word and that text -/
def From (W : Word) (w : Word) (t : Text) : Prop := lits W <:+: noQuotes t ∨ clean w ∧ lits W <:+: lits w ++ noQuotes t
theorem from_later {W t t'} (h : From W [] t') (s : t' <:+ t) (w) : From W w t := by
  rcases h with h | ⟨-, h⟩
  · exact .inl (infix_suffix h (suffix_noQuotes s))
  · exact .inl (infix_suffix (by simpa [lits, noQuotes] using h) (suffix_noQuotes s))
theorem from_var {W w p t t'} (h : From W (w ++ [p]) t') (hp : p ≠ .quote ∧ ∀ b q, p ≠ .lit b q) (s : t' <:+ t) : From W w t := by
  rcases h with h | ⟨h, -⟩
  · exact .inl (infix_suffix h (suffix_noQuotes s))
  · rcases h p (by simp) with q | ⟨b, q, e⟩; exact absurd q hp.1; exact absurd e (hp.2 b q)
theorem from_lit {W w b q t} (h : From W (w ++ [.lit b q]) t) : From W w (b :: t) := by
  rcases h with h | ⟨h, k⟩
  · exact .inl (infix_suffix h (suffix_noQuotes (List.suffix_cons b t)))
  · refine .inr ⟨fun p hp => h p (by simp [hp]), ?_⟩
    rw [lits_app, List.append_assoc] at k; rw [show b :: t = [b] ++ t from rfl, noQuotes_app]; exact k
theorem from_quote {W w b t} (h : From W (w ++ [.quote]) t) (hb : b = 34 ∨ b = 39) : From W w (b :: t) := by
  have e : noQuotes (b :: t) = noQuotes t := by rcases hb with rfl | rfl <;> rfl
  rcases h with h | ⟨h, k⟩
  · exact .inl (e ▸ h)
  · refine .inr ⟨fun p hp => h p (by simp [hp]), ?_⟩
    rw [lits_app] at k; rw [e]; simpa [lits, noQuotes] using k
theorem from_end {W w b t} (h : From W w t) (hb : b = 34 ∨ b = 39) : From W w (b :: t) := by
  have e : noQuotes (b :: t) = noQuotes t := by rcases hb with rfl | rfl <;> rfl
  unfold From; rw [e]; exact h
theorem quote_chars : ∀ b : UInt8, (Char.ofNat b.toNat = '\'' → b = 39) ∧ (Char.ofNat b.toNat = '"' → b = 34) := by
  have : ∀ k : Fin 256, (Char.ofNat (UInt8.ofFin k).toNat = '\'' → UInt8.ofFin k = 39) ∧ (Char.ofNat (UInt8.ofFin k).toNat = '"' → UInt8.ofFin k = 34) := by decide +kernel
  exact fun b => this b.toFin
/-- each word that is letters alone stands in the text -/
theorem lex_from (n : Nat) : ∀ (m : Mode) (w : Option Word) (t : Text) (ts : List Tok), lex n m w t = .ok ts → ∀ W, .word W ∈ ts → clean W → From W (w.getD []) t := by
  induction n with
  | zero => intro m w t ts h; simp [lex, said] at h
  | succ n ih =>
    intro m w t ts h W hW cW
    have fl : ∀ t, .word W ∈ flush w → From W (w.getD []) t := by
      intro t h; cases w with
      | none => simp [flush] at h
      | some v => simp [flush] at h; subst h; exact .inr ⟨cW, (List.prefix_append _ _).isInfix⟩
    cases t with
    | nil => cases m with
             | plain => simp only [lex, Res.ok.injEq] at h; subst h; exact fl _ hW
             | _ => simp [lex] at h
    | cons b t =>
      have tl : t.tail <:+ b :: t := (List.tail_suffix t).trans (List.suffix_cons b t)
      have op : ∀ (o : List Tok) (t' : Text), t' <:+ b :: t → (∀ W, .word W ∉ o) → (lex n .plain none t' >>= fun r => Res.ok (flush w ++ o ++ r)) = .ok ts → From W (w.getD []) (b :: t) := by
        intro o t' s ho h
        cases e : lex n .plain none t' with
        | ok r =>
          rw [e] at h; have h : flush w ++ o ++ r = ts := Res.ok.inj h
          subst h; rcases List.mem_append.1 hW with q | q
          · rcases List.mem_append.1 q with q | q; exact fl _ q; exact absurd q (ho W)
          · exact from_later (ih .plain none t' r e W q cW) s _
        | more => rw [e] at h; cases h
        | no _ => rw [e] at h; cases h
      cases m with
      | single =>
        rw [lex] at h; split at h
        · rename_i q; exact from_end (ih _ _ _ _ h W hW cW) (.inr q)
        · exact from_lit (ih _ _ _ _ h W hW cW)
      | double =>
        rw [lex] at h; dsimp only at h; split at h
        · rename_i q; exact from_end (ih _ _ _ _ h W hW cW) (.inl ((quote_chars b).2 q))
        split at h; · cases h
        split at h
        · split at h
          · exact from_var (ih _ _ _ _ h W hW cW) (by simp) tl
          · generalize hu : (if t.head? = some 123 then t.tail else t) = u at h
            have su : u <:+ b :: t := by subst hu; split; exact tl; exact List.suffix_cons b t
            generalize u.takeWhile letter = x at h
            split at h; · cases h
            split at h; · cases h
            have sd := (List.drop_suffix x.length u).trans su
            refine from_var (ih _ _ _ _ h W hW cW) (by simp) ?_
            split; exact (List.tail_suffix _).trans sd; exact sd
        · exact from_lit (ih _ _ _ _ h W hW cW)
      | plain =>
        rw [lex] at h; dsimp only at h
        split at h; · exact op [] t (List.suffix_cons b t) (by simp) h
        split at h; · exact op [.line] t (List.suffix_cons b t) (by simp) h
        split at h; · exact op [.semi] t (List.suffix_cons b t) (by simp) h
        split at h
        · split at h; exact op [.or] _ tl (by simp) h; exact op [.pipe] t (List.suffix_cons b t) (by simp) h
        split at h
        · split at h; exact op [.and] _ tl (by simp) h; cases h
        split at h
        · split at h; cases h; split at h; cases h; exact op [.less] t (List.suffix_cons b t) (by simp) h
        split at h; · rename_i q; exact from_quote (ih _ _ _ _ h W hW cW) (.inr ((quote_chars b).1 q))
        split at h; · rename_i q; exact from_quote (ih _ _ _ _ h W hW cW) (.inl ((quote_chars b).2 q))
        split at h; · exact from_lit (ih _ _ _ _ h W hW cW)
        split at h <;> cases h
/-! ## The names of the tools are words of the text -/
open Parse (ok_bind isWord_cons)
theorem tail_in {ts : List Tok} {a} (h : a ∈ ts.tail) : a ∈ ts := List.mem_of_mem_tail h
theorem lines_in {ts : List Tok} {a} (h : a ∈ lines ts) : a ∈ ts := (List.dropWhile_sublist _).mem h
theorem want_in {s ts r a} (h : want s ts = .ok r) (ha : a ∈ r) : a ∈ ts := by
  rw [want] at h; split at h; cases h; split at h; cases h; exact tail_in ha; cases h
theorem simple_in (n : Nat) : ∀ (ts : List Tok) (c d : Simple) (r : List Tok), ts.length ≤ n → simple c ts = .ok (d, r) → (∀ w ∈ d.words, w ∈ c.words ∨ .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts := by
  induction n with
  | zero => intro ts c d r hn h
            have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rw [simple] at h; split at h; cases h; cases h; exact ⟨fun w hw => .inl hw, fun a ha => ha⟩; all_goals (intros; contradiction)
  | succ n ih =>
    intro ts c d r hn h
    have stop : (if c.words = [] then said "a tool is wanted" else Res.ok (c, ts)) = .ok (d, r) → (∀ w ∈ d.words, w ∈ c.words ∨ .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts := by
      intro h; split at h; cases h; cases h; exact ⟨fun w hw => .inl hw, fun a ha => ha⟩
    cases ts with
    | nil => exact stop (by simpa [simple] using h)
    | cons a ts =>
      cases a with
      | word x =>
        rw [simple] at h
        obtain ⟨I, J⟩ := ih ts { c with words := c.words ++ [x] } d r (by simpa using hn) h
        refine ⟨fun w hw => ?_, fun a ha => by simp [J a ha]⟩
        rcases I w hw with q | q
        · rcases List.mem_append.1 q with q | q; exact .inl q; rw [List.mem_singleton.1 q]; exact .inr (by simp)
        · exact .inr (by simp [q])
      | less =>
        cases ts with
        | nil => cases h
        | cons a ts =>
          cases a with
          | word x =>
            rw [simple] at h; split at h; cases h
            obtain ⟨I, J⟩ := ih ts { c with file := some x } d r (by simp at hn; omega) h
            exact ⟨fun w hw => (I w hw).imp id fun q => by simp [q], fun a ha => by simp [J a ha]⟩
          | _ => cases h
      | _ => exact stop (by simpa [simple] using h)
theorem list_in (n : Nat) :
    (∀ ts l r, pipeline n ts = .ok (l, r) → (∀ w ∈ (Cmd.pipe l).tools, .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts) ∧
    (∀ ts c r, command n ts = .ok (c, r) → (∀ w ∈ c.tools, .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts) ∧
    (∀ ts c r, branch n ts = .ok (c, r) → (∀ w ∈ c.tools, .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts) ∧
    (∀ ts a c r, chain n a ts = .ok (c, r) → (∀ w ∈ c.tools, w ∈ a.tools ∨ .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts) ∧
    (∀ ts c r, list n ts = .ok (c, r) → (∀ w ∈ c.tools, .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts) := by
  induction n with
  | zero => exact ⟨fun _ _ _ h => (by cases h), fun ts _ _ h => (by cases ts <;> cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3, i4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts l r h
      rw [pipeline] at h; obtain ⟨⟨d, r1⟩, h1, h⟩ := ok_bind h; dsimp only at h
      obtain ⟨I, J⟩ := simple_in _ ts _ d r1 (Nat.le_refl _) h1
      have hd : ∀ w, d.words.head? = some w → .word w ∈ ts := fun w hw => (I w (List.mem_of_mem_head? hw)).resolve_left (by simp)
      split at h
      · split at h; cases h
        obtain ⟨⟨l1, r2⟩, h2, h⟩ := ok_bind h; cases h
        obtain ⟨A, B⟩ := i0 _ _ _ h2
        refine ⟨fun w hw => ?_, fun a ha => J a (tail_in (lines_in (B a ha)))⟩
        obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hw
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hd w e
        · exact J _ (tail_in (lines_in (A w (List.mem_filterMap.2 ⟨c, hc, e⟩))))
      · cases h; refine ⟨fun w hw => ?_, J⟩
        obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hw; rw [List.mem_singleton.1 hc] at e; exact hd w e
    · intro ts c r h
      cases ts with
      | nil => cases h
      | cons a ts =>
        rw [command.eq_def] at h; dsimp only at h
        have pl : (pipeline n (a :: ts) >>= fun x => Res.ok (Cmd.pipe x.1, x.2)) = .ok (c, r) → (∀ w ∈ c.tools, .word w ∈ a :: ts) ∧ ∀ x ∈ r, x ∈ a :: ts := by
          intro h; obtain ⟨⟨l, r1⟩, h1, h⟩ := ok_bind h; cases h; exact i0 _ _ _ h1
        have tl : ∀ {x}, x ∈ (a :: ts).tail → x ∈ a :: ts := tail_in
        split at h
        · obtain ⟨A, B⟩ := i2 _ _ _ h; exact ⟨fun w hw => tail_in (A w hw), fun x hx => tail_in (B x hx)⟩
        split at h
        · revert tl h; generalize (a :: ts).tail = u; intro tl h
          split at h
          · rename_i x t
            split at h
            · rename_i xs qb
              split at h; cases h
              obtain ⟨t3, h3, h⟩ := ok_bind h
              split at h; cases h
              split at h; cases h
              obtain ⟨t4, h4, h⟩ := ok_bind h
              obtain ⟨⟨b, t5⟩, h5, h⟩ := ok_bind h
              obtain ⟨t6, h6, h⟩ := ok_bind h
              have h := Res.ok.inj h
              obtain ⟨A, B⟩ := i4 _ _ _ h5
              have up : ∀ x, x ∈ t4 → x ∈ a :: ts := fun x hx => tl (List.mem_cons_of_mem _ (want_in h3 (List.mem_of_mem_drop (tail_in (lines_in (want_in h4 hx))))))
              have e1 : c.tools = b.tools := (congrArg (Cmd.tools ∘ Prod.fst) h).symm
              have e2 : r = t6 := (congrArg Prod.snd h).symm
              rw [e1, e2]; exact ⟨fun w hw => up _ (A w hw), fun x hx => up x (B x (want_in h6 hx))⟩
            · cases h
          · cases h
          · cases h
        split at h; cases h
        split at h; cases h
        split at h
        · rename_i w u e; cases e
          split at h
          · split at h; cases h
            split at h
            · cases h
            · cases h
            · cases h
            · cases h; exact ⟨fun w hw => (by cases hw), fun x hx => List.mem_cons_of_mem _ hx⟩
          · exact pl h
        · exact pl h
    · intro ts c r h
      rw [branch] at h
      obtain ⟨⟨c1, t1⟩, h1, h⟩ := ok_bind h; obtain ⟨t2, h2, h⟩ := ok_bind h; obtain ⟨⟨a, t3⟩, h3, h⟩ := ok_bind h
      obtain ⟨A1, B1⟩ := i4 _ _ _ h1; obtain ⟨A3, B3⟩ := i4 _ _ _ h3
      have u2 : ∀ x ∈ t2, x ∈ ts := fun x hx => B1 x (want_in h2 hx)
      have u3 : ∀ x ∈ t3, x ∈ ts := fun x hx => u2 x (B3 x hx)
      have three : ∀ b : Cmd, (∀ w ∈ b.tools, .word w ∈ ts) → ∀ w ∈ (Cmd.cond c1 a b).tools, .word w ∈ ts := by
        intro b hb w hw; simp only [Cmd.tools, List.mem_append] at hw; rcases hw with (q | q) | q; exact A1 w q; exact u2 _ (A3 w q); exact hb w q
      dsimp only at h
      split at h
      · obtain ⟨⟨b, t4⟩, h4, h⟩ := ok_bind h; cases h
        obtain ⟨A, B⟩ := i2 _ _ _ h4
        exact ⟨three b fun w hw => u3 _ (tail_in (A w hw)), fun x hx => u3 x (tail_in (B x hx))⟩
      split at h
      · obtain ⟨⟨b, t4⟩, h4, h⟩ := ok_bind h; obtain ⟨t5, h5, h⟩ := ok_bind h; cases h
        obtain ⟨A, B⟩ := i4 _ _ _ h4
        exact ⟨three b fun w hw => u3 _ (tail_in (A w hw)), fun x hx => u3 x (tail_in (B x (want_in h5 hx)))⟩
      · obtain ⟨t5, h5, h⟩ := ok_bind h; cases h
        exact ⟨three .nothing (fun w hw => by cases hw), fun x hx => u3 x (want_in h5 hx)⟩
    · intro ts a c r h
      have two : ∀ (x : Tok) (u : List Tok) (F : Cmd → Cmd → Cmd), ts = x :: u → (∀ b, (F a b).tools = a.tools ++ b.tools) → (command n (lines u) >>= fun y => chain n (F a y.1) y.2) = .ok (c, r) → (∀ w ∈ c.tools, w ∈ a.tools ∨ .word w ∈ ts) ∧ ∀ a ∈ r, a ∈ ts := by
        intro x u F e hF h; obtain ⟨⟨b, t1⟩, h1, h⟩ := ok_bind h
        obtain ⟨A, B⟩ := i1 _ _ _ h1; obtain ⟨A', B'⟩ := i3 _ _ _ _ h; subst e
        have up : ∀ y ∈ t1, y ∈ x :: u := fun y hy => List.mem_cons_of_mem _ (lines_in (B y hy))
        refine ⟨fun w hw => ?_, fun y hy => up y (B' y hy)⟩
        rcases A' w hw with q | q
        · rw [hF] at q; exact (List.mem_append.1 q).imp id fun q => List.mem_cons_of_mem _ (lines_in (A w q))
        · exact .inr (up _ q)
      cases ts with
      | nil => cases h; exact ⟨fun w hw => .inl hw, fun a ha => ha⟩
      | cons x ts =>
        cases x with
        | and => exact two _ ts .and rfl (fun b => rfl) h
        | or => exact two _ ts .or rfl (fun b => rfl) h
        | _ => cases h; exact ⟨fun w hw => .inl hw, fun a ha => ha⟩
    · intro ts c r h
      rw [list] at h
      obtain ⟨⟨a, t1⟩, h1, h⟩ := ok_bind h; obtain ⟨⟨a2, t2⟩, h2, h⟩ := ok_bind h
      obtain ⟨A1, B1⟩ := i1 _ _ _ h1; obtain ⟨A2, B2⟩ := i3 _ _ _ _ h2
      have u2 : ∀ x ∈ t2, x ∈ ts := fun x hx => lines_in (B1 x (B2 x hx))
      have w2 : ∀ w ∈ a2.tools, .word w ∈ ts := fun w hw => (A2 w hw).elim (fun q => lines_in (A1 w q)) fun q => lines_in (B1 _ q)
      dsimp only at h
      split at h; · cases h; exact ⟨w2, u2⟩
      split at h
      · split at h; · cases h; exact ⟨w2, fun x hx => u2 x (tail_in (lines_in hx))⟩
        obtain ⟨⟨b, t3⟩, h3, h⟩ := ok_bind h; cases h
        obtain ⟨A, B⟩ := i4 _ _ _ h3
        exact ⟨fun w hw => (List.mem_append.1 hw).elim (w2 w) fun q => u2 _ (tail_in (lines_in (A w q))), fun x hx => u2 x (tail_in (lines_in (B x hx)))⟩
      · cases h
/-! ## What runs -/
/-- the name `n` is one of ours, and stands in the typed text `l` -/
def Typed (tools : List Text) (l : Text) (n : Text) : Prop := n ∈ tools ∧ n <:+: noQuotes l
/-- all that ran since `s`: each tool's name is typed -/
def Only (P : Text → Prop) (s s' : State) : Prop := ∃ ran, s'.ran = s.ran ++ ran ∧ ∀ r ∈ ran, ∀ c ∈ r.tools, ∃ n, c.1.head? = some n ∧ P n
theorem Only.same {P s s'} (h : s'.ran = s.ran) : Only P s s' := ⟨[], by simp [h], by simp⟩
theorem Only.trans {P s s1 s2} (h : Only P s s1) (h' : Only P s1 s2) : Only P s s2 := by
  obtain ⟨a, e, ha⟩ := h; obtain ⟨b, e', hb⟩ := h'
  exact ⟨a ++ b, by rw [e', e, List.append_assoc], fun r hr => (List.mem_append.1 hr).elim (ha r) (hb r)⟩
/-- a word whose letters are fixed: it is `n` in every state -/
def Fixed (w : Word) (n : Text) : Prop := noStar w = true ∧ ∀ s, flat s w = n
/-- the state in which something leaves the session, whether it stopped or not; `f` finds it in the result -/
def left (f : A → State) : Except (Text × State) A → State | .ok a => f a | .error (_, s) => s
theorem left_bind {P : State → Prop} {f : A → State} {g : B → State} {r : Except (Text × State) A} {k : A → Except (Text × State) B} (h : P (left f r)) (H : ∀ a, r = .ok a → P (left g (k a))) : P (left g (r >>= k)) := by
  cases r with
  | ok a => exact H a rfl
  | error e => exact h
theorem pay_ran (s : State) (n : Nat) : (left id (pay s n)).ran = s.ran := by unfold pay; split <;> rfl
theorem pay_ok {s s' : State} {n} (h : pay s n = .ok s') : s'.ran = s.ran := by have := pay_ran s n; rw [h] at this; exact this
theorem expand_ran (W : World) (s : State) (n : Nat) (w : Word) : (left Prod.snd (expand W s n w)).ran = s.ran := by
  unfold expand; dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  refine left_bind (f := id) (P := fun x => x.ran = s.ran) (pay_ran s _) fun s1 h1 => ?_
  have := pay_ok h1
  split; · exact this
  split; · exact this
  split <;> exact this
theorem words_ran (W : World) (l : List Word) : ∀ (s : State) (n : Nat), (left Prod.snd (words W s n l)).ran = s.ran := by
  induction l with
  | nil => intro s n; rfl
  | cons w l ih =>
    intro s n; rw [words]
    refine left_bind (f := Prod.snd) (P := fun x => x.ran = s.ran) (expand_ran W s n w) fun a h1 => ?_
    have e := expand_ran W s n w; rw [h1] at e
    exact left_bind (f := Prod.snd) (P := fun x => x.ran = s.ran) ((ih a.2 _).trans e) fun b h2 => by have e2 := ih a.2 (n + size a.1); rw [h2] at e2; exact e2.trans e
theorem allWords_ran (W : World) (l : List Simple) : ∀ (s : State) (n : Nat), (left Prod.snd (allWords W s n l)).ran = s.ran := by
  induction l with
  | nil => intro s n; rfl
  | cons c l ih =>
    intro s n; rw [allWords]; split; · rfl
    refine left_bind (f := Prod.snd) (P := fun x => x.ran = s.ran) (words_ran W c.words s _) fun a h1 => ?_
    have e := words_ran W c.words s (n + 1); rw [h1] at e
    dsimp only; split; · exact e
    refine left_bind (f := Prod.snd) (P := fun x => x.ran = s.ran) ((ih a.2 _).trans e) fun b h2 => ?_
    have e2 := ih a.2 (n + 1 + size a.1 + (Option.map (fun x => x.length + 2) (Option.map (flat a.2) c.file)).getD 0); rw [h2] at e2; exact e2.trans e
theorem bind_eq {r : Except E A} {k : A → Except E B} {b} (h : (r >>= k) = .ok b) : ∃ a, r = .ok a ∧ k a = .ok b := by cases r with | ok a => exact ⟨a, rfl, h⟩ | error e => cases h
theorem words_first {W : World} {s : State} {w : Word} {l : List Word} {n k} {r : List Text × State} (f : Fixed w n) (h : words W s k (w :: l) = .ok r) : r.1.head? = some n := by
  rw [words] at h; obtain ⟨a, h1, h⟩ := bind_eq h; obtain ⟨b, h2, h⟩ := bind_eq h; cases h
  unfold expand at h1; dsimp only at h1; split at h1; · cases h1
  rw [if_pos f.1] at h1; cases h1; rw [f.2]; rfl
theorem all_only (W : World) (P : Text → Prop) (l : List Simple) : ∀ (s : State) k r, (∀ c ∈ l, ∃ w ws n, c.words = w :: ws ∧ Fixed w n ∧ P n) → allWords W s k l = .ok r → ∀ c ∈ r.1, ∃ n, c.1.head? = some n ∧ P n := by
  induction l with
  | nil => intro s k r _ h c q; cases h; cases q
  | cons c l ih =>
    intro s k r h hx c' q
    obtain ⟨w, wr, n, hw, f, pn⟩ := h c (by simp)
    rw [allWords, hw] at hx; split at hx; · cases hx
    obtain ⟨a, h1, hx⟩ := bind_eq hx; dsimp only at hx; split at hx; · cases hx
    obtain ⟨b, h2, hx⟩ := bind_eq hx; cases hx
    rcases List.mem_cons.1 q with q | q
    · rw [q]; exact ⟨n, words_first f h1, pn⟩
    · exact ih _ _ _ (fun c hc => h c (by simp [hc])) h2 c' q
theorem only_bind {P : Text → Prop} {s : State} {r : End} {f : State → End} (h : Only P s (left id r)) (g : ∀ s1, Only P s1 (left id (f s1))) : Only P s (left id (r >>= f)) := by
  cases r with
  | ok s1 => exact h.trans (g s1)
  | error e => exact h
theorem set_only (P : Text → Prop) (s : State) (x w : Text) (m : Nat) : Only P s (left id (set s x w m)) := by
  unfold set; dsimp only; split; · exact .same rfl
  exact only_bind (.same (pay_ran s _)) fun s1 => .same rfl
theorem run_only (W : World) (P : Text → Prop) (c : Cmd) : Parse.FineC c → (∀ w ∈ c.tools, ∃ n, Fixed w n ∧ P n) → ∀ s, Only P s (left id (run W c s)) := by
  induction c with
  | pipe l =>
    intro fc h s
    rw [run]; split; · exact .same rfl
    refine left_bind (f := Prod.snd) (P := Only P s) (.same (allWords_ran W l s 0)) fun a h1 => ?_
    have K := all_only W P l s 0 a (fun c hc => by
      obtain ⟨w, ws, e⟩ := List.exists_cons_of_ne_nil (fc.2 c hc).2.1
      obtain ⟨n, hn⟩ := h w (List.mem_filterMap.2 ⟨c, hc, by rw [e]; rfl⟩); exact ⟨w, ws, n, e, hn⟩) h1
    have e : a.2.ran = s.ran := by have := allWords_ran W l s 0; rw [h1] at this; exact this
    refine left_bind (f := id) (P := Only P s) (.same ((pay_ran a.2 _).trans e)) fun s1 h2 => ?_
    have e1 := (pay_ok h2).trans e
    refine left_bind (f := id) (P := Only P s) (.same ((pay_ran s1 _).trans e1)) fun s2 h3 => ?_
    exact ⟨[_], by show s2.ran ++ _ = _; rw [(pay_ok h3).trans e1], fun x hx => by rw [List.mem_singleton.1 hx]; exact K⟩
  | set x w => intro _ _ s; rw [run]; exact only_bind (set_only P s x _ _) fun s1 => .same rfl
  | then' a b ha hb => intro f h s; rw [run]; exact only_bind (ha f.1 (fun w hw => h w (by simp [Cmd.tools, hw])) s) (hb f.2 (fun w hw => h w (by simp [Cmd.tools, hw])))
  | and a b ha hb =>
    intro f h s; have B := hb f.2 (fun w hw => h w (by simp [Cmd.tools, hw]))
    rw [run]; refine only_bind (ha f.1 (fun w hw => h w (by simp [Cmd.tools, hw])) s) fun s1 => ?_; split; exact B s1; exact .same rfl
  | or a b ha hb =>
    intro f h s; have B := hb f.2 (fun w hw => h w (by simp [Cmd.tools, hw]))
    rw [run]; refine only_bind (ha f.1 (fun w hw => h w (by simp [Cmd.tools, hw])) s) fun s1 => ?_; split; exact .same rfl; exact B s1
  | cond c a b hc ha hb =>
    intro f h s; have A := ha f.2.1 (fun w hw => h w (by simp [Cmd.tools, hw])); have B := hb f.2.2 (fun w hw => h w (by simp [Cmd.tools, hw]))
    rw [run]; refine only_bind (hc f.1 (fun w hw => h w (by simp [Cmd.tools, hw])) s) fun s1 => ?_; split; exact A s1; exact B s1
  | each x l a ha =>
    intro f h s; have A := ha f.2.2 h
    rw [run]
    refine left_bind (f := Prod.snd) (P := Only P s) (.same (words_ran W l s 0)) fun r h1 => ?_
    have e : r.2.ran = s.ran := by have := words_ran W l s 0; rw [h1] at this; exact this
    refine left_bind (f := id) (P := Only P s) (.same ((pay_ran r.2 _).trans e)) fun s1 h2 => ?_
    have e1 := (pay_ok h2).trans e
    split; · exact .same e1
    dsimp only; split; · exact .same e1
    refine (Only.same (s' := { s1 with held := s1.held + size r.1 + 9 }) e1).trans (only_bind ?_ fun s2 => .same rfl)
    generalize ({ s1 with held := s1.held + size r.1 + 9 } : State) = s2; clear e1 h2
    generalize r.1 = ws; induction ws generalizing s2 with
    | nil => exact .same rfl
    | cons w ws ih => rw [List.foldlM_cons]; exact only_bind (only_bind (set_only P s2 x w _) A) ih
  | nothing => intro _ _ s; exact .same rfl
  | blank => intro _ _ s; exact .same rfl
/-- a word that is the name of a tool -/
theorem named_fixed (w : Word) : ∀ n : Text, (∀ b ∈ n, letter b = true) → w.filterMap (fun | .quote => none | .lit b _ => some (some b) | _ => some none) = n.map some → Fixed w n ∧ clean w ∧ lits w = n := by
  have nq : ∀ b : UInt8, letter b = true → b ≠ 42 ∧ b ≠ 63 ∧ b ≠ 34 ∧ b ≠ 39 := fun b => (by decide +kernel : ∀ k : Fin 256, letter (UInt8.ofFin k) = true → UInt8.ofFin k ≠ 42 ∧ UInt8.ofFin k ≠ 63 ∧ UInt8.ofFin k ≠ 34 ∧ UInt8.ofFin k ≠ 39) b.toFin
  induction w with
  | nil => intro n _ h; cases n with
           | nil => exact ⟨⟨rfl, fun _ => rfl⟩, by simp [clean], rfl⟩
           | cons b n => cases h
  | cons p w ih =>
    intro n hn h
    cases p with
    | quote =>
      obtain ⟨⟨a, b⟩, c, d⟩ := ih n hn h
      exact ⟨⟨a, b⟩, fun p hp => (List.mem_cons.1 hp).elim (fun q => .inl q) (c p), d⟩
    | lit b q =>
      cases n with
      | nil => cases h
      | cons x n =>
        have h : some b :: w.filterMap _ = some x :: n.map some := h
        obtain ⟨h1, h2⟩ := List.cons.inj h; cases h1
        obtain ⟨⟨a, k⟩, c, d⟩ := ih n (fun b hb => hn b (by simp [hb])) h2
        have z := nq b (hn b (by simp))
        refine ⟨⟨?_, fun s => ?_⟩, ?_, ?_⟩
        · have : noStar (.lit b q :: w) = ((q || (b ≠ 42 ∧ b ≠ 63 : Bool)) && noStar w) := by simp [noStar]
          rw [this, a]; simp [z.1, z.2.1]
        · show b :: flat s w = _; rw [k]
        · exact fun p hp => (List.mem_cons.1 hp).elim (fun e => .inr ⟨b, q, e⟩) (c p)
        · rw [show (Piece.lit b q :: w) = [.lit b q] ++ w from rfl, lits_app, d]; simp [lits, noQuotes, z.2.2.1, z.2.2.2]
    | var x => cases n <;> cases h
    | status => cases n <;> cases h
/-- **A file never runs.** `W` is all that is outside: the files, the names on the disks, what the tools give. Whatever it is: every tool that runs because of the typed text `l` is one of `tools`, and its name stands in `l`, letter next to letter, quotes left out. No name comes from a file, from a name on a disk or from the output of a tool. -/
theorem file_never_runs (W : World) (tools : List Text) (s s' : State) (l : Text) (ht : ∀ a ∈ tools, Parse.ToolOk a) (hl : Parse.Typed l) (hb : l.length < 2 ^ 28) (h : step W tools s l = some s') : Only (Typed tools l) s s' := by
  rw [step] at h; dsimp only at h
  split at h; · cases h; exact .same rfl
  cases hr : read tools (s.vars.map (·.1)) l with
  | more => rw [hr] at h; cases h
  | no why => rw [hr] at h; cases h; exact .same rfl
  | ok c =>
    rw [hr] at h; dsimp only at h
    suffices A : Only (Typed tools l) s (left id (run W c { s with tools := 0, work := 0, held := 0, long := l.length, stopped := none })) by
      split at h <;> rename_i e <;> rw [e] at A <;> cases h <;> exact A
    refine (Only.same (s' := { s with tools := 0, work := 0, held := 0, long := l.length, stopped := none }) rfl).trans ?_
    rw [read] at hr; unfold deep at hr; revert hr; generalize (4000 : Nat) = fuel; intro hr
    obtain ⟨ts, h1, hr⟩ := ok_bind hr
    split at hr
    · cases hr; exact .same rfl
    obtain ⟨⟨c1, r⟩, h2, hr⟩ := ok_bind hr
    obtain ⟨gs, sz⟩ := Parse.lex_good _ .plain none l ts hl (fun z => absurd rfl z) Parse.good_nil h1
    have fine : Parse.FineC c1 := by
      have G := (Parse.go_eq (t := Parse.toks ts) fuel).2.2.2.2 ts 0 [] ⟨by simp only [Parse.opn, List.length_nil] at sz; omega, by simp, by simp⟩ gs
      rw [h2] at G; exact G.2.2.2
    dsimp only at hr
    split at hr; · cases hr
    split at hr; · cases hr
    rename_i hn
    split at hr; · cases hr
    split at hr; · cases hr
    cases hr
    have hn := Decidable.not_not.1 hn
    refine run_only W _ c fine (fun w hw => ?_) _
    obtain ⟨n, n1, n2⟩ := List.any_eq_true.1 (List.all_eq_true.1 hn w hw)
    obtain ⟨F, C, E⟩ := named_fixed w n (ht n n1).2 (of_decide_eq_true n2)
    refine ⟨n, F, n1, ?_⟩
    have K := lex_from _ .plain none l ts h1 w (((list_in fuel).2.2.2.2 ts c r h2).1 w hw) C
    rw [← E]; rcases K with K | ⟨-, K⟩
    · exact K
    · simpa [lits, noQuotes] using K
end Shell
