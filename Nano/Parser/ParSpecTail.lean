/- Nano/Parser/ParSpecTail: pure ParSpec facts about the tail flag.  `tl_same` (G5): when a parse succeeds both with
`tl = false` and with `tl = true`, they stop at the same token and slot counter (they can differ: a self-call is a CALL
without the flag, a CONTINUE with it; before G5 they were identical, `tl_up`).  `tl_down`: a `tl = true` parse with no
CONTINUE on its tail spine is the `tl = false` parse.  Used by the Layer-2 refinement for `pBin`'s re-parse and the
tuple re-parse. -/
import Nano.Parser.ParSpec
namespace ParSpec

theorem pLoop_noop {f cx m a ta ts nx res} (hts : ∀ t r', ts = .k t :: r' → opInfo t = none)
    (h : pLoop f cx m a ta ts nx = some res) : res = (a, ta, ts, nx) := by
  cases f with
  | zero => simp [pLoop] at h
  | succ f =>
    rw [pLoop.eq_def] at h
    simp only at h
    split at h
    · rw [hts _ _ rfl] at h; simp at h; exact h.symm
    · simp at h; exact h.symm

/-- G5: with the tail flag on, a self-call is a CONTINUE; off, a CALL (non-tail self-call). So the two parses can differ,
but when both succeed they stop at the same token and slot counter. -/
theorem tl_same : ∀ f, (∀ cx ts nx r r', pExpr f cx false ts nx = some r → pExpr f cx true ts nx = some r' →
      r'.2.2 = r.2.2) ∧
    (∀ cx m ts nx r r', pBin f cx false m ts nx = some r → pBin f cx true m ts nx = some r' → r'.2.2 = r.2.2) ∧
    (∀ cx ts nx r r', pApp f cx false ts nx = some r → pApp f cx true ts nx = some r' → r'.2.2 = r.2.2) ∧
    (∀ cx ts nx r r', pAtom f cx false ts nx = some r → pAtom f cx true ts nx = some r' → r'.2.2 = r.2.2) := by
  intro f
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pApp, pAtom]
  | succ f ih =>
    obtain ⟨iE, iB, iP, iA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cx ts nx r r' h h'
      rw [pExpr.eq_def] at h h'
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars) <;> (try simp only at h')
      · simp at h
      · obtain ⟨⟨v, tv, r1, nx1⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨v', tv', r1', nx1'⟩, hv', h'⟩ := Option.bind_eq_some_iff.mp h'
        rw [hv] at hv'; cases hv'
        simp only at h h'
        split at h
        · rename_i s r2 heq
          simp only [heq] at h'
          obtain ⟨⟨b, tb, r3, nx3⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨b', tb', r3', nx3'⟩, hb', rfl⟩ := Option.map_eq_some_iff.mp h'
          simpa using iE _ _ _ (b, tb, r3, nx3) (b', tb', r3', nx3') hb hb'
        · simp at h
      · obtain ⟨⟨v, tv, r1, nx1⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨v', tv', r1', nx1'⟩, hv', h'⟩ := Option.bind_eq_some_iff.mp h'
        rw [hv] at hv'; cases hv'
        simp only at h h'
        split at h
        · rename_i l rr r2 heq
          simp only [heq] at h'
          obtain ⟨⟨b, tb, r3, nx3⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨b', tb', r3', nx3'⟩, hb', rfl⟩ := Option.map_eq_some_iff.mp h'
          simpa using iE _ _ _ (b, tb, r3, nx3) (b', tb', r3', nx3') hb hb'
        · simp at h
      · obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨a', ta', r1', nx1'⟩, ha', h'⟩ := Option.bind_eq_some_iff.mp h'
        rw [ha] at ha'; cases ha'
        simp only at h h'
        split at h
        · rename_i c r2 hu
          simp only [hu] at h'
          split at h
          · rename_i hc
            simp only [hc, ite_true] at h'
            obtain ⟨⟨b, tb, r3, nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨⟨b', tb', r3', nx2'⟩, hb', h'⟩ := Option.bind_eq_some_iff.mp h'
            rw [hb] at hb'; cases hb'
            simp only at h h'
            split at h
            · rename_i r4 hu2
              simp only [hu2] at h'
              obtain ⟨⟨tt, ttt, r5, nx3⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨⟨tt', ttt', r5', nx3'⟩, ht', h'⟩ := Option.bind_eq_some_iff.mp h'
              have e5 := iE _ _ _ (tt, ttt, r5, nx3) (tt', ttt', r5', nx3') ht ht'
              simp only [Prod.mk.injEq] at e5; obtain ⟨rfl, rfl⟩ := e5
              simp only at h h'
              split at h
              · rename_i r6
                obtain ⟨⟨el, te, r7, nx4⟩, hel, h⟩ := Option.bind_eq_some_iff.mp h
                obtain ⟨⟨el', te', r7', nx4'⟩, hel', h'⟩ := Option.bind_eq_some_iff.mp h'
                have e7 := iE _ _ _ (el, te, r7, nx4) (el', te', r7', nx4') hel hel'
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h'
                simpa using e7
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · exact iB _ _ _ _ _ _ h h'
    · intro cx m ts nx r r' h h'
      rw [pBin.eq_def] at h h'
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars)
      · simp at h
      · try simp only at h'
        obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨a', ta', r1', nx1'⟩, ha', h'⟩ := Option.bind_eq_some_iff.mp h'
        have e1 := iP _ _ _ (a, ta, r1, nx1) (a', ta', r1', nx1') ha ha'
        simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        simp only at h h'
        split at h'
        · rename_i t rr _
          split at h'
          · -- an operator follows: the true parse re-parses with the flag off, as the false parse did
            obtain ⟨⟨a2, ta2, r2, nx2⟩, ha2, h'⟩ := Option.bind_eq_some_iff.mp h'
            rw [ha] at ha2; cases ha2
            rw [h] at h'; cases h'; rfl
          · rename_i hop
            have hts : ∀ t' r'', (Tok.k t :: rr) = .k t' :: r'' → opInfo t' = none := by
              intro t' r'' he; cases he; simpa using hop
            rw [pLoop_noop hts h, pLoop_noop hts h']
        · rename_i hnk
          rw [pLoop_noop (fun t' r'' he => absurd he (hnk t' r'' rfl)) h,
            pLoop_noop (fun t' r'' he => absurd he (hnk t' r'' rfl)) h']
    · intro cx ts nx r r' h h'
      rcases ts with _ | ⟨t, rs⟩
      · exact iA cx [] nx r r' (by simpa [pApp] using h) (by simpa [pApp] using h')
      · cases t with
        | k t =>
          simp only [pApp] at h h'
          split at h
          · rw [‹primSig t = _›] at h'; simp only at h'; rw [h] at h'; cases h'; rfl
          · rw [‹primSig t = none›] at h'; exact iA _ _ _ _ _ h h'
        | num v => simp only [pApp] at h h'; exact iA _ _ _ _ _ h h'
        | id n =>
          simp only [pApp] at h h'
          split at h
          · rw [‹findEnv cx.env n = some _›] at h'; exact iA _ _ _ _ _ h h'
          · rw [‹findEnv cx.env n = none›] at h'
            split at h
            · rename_i sn sps hs
              rw [hs] at h'; simp only at h h'
              split at h
              · rename_i heq; simp only [heq, ite_true, Bool.false_eq_true, ite_false] at h h'
                split at h
                · rename_i fn r1
                  simp only at h'
                  split at h
                  · rename_i x hf
                    rw [hf] at h'
                    obtain ⟨⟨as, r2, nx2⟩, hg, rfl⟩ := Option.map_eq_some_iff.mp h
                    obtain ⟨⟨as', r2', nx2'⟩, hg', h'⟩ := Option.bind_eq_some_iff.mp h'
                    rw [hg] at hg'; cases hg'
                    split at h' <;> simp at h'; subst h'; rfl
                  · simp at h
                · simp at h
              · rename_i heq; simp only [heq, Bool.false_eq_true, ite_false] at h h'
                rw [h] at h'; cases h'; rfl
            · rename_i hs; rw [hs] at h'; rw [h] at h'; cases h'; rfl
    · intro cx ts nx r r' h h'
      rw [pAtom.eq_def] at h h'
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars) <;> (try simp only at h')
      all_goals first
        | (simp at h; done)
        | (simp only [Option.some.injEq] at h h'; subst h h'; rfl)
        | (rw [h] at h'; cases h'; rfl)
        | skip
      -- the parenthesised atom: the first parses agree on the remainder; `)` keeps it, `,` re-parses with the flag off
      obtain ⟨⟨e1, t1, r1, n1⟩, hx, hc⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨e1', t1', r1', n1'⟩, hx', hc'⟩ := Option.bind_eq_some_iff.mp h'
      have e := iE _ _ _ (e1, t1, r1, n1) (e1', t1', r1', n1') hx hx'
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      simp only at hc hc'
      split at hc
      · simp only [Option.some.injEq] at hc hc'; subst hc hc'; rfl
      · rw [hc] at hc'; cases hc'; rfl
      · simp at hc

/-- a CONTINUE on the tail spine (if branches, let body) -/
def Nd.tailCont : Nd → Bool
  | .cont _ => true
  | .ite _ _ _ t e => t.tailCont || e.tailCont
  | .letE _ _ _ b => b.tailCont
  | _ => false

theorem tl_down : ∀ f, (∀ cx ts nx r, pExpr f cx true ts nx = some r → r.1.tailCont = false → pExpr f cx false ts nx = some r) ∧
    (∀ cx m ts nx r, pBin f cx true m ts nx = some r → r.1.tailCont = false → pBin f cx false m ts nx = some r) ∧
    (∀ cx ts nx r, pApp f cx true ts nx = some r → r.1.tailCont = false → pApp f cx false ts nx = some r) ∧
    (∀ cx ts nx r, pAtom f cx true ts nx = some r → r.1.tailCont = false → pAtom f cx false ts nx = some r) := by
  intro f
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pApp, pAtom]
  | succ f ih =>
    obtain ⟨iE, iB, iP, iA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cx ts nx r h hn
      rw [pExpr.eq_def] at h ⊢
      (repeat' split at h) <;> (try simp_all [-Prod.forall])
      · obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [hx]; simp only [Option.bind_some]
        revert h2; split
        · intro h2; obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h2
          simp only [Nd.tailCont] at hn; rw [iE _ _ _ _ hy hn]; rfl
        · intro h2; simp at h2
      · obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [hx]; simp only [Option.bind_some]
        revert h2; split
        · intro h2; obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h2
          simp only [Nd.tailCont] at hn; rw [iE _ _ _ _ hy hn]; rfl
        · intro h2; simp at h2
      · obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [ha]; simp only [Option.bind_some]
        revert h2; split
        · rename_i c r2 _
          split
          · intro h2
            obtain ⟨b, hb, h3⟩ := Option.bind_eq_some_iff.mp h2
            rw [hb]; simp only [Option.bind_some]
            revert h3; split
            · rename_i r4 heq4
              intro h3
              obtain ⟨t, ht, h4⟩ := Option.bind_eq_some_iff.mp h3
              revert h4; split
              · rename_i r6 heq6
                intro h4
                obtain ⟨e, he, h5⟩ := Option.bind_eq_some_iff.mp h4
                obtain ⟨ty, hty, rfl⟩ := Option.map_eq_some_iff.mp h5
                simp only [Nd.tailCont, Bool.or_eq_false_iff] at hn
                rw [iE _ _ _ _ ht hn.1]; simp only [Option.bind_some, heq6]
                rw [iE _ _ _ _ he hn.2]; simp [hty]
              · intro h4; simp at h4
            · intro h3; simp at h3
          · intro h2; simp at h2
        · intro h2; simp at h2
    · intro cx m ts nx r h hn
      rw [pBin.eq_def] at h ⊢
      (repeat' split at h) <;> (try simp_all [-Prod.forall])
      obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.mp h
      revert h2; split
      · rename_i t tl' heq
        split
        · intro h2; exact h2
        · rename_i hop
          intro h2
          have := pLoop_noop (fun t' r' he => by rw [heq] at he; cases he; simpa using hop) h2
          subst this
          rw [iP _ _ _ _ hx hn]; simpa using h2
      · rename_i hne
        intro h2
        have := pLoop_noop (fun t' r' he => by simp_all) h2
        subst this
        rw [iP _ _ _ _ hx hn]; simpa using h2
    · intro cx ts nx r h hn
      rw [pApp.eq_def] at h ⊢
      (repeat' split at h) <;> (try simp_all [-Prod.forall])
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp at h
      · simp at h; subst h; simp [Nd.tailCont] at hn
    · intro cx ts nx r h hn
      rw [pAtom.eq_def] at h ⊢
      split at h <;> (try simp_all [-Prod.forall])
      subst_vars
      obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.mp h
      revert h2; split
      · rename_i r2 heq
        intro h2; simp at h2; subst h2
        rw [iE _ _ _ _ hx hn]; simp [heq]
      · rename_i tl' heq
        intro h2
        obtain ⟨y, hy, h3⟩ := Option.bind_eq_some_iff.mp h2
        have e := (tl_same _).1 _ _ _ _ _ hy hx
        have heq' : y.2.2.1 = .k 15 :: tl' := by rw [← heq, ← e]
        rw [hy]; simp only [Option.bind_some, heq']; simpa [heq'] using h3
      · intro h2; simp at h2


theorem join_ne_bot {a b c : Ty} (h : a.join b = some c) (ha : a ≠ .bot) : c ≠ .bot := by
  rintro rfl
  cases a <;> cases b <;> simp_all [Ty.join] <;> (try (split at h <;> simp_all))

theorem pLoop_ne_bot : ∀ f cx m a ta ts nx r, pLoop f cx m a ta ts nx = some r → ta ≠ .bot → r.2.1 ≠ .bot := by
  intro f
  induction f with
  | zero => intros; simp_all [pLoop]
  | succ f ih =>
    intro cx m a ta ts nx r h hta
    rw [pLoop.eq_def] at h
    (repeat' split at h) <;> (try simp_all [-Prod.forall]) <;> (try subst_vars)
    all_goals (first
      | (simpa using hta)
      | (subst h; simpa using hta)
      | (exact ih _ _ _ _ _ _ _ h (by simp))
      | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; split at h; exact ih _ _ _ _ _ _ _ h (by simp); simp at h))

theorem pCallDef_ne_bot {f cx n ts nx r} (h : pCallDef f cx n ts nx = some r) : r.2.1 ≠ .bot := by
  cases f with
  | zero => simp [pCallDef] at h
  | succ f =>
    simp only [pCallDef] at h
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp
    · simp at h

/- the successor step of `nobot`, one lemma per parser function: separate theorems elaborate in parallel (as one proof
the three large cases ran one after the other, ~4 s each) -/
theorem nobot_E {f : Nat}
    (iE : ∀ cx ts nx r, pExpr f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iB : ∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.2.1 ≠ .bot)
    (iP : ∀ cx ts nx r, pApp f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iA : ∀ cx ts nx r, pAtom f cx false ts nx = some r → r.2.1 ≠ .bot) :
    ∀ cx ts nx r, pExpr (f + 1) cx false ts nx = some r → r.2.1 ≠ .bot := by
  intro cx ts nx r h
  rw [pExpr.eq_def] at h
  (repeat' split at h) <;> (try simp_all [-Prod.forall])
  all_goals (repeat' (first
    | (split at h <;> (try (simp at h; done)))
    | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h)))
  all_goals (try (obtain ⟨_, _, _, _, rfl⟩ := h))
  all_goals (try (obtain ⟨_, _, _, _, _, rfl⟩ := h))
  all_goals (try simp only)
  all_goals (first
    | simp
    | exact iE _ _ _ _ ‹_› | exact iB _ _ _ _ _ ‹_› | exact iP _ _ _ _ ‹_› | exact iA _ _ _ _ ‹_›
    | exact iE _ _ _ _ h | exact iB _ _ _ _ _ h | exact iP _ _ _ _ h | exact iA _ _ _ _ h
    | exact join_ne_bot ‹_› (iE _ _ _ _ ‹_›)
    | exact pCallDef_ne_bot h
    | (subst h; simp))

theorem nobot_P {f : Nat}
    (iE : ∀ cx ts nx r, pExpr f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iB : ∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.2.1 ≠ .bot)
    (iP : ∀ cx ts nx r, pApp f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iA : ∀ cx ts nx r, pAtom f cx false ts nx = some r → r.2.1 ≠ .bot) :
    ∀ cx ts nx r, pApp (f + 1) cx false ts nx = some r → r.2.1 ≠ .bot := by
  intro cx ts nx r h
  rw [pApp.eq_def] at h
  (repeat' split at h) <;> (try simp_all [-Prod.forall])
  all_goals (repeat' (first
    | (split at h <;> (try (simp at h; done)))
    | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h)))
  all_goals (try (obtain ⟨_, _, _, _, rfl⟩ := h))
  all_goals (try (obtain ⟨_, _, _, _, _, rfl⟩ := h))
  all_goals (try simp only)
  all_goals (first
    | simp
    | exact iE _ _ _ _ ‹_› | exact iB _ _ _ _ _ ‹_› | exact iP _ _ _ _ ‹_› | exact iA _ _ _ _ ‹_›
    | exact iE _ _ _ _ h | exact iB _ _ _ _ _ h | exact iP _ _ _ _ h | exact iA _ _ _ _ h
    | exact join_ne_bot ‹_› (iE _ _ _ _ ‹_›)
    | exact pCallDef_ne_bot h
    | (subst h; simp))

theorem nobot_A {f : Nat}
    (iE : ∀ cx ts nx r, pExpr f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iB : ∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.2.1 ≠ .bot)
    (iP : ∀ cx ts nx r, pApp f cx false ts nx = some r → r.2.1 ≠ .bot)
    (iA : ∀ cx ts nx r, pAtom f cx false ts nx = some r → r.2.1 ≠ .bot) :
    ∀ cx ts nx r, pAtom (f + 1) cx false ts nx = some r → r.2.1 ≠ .bot := by
  intro cx ts nx r h
  rw [pAtom.eq_def] at h
  (repeat' split at h) <;> (try simp_all [-Prod.forall])
  all_goals (repeat' (first
    | (split at h <;> (try (simp at h; done)))
    | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h)))
  all_goals (try (obtain ⟨_, _, _, _, rfl⟩ := h))
  all_goals (try (obtain ⟨_, _, _, _, _, rfl⟩ := h))
  all_goals (try simp only)
  all_goals (first
    | simp
    | exact iE _ _ _ _ ‹_› | exact iB _ _ _ _ _ ‹_› | exact iP _ _ _ _ ‹_› | exact iA _ _ _ _ ‹_›
    | exact iE _ _ _ _ h | exact iB _ _ _ _ _ h | exact iP _ _ _ _ h | exact iA _ _ _ _ h
    | exact join_ne_bot ‹_› (iE _ _ _ _ ‹_›)
    | exact pCallDef_ne_bot h
    | (subst h; simp))

/-- with the tail flag off, no parse has type `bot` (a CONTINUE needs the flag) -/
theorem nobot : ∀ f, (∀ cx ts nx r, pExpr f cx false ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → r.2.1 ≠ .bot) := by
  intro f
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pApp, pAtom]
  | succ f ih =>
    obtain ⟨iE, iB, iP, iA⟩ := ih
    refine ⟨nobot_E iE iB iP iA, ?_, nobot_P iE iB iP iA, nobot_A iE iB iP iA⟩
    intro cx m ts nx r h
    rw [pBin.eq_def] at h
    simp only at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    exact pLoop_ne_bot _ _ _ _ _ _ _ _ h (iP _ _ _ _ hx)


/-! ## G5: the tail parse exists whenever the non-tail parse does (and no tail-spine self-call is empty) -/

/-- `x` is a type a tail parse may give where the non-tail parse gives `y`: a CONTINUE is `bot`; `lit` below `s uw` -/
def Ty.R (x y : Ty) : Prop := x = y ∨ x = .bot ∨ (x = .lit ∧ y = .s .uw)

/-- the left spine of a node (the first operand of an operator, the branches of an `if`, the body of a `let`, the first
element of a tuple) holds no self-call (`dl` = the number of earlier defs) with only the fuel argument: such a self-call
would fail as a CONTINUE (`dropInp = []`) when the node is re-parsed with the tail flag on -/
def Nd.SP (dl : Nat) : Nd → Prop
  | .call i as => ¬ (i = dl ∧ as.length ≤ 1)
  | .bin _ a _ => a.SP dl
  | .ite _ _ _ t e => t.SP dl ∧ e.SP dl
  | .letE _ _ _ b => b.SP dl
  | .pair (a :: _) => a.SP dl
  | _ => True

theorem Ty.R_refl (x : Ty) : Ty.R x x := Or.inl rfl

theorem join_R {x' x y' y z : Ty} (hx : Ty.R x' x) (hy : Ty.R y' y) (h : x.join y = some z) :
    ∃ z', x'.join y' = some z' ∧ Ty.R z' z := by
  unfold Ty.R at *
  rcases x with (_|_|_|_|⟨a,b⟩) | _ | _ | _ <;> rcases y with (_|_|_|_|⟨c,d⟩) | _ | _ | _ <;>
  rcases hx with rfl | rfl | ⟨rfl, h1⟩ <;> rcases hy with rfl | rfl | ⟨rfl, h2⟩ <;>
    simp_all [Ty.join] <;> (try subst_vars) <;> simp_all

theorem pLoop_sp : ∀ f cx m a ta ts nx r dl, pLoop f cx m a ta ts nx = some r → r.1.SP dl → a.SP dl := by
  intro f
  induction f with
  | zero => intros; simp_all [pLoop]
  | succ f ih =>
    intro cx m a ta ts nx r dl h hs
    rw [pLoop.eq_def] at h
    (repeat' split at h) <;> (try simp_all [-Prod.forall]) <;> (try subst_vars)
    all_goals (first
      | exact hs
      | (have := ih _ _ _ _ _ _ _ _ h hs; exact this)
      | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
         split at h
         · (have := ih _ _ _ _ _ _ _ _ h hs; exact this)
         · simp at h))

theorem pLoop_noop_ex {f cx m a ta ts nx res} (hts : ∀ t r', ts = .k t :: r' → opInfo t = none)
    (h : pLoop f cx m a ta ts nx = some res) (a' : Nd) (ta' : Ty) : pLoop f cx m a' ta' ts nx = some (a', ta', ts, nx) := by
  cases f with
  | zero => simp [pLoop] at h
  | succ f =>
    rw [pLoop.eq_def]
    simp only
    split
    · rw [hts _ _ rfl]
    · rfl

theorem tl_up_ex : ∀ f,
    (∀ cx ts nx r, pExpr f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pExpr f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pBin f cx true m ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pApp f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pAtom f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) := by
  intro f
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pApp, pAtom]
  | succ f ih =>
    obtain ⟨iE, iB, iP, iA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cx ts nx r h hsp
      rw [pExpr.eq_def] at h ⊢
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars) <;> (try simp only)
      · simp at h
      · obtain ⟨⟨v, tv, r1, nx1⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
        simp only at h
        split at h
        · rename_i s r2 heq
          obtain ⟨⟨b, tb, r3, nx3⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨b', tb', r3', nx3'⟩, hb', e1, e2⟩ := iE _ _ _ _ hb hsp
          refine ⟨(Nd.letE nx1 s.width v b', tb', r3', nx3'), ?_, e1, e2⟩
          rw [hv]; simp only [Option.bind_some, heq]; rw [hb']; rfl
        · simp at h
      · obtain ⟨⟨v, tv, r1, nx1⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
        simp only at h
        split at h
        · rename_i l rr r2 heq
          obtain ⟨⟨b, tb, r3, nx3⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨b', tb', r3', nx3'⟩, hb', e1, e2⟩ := iE _ _ _ _ hb hsp
          refine ⟨(Nd.letE nx1 (l.width + rr.width) v b', tb', r3', nx3'), ?_, e1, e2⟩
          rw [hv]; simp only [Option.bind_some, heq]; rw [hb']; rfl
        · simp at h
      · obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        simp only at h
        split at h
        · rename_i c r2 hu
          split at h
          · rename_i hc
            obtain ⟨⟨b, tb, r3, nx2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
            simp only at h
            split at h
            · rename_i r4 hu2
              obtain ⟨⟨tt, ttt, r5, nx3⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
              simp only at h
              split at h
              · rename_i r6
                obtain ⟨⟨el, te, r7, nx4⟩, hel, h⟩ := Option.bind_eq_some_iff.mp h
                obtain ⟨ty, hty, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨⟨t', tt', r5', nx3'⟩, ht', e5, R5⟩ := iE _ _ _ _ ht hsp.1
                simp only [Prod.mk.injEq] at e5; obtain ⟨rfl, rfl⟩ := e5
                obtain ⟨⟨e', te', r7', nx4'⟩, hel', e7, R7⟩ := iE _ _ _ _ hel hsp.2
                obtain ⟨z', hz', Rz⟩ := join_R R5 R7 hty
                refine ⟨(.ite (if c = 23 then 1 else 2) a b t' e', z', r7', nx4'), ?_, e7, Rz⟩
                rw [ha]; simp only [Option.bind_some, hu, hc, ite_true]
                rw [hb]; simp only [Option.bind_some, hu2]
                rw [ht']; simp only [Option.bind_some]
                rw [hel']; simp only [Option.bind_some, hz']; rfl
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · exact iB _ _ _ _ _ h hsp
    · intro cx m ts nx r h hsp
      rw [pBin.eq_def] at h ⊢
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars)
      · simp at h
      · try simp only at h ⊢
        obtain ⟨⟨a, ta, r1, nx1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        simp only at h
        have hsa := pLoop_sp _ _ _ _ _ _ _ _ _ h hsp
        obtain ⟨⟨a', ta', r1', nx1'⟩, ha', e1, R1⟩ := iP _ _ _ _ ha hsa
        simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        rw [ha']; simp only [Option.bind_some]
        split
        · rename_i t rr _
          split
          · rw [ha]; simp only [Option.bind_some]; exact ⟨_, h, rfl, Ty.R_refl _⟩
          · rename_i hop
            have hts : ∀ t' r'', (Tok.k t :: rr) = .k t' :: r'' → opInfo t' = none := by
              intro t' r'' he; cases he; simpa using hop
            have h2 := pLoop_noop_ex hts h a' ta'
            rw [pLoop_noop hts h] at hsp ⊢
            exact ⟨_, h2, rfl, R1⟩
        · rename_i hnk
          have h2 := pLoop_noop_ex (fun t' r'' he => absurd he (hnk t' r'' rfl)) h a' ta'
          rw [pLoop_noop (fun t' r'' he => absurd he (hnk t' r'' rfl)) h]
          exact ⟨_, h2, rfl, R1⟩
    · intro cx ts nx r h hsp
      rcases ts with _ | ⟨t, rs⟩
      · exact iA cx [] nx r (by simpa [pApp] using h) hsp |>.imp fun r' hr' => ⟨by simpa [pApp] using hr'.1, hr'.2⟩
      · cases t with
        | k t =>
          simp only [pApp] at h ⊢
          split at h
          · exact ⟨_, h, rfl, Ty.R_refl _⟩
          · exact iA _ _ _ _ h hsp
        | num v => simp only [pApp] at h ⊢; exact iA _ _ _ _ h hsp
        | id n =>
          simp only [pApp] at h ⊢
          split at h
          · exact iA _ _ _ _ h hsp
          · split at h
            · rename_i sn sps hs
              try simp only at h ⊢
              split at h
              · rename_i heq; simp only [heq, ite_true, Bool.false_eq_true, ite_false] at h ⊢
                split at h
                · rename_i fn r1
                  split at h
                  · rename_i x hf
                    obtain ⟨⟨as, r2, nx2⟩, hg, rfl⟩ := Option.map_eq_some_iff.mp h
                    cases hd : dropInp sps (List.map (fun x => x.fst) as) with
                    | nil => exfalso; apply hsp; simp [hd]
                    | cons c cs =>
                      refine ⟨(.cont (mkPairFlat (c :: cs)), .bot, r2, nx2), ?_, rfl, Or.inr (Or.inl rfl)⟩
                      simp only [hg, Option.bind_some, hd]
                  · simp at h
                · simp at h
              · rename_i heq; simp only [heq, Bool.false_eq_true, ite_false] at h ⊢
                exact ⟨_, h, rfl, Ty.R_refl _⟩
            · exact ⟨_, h, rfl, Ty.R_refl _⟩
    · intro cx ts nx r h hsp
      rw [pAtom.eq_def] at h ⊢
      split at h <;> (try simp only [Nat.succ.injEq] at *) <;> (try subst_vars) <;> (try simp only)
      all_goals first
        | (simp at h; done)
        | (exact ⟨_, h, rfl, Ty.R_refl _⟩)
        | skip
      obtain ⟨⟨e1, t1, r1, n1⟩, hx, hc⟩ := Option.bind_eq_some_iff.mp h
      simp only at hc
      have hc0 := hc
      split at hc
      · rename_i r2
        simp only [Option.some.injEq] at hc; subst hc
        obtain ⟨⟨e', t', r1', n1'⟩, hx', e5, R5⟩ := iE _ _ _ _ hx hsp
        simp only [Prod.mk.injEq] at e5; obtain ⟨rfl, rfl⟩ := e5
        refine ⟨(e', t', r2, n1'), ?_, rfl, R5⟩
        rw [hx']; simp only [Option.bind_some]
      · rename_i tl'
        obtain ⟨⟨e2, t2, r1b, nx1b⟩, hx2, hc2⟩ := Option.bind_eq_some_iff.mp hc
        rw [hx] at hx2; cases hx2
        simp only at hc2
        split at hc2
        · obtain ⟨⟨tl'', st, r3, nx3⟩, hT, rfl⟩ := Option.map_eq_some_iff.mp hc2
          obtain ⟨⟨e', t', r1', n1'⟩, hx', e5, R5⟩ := iE _ _ _ _ hx hsp
          simp only [Prod.mk.injEq] at e5; obtain ⟨rfl, rfl⟩ := e5
          refine ⟨_, ?_, rfl, Ty.R_refl _⟩
          rw [hx']; simp only [Option.bind_some]
          exact hc0
        · simp at hc2
      · simp at hc

end ParSpec
