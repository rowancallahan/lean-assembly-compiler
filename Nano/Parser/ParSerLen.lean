/- Nano/Parser/ParSerLen: the serialization of a parsed program is linear in its tokens (box D, item hXl):
`ser_len : ParsesProgram ts p → (serialize p).length ≤ 16 * ts.length + 1`.  Every expression node costs at most 16 words
per consumed token (3 before `UInt<k>`: a masked operator is 10 words for its one token, `toU32` 16); a def header +
terminator costs 8 words for at least 2 tokens.  Widths and slot numbers are NOT
bounded by the parser (nested pair lets double widths); only the word count is. -/
import Nano.Parser.ParInduct
namespace ParSerLen
open ParSpec

abbrev L (e : Nd) : Nat := e.ser.length

theorem serL_len_cons (n : Nd) (r : List Nd) : (serL (n :: r)).length = L n + (serL r).length := by
  simp [serL]

theorem serL_dropInp : ∀ (ps : List Ps) (xs : List Nd), (serL (dropInp ps xs)).length ≤ (serL xs).length
  | [], xs => by simp [dropInp, serL]
  | _ :: _, [] => by simp [dropInp, serL]
  | p :: ps, x :: xs => by
    have ih := serL_dropInp ps xs
    simp only [dropInp, List.zip_cons_cons, List.filterMap_cons] at ih ⊢
    cases p <;> simp only [serL, List.length_append] <;> omega

theorem L_mkPairFlat : ∀ cs : List Nd, L (mkPairFlat cs) ≤ 2 + (serL cs).length
  | [] => by simp [L, mkPairFlat, Nd.ser, serL]
  | [c] => by simp [mkPairFlat, serL]
  | c :: d :: r => by simp only [L, mkPairFlat, Nd.ser, List.length_cons]; omega

/-- the `UInt<k>` forms: a mask is 8 words, a shift amount 6, the `toU32` marker 8 -/
theorem L_binU (k op : Nat) (a b : Nd) : L (binU k op a b) ≤ L a + L b + 10 := by
  unfold binU; split <;> simp only [L, maskU, Nd.ser, List.length_cons, List.length_append, List.length_nil] <;> omega
theorem L_shiftU (k op : Nat) (a : Nd) (n : Nat) : L (shiftU k op a n) ≤ L a + 16 := by
  unfold shiftU; simp only; split <;>
    simp only [L, maskU, Nd.ser, List.length_cons, List.length_append, List.length_nil] <;> omega
theorem L_toU32 (a : Nd) : L (toU32Nd a) = L a + 16 := by
  simp only [L, toU32Nd, maskU, Nd.ser, serL, List.length_cons, List.length_append, List.length_nil]
theorem L_toU64 (a : Nd) : L (toU64Nd a) = L a + 4 := by
  simp only [L, toU64Nd, Nd.ser, List.length_cons, List.length_append, List.length_nil]

/-- G5's non-tail self-call `CALL k (LOCAL 0 1 :: dropInp ps xs)`: 6 header words for the 2 tokens `f n` -/
theorem g5_bound (ps : List Ps) (xs : List Nd) (b c : Nat) (h : (serL xs).length + 16 * b ≤ 16 * c) :
    ([] : List UInt64).length + 1 + 1 + 1 + (serL (dropInp ps xs)).length + 1 + 1 + 1 + 16 * b ≤ 16 * (c + 1 + 1) := by
  have := serL_dropInp ps xs; simp only [List.length_nil]; omega

/-- at most 16 words per consumed token, for every parse function (`pLoop`: on top of the left operand it was given;
`pCallDef`: 3 more, for the name token `pApp` consumed) -/
theorem len_all (f : Nat) :
    (HE (fun _ _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 16 * ts.length) f) ∧
    (HB (fun _ _ _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 16 * ts.length) f) ∧
    (HL (fun _ _ _ a _ ts _ e _ r _ => L e + 16 * r.length ≤ L a + 16 * ts.length) f) ∧
    (HA (fun _ _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 16 * ts.length) f) ∧
    (HC (fun _ _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 3 + 16 * ts.length) f) ∧
    (HG (fun _ _ _ ts _ as r _ => (serL (as.map (·.1))).length + 16 * r.length ≤ 16 * ts.length) f) ∧
    (HT (fun _ _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 16 * ts.length) f) ∧
    (HU (fun _ _ ts _ e _ r _ => L e + 16 * r.length ≤ 16 * ts.length) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  -- by default: the clause returns a sub-result as it is (fall-throughs), or builds a node of constant size from
  -- the tokens it consumed
  all_goals first
    | (intros; first | assumption | (rename_i n h; exact n h))
    | (intros; simp only [L, Nd.ser, serL, List.length_cons, List.length_nil]; omega)
    | skip
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ nw nb
    simp only [L, Nd.ser, List.length_cons, List.length_append] at nw nb ⊢; omega
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ nw nb
    simp only [L, Nd.ser, List.length_cons, List.length_append] at nw nb ⊢; omega
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ na nb nt ne
    simp only [L, Nd.ser, List.length_cons, List.length_append] at na nb nt ne ⊢; omega
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na nl; omega
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; omega
  case L.shift =>
    intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl
    simp only [L, Nd.ser, List.length_cons, List.length_append, List.length_nil] at nl ⊢; omega
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl
    simp only [L, Nd.ser, List.length_cons, List.length_append] at nl nb ⊢; omega
  case L.binLU =>
    intro cx minp a ta t r nx op p b k r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl
    have := L_binU k.bits op a b; simp only [L, List.length_cons] at this nl nb ⊢; omega
  case L.shiftU =>
    intro cx minp a k t n r' nx op p e ty rr nxr _ _ _ _ nl
    have := L_shiftU k.bits op a n; simp only [L, List.length_cons] at this nl ⊢; omega
  case L.binU =>
    intro cx minp a k t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl
    have := L_binU k.bits op a b; simp only [L, List.length_cons] at this nl nb ⊢; omega
  case A.to32 =>
    intro cx tl n r nx a ta r1 nx1 _ _ _ _ _ na; have := L_toU32 a; simp only [List.length_cons] at *; omega
  case A.to64 =>
    intro cx tl n r nx a ta r1 nx1 _ _ _ _ _ na; have := L_toU64 a; simp only [List.length_cons] at *; omega
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng
    have := serL_dropInp ps (as.map (·.1))
    simp only [L, Nd.ser, List.length_cons] at *; omega
  case A.cont =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    have := L_mkPairFlat (dropInp sps (as.map (·.1))); have := serL_dropInp sps (as.map (·.1))
    simp only [L, Nd.ser, List.length_cons] at *; omega
  case A.self =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ ng
    simp only [L, Nd.ser, serL_len_cons, List.length_cons] at *
    exact g5_bound _ _ _ _ ng
  case A.call =>
    intro cx tl n r nx e ty r' nx' _ _ _ nc; simp only [List.length_cons] at *; omega
  case C =>
    intro cx n r nx id d as r1 nx1 _ _ ng
    have := serL_dropInp d.params (as.map (·.1))
    simp only [L, Nd.ser, List.length_cons]; omega
  case G.nil =>
    intro cx ts nx; simp [serL]
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng
    simp only [List.map_cons, serL_len_cons] at ng ⊢; omega
  case T.paren =>
    intro cx tl r nx e t r2 nx1 _ n1; simp only [List.length_cons] at *; omega
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ n0 n1 n3
    simp only [L, Nd.ser, serL, List.length_cons, List.length_append, List.length_nil] at *; omega
  case U.last =>
    intro cx r nx e t r2 nx1 s _ _ n1; simp only [List.length_cons] at *; omega
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2
    simp only [L, Nd.ser, serL, List.length_cons, List.length_append, List.length_nil] at *; omega

theorem pExpr_len {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) :
    L e + 16 * r.length ≤ 16 * ts.length :=
  (len_all f).1 _ _ _ _ _ _ _ _ h

/-! ## headers consume tokens -/
theorem pTy_le : ∀ f, (∀ ts t r, pTyAtom f ts = some (t, r) → r.length < ts.length) ∧
    (∀ ts t r, pTy f ts = some (t, r) → r.length < ts.length)
  | 0 => ⟨fun _ _ _ h => by simp [pTyAtom] at h, fun _ _ _ h => by simp [pTy] at h⟩
  | f + 1 => by
    have ih := pTy_le f
    refine ⟨fun ts t r h => ?_, fun ts t r h => ?_⟩
    · unfold pTyAtom at h
      split at h
      all_goals (try (simp only [Nat.succ.injEq] at *; subst_vars))
      all_goals first
        | (cases h; simp only [List.length_cons]; omega)
        | (obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
           have := ih.2 _ _ _ h1
           simp only at h; split at h
           · cases h; simp only [List.length_cons] at *; omega
           · cases h)
        | (split at h <;> cases h; simp only [List.length_cons]; omega)
        | cases h
    · unfold pTy at h
      obtain ⟨⟨a, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have h1' := ih.1 _ _ _ h1
      simp only at h; split at h
      · obtain ⟨⟨b, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        have := ih.2 _ _ _ h2
        cases h; simp only [List.length_cons] at *; omega
      · cases h; omega

theorem pArrows_le : ∀ f ts l r, pArrows f ts = some (l, r) → r.length < ts.length
  | 0, _, _, _, h => by simp [pArrows] at h
  | f + 1, ts, l, r, h => by
    unfold pArrows at h
    obtain ⟨⟨t, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have := (pTy_le f).2 _ _ _ h1
    simp only at h; split at h
    · obtain ⟨⟨l2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      have := pArrows_le f _ _ _ h2; simp only [List.length_cons] at *; omega
    · cases h; omega

theorem ids_le : ∀ ts ns r, pBinders.ids ts = some (ns, r) → r.length ≤ ts.length
  | [], _, _, h => by simp [pBinders.ids] at h; obtain ⟨-, rfl⟩ := h; simp
  | .id a :: ts, ns, r, h => by
    simp only [pBinders.ids] at h
    obtain ⟨⟨l, r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    have := ids_le _ _ _ h1; simp only [List.length_cons] at *; omega
  | .k _ :: ts, ns, r, h => by simp only [pBinders.ids, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | .num _ :: ts, ns, r, h => by simp only [pBinders.ids, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp

theorem pBinders_le : ∀ f b ts g r, pBinders f b ts = some (g, r) → r.length ≤ ts.length
  | 0, _, _, _, _, h => by simp [pBinders] at h
  | f + 1, b, ts, g, r, h => by
    unfold pBinders at h
    split at h
    all_goals (try (simp only [Nat.succ.injEq] at *; subst_vars))
    · cases h
    · obtain ⟨⟨ns, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have e1 := ids_le _ _ _ h1
      simp only at h; split at h
      · obtain ⟨⟨t, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
        have e3 := (pTy_le _).2 _ _ _ h3
        simp only at h; split at h
        · obtain ⟨⟨g', r5⟩, h5, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
          have := pBinders_le _ _ _ _ _ h5; simp only [List.length_cons] at *; omega
        · obtain ⟨⟨g', r5⟩, h5, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
          have := pBinders_le _ _ _ _ _ h5; simp only [List.length_cons] at *; omega
        · cases h
      · cases h
    · cases h; omega

theorem armPat_le (n : Nat) : ∀ ts l r, armPat n ts = some (l, r) → r.length ≤ ts.length
  | .k 19 :: r, l, r', h => by simp only [armPat, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | .k 15 :: .id a :: r, l, r', h => by
    simp only [armPat] at h
    obtain ⟨⟨l', r''⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    have := armPat_le n _ _ _ h1; simp only [List.length_cons] at *; omega
  | [], _, _, h => by simp [armPat] at h
  | .k 15 :: [], _, _, h => by simp [armPat] at h
  | .k 15 :: .k _ :: _, _, _, h => by simp [armPat] at h
  | .k 15 :: .num _ :: _, _, _, h => by simp [armPat] at h
  | .k (t + 20) :: _, _, _, h => by simp [armPat] at h
  | .k 16 :: _, _, _, h => by simp [armPat] at h
  | .k 17 :: _, _, _, h => by simp [armPat] at h
  | .k 18 :: _, _, _, h => by simp [armPat] at h
  | .k 0 :: _, _, _, h => by simp [armPat] at h
  | .k 1 :: _, _, _, h => by simp [armPat] at h
  | .k 2 :: _, _, _, h => by simp [armPat] at h
  | .k 3 :: _, _, _, h => by simp [armPat] at h
  | .k 4 :: _, _, _, h => by simp [armPat] at h
  | .k 5 :: _, _, _, h => by simp [armPat] at h
  | .k 6 :: _, _, _, h => by simp [armPat] at h
  | .k 7 :: _, _, _, h => by simp [armPat] at h
  | .k 8 :: _, _, _, h => by simp [armPat] at h
  | .k 9 :: _, _, _, h => by simp [armPat] at h
  | .k 10 :: _, _, _, h => by simp [armPat] at h
  | .k 11 :: _, _, _, h => by simp [armPat] at h
  | .k 12 :: _, _, _, h => by simp [armPat] at h
  | .k 13 :: _, _, _, h => by simp [armPat] at h
  | .k 14 :: _, _, _, h => by simp [armPat] at h
  | .num _ :: _, _, _, h => by simp [armPat] at h
  | .id _ :: _, _, _, h => by simp [armPat] at h

/-! ## defs and programs -/
theorem pDef_len {fuel defs ts di da r} (h : pDef fuel defs ts = some (di, da, r)) :
    da.ser.length + 16 * r.length ≤ 16 * ts.length := by
  unfold pDef at h
  split at h
  · split at h
    · cases h
    · split at h
      · -- fuel loop
        obtain ⟨⟨tys, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        have e1 := pArrows_le _ _ _ _ h1
        simp only at h
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            split at h
            · obtain ⟨⟨zn, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
              have e3 := armPat_le _ _ _ _ h3
              split at h
              · cases h
              · obtain ⟨envZ, -, h⟩ := Option.bind_eq_some_iff.1 h
                obtain ⟨⟨z, tz, r4, nx1⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
                have e4 := pExpr_len h4
                simp only at h
                split at h
                · cases h
                · split at h
                  · obtain ⟨⟨sn, r6⟩, h6, h⟩ := Option.bind_eq_some_iff.1 h
                    have e6 := armPat_le _ _ _ _ h6
                    split at h
                    · cases h
                    · obtain ⟨envS, -, h⟩ := Option.bind_eq_some_iff.1 h
                      obtain ⟨⟨sb, ts', r7, nx2⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
                      have e7 := pExpr_len h7
                      simp only at h
                      split at h
                      · split at h
                        · cases h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
                        simp only [DefA.ser, L, Nd.ser, List.length_append, List.length_cons, List.length_nil] at *
                        omega
                      · cases h
                  · cases h
            · cases h
        · cases h
      · -- plain def
        obtain ⟨⟨groups, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        have e1 := pBinders_le _ _ _ _ _ h1
        simp only at h
        split at h
        · obtain ⟨⟨resT, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
          have e3 := (pTy_le _).2 _ _ _ h3
          simp only at h
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              obtain ⟨⟨b, tb, r5, nx⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
              have e5 := pExpr_len h5
              simp only at h
              split at h
              · cases h
              · split at h
                · cases h
                simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
                simp only [DefA.ser, L, List.length_append, List.length_cons, List.length_nil] at *
                omega
          · cases h
        · cases h
  · cases h

theorem pDefs_len (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → (as.flatMap DefA.ser).length ≤ 16 * ts.length
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, ts, ds, as, h => by
    unfold pDefs at h
    split at h
    · cases h
    · cases h; simp
    · rename_i f0 heq _
      obtain rfl : f = f0 := by omega
      obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      have := pDef_len hd
      have := pDefs_len fuel f _ _ _ _ hr
      simp only [List.flatMap_cons, List.length_append]; omega

theorem idn_le : ∀ l n r, idn l = some (n, r) → r.length < l.length
  | 0 :: r, n, r', h => by simp only [idn, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | 1 :: b :: r, n, r', h => by
    simp only [idn] at h
    obtain ⟨⟨n', r''⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    have := idn_le _ _ _ h1; simp only [List.length_cons]; omega
  | [], _, _, h => by simp [idn] at h
  | [1], _, _, h => by simp [idn] at h
  | (k + 2) :: _, _, _, h => by simp [idn] at h

theorem detokA_len : ∀ f l acc toks, detokA f l acc = some toks → toks.length ≤ acc.length + l.length
  | _, [], acc, toks, h => by simp only [detokA, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, _, _, h => by simp [detokA] at h
  | f + 1, t :: r, acc, toks, h => by
    simp only [detokA] at h
    split at h
    · split at h
      · have := detokA_len f _ _ _ h; simp only [List.length_drop, List.length_cons] at *; omega
      · cases h
    · split at h
      · obtain ⟨⟨n, r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        have := idn_le _ _ _ h1
        have := detokA_len f _ _ _ h; simp only [List.length_cons] at *; omega
      · split at h
        · have := detokA_len f _ _ _ h; simp only [List.length_cons] at *; omega
        · cases h

theorem tokens_len {ts : List UInt64} {toks : List Tok} (h : tokens ts = some toks) : toks.length ≤ ts.length := by
  have := detokA_len _ _ _ _ h; simpa using this

/-- **the serialization is linear in the token stream** -/
theorem ser_len {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) : (serialize p).length ≤ 16 * ts.length + 1 := by
  unfold ParsesProgram refParse at h
  obtain ⟨toks, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  have e1 := tokens_len ht
  have e2 := pDefs_len _ _ _ _ _ _ hd
  simp only at h
  split at h
  · split at h
    · cases h; simp only [serialize, List.length_cons]; omega
    · cases h
  · cases h

/-- E's `hXl` -/
theorem ser_lt {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) (hts : ts.length < 2 ^ 24) :
    (serialize p).length < 2 ^ 31 := by
  have := ser_len h; omega

end ParSerLen
