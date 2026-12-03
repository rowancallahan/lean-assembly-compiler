import Nano.SelfHost.SrcLink.SrcLink
import Nano.Expr.ExprSpec

/-! DEPFREE front-end certificate: `lexAll` composes over newline-terminated chunks, so the kernel can lex nk's
57 KB source chunk by chunk (one `decide` of the whole `lexAll` runs out of memory). Each chunk is checked with fuel
equal to its own length (`decide` shows that fuel suffices), and the fuels add up to at most `src.length + 1`. -/

namespace ExprLeanNK
open ParSpec LexSpec SrcLink ExprSpec

theorem lexAcc_mono : ∀ (f k : Nat) (l : List UInt8) (a o : List UInt64), lexAcc f l a = some o →
    lexAcc (f + k) l a = some o
  | _, _, [], a, o, h => by simpa [lexAcc] using h
  | 0, _, _ :: _, _, _, h => by simp [lexAcc] at h
  | f + 1, k, c :: r, a, o, h => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    simp only [lexAcc] at h ⊢
    obtain ⟨⟨e, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hs]; exact lexAcc_mono f k r' _ o h

theorem lexAcc_acc : ∀ (f : Nat) (l : List UInt8) (a b o : List UInt64), lexAcc f l a = some o →
    lexAcc f l (a ++ b) = some (b.reverse ++ o)
  | _, [], a, b, o, h => by simp only [lexAcc, Option.some.injEq] at h ⊢; subst h; simp
  | 0, _ :: _, _, _, _, h => by simp [lexAcc] at h
  | f + 1, c :: r, a, b, o, h => by
    simp only [lexAcc] at h ⊢
    obtain ⟨⟨e, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hs]; simp only [Option.bind_some]
    rw [← List.append_assoc]; exact lexAcc_acc f r' _ b o h

/-- **one newline-terminated chunk, then the rest** -/
theorem lexAcc_app : ∀ (f g : Nat) (l m : List UInt8) (a o o2 : List UInt64), lexAcc f l a = some o →
    (l = [] ∨ l.getLast? = some 10) → lexAcc g m o.reverse = some o2 → lexAcc (f + g) (l ++ m) a = some o2
  | f, g, [], m, a, o, o2, h, _, h2 => by
    simp only [lexAcc, Option.some.injEq] at h; subst h
    simp only [List.reverse_reverse, List.nil_append] at h2 ⊢
    rw [Nat.add_comm]; exact lexAcc_mono g f m a o2 h2
  | 0, _, _ :: _, _, _, _, _, h, _, _ => by simp [lexAcc] at h
  | f + 1, g, c :: r, m, a, o, o2, h, hl, h2 => by
    rcases hl with hl | hl
    · cases hl
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [lexAcc] at h
    obtain ⟨⟨e, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hs', hr'⟩ := step_app (m := m) hl hs
    simp only [List.cons_append] at hs' ⊢
    simp only [lexAcc, hs', Option.bind_some]
    exact lexAcc_app f g r' m _ o o2 h hr' h2

/-- the chaining step the generated certificate uses: chunk `x` (newline-terminated, lexed to `w` with fuel `f`)
in front of a rest `X` (lexed to `W` with fuel `F`) -/
theorem lex_cons {f F : Nat} {x X : List UInt8} {w W : List UInt64} (h1 : lexAll f x = some w)
    (hx : x.getLast? = some 10) (h2 : lexAll F X = some W) : lexAll (f + F) (x ++ X) = some (w ++ W) := by
  unfold lexAll at *
  have h2' := lexAcc_acc F X [] w.reverse W h2
  simp only [List.nil_append, List.reverse_reverse] at h2'
  exact lexAcc_app f F x X [] w (w ++ W) h1 (.inr hx) h2'

theorem lex_fuel {f F : Nat} {x : List UInt8} {w : List UInt64} (h : lexAll f x = some w) (hf : f ≤ F) :
    lexAll F x = some w := by
  unfold lexAll at *
  have := lexAcc_mono f (F - f) x [] w h
  rwa [show f + (F - f) = F by omega] at this

/-- **`emitXs` from its stages**, over variables. The certificate applies it to the kernel-checked stage theorems:
unfolding `emitXs` on the concrete 57 KB source makes the elaborator's reduction run the lexer (out of memory),
so no tactic touches the concrete data. -/
theorem emitXs_of {src : List UInt8} {ws ts : List UInt64} {toks : List Tok} {ds : List DefI} {as : List DefA}
    {o : List (String × X × X)}
    (h1 : lexAll (src.length + 1) src = some ws) (h2 : DsSpec.ds ws = some ts) (h3 : tokens ts = some toks)
    (h4 : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as))
    (h5 : ds.getLast?.map isMain = some true)
    (h6 : NumSpec.numOkP as = true)
    (h7 : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) = some o)
    (h8 : ((o.map (·.1)).eraseDups.length ≠ (o.map (·.1)).length ∨ (o.map (·.1)).any reserved = true) = False)
    (h9 : namesB o = true)
    (h10 : ((ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls)) = true)
    (h11 : o.all (fun e => ddAllB e.2.2) = true) : emitXs src = .ok o := by
  unfold emitXs
  simp only [h1, h2, h3, h4]
  simp only [h6, h7, h8, h9, h10, h11]
  cases hd : ds.getLast? with
  | none => rw [hd] at h5; cases h5
  | some d =>
    rw [hd] at h5; simp only [Option.map_some, Option.some.injEq] at h5
    simp [h5]; rfl

end ExprLeanNK
