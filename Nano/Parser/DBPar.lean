/- Opus box E: parsed bodies have Gen's prim operand counts (`PAr`), by induction over the parser functions. -/
import Nano.Codegen.DBNode
import Nano.Parser.ParInduct
namespace Templates
open ParSpec

theorem parL_iff : ∀ l : List Nd, PArL l ↔ ∀ x ∈ l, PAr x
  | [] => by simp [PArL]
  | c :: l => by simp [PArL, parL_iff l]

/-- the operands Gen reads: the non-input parameters -/
def nI (ps : List Ps) : Nat := (ps.filter fun p => match p with | .inp => false | _ => true).length

theorem dropInp_len : ∀ (ps : List Ps) (xs : List Nd), xs.length = ps.length → (dropInp ps xs).length = nI ps
  | [], [], _ => rfl
  | p :: ps, x :: xs, h => by
    have ih := dropInp_len ps xs (by simpa using h)
    unfold dropInp nI at *
    cases p <;> simp [ih]

theorem primSig_nI {t pid ps rs} (h : primSig t = some (pid, ps, rs)) : nI ps = (C.g33 pid.toUInt64).toNat := by
  unfold primSig at h; split at h <;> cases h <;> decide

theorem par_cl : NdCl PAr where
  const _ := trivial
  loc _ _ := trivial
  bin _ _ _ na nb := ⟨na, nb⟩
  ite _ _ _ _ _ na nb nt ne := ⟨na, nb, nt, ne⟩
  letE _ _ _ _ nw nb := ⟨nw, nb⟩
  pair _ h := (parL_iff _).2 h
  call _ _ h := (parL_iff _).2 h
  prim _ _ ps _ xs hp hl h :=
    ⟨by rw [dropInp_len ps xs hl, primSig_nI hp], (parL_iff _).2 (fun x hx => h x (dropInp_mem ps xs x hx))⟩
  nil := ⟨rfl, trivial⟩
  cont _ h := h

theorem pDef_par (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : PAr da.body ∧ da.kind ≤ 1 ∧ da.id = defs.length := by
  have hE := (nd_all par_cl fuel).1
  unfold pDef at h
  split at h
  · split at h
    · cases h
    · split at h
      · obtain ⟨⟨tys, r1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · split at h
          · cases h
          split at h
          · cases h
          · split at h
            · obtain ⟨⟨zn, r3⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · obtain ⟨envZ, hZ, h⟩ := Option.bind_eq_some_iff.1 h
                obtain ⟨⟨z, tz, r4, nx1⟩, hpz, h⟩ := Option.bind_eq_some_iff.1 h
                simp only at h
                split at h
                · cases h
                · split at h
                  · obtain ⟨⟨sn, r6⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
                    simp only at h
                    split at h
                    · cases h
                    · obtain ⟨envS, hS, h⟩ := Option.bind_eq_some_iff.1 h
                      obtain ⟨⟨sb, ts', r7, nx2⟩, hps, h⟩ := Option.bind_eq_some_iff.1 h
                      simp only at h
                      split at h
                      · split at h
                        · cases h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl, rfl⟩ := h
                        exact ⟨⟨hE _ _ _ _ _ _ _ _ hpz, hE _ _ _ _ _ _ _ _ hps⟩, Nat.le_refl 1, rfl⟩
                      · cases h
                  · cases h
            · cases h
        · cases h
      · obtain ⟨⟨groups, r1⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · obtain ⟨⟨resT, r3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h
          split at h
          · split at h
            · cases h
            split at h
            · cases h
            · obtain ⟨⟨b, tb, r5, nx⟩, hpe, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · split at h
                · cases h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨hE _ _ _ _ _ _ _ _ hpe, Nat.zero_le 1, rfl⟩
          · cases h
        · cases h
  · cases h

theorem pDefs_par (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ (i : Nat) (d : DefA), as[i]? = some d → PAr d.body ∧ d.kind ≤ 1 ∧ d.id = defs.length + i
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, h => by
    simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    intro i d hi
    cases i with
    | zero => simp at hi; subst hi; simpa using pDef_par fuel defs _ di _ r hd
    | succ i =>
      have := pDefs_par fuel f (defs ++ [di]) r ds' as' hr i d (by simpa using hi)
      simp at this; refine ⟨this.1, this.2.1, by omega⟩

theorem parsed_par {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) :
    ∀ (i : Nat) (d : DefA), p[i]? = some d → PAr d.body ∧ d.kind ≤ 1 ∧ d.id = i := by
  unfold ParsesProgram refParse at h
  obtain ⟨toks, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · cases h
      intro i d hi
      simpa using pDefs_par _ _ _ _ _ _ hd i d hi
    · cases h
  · cases h

end Templates
