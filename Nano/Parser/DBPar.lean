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
  nat op a b c h na nb := by
    have k := natNd_cases h; clear h
    rcases k with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨?_, (parL_iff _).2 (by simpa using ⟨na, nb⟩)⟩
      rcases h with rfl | rfl | rfl
      · exact (by decide : 2 = (C.g33 (11 : Nat).toUInt64).toNat)
      · exact (by decide : 2 = (C.g33 (12 : Nat).toUInt64).toNat)
      · exact (by decide : 2 = (C.g33 (13 : Nat).toUInt64).toNat)
    · exact (parL_iff _).2 (by intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨na, nb⟩)
  ite _ _ _ _ _ na nb nt ne := ⟨na, nb, nt, ne⟩
  letE _ _ _ _ nw nb := ⟨nw, nb⟩
  pair _ _ h := (parL_iff _).2 h
  call _ _ h := (parL_iff _).2 h
  prim _ _ ps _ xs hp hl h :=
    ⟨by rw [dropInp_len ps xs hl, primSig_nI hp], (parL_iff _).2 (fun x hx => h x (dropInp_mem ps xs x hx))⟩
  blt _ _ _ _ _ hp ht hl h := blt_of (fun _ he => (parL_iff _).2 (by simpa using he)) (fun _ _ na nb => ⟨na, nb⟩) trivial
    (fun _ _ ps _ xs hp hl h => ⟨by rw [dropInp_len ps xs hl, primSig_nI hp], (parL_iff _).2 (fun x hx => h x (dropInp_mem ps xs x hx))⟩) hp ht hl h
  hid _ h := ⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩
  one _ _ _ h := ⟨h, trivial⟩
  nil := ⟨rfl, trivial⟩
  cont _ h := h

theorem pDef_par (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : PAr da.body ∧ da.kind ≤ 2 ∧ da.id = defs.length := by
  have hE := (nd_all par_cl fuel).1
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 =>
    exact ⟨⟨hE _ _ _ _ _ _ _ _ hz, hE _ _ _ _ _ _ _ _ hs⟩, Nat.le_succ 1, rfl⟩
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 =>
    exact ⟨hE _ _ _ _ _ _ _ _ hb, kindOf_le name, rfl⟩

theorem pDefs_par (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ (i : Nat) (d : DefA), as[i]? = some d → PAr d.body ∧ d.kind ≤ 2 ∧ d.id = defs.length + i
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
    ∀ (i : Nat) (d : DefA), p[i]? = some d → PAr d.body ∧ d.kind ≤ 2 ∧ d.id = i := by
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
