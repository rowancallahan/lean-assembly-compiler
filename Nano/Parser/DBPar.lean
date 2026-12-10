/- Opus box E: parsed bodies have Gen's prim operand counts (`PAr`), by induction over the parser functions. -/
import Nano.Codegen.DBNode
import Nano.Parser.ParInduct
namespace Templates
open ParSpec

def QE (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pExpr f cx tl ts nx = some (e, ty, r, nx') → PAr e
def QB (f : Nat) : Prop := ∀ cx tl minp ts nx e ty r nx', pBin f cx tl minp ts nx = some (e, ty, r, nx') → PAr e
def QL (f : Nat) : Prop := ∀ cx minp a ta ts nx e ty r nx', PAr a → pLoop f cx minp a ta ts nx = some (e, ty, r, nx') → PAr e
def QA (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pApp f cx tl ts nx = some (e, ty, r, nx') → PAr e
def QC (f : Nat) : Prop := ∀ cx n ts nx e ty r nx', pCallDef f cx n ts nx = some (e, ty, r, nx') → PAr e
def QG (f : Nat) : Prop := ∀ cx ps ts nx as r nx', pArgs f cx ps ts nx = some (as, r, nx') →
  as.length = ps.length ∧ ∀ a ∈ as, PAr a.1
def QT (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pAtom f cx tl ts nx = some (e, ty, r, nx') → PAr e
def QU (f : Nat) : Prop := ∀ cx ts nx e sh r nx', pTup f cx ts nx = some (e, sh, r, nx') → PAr e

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
    cases p <;> simp [List.filterMap_cons, List.filter_cons, ih]

theorem dropInp_mem : ∀ (ps : List Ps) (xs : List Nd) x, x ∈ dropInp ps xs → x ∈ xs := by
  intro ps xs x h
  unfold dropInp at h
  obtain ⟨⟨p, a⟩, hm, he⟩ := List.mem_filterMap.1 h
  have := (List.of_mem_zip hm).2
  cases p <;> simp at he <;> subst he <;> exact this

theorem primSig_nI {t pid ps rs} (h : primSig t = some (pid, ps, rs)) : nI ps = (C.g33 pid.toUInt64).toNat := by
  unfold primSig at h; split at h <;> cases h <;> decide

theorem mkPairFlat_par (cs : List Nd) (h : ∀ x ∈ cs, PAr x) : PAr (mkPairFlat cs) := by
  match cs with
  | [c] => exact h c (by simp)
  | [] => simp [mkPairFlat, PAr, PArL]
  | a :: b :: l => simp only [mkPairFlat, PAr]; exact (parL_iff _).2 h

theorem qE_step (f : Nat) (hB : QB f) (hE : QE f) : QE (f + 1) := by
  refine pExpr_step { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ } hB hE
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ nw nb; exact ⟨nw, nb⟩
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ nw nb; exact ⟨nw, nb⟩
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ na nb nt ne
    exact ⟨na, nb, nt, ne⟩
  · intro cx tl ts nx e ty r nx' _ nb; exact nb

/-- `QL` takes `PAr a` before the parse equation; the principle's motives take it after -/
abbrev QLM : MotL := fun _ _ a _ _ _ e _ _ _ => PAr a → PAr e
theorem ql_iff (f : Nat) : QL f ↔ HL QLM f :=
  ⟨fun h _ _ _ _ _ _ _ _ _ _ hp ha => h _ _ _ _ _ _ _ _ _ _ ha hp, fun h _ _ _ _ _ _ _ _ _ _ ha hp => h _ _ _ _ _ _ _ _ _ _ hp ha⟩

theorem qB_step (f : Nat) (hA : QA f) (hL : QL f) : QB (f + 1) := by
  refine pBin_step { op := ?_, one := ?_ } hA ((ql_iff f).1 hL)
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na nl; exact nl na
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl na

theorem qL_step (f : Nat) (hB : QB f) (hL : QL f) : QL (f + 1) := by
  refine (ql_iff (f + 1)).2 (pLoop_step { ret := ?_, shift := ?_, bin := ?_ } hB ((ql_iff f).1 hL))
  · intro cx minp a ta ts nx ha; exact ha
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl ha
    exact nl (by simp only [PAr]; exact ⟨ha, trivial⟩)
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl ha
    exact nl (by simp only [PAr]; exact ⟨ha, nb⟩)

theorem qC_step (f : Nat) (hG : QG f) : QC (f + 1) := by
  refine pCallDef_step { call := ?_ } hG
  intro cx n r nx id d as r1 nx1 _ _ ng
  exact (parL_iff _).2 fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact ng.2 y hy

theorem qG_step (f : Nat) (hT : QT f) (hG : QG f) : QG (f + 1) := by
  refine pArgs_step { nil := ?_, cons := ?_ } hT hG
  · intro cx ts nx; exact ⟨rfl, by simp⟩
  · intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng
    refine ⟨by simp [ng.1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact na
    · exact ng.2 x hx

theorem qA_step (f : Nat) (hT : QT f) (hG : QG f) (hC : QC f) : QA (f + 1) := by
  refine pApp_step { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ } hT hG hC
  · intro cx tl t r nx pid ps rs as r1 nx1 hp _ ng
    refine ⟨?_, (parL_iff _).2 fun x hx => ?_⟩
    · rw [dropInp_len _ _ (by simpa using ng.1), primSig_nI hp]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact ng.2 y hy
  · intro cx tl ts nx e ty r nx' _ nt; exact nt
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    exact mkPairFlat_par _ fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact ng.2 y hy
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ ng
    refine ⟨trivial, (parL_iff _).2 fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem _ _ _ hx); exact ng.2 y hy
  · intro cx tl n r nx e ty r' nx' _ _ nc; exact nc

theorem qT_step (f : Nat) (hE : QE f) (hU : QU f) : QT (f + 1) := by
  refine pAtom_step { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ } hE hU
  · intros; trivial
  · intros; exact ⟨rfl, trivial⟩
  · intros; exact ⟨rfl, trivial⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro cx tl r nx e t r2 nx1 _ n1; exact n1
  · intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3; exact ⟨n1, n3, trivial⟩

theorem qU_step (f : Nat) (hE : QE f) (hU : QU f) : QU (f + 1) := by
  refine pTup_step { last := ?_, more := ?_ } hE hU
  · intro cx r nx e t r2 nx1 s _ _ n1; exact n1
  · intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2; exact ⟨n1, n2, trivial⟩

theorem q_all : ∀ f, QE f ∧ QB f ∧ QL f ∧ QA f ∧ QC f ∧ QG f ∧ QT f ∧ QU f := fun f =>
  have h := p_fuel qE_step (fun f hA hL => qB_step f hA ((ql_iff f).2 hL))
    (fun f hB hL => (ql_iff (f + 1)).1 (qL_step f hB ((ql_iff f).2 hL))) qA_step qC_step qG_step qT_step qU_step f
  ⟨h.1, h.2.1, (ql_iff f).2 h.2.2.1, h.2.2.2⟩

theorem pDef_par (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : PAr da.body ∧ da.kind ≤ 1 ∧ da.id = defs.length := by
  obtain ⟨hE, -⟩ := q_all fuel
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
