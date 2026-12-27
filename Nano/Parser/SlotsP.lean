/- Nano/Parser/SlotsP: **every variable has its own slots**: in a parsed def each `let` binds slots above the parameters' and above those of
every earlier `let` (`refParse_slots`).  The number rule (`NumSpec.ty`) relies on it: it keeps one list of Nat slots per def. -/
import Nano.Parser.SelfOKP
namespace ParSpec

mutual
/-- the binders of an expression in the order they are bound: (first slot, number of slots) -/
def bnds : Nd → List (Nat × Nat)
  | .const _ | .loc _ _ => []
  | .bin _ a b => bnds a ++ bnds b
  | .ite _ a b t e => bnds a ++ (bnds b ++ (bnds t ++ bnds e))
  | .letE s w v b => bnds v ++ (s, w) :: bnds b
  | .pair cs | .call _ cs | .prim _ cs => bndsL cs
  | .loop z s => bnds z ++ bnds s
  | .cont e => bnds e
def bndsL : List Nd → List (Nat × Nat)
  | [] => []
  | c :: cs => bnds c ++ bndsL cs
end

/-- the binders `l` take slots from `a` on, below `b`, each above the one before -/
def Ch : Nat → List (Nat × Nat) → Nat → Prop
  | a, [], b => a ≤ b
  | a, (s, w) :: l, b => a ≤ s ∧ Ch (s + w) l b

theorem Ch.le : ∀ {l a b}, Ch a l b → a ≤ b
  | [], _, _, h => h
  | (s, w) :: _, _, _, h => by have := Ch.le h.2; have := h.1; omega
theorem Ch.app : ∀ {l m a b c}, Ch a l b → Ch b m c → Ch a (l ++ m) c
  | [], [], _, _, _, h, h' => Nat.le_trans h h'
  | [], (_, _) :: _, _, _, _, h, h' => ⟨Nat.le_trans h h'.1, h'.2⟩
  | (_, _) :: _, _, _, _, _, h, h' => ⟨h.1, h.2.app h'⟩
theorem Ch.lo {l a a' b} (h : Ch a l b) (ha : a' ≤ a) : Ch a' l b := Ch.app (l := []) ha h

/-- one binder is above every earlier one -/
theorem Ch.pw : ∀ {l a b}, Ch a l b → (∀ p ∈ l, a ≤ p.1) ∧ l.Pairwise fun p q => p.1 + p.2 ≤ q.1
  | [], _, _, _ => by simp
  | (s, w) :: l, a, b, h => by
    obtain ⟨h1, h2⟩ := h.2.pw
    refine ⟨?_, List.pairwise_cons.2 ⟨h1, h2⟩⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · have := h1 p hp; have := h.1; omega

/-- a node bound between `nx` and `nx'` -/
abbrev B1 (nx : Nat) (e : Nd) (nx' : Nat) : Prop := Ch nx (bnds e) nx'

theorem dropInp_ch {nx nx' : Nat} {a : Nd} {n1 : Nat} {xs : List Nd} (ha : B1 nx a n1) (h : ∀ ps, Ch n1 (bndsL (dropInp ps xs)) nx') :
    ∀ ps, Ch nx (bndsL (dropInp ps (a :: xs))) nx'
  | [] => (h []).lo ha.le
  | p :: ps => by
    have e : dropInp (p :: ps) (a :: xs) = (match p with | .inp => [] | _ => [a]) ++ dropInp ps xs := by
      unfold dropInp; cases p <;> simp
    rw [e]
    cases p with
    | inp => exact (h ps).lo ha.le
    | _ => exact ha.app (h ps)

theorem mkPairFlat_bnds (cs : List Nd) : bnds (mkPairFlat cs) = bndsL cs := by
  match cs with
  | [c] => simp [mkPairFlat, bndsL]
  | [] => simp [mkPairFlat, bnds]
  | _ :: _ :: _ => simp [mkPairFlat, bnds]

theorem ch_all (f : Nat) :
    (HE (fun _ _ _ _ nx e _ _ nx' => B1 nx e nx') f) ∧ (HB (fun _ _ _ _ _ nx e _ _ nx' => B1 nx e nx') f) ∧
    (HL (fun _ _ _ a _ _ nx e _ _ nx' => ∀ n0, B1 n0 a nx → B1 n0 e nx') f) ∧
    (HA (fun _ _ _ _ nx e _ _ nx' => B1 nx e nx') f) ∧ (HC (fun _ _ _ _ nx e _ _ nx' => B1 nx e nx') f) ∧
    (HG (fun _ _ _ _ nx as _ nx' => ∀ ps, Ch nx (bndsL (dropInp ps (as.map (·.1)))) nx') f) ∧
    (HT (fun _ _ _ _ nx e _ _ nx' => B1 nx e nx') f) ∧ (HU (fun _ _ _ nx e _ _ nx' => B1 nx e nx') f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  all_goals first
    | (intros; first | assumption | (rename_i n h; exact n h))
    | (intros; exact Nat.le_refl _)
    | skip
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ _ nw nb
    exact Ch.app nw (m := (nx1, s.width) :: _) ⟨Nat.le_refl _, nb⟩
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ _ nw nb
    exact Ch.app nw (m := (nx1, l.width + rr.width) :: _) ⟨Nat.le_refl _, by rw [← Nat.add_assoc]; exact nb⟩
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ na nb nt ne
    exact na.app (nb.app (nt.app ne))
  case B.op => intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na' nl; exact nl nx na'
  case B.one => intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl nx na
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl n0 na
    exact nl n0 (na.app nb)
  case A.prim => intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng; exact ng ps
  case A.cont =>
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    show Ch nx (bnds (mkPairFlat _)) nx2
    rw [mkPairFlat_bnds]; exact ng sps
  case A.self => intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ ng; exact ng sps
  case C => intro cx n r nx id d as r1 nx1 _ _ ng; exact ng d.params
  case G.nil => intro cx ts nx ps; cases ps <;> exact Nat.le_refl _
  case G.cons => intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng; exact dropInp_ch na ng
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3
    exact n1.app (n3.app (m := []) (Nat.le_refl _))
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2
    exact n1.app (n2.app (m := []) (Nat.le_refl _))

theorem pExpr_ch {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : B1 nx e nx' :=
  (ch_all f).1 _ _ _ _ _ _ _ _ h

/-- a def's binders: the parameters, then its `let`s in order -/
def DefA.bnds (d : DefA) : List (Nat × Nat) := (0, d.npw) :: ParSpec.bnds d.body

theorem pDef_ch (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : Ch da.npw (ParSpec.bnds da.body) da.nslots := by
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
                        obtain ⟨-, rfl, -⟩ := h
                        exact (pExpr_ch hpz).app (pExpr_ch hps)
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
          · rcases hbs : bindSlots 0 false groups with ⟨env, ps, npw⟩
            simp only [hbs] at h
            split at h
            · cases h
            · obtain ⟨⟨b, tb, r5, nx⟩, hpe, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · split at h
                · cases h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                exact pExpr_ch hpe
          · cases h
        · cases h
  · cases h

theorem pDefs_ch (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ d ∈ as, Ch d.npw (ParSpec.bnds d.body) d.nslots
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, ts, ds, as, h => by
    unfold pDefs at h
    split at h
    · cases h
    · cases h; intro d hd; simp at hd
    · rename_i f0 heq _
      obtain rfl : f = f0 := by omega
      obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      intro d hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact pDef_ch fuel _ _ di _ r hd
      · exact pDefs_ch fuel f _ _ _ _ hr d hi

/-- **every variable has its own slots**: in a parsed program each binder's slots lie above those of every earlier binder of its def -/
theorem refParse_slots {ts : List UInt64} {p : List DefA} (h : refParse ts = some p) :
    ∀ d ∈ p, d.bnds.Pairwise fun a b => a.1 + a.2 ≤ b.1 := by
  unfold refParse at h
  obtain ⟨toks, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · cases h; intro d hi
      have := (pDefs_ch _ _ _ _ _ _ hd d hi).pw
      exact List.pairwise_cons.2 ⟨fun b hb => by simpa using this.1 b hb, this.2⟩
    · cases h
  · cases h

end ParSpec
