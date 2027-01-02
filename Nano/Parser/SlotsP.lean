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

theorem bltNd_bnds (p : Nat) (as : List Nd) : bnds (bltNd p as) = bndsL as := by
  unfold bltNd; (repeat' split) <;> simp [bnds, bndsL]

theorem bndsL_append : ∀ xs ys : List Nd, bndsL (xs ++ ys) = bndsL xs ++ bndsL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [bndsL, bndsL_append xs ys]

theorem args_len {f cx ps ts nx as r nx'} (h : pArgs f cx ps ts nx = some (as, r, nx')) : as.length = ps.length :=
  ((nd_all (P := fun _ => True) (by constructor <;> intros <;> trivial) f).2.2.2.2.2.1 _ _ _ _ _ _ _ h).1

/-- `len'` has no argument node (its argument is the input) -/
theorem len_cl : NdCl (fun e => ∀ w, e = .prim 1 w → w = []) := by
  constructor
  case prim =>
    intro t pid ps rs xs hp hl _ w e
    cases e
    have hps : ps = [.inp] := by unfold primSig at hp; split at hp <;> simp_all
    subst hps
    match xs, hl with
    | [x], _ => rfl
  case nat =>
    intro op a b c h _ _ w e
    rcases natNd_cases h with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · injection e with e _; omega
    · cases e
  case blt => intro t pid ps rs xs _ _ _ _ w e; unfold bltNd at e; (repeat' split at e) <;> cases e
  case one => intro op a b _ w e; cases e
  case hid => intro a _ w e; unfold hide at e; repeat' split at e
              all_goals first | (cases e; done) | (simp at e; done) | skip
  all_goals intros; simp_all

/-- arguments read before and after the counter's name -/
theorem split_ch {j : Nat} {ps : List Ps} {a0 a : List (Nd × Ty)} {nx n0 n1 : Nat} (hl : a0.length = (ps.take j).length)
    (h0 : Ch nx (bndsL (dropInp (ps.take j) (a0.map (·.1)))) n0) (h1 : Ch n0 (bndsL (dropInp (ps.drop j) (a.map (·.1)))) n1) :
    Ch nx (bndsL (dropInp ps ((a0 ++ a).map (·.1)))) n1 := by
  rw [dropInp_split j hl, bndsL_append]; exact h0.app h1

/-- a counter's argument without binders can stand first -/
theorem ctr_bnds {j : Nat} {ps : List Ps} {as : List Nd} (hl : as.length = ps.length) (h : ∀ a l, fr j as = a :: l → bnds a = []) :
    bndsL (dropInp ps (fr j as)) = bndsL (dropInp (mv j ps) as) := by
  have hf : (fr j as).length = ps.length := by rw [fr_length, hl]
  conv => rhs; rw [← mv_fr j as]
  generalize fr j as = bs at h hf
  cases bs with
  | nil => cases ps with | nil => rfl | cons _ _ => simp at hf
  | cons a l =>
    cases ps with
    | nil => simp at hf
    | cons p ps =>
      have ha := h a l rfl
      have hf : l.length = ps.length := by simpa using hf
      have e : ∀ ps' l', bndsL (dropInp (p :: ps') (a :: l')) = bndsL (dropInp ps' l') := fun ps' l' => by
        cases p <;> simp [dropInp, bndsL, ha]
      have h1 : (l.take j).length = (ps.take j).length := by simp [hf]
      simp only [mv]
      rw [e, dropInp_append h1, bndsL_append, e, ← bndsL_append, ← dropInp_append h1, List.take_append_drop, List.take_append_drop]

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
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ _ na nb nt ne
    exact na.app (nb.app (nt.app ne))
  case B.op => intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na' nl; exact nl nx na'
  case B.one => intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl nx na
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl n0 na
    exact nl n0 (na.app nb)
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr hop hp hu hb hub hj hc hl nb nl n0 na
    refine nl n0 ?_
    have e : bnds c = bnds a ++ bnds b := by rcases natNd_cases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [bnds, bndsL]
    show Ch _ (bnds _) _
    rw [e]; exact na.app nb
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr _ _ _ _ _ nb nl n0 na
    refine nl n0 ?_
    have e : bnds (byteOp m k op a b) = bnds a ++ bnds b := by unfold byteOp; simp only; (repeat' split) <;> simp [bnds]
    show Ch _ (bnds _) _
    rw [e]; exact na.app nb
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty _ _ hm na
    have e : bnds e = bnds a := by
      unfold mark at hm; repeat' split at hm
      all_goals first | (cases hm; simp [hide, bnds, bndsL]; done) | cases hm
    show Ch _ (bnds _) _
    rw [e]; exact na
  case A.prim => intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng; exact ng ps
  case A.pte => intro cx tl r nx as r1 nx1 _ _ ng; exact ng [.sh .ls, .sh .any]
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 _ _ _ hg ng
    have h := ng (bltSig t)
    rw [NanoMain.dropInp_blt (by rw [List.length_map, args_len hg])] at h
    show Ch _ (bnds _) _
    rw [bltNd_bnds]; exact h
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ _ _ hg0 _ _ _ n0 n1
    show Ch nx (bnds (mkPairFlat _)) nx2
    rw [mkPairFlat_bnds]; exact split_ch (args_len hg0) (n0 _) (n1 _)
  case A.self =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ _ _ hg0 _ _ n0 n1; exact split_ch (args_len hg0) (n0 _) (n1 _)
  case C =>
    intro cx n r nx id d as r1 nx1 _ hg hc ng
    show Ch nx (bndsL (dropInp d.params (fr d.cj (as.map (·.1))))) nx1
    by_cases hj : d.cj = 0
    · rw [hj, fr_zero]; exact ng d.params
    · rw [ctr_bnds (by rw [List.length_map, args_len hg, mv_length]) ?_]; exact ng _
      intro a l e
      rw [fr_map] at e
      have hcc := hc
      cases hf : fr d.cj as with
      | nil => rw [hf] at e; cases e
      | cons x l' =>
        rw [hf] at e hcc
        obtain ⟨x, t⟩ := x
        cases e
        have hP : ∀ y ∈ as, ∀ w, y.1 = .prim 1 w → w = [] :=
          ((nd_all (P := fun e => ∀ w, e = .prim 1 w → w = []) len_cl f).2.2.2.2.2.1 _ _ _ _ _ _ _ hg).2
        have hx := hP (x, t) (fr_mem.1 (hf ▸ List.mem_cons_self))
        have hc0 : (d.cj == 0) = false := by simpa using hj
        simp only [cntOk, hc0, Bool.false_or] at hcc
        split at hcc
        · rename_i e; cases e; rfl
        · rename_i e; cases e; rfl
        · rename_i e; cases e; rw [hx _ rfl]; rfl
        · rename_i e; cases e; rfl
        · cases hcc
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
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 => exact (pExpr_ch hz).app (pExpr_ch hs)
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 => exact pExpr_ch hb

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
