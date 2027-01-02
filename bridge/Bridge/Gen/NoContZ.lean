import Bridge.Gen.NoFuel
import Nano.Expr.Correct
import Bridge.Gen.XshProg
import Nano.Parser.SelfOKP
import Nano.Parser.ParInduct

namespace Bridge.Gen.NoContZ
open ExprSpec ParSpec Bridge.Gen.NoFuel

mutual
def ncN : Nd → Bool
  | .const _ | .loc _ _ => true
  | .bin _ a b => ncN a && ncN b
  | .ite _ a b t e => ncN a && ncN b && ncN t && ncN e
  | .letE _ _ v b => ncN v && ncN b
  | .pair cs => ncNL cs
  | .call _ as => ncNL as
  | .prim _ as => ncNL as
  | .loop z s => ncN z && ncN s
  | .cont _ => false
def ncNL : List Nd → Bool
  | [] => true
  | a :: as => ncN a && ncNL as
end

theorem ncNL_all : ∀ l : List Nd, ncNL l = true ↔ ∀ a ∈ l, ncN a = true
  | [] => by simp [ncNL]
  | a :: as => by simp [ncNL, ncNL_all as]

theorem ncN_dropInp (ps : List Ps) (as : List Nd) (h : ∀ a ∈ as, ncN a = true) :
    ncNL (dropInp ps as) = true := by
  rw [ncNL_all]
  intro a ha
  simp only [dropInp, List.mem_filterMap] at ha
  obtain ⟨⟨p, b⟩, hm, hb⟩ := ha
  have := h b (List.of_mem_zip hm).2
  cases p <;> simp at hb <;> subst hb <;> exact this

theorem pAll (f : Nat) :
    (∀ cx tl ts nx r, cx.self = none → pExpr f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx tl m ts nx r, cx.self = none → pBin f cx tl m ts nx = some r → ncN r.1 = true) ∧
    (∀ cx m a ta ts nx r, cx.self = none → ncN a = true → pLoop f cx m a ta ts nx = some r → ncN r.1 = true) ∧
    (∀ cx tl ts nx r, cx.self = none → pApp f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx n ts nx r, cx.self = none → pCallDef f cx n ts nx = some r → ncN r.1 = true) ∧
    (∀ cx ps ts nx r, cx.self = none → pArgs f cx ps ts nx = some r → ∀ p ∈ r.1, ncN p.1 = true) ∧
    (∀ cx tl ts nx r, cx.self = none → pAtom f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx ts nx r, cx.self = none → pTup f cx ts nx = some r → ncN r.1 = true) := by
  suffices h :
      (HE (fun _ cx _ _ _ e _ _ _ => cx.self = none → ncN e = true) f) ∧
      (HB (fun _ cx _ _ _ _ e _ _ _ => cx.self = none → ncN e = true) f) ∧
      (HL (fun _ cx _ a _ _ _ e _ _ _ => cx.self = none → ncN a = true → ncN e = true) f) ∧
      (HA (fun _ cx _ _ _ e _ _ _ => cx.self = none → ncN e = true) f) ∧
      (HC (fun _ cx _ _ _ e _ _ _ => cx.self = none → ncN e = true) f) ∧
      (HG (fun _ cx _ _ _ as _ _ => cx.self = none → ∀ p ∈ as, ncN p.1 = true) f) ∧
      (HT (fun _ cx _ _ _ e _ _ _ => cx.self = none → ncN e = true) f) ∧
      (HU (fun _ cx _ _ e _ _ _ => cx.self = none → ncN e = true) f) from
    ⟨fun _ _ _ _ _ hs hp => h.1 _ _ _ _ _ _ _ _ hp hs, fun _ _ _ _ _ _ hs hp => h.2.1 _ _ _ _ _ _ _ _ _ hp hs,
      fun _ _ _ _ _ _ _ hs ha hp => h.2.2.1 _ _ _ _ _ _ _ _ _ _ hp hs ha,
      fun _ _ _ _ _ hs hp => h.2.2.2.1 _ _ _ _ _ _ _ _ hp hs, fun _ _ _ _ _ hs hp => h.2.2.2.2.1 _ _ _ _ _ _ _ _ hp hs,
      fun _ _ _ _ _ hs hp => h.2.2.2.2.2.1 _ _ _ _ _ _ _ hp hs,
      fun _ _ _ _ _ hs hp => h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hp hs,
      fun _ _ _ _ hs hp => h.2.2.2.2.2.2.2 _ _ _ _ _ _ _ hp hs⟩
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  -- by default: the clause returns a sub-result as it is (fall-throughs, parentheses), so its motive is the goal;
  -- or it builds a leaf (no sub-node, so no `.cont`)
  all_goals first
    | (intros; first | assumption | (rename_i n h; exact n h))
    | (intros; simp [ncN, ncNL]; done)
    | skip
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ _ nw nb hs; simp [ncN, nw hs, nb hs]
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ _ nw nb hs; simp [ncN, nw hs, nb hs]
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ _ na nb nt ne hs
    simp [ncN, na hs, nb hs, nt hs, ne hs]
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na' nl hs; exact nl hs (na' hs)
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl hs; exact nl hs (na hs)
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ nb nl hs ha
    exact nl hs (by simp [ncN, ha, nb hs])
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr _ _ _ _ _ _ hc _ nb nl hs ha
    exact nl hs (by rcases natNd_cases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [ncN, ncNL, ha, nb hs])
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr _ _ _ _ _ nb nl hs ha
    exact nl hs (by unfold byteOp; (repeat' split) <;> simp [ncN, ncNL, ha, nb hs])
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty _ _ hm na hs
    unfold ParSpec.mark at hm; (repeat' split at hm) <;> first | (cases hm; done) | (cases hm; simp [ncN, ncNL, ParSpec.hide, na hs])
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng hs
    simp only [ncN]; apply ncN_dropInp; simpa using ng hs
  case A.pte =>
    intro cx tl r nx as r1 nx1 _ _ ng hs
    simp only [ncN]; apply ncN_dropInp; simpa using ng hs
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ht hg ng hs
    refine blt_of (P := fun e => ncN e = true) (fun _ h => by simpa [ncN, ncNL] using h) (fun _ _ ha hb => by simp [ncN, ha, hb]) rfl
      (fun _ _ _ _ _ _ _ h => ncN_dropInp _ _ h) hp ht (by simp [pArgs_len hg]) (by simpa using ng hs)
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ _ _ _ _ _ hs; rw [hself] at hs; cases hs
  case A.self =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ _ _ _ _ hs; rw [hself] at hs; cases hs
  case C =>
    intro cx n r nx id d as r1 nx1 _ _ _ ng hs
    simp only [ncN]; apply ncN_dropInp
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (fr_mem.1 ha)
    exact ng hs p hp
  case G.nil =>
    intro cx ts nx _ p hp; cases hp
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng hs q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact na hs
    · exact ng hs q hq
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3 hs; simp [ncN, ncNL, n1 hs, n3 hs]
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2 hs; simp [ncN, ncNL, n1 hs, n2 hs]

theorem pDef_loop (fuel : Nat) (defs : List DefI) (ts : List Tok) {di : DefI} {da : DefA} {r : List Tok}
    (h : pDef fuel defs ts = some (di, da, r)) : ∀ z s, da.body = .loop z s → ncN z = true := by
  intro z s hb
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd
  case loop => rename_i hz _ _ _ _ _ _ _ _ _; cases hb; exact (pAll fuel).1 _ _ _ _ _ rfl hz
  case plain =>
    have h1 := (pAll fuel).1 _ _ _ _ _ rfl ‹pExpr _ _ _ _ _ = some _›
    simp only at hb; subst hb
    simp only [ncN, Bool.and_eq_true] at h1; exact h1.1

/-! ## the zero clause does not read slot 0: its names are the states, from slot 1 on -/
mutual
def no0 : Nd → Bool
  | .const _ => true
  | .loc s _ => s != 0
  | .bin _ a b => no0 a && no0 b
  | .ite _ a b t e => no0 a && no0 b && no0 t && no0 e
  | .letE _ _ v b => no0 v && no0 b
  | .pair cs => no0L cs
  | .call _ as => no0L as
  | .prim _ as => no0L as
  | .loop z s => no0 z && no0 s
  | .cont e => no0 e
def no0L : List Nd → Bool
  | [] => true
  | a :: as => no0 a && no0L as
end

theorem no0L_all : ∀ l : List Nd, no0L l = true ↔ ∀ a ∈ l, no0 a = true
  | [] => by simp [no0L]
  | a :: as => by simp [no0L, no0L_all as]

theorem no0_args {ps : List Ps} {as : List (Nd × Ty)} (h : ∀ x ∈ as, no0 x.1 = true) : no0L (dropInp ps (as.map (·.1))) = true := by
  rw [no0L_all]; intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (dropInp_mem ps _ a ha); exact h y hy

/-- the names of an arm without self-calls, all at slots from 1 on -/
def Pos (cx : ParSpec.Cx) (nx : Nat) : Prop := cx.self = none ∧ 0 < nx ∧ ∀ n s p, findEnv cx.env n = some (s, p) → 0 < s

theorem Pos.mono {cx nx nx'} (h : Pos cx nx) (hle : nx ≤ nx') : Pos cx nx' := ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem Pos.push {cx nx nx'} (h : Pos cx nx) (x : List Nat) (p : Ps) (hle : nx ≤ nx') : Pos { cx with env := (x, nx, p) :: cx.env } nx' := by
  refine ⟨h.1, by have := h.2.1; omega, fun n s q hn => ?_⟩
  simp only [findEnv, List.find?_cons] at hn
  split at hn
  · cases hn; exact h.2.1
  · exact h.2.2 n s q hn

theorem no0_all (f : Nat) :
    (HE (fun _ cx _ _ nx e _ _ _ => Pos cx nx → no0 e = true) f) ∧ (HB (fun _ cx _ _ _ nx e _ _ _ => Pos cx nx → no0 e = true) f) ∧
    (HL (fun _ cx _ a _ _ nx e _ _ _ => Pos cx nx → no0 a = true → no0 e = true) f) ∧
    (HA (fun _ cx _ _ nx e _ _ _ => Pos cx nx → no0 e = true) f) ∧ (HC (fun _ cx _ _ nx e _ _ _ => Pos cx nx → no0 e = true) f) ∧
    (HG (fun _ cx _ _ nx as _ _ => Pos cx nx → ∀ x ∈ as, no0 x.1 = true) f) ∧
    (HT (fun _ cx _ _ nx e _ _ _ => Pos cx nx → no0 e = true) f) ∧ (HU (fun _ cx _ nx e _ _ _ => Pos cx nx → no0 e = true) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  all_goals first
    | (intros; first | assumption | (rename_i n h; exact n h))
    | (intros; simp [no0, no0L]; done)
    | skip
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw _ _ _ nw nb hs
    simp [no0, nw hs, nb ((hs.mono (mE hw)).push x _ (Nat.le_add_right _ _))]
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw _ _ _ nw nb hs
    simp [no0, nw hs, nb (((hs.mono (mE hw)).push x _ (Nat.le_add_right _ l.width)).push y _ (Nat.le_add_right _ _))]
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha _ _ hb _ _ ht _ _ na nb nt ne hs
    have h1 := hs.mono (mB ha); have h2 := h1.mono (mB hb); have h3 := h2.mono (mE ht)
    simp [no0, na hs, nb h1, nt h2, ne h3]
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ ha' _ _ na' nl hs; exact nl (hs.mono (mA ha')) (na' hs)
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr ha _ _ na nl hs; exact nl (hs.mono (mA ha)) (na hs)
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ hb _ _ nb nl hs ha
    exact nl (hs.mono (mB hb)) (by simp [no0, ha, nb hs])
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr _ _ _ hb _ _ hc _ nb nl hs ha
    exact nl (hs.mono (mB hb)) (by rcases natNd_cases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [no0, no0L, ha, nb hs])
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr _ _ _ hb _ nb nl hs ha
    exact nl (hs.mono (mB hb)) (by unfold byteOp; (repeat' split) <;> simp [no0, no0L, ha, nb hs])
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty _ _ hm na hs
    unfold ParSpec.mark at hm; (repeat' split at hm) <;> first | (cases hm; done) | (cases hm; simp [no0, no0L, ParSpec.hide, na hs])
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng hs; simp only [no0]; exact no0_args (ng hs)
  case A.pte =>
    intro cx tl r nx as r1 nx1 _ _ ng hs; simp only [no0]; exact no0_args (ng hs)
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ht hg ng hs
    refine blt_of (P := fun e => no0 e = true) (fun _ h => by simpa [no0, no0L] using h) (fun _ _ ha hb => by simp [no0, ha, hb]) rfl
      (fun _ _ _ _ _ _ _ h => (no0L_all _).2 fun a ha => h a (dropInp_mem _ _ a ha)) hp ht (by simp [pArgs_len hg]) (by simpa using ng hs)
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ _ _ _ _ _ hs; exact absurd (hself.symm.trans hs.1) nofun
  case A.self =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ _ _ _ _ hs; exact absurd (hself.symm.trans hs.1) nofun
  case C =>
    intro cx n r nx id d as r1 nx1 _ _ _ ng hs
    rw [fr_map]; simp only [no0]; exact no0_args (fun x hx => ng hs x (fr_mem.1 hx))
  case G.nil => intro cx ts nx _ p hp; cases hp
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 ha _ _ na ng hs q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact na hs
    · exact ng (hs.mono (mT ha)) q hq
  case T.var => intro cx tl n r nx slot s hn hs; have := hs.2.2 _ _ _ hn; simp [no0]; omega
  case T.inp => intro cx tl n r nx slot hn hs; have := hs.2.2 _ _ _ hn; simp [no0]; omega
  case T.ctr => intro cx tl n r nx slot hn hs; have := hs.2.2 _ _ _ hn; simp [no0]; omega
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ he1 _ _ _ n1 n3 hs; simp [no0, no0L, n1 hs, n3 (hs.mono (mE he1))]
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 he _ _ n1 n2 hs; simp [no0, no0L, n1 hs, n2 (hs.mono (mE he))]

theorem pDef_no0 (fuel : Nat) (defs : List DefI) (ts : List Tok) {di : DefI} {da : DefA} {r : List Tok}
    (h : pDef fuel defs ts = some (di, da, r)) : ∀ z s, da.body = .loop z s → no0 z = true := by
  intro z s hb
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd
  case loop hnpw _ _ _ heZ hz _ _ _ _ _ _ _ _ _ =>
    cases hb
    refine (no0_all fuel).1 _ _ _ _ _ _ _ _ hz ⟨rfl, by omega, fun n s p hn => ?_⟩
    obtain ⟨i, _, _, e1⟩ := NanoMain.mkEnv_lay _ _ _ _ heZ _ (List.mem_reverse.1 (NanoMain.findEnv_mem hn))
    have e2 : s = 1 + _ := e1; omega
  case plain => exact absurd hb ((pExpr_sm ‹pExpr _ _ _ _ _ = some _›).2.2 z s)

theorem pDefs_loop (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) {ds : List DefI} {as : List DefA},
    pDefs fuel f defs ts = some (ds, as) → ∀ da ∈ as, ∀ z s, da.body = .loop z s → ncN z = true ∧ no0 z = true
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | _ + 1, defs, [], ds, as, h => by simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    rcases h1 : pDef fuel defs (t :: ts) with _ | ⟨di, da, r⟩ <;> rw [h1] at h <;> simp only [Option.bind] at h
    · cases h
    rcases h2 : pDefs fuel f (defs ++ [di]) r with _ | ⟨ds', as'⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    intro da' hda'
    rcases List.mem_cons.1 hda' with rfl | hm
    · exact fun z s hb => ⟨pDef_loop fuel defs _ h1 z s hb, pDef_no0 fuel defs _ h1 z s hb⟩
    · exact pDefs_loop fuel f _ _ h2 da' hm

mutual
theorem noCont_erase : ∀ b : Na, noCont b = ncN b.erase
  | .const _ => rfl
  | .loc _ _ => rfl
  | .nil _ => rfl
  | .bin _ a b => by simp [noCont, Na.erase, ncN, noCont_erase a, noCont_erase b]
  | .nat _ a b => by simp only [noCont, Na.erase]; split <;> simp [ncN, ncNL, noCont_erase a, noCont_erase b]
  | .ite _ a b t e => by simp [noCont, Na.erase, ncN, noCont_erase a, noCont_erase b, noCont_erase t, noCont_erase e]
  | .letE _ _ _ v b => by simp [noCont, Na.erase, ncN, noCont_erase v, noCont_erase b]
  | .pair cs => by simp [noCont, Na.erase, ncN, noContL_erase cs]
  | .call _ as => by simp [noCont, Na.erase, ncN, noContL_erase as]
  | .prim _ as => by simp [noCont, Na.erase, ncN, noContL_erase as]
  | .blt _ as => by simp only [noCont, Na.erase, bltNd, noContL_erase as]; (repeat' split) <;> simp [ncN, ncNL]
  | .con b e => by cases b <;> simp [noCont, Na.erase, hide, ncN, ncNL, noCont_erase e]
  | .loop z s => by simp [noCont, Na.erase, ncN, noCont_erase z, noCont_erase s]
  | .cont _ => rfl
theorem noContL_erase : ∀ bs : List Na, noContL bs = ncNL (Na.eraseL bs)
  | [] => rfl
  | b :: bs => by simp [noContL, Na.eraseL, ncNL, noCont_erase b, noContL_erase bs]
end

/-- the annotated body of a loop-form def has a CONTINUE-free zero arm -/
theorem noCont_of_erase {b : Na} {da : DefA}
    (hb : b.erase = da.body) (hd : ∀ z s, da.body = .loop z s → ncN z = true) :
    ∀ z' s' : Na, b = .loop z' s' → noCont z' = true := by
  intro z' s' h
  subst h
  have := hd z'.erase s'.erase hb.symm
  rw [noCont_erase]; exact this

/- the zero arm's guard `ncs`: no CONTINUE, and every call goes to an earlier def (`callsLt`, the parser's `SelfOK`),
whose name differs from the loop's (distinct def names), and no read of slot 0 (`no0`) -/
mutual
theorem ncs_of {cx : ExprSpec.Cx} {k : Nat}
    (hnm : ∀ i d, i < k → cx.defs[i]? = some d → nameS d.name ≠ cx.self.1) :
    ∀ b : Na, noCont b = true → NanoMain.callsLt k b.erase = true → no0 b.erase = true → ncs cx b = true
  | .const _, _, _, _ => by simp [ncs]
  | .loc _ _, _, _, h0 => by simpa [ncs, Na.erase, no0] using h0
  | .nil _, _, _, _ => by simp [ncs]
  | .bin _ a b, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0, Bool.and_eq_true] at h h' h0
    simp [ncs, ncs_of hnm a h.1 h'.1 h0.1, ncs_of hnm b h.2 h'.2 h0.2]
  | .nat _ a b, h, h', h0 => by
    have h' : NanoMain.callsLt k a.erase = true ∧ NanoMain.callsLt k b.erase = true := by
      simp only [Na.erase] at h'; split at h' <;> simpa [NanoMain.callsLt, NanoMain.callsLtL] using h'
    have h0 : no0 a.erase = true ∧ no0 b.erase = true := by
      simp only [Na.erase] at h0; split at h0 <;> simpa [no0, no0L] using h0
    simp only [noCont, Bool.and_eq_true] at h
    simp [ncs, ncs_of hnm a h.1 h'.1 h0.1, ncs_of hnm b h.2 h'.2 h0.2]
  | .ite _ a b t e, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0, Bool.and_eq_true] at h h' h0
    simp [ncs, ncs_of hnm a h.1.1.1 h'.1.1.1 h0.1.1.1, ncs_of hnm b h.1.1.2 h'.1.1.2 h0.1.1.2, ncs_of hnm t h.1.2 h'.1.2 h0.1.2,
      ncs_of hnm e h.2 h'.2 h0.2]
  | .letE _ _ _ v b, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0, Bool.and_eq_true] at h h' h0
    simp [ncs, ncs_of hnm v h.1 h'.1 h0.1, ncs_of hnm b h.2 h'.2 h0.2]
  | .pair cs, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0] at h h' h0
    simpa [ncs] using ncsL_of hnm cs h h' h0
  | .call i as, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0, Bool.and_eq_true, decide_eq_true_eq] at h h' h0
    simp only [ncs, Bool.and_eq_true]
    refine ⟨?_, ncsL_of hnm as h h'.2 h0⟩
    unfold ncalls
    rcases hd : cx.defs[i]? with _ | d
    · rfl
    · simpa using hnm i d h'.1 hd
  | .prim _ as, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0] at h h' h0
    simpa [ncs] using ncsL_of hnm as h h' h0
  | .blt p as, h, h', h0 => by
    simp only [noCont, Na.erase] at h h' h0
    have e1 : NanoMain.callsLt k (bltNd p (Na.eraseL as)) = NanoMain.callsLtL k (Na.eraseL as) := by
      unfold bltNd; (repeat' split) <;> simp [NanoMain.callsLt, NanoMain.callsLtL]
    have e2 : no0 (bltNd p (Na.eraseL as)) = no0L (Na.eraseL as) := by unfold bltNd; (repeat' split) <;> simp [no0, no0L]
    simpa [ncs] using ncsL_of hnm as h (e1 ▸ h') (e2 ▸ h0)
  | .con b e, h, h', h0 => by
    simp only [noCont] at h
    have h1 : NanoMain.callsLt k e.erase = true := by cases b <;> simpa [Na.erase, hide, NanoMain.callsLt, NanoMain.callsLtL] using h'
    have h2 : no0 e.erase = true := by cases b <;> simpa [Na.erase, hide, no0, no0L] using h0
    simpa [ncs] using ncs_of hnm e h h1 h2
  | .loop z s, h, h', h0 => by
    simp only [noCont, Na.erase, NanoMain.callsLt, no0, Bool.and_eq_true] at h h' h0
    simp [ncs, ncs_of hnm z h.1 h'.1 h0.1, ncs_of hnm s h.2 h'.2 h0.2]
  | .cont _, h, _, _ => by simp [noCont] at h
theorem ncsL_of {cx : ExprSpec.Cx} {k : Nat}
    (hnm : ∀ i d, i < k → cx.defs[i]? = some d → nameS d.name ≠ cx.self.1) :
    ∀ bs : List Na, noContL bs = true → NanoMain.callsLtL k (Na.eraseL bs) = true → no0L (Na.eraseL bs) = true → ncsL cx bs = true
  | [], _, _, _ => by simp [ncsL]
  | a :: as, h, h', h0 => by
    simp only [noContL, Na.eraseL, NanoMain.callsLtL, no0L, Bool.and_eq_true] at h h' h0
    simp [ncsL, ncs_of hnm a h.1 h'.1 h0.1, ncsL_of hnm as h.2 h'.2 h0.2]
end

theorem emitAll_noContZ {ds : List DefI} : ∀ {i : Nat} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAll ds i as st = some o →
    (∀ da ∈ as, ∀ z s, da.body = .loop z s → ncN z = true) →
    ∀ j, j < as.length → ∃ di ty v b, ds[i + j]? = some di ∧
      o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds di b = some (ty, v) ∧
      (∃ da, as[j]? = some da ∧ b.erase = da.body) ∧
      ∀ z s : Na, b = .loop z s → noCont z = true
  | _, [], ([], []), o, h, _ => by simp [emitAll] at h; subst h; simp
  | _, [], (_ :: _, _), o, h, _ => by simp [emitAll] at h
  | _, [], ([], _ :: _), o, h, _ => by simp [emitAll] at h
  | i, da :: as, st, o, h, hd => by
    simp only [emitAll] at h
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases h1 : annot da.body st with _ | ⟨b, st1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : ds[i]? with _ | di <;> rw [h2] at h <;> simp only at h
    · cases h
    rcases h3 : emitDef ds di b with _ | ⟨t, v⟩ <;> rw [h3] at h <;> simp only at h
    · cases h
    rcases h4 : emitAll ds (i + 1) as st1 with _ | rest <;> rw [h4] at h <;> simp at h
    subst h
    intro j hj
    cases j with
    | zero =>
      exact ⟨di, t, v, b, by simpa using h2, rfl, h3, ⟨da, by simp, ExprSpec.annot_erase _ _ _ _ h1⟩,
        noCont_of_erase (ExprSpec.annot_erase _ _ _ _ h1) (hd da (List.mem_cons_self ..))⟩
    | succ j =>
      obtain ⟨di', ty', v', b', e1, e2, e3, ⟨da', e5, e6⟩, e4⟩ :=
        emitAll_noContZ h4 (fun da' hm => hd da' (List.mem_cons_of_mem _ hm)) j (by simpa using hj)
      exact ⟨di', ty', v', b', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2, e3,
        ⟨da', by simpa using e5, e6⟩, e4⟩

/-- the top-level table: def `j`'s annotated body is a `D` line of `emitDef`; when it is a loop, its zero arm has no
CONTINUE and no self-call (`ncs` in the def's own `Cx`) -/
theorem emitAll_ncs {toks : List Tok} {ds ds0 : List DefI} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}
    (hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds0, as))
    (he' : emitAll ds 0 as st = some o) (hnd : (o.map (·.1)).Nodup) :
    ∀ j, j < as.length → ∃ di ty v b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
      emitDef ds di b = some (ty, v) ∧ ∀ z s : Na, b = .loop z s → noCont z = true ∧
        ncs (ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)) z = true := by
  intro j hjl
  obtain ⟨hl, hsp⟩ := Bridge.Gen.XshProg.emitAll_spec he'
  obtain ⟨di, ty', v', b, e1, e2, e3, ⟨da, hda, hera⟩, e4⟩ :=
    emitAll_noContZ he' (fun da hm z s hb => (pDefs_loop _ _ _ _ hpd da hm z s hb).1) j hjl
  simp only [Nat.zero_add] at e1
  refine ⟨di, ty', v', b, e1, e2, e3, fun z s hb => ?_⟩
  have hz := e4 z s hb
  subst hb
  have h0 : no0 z.erase = true := (pDefs_loop _ _ _ _ hpd da (List.mem_of_getElem? hda) z.erase s.erase hera.symm).2
  have hso := ParSpec.pDefs_selfOK _ _ _ _ _ _ hpd j da hda
  simp only [List.length_nil, Nat.zero_add] at hso
  have hlt : NanoMain.callsLt j z.erase = true := by
    simp only [Na.erase] at hera
    unfold NanoMain.SelfOK at hso
    rw [← hera] at hso
    simp only [Bool.and_eq_true] at hso
    exact hso.1
  have hnm : ∀ i d, i < j → ds[i]? = some d → nameS d.name ≠ nameS di.name := by
    intro i d hi hd
    have hil : i < as.length := by omega
    obtain ⟨d', ty2, v2, b2, f1, f2, f3⟩ := hsp i hil
    simp only [Nat.zero_add] at f1
    rw [hd] at f1; cases f1
    exact XshProg.getElem?_name_ne hnd hi f2 e2
  exact ⟨hz, ncs_of (cx := ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj
      (di.params.head? == some Ps.fuel)) (k := j) hnm z hz hlt h0⟩

end Bridge.Gen.NoContZ
