/- Nano/Parser/ParRunExprMain: the expression refinement, assembled from per-family lemmas (box B). -/
import Nano.Parser.ParRunExprInv
namespace ParRun
open ParSpec

/-- a primary (`prim md`, not at `if` / `let` unless md = 2) ↔ `pApp f cx (md == 1)` -/
def PrimSpec (n : Nat) : Prop := ∀ md ks st fin cx, StarN n (.prim md :: ks, st) ([], fin) → CxRel st cx → CxNN st →
  (md = 2 ∨ ((∀ r, st.toks ≠ .k 32 :: r) ∧ (∀ r, st.toks ≠ .k 2 :: r))) →
  ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 2 ≤ f → Gd md v st'.toks →
        pApp f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

theorem bin_of {n : Nat} (hP : ∀ n' < n, PrimSpec n') (hL : ∀ n' < n, LoopSpec n') : BinSpec n := by
  classical
  intro m ks st fin cx h hc hnn
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  simp only [List.cons_append, List.nil_append] at h1
  obtain ⟨a, st1, n1, hn1, hp1, hlt1, h2, hna, hspa⟩ := hP n (by omega) 2 _ _ fin cx h1 hc hnn (Or.inl rfl)
  let ta : Ty := if hva : VT (rows st) a then Classical.choose (hspa hva) else .bot
  have hta : VT (rows st1) a → TyRel a ta ∧ PT a := fun hva => by
    have hr : rows st1 = rows st := by simp [rows, hp1.defs, hp1.cur]
    rw [hr] at hva
    simp only [ta, dite_eq_left hva]; exact ⟨(Classical.choose_spec (hspa hva)).1, (Classical.choose_spec (hspa hva)).2.1⟩
  obtain ⟨v, st', n', hn', hp, hsub, hrun, hstop, hnv, hstay, hspec⟩ :=
    hL n1 (by omega) m ks st1 fin cx a st.vals ta h2 hp1.vals (CxRel.transport hc hp1.binds hp1.defs hp1.cur hp1.arm)
      (CxNN.transport hnn hp1.binds hp1.defs hp1.cur) hna hta
  have hr : rows st1 = rows st := by simp [rows, hp1.defs, hp1.cur]
  refine ⟨v, st', n', by omega, ⟨hp.vals, by rw [hp.binds, hp1.binds], by rw [hp.defs, hp1.defs], by rw [hp.cur, hp1.cur],
    by rw [hp.arm, hp1.arm], by rw [hp.all, hp1.all], by have := hp.toks; omega, by have := hp.nx; have := hp1.nx; omega, by rw [hp.out, hp1.out]⟩,
    by have := hp.toks; omega, hrun, hstop, hnv, fun hvt => ?_⟩
  rw [hr] at hspec
  obtain ⟨ty, hty, hpt, hf⟩ := hspec hvt
  have hva : VT (rows st) a := fun u hu => hvt u (hsub u hu)
  refine ⟨ty, hty, hpt, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hpa : pApp g cx false st.toks st.nx = some (a.toNd, Classical.choose (hspa hva), st1.toks, st1.nx) :=
    (Classical.choose_spec (hspa hva)).2.2.2 g (by omega) (by simp [Gd])
  rw [pBin.eq_def]; simp only
  rw [hpa]; simp only [Option.bind_some]
  have := hf g (by omega)
  simp only [ta, dite_eq_left hva] at this
  exact this


/-- a full expression (`expr 0 md`, md < 2) ↔ `pExpr f cx (md == 1)` -/
def ExprSpec (n : Nat) : Prop := ∀ md ks st fin cx, md < 2 → StarN n (.expr 0 md :: ks, st) ([], fin) → CxRel st cx → CxNN st →
  ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop 0 st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks →
        pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

theorem pExpr_other {f cx tl ts nx} (h32 : ∀ r, ts ≠ .k 32 :: r) (h2 : ∀ r, ts ≠ .k 2 :: r) :
    pExpr (f + 1) cx tl ts nx = pBin f cx tl 0 ts nx := by
  rw [pExpr.eq_def]; simp only
  split <;> first | exact (h2 _ rfl).elim | exact (h32 _ rfl).elim | rfl | simp_all

theorem bm_eq_one {md : Nat} : bm (md == 1) = 1 ↔ md = 1 := by by_cases h : md = 1 <;> simp [bm, h]

theorem opInfo_opNext {t : Nat} {op p : Nat} {r : List Tok} (h : opInfo t = some (op, p)) : opNext (.k t :: r) = true := by
  unfold opInfo at h
  split at h <;> simp_all [opNext]

theorem binTy_SP {dl op : Nat} {a b e : Nd} {ta tb t : Ty} (h : binTy op a ta b tb = some (e, t)) (ha : a.SP dl) : e.SP dl := by
  unfold binTy at h
  split at h
  · cases h; simpa [Nd.SP] using ha
  split at h
  · cases h; unfold byteOp; simp only; split <;> simpa [Nd.SP] using ha
  split at h
  · obtain ⟨c, hc, h9⟩ := Option.map_eq_some_iff.1 h; cases h9
    rcases natNd_cases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Nd.SP, ha]
  · cases h

theorem pLoop_SP {dl : Nat} : ∀ f cx m a ta ts nx r, pLoop f cx m a ta ts nx = some r → a.SP dl → r.1.SP dl := by
  intro f
  induction f with
  | zero => intros; simp_all [pLoop]
  | succ f ih =>
    intro cx m a ta ts nx r h ha
    rw [pLoop.eq_def] at h
    simp only at h
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq] at h; subst h; exact ha; done)
      | (simp at h; done)
      | exact ih _ _ _ _ _ _ _ h (by simpa [Nd.SP] using ha)
      | (obtain ⟨⟨b, tb, r', nx'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
         obtain ⟨⟨e, te⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
         exact ih _ _ _ _ _ _ _ h (binTy_SP hb ha))

/-- `expr 0 md` at a token that is neither `if` nor `let`: the primary, then the operator loop at precedence 0 -/
theorem expr_other {n : Nat} (hP : ∀ n' < n, PrimSpec n') (hL : ∀ n' < n, LoopSpec n') {md ks st fin cx} (hmd : md < 2)
    (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st)
    (h32 : ∀ r, st.toks ≠ .k 32 :: r) (h2 : ∀ r, st.toks ≠ .k 2 :: r) :
    ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop 0 st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks →
        pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx)) := by
  classical
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  simp only [List.cons_append, List.nil_append] at h1
  obtain ⟨a, st1, n1, hn1, hp1, hlt1, h2', hna, hspa⟩ := hP n (by omega) md _ _ fin cx h1 hc hnn (Or.inr ⟨h32, h2⟩)
  let ta : Ty := if hva : VT (rows st) a then Classical.choose (hspa hva) else .bot
  have hr : rows st1 = rows st := by simp [rows, hp1.defs, hp1.cur]
  have hta : VT (rows st1) a → TyRel a ta ∧ PT a := fun hva => by
    rw [hr] at hva
    simp only [ta, dite_eq_left hva]; exact ⟨(Classical.choose_spec (hspa hva)).1, (Classical.choose_spec (hspa hva)).2.1⟩
  -- the first step of the loop decides whether an operator follows
  obtain ⟨v, st', n', hn', hp, hsub, hrun, hstop, hnv, hstay, hspec⟩ :=
    hL n1 (by omega) 0 ks st1 fin cx a st.vals ta h2' hp1.vals (CxRel.transport hc hp1.binds hp1.defs hp1.cur hp1.arm)
      (CxNN.transport hnn hp1.binds hp1.defs hp1.cur) hna hta
  refine ⟨v, st', n', by omega, ⟨hp.vals, by rw [hp.binds, hp1.binds], by rw [hp.defs, hp1.defs], by rw [hp.cur, hp1.cur],
    by rw [hp.arm, hp1.arm], by rw [hp.all, hp1.all], by have := hp.toks; omega, by have := hp.nx; have := hp1.nx; omega, by rw [hp.out, hp1.out]⟩,
    by have := hp.toks; omega, hrun, hstop, hnv, fun hvt => ?_⟩
  rw [hr] at hspec
  obtain ⟨ty, hty, hpt, hf⟩ := hspec hvt
  have hva : VT (rows st) a := fun u hu => hvt u (hsub u hu)
  have hspA := (Classical.choose_spec (hspa hva)).2.2.1
  refine ⟨ty, hty, hpt, fun hm1 => ?_, fun f hf' hG => ?_⟩
  · have hl := hf (4 * st1.toks.length + 1) (Nat.le_refl _)
    simp only [ta, dite_eq_left hva] at hl
    exact pLoop_SP _ _ _ _ _ _ _ _ hl (hspA hm1)
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have hloop := hf g (by omega)
  simp only [ta, dite_eq_left hva] at hloop
  have hpa0 := (Classical.choose_spec (hspa hva)).2.2.2 g (by omega)
  generalize Classical.choose (hspa hva) = tyA at hpa0 hloop
  rw [pExpr_other h32 h2, pBin.eq_def]; simp only
  by_cases hm : md = 1
  · subst hm
    by_cases hopn : ∃ t rest op p, st1.toks = .k t :: rest ∧ opInfo t = some (op, p)
    · obtain ⟨t, rest, op, p, hrt, hop⟩ := hopn
      have hpend : a.pend = false := by
        match n1, h2' with
        | 0, h2' => exact absurd h2'.zero_nil.1 (by simp)
        | n1 + 1, h2' =>
          obtain ⟨k, st2, hs2, _⟩ := h2'.head
          rcases binLoop_inv hs2 with ⟨_, _, hlt⟩ | ⟨t', r', op', p', top, rest', ht', _, _, hv', hpend, _⟩
          · exact absurd (hlt t rest op p hrt hop) (by omega)
          · rw [hp1.vals] at hv'; injection hv' with hv'; rw [hv']; exact hpend
      have hon : opNext st1.toks = true := by rw [hrt]; exact opInfo_opNext hop
      have hpa := hpa0 (by simp [Gd, hpend])
      simp only [tlS, hon, Bool.not_true, Bool.and_false] at hpa
      cases htl : tlS 1 st'.toks
      · simp only [hpa, Option.bind_some]; first | exact hloop | (rw [hrt] at hloop; exact hloop)
      · obtain ⟨r', hr', hrem, _⟩ := (tl_up_ex g).2.2.1 cx _ _ _ hpa (hspA rfl)
        rw [hr']
        obtain ⟨a', ta', rr, nx'⟩ := r'
        simp only [Prod.mk.injEq] at hrem
        obtain ⟨rfl, -⟩ := hrem
        simp only [hrt, hop, Option.isSome_some, ite_true, hpa, Option.bind_some]
        first | exact hloop | (rw [hrt] at hloop; exact hloop)
    · have hstopA : Stop 0 st1.toks := fun t r op p h1 h2 => absurd ⟨t, r, op, p, h1, h2⟩ hopn
      obtain ⟨hva', htk, hnx⟩ := hstay hstopA
      subst hva'
      rw [htk] at hG hloop ⊢
      have hpa := hpa0 (by simpa [Gd] using hG)
      simp only [hpa, Option.bind_some]
      split
      · rename_i t rest hmd1 hrt
        split
        · rename_i hop
          exact absurd ⟨t, rest, _, _, hrt, (Option.isSome_iff_exists.mp hop).choose_spec⟩ hopn
        · exact hloop
      · exact hloop
  · have hm0 : md = 0 := by omega
    subst hm0
    have hpa := hpa0 (by simp [Gd])
    simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at hpa ⊢
    simp only [hpa, Option.bind_some]
    exact hloop

/-- v209 on a bin / ite / let / loop / cont node: no input-local child -/
theorem nodeOK_noInp {ds : List DefR} {t a b : Nat} {sh : Option Sh} {p : Bool} {ks : List RN}
    (ht : t ≠ 6 ∧ t ≠ 8 ∧ t ≠ 9) (h : nodeOK ds (.mk t a b sh p ks) = true) : ∀ k ∈ ks, k.isInp = false := by
  intro k hk
  cases hki : k.isInp
  · rfl
  · exfalso
    have hm : (ks.filter RN.isInp).length ≠ 0 := by
      intro h0; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0; have := h0 k hk; simp [hki] at this
    simp only [nodeOK, RN.kids, RN.tag, Bool.and_eq_true] at h
    obtain ⟨h1, _⟩ := h
    simp only [hm, ite_false, ht.1, ht.2.1, ht.2.2, Bool.false_eq_true] at h1

theorem VT.self {ds : List DefR} {v : RN} (h : VT ds v) : nodeOK ds v = true := h v (self_mem_nodes v)

theorem iteNode_toNd {c : Nat} {sh : Option Sh} {p : Bool} {a b t e : RN}
    (ha : a.isInp = false) (hb : b.isInp = false) (ht : t.isInp = false) (he : e.isInp = false) :
    (RN.mk 4 c 0 sh p [a, b, t, e]).toNd = .ite c a.toNd b.toNd t.toNd e.toNd := by
  rw [RN.toNd_mk]; simp [RN.toNdL, ha, hb, ht, he]

theorem bm_eq (tl : Bool) : (bm tl == 1) = tl := by cases tl <;> rfl

theorem joinS_some {a b w : Option Sh} (h : joinS a b = some w) : (a = b ∧ w = a) ∨ (numJ a b = true ∧ w = b) ∨ (numJ b a = true ∧ w = a) := by
  unfold joinS at h
  split at h
  · cases h; exact .inl ⟨‹_›, rfl⟩
  split at h
  · cases h; exact .inr (.inl ⟨‹_›, rfl⟩)
  split at h
  · cases h; exact .inr (.inr ⟨‹_›, rfl⟩)
  · cases h

/-- what the type says of the shape (`p`: a CONTINUE inside) -/
def ShT (p : Bool) (sh : Option Sh) : Ty → Prop
  | .s s => sh = some s ∨ (s = .big ∧ p = true ∧ (sh = some .uw ∨ sh = some .nt))
  | .lit => sh = none ∨ (p = true ∧ (sh = some .uw ∨ sh = some .nt ∨ sh = some .b8 ∨ sh = some .big))
  | .inp => False
  | .bot => p = true

theorem TyRel.shT {v : RN} {t : Ty} (h : TyRel v t) (hi : t ≠ .inp) : ShT v.pend v.sh t := by
  cases t with
  | s s => exact h.1
  | lit => exact h.2.2
  | inp => exact absurd rfl hi
  | bot => exact h

/-- a shape that is no number's joins only itself -/
theorem joinS_other {s : Sh} {b w : Option Sh} (hs : s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big) (h : joinS (some s) b = some w ∨ joinS b (some s) = some w) :
    b = some s ∧ w = some s := by
  have n1 : ∀ b, numJ (some s) b = false := fun b => by simp [numJ, hs]
  have n2 : ∀ b, numJ b (some s) = false := fun b => by unfold numJ; split <;> (try split) <;> simp [hs]
  rcases h with h | h <;> rcases joinS_some h with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨h1.symm, h2⟩
  · rw [n1] at h1; cases h1
  · rw [n2] at h1; cases h1
  · exact ⟨h1, h2.trans h1⟩
  · rw [n2] at h1; cases h1
  · rw [n1] at h1; cases h1

theorem Sh.num_or (s : Sh) : s = .uw ∨ s = .nt ∨ s = .b8 ∨ s = .big ∨ (s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big) := by
  cases s <;> simp

/-- the join of the shapes is that of the types -/
theorem ShT.join {p q : Bool} {a b w : Option Sh} {ta tb : Ty} (ha : ShT p a ta) (hb : ShT q b tb) (h : joinS a b = some w) :
    ∃ t, ta.join tb = some t ∧ ShT (p || q) w t := by
  have other : ∀ {s : Sh} {p : Bool} {c : Option Sh} {t : Ty}, (s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big) → ShT p c t → c = some s → t = .s s ∨ t = .bot := by
    intro s p c t hs h e; subst e
    cases t with
    | s s' => rcases h with h | ⟨-, -, h | h⟩; cases h; exact .inl rfl; cases h; simp at hs; cases h; simp at hs
    | lit => rcases h with h | ⟨-, h⟩; cases h; simp [hs] at h
    | inp => exact h.elim
    | bot => exact .inr rfl
  by_cases ho : ∃ s : Sh, (s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big) ∧ (a = some s ∨ b = some s)
  · obtain ⟨s, hs, hab⟩ := ho
    have : a = some s ∧ b = some s ∧ w = some s := by
      rcases hab with rfl | rfl
      · have := joinS_other hs (.inl h); exact ⟨rfl, this⟩
      · have := joinS_other hs (.inr h); exact ⟨this.1, rfl, this.2⟩
    obtain ⟨rfl, rfl, rfl⟩ := this
    rcases other hs ha rfl with rfl | rfl <;> rcases other hs hb rfl with rfl | rfl
    · exact ⟨.s s, by cases s <;> simp [Ty.join], .inl rfl⟩
    · exact ⟨.s s, by cases s <;> rfl, .inl rfl⟩
    · exact ⟨.s s, by cases s <;> rfl, .inl rfl⟩
    · exact ⟨.bot, rfl, by simp only [ShT] at ha ⊢; simp [ha]⟩
  · have fin : ∀ {c : Option Sh}, (∀ s, c = some s → s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big → False) → c = none ∨ c = some .uw ∨ c = some .nt ∨ c = some .b8 ∨ c = some .big := by
      intro c hc; cases c with
      | none => exact .inl rfl
      | some s => rcases Sh.num_or s with rfl | rfl | rfl | rfl | h <;> simp; exact (hc s rfl h).elim
    have fa := fin (c := a) (fun s e h => ho ⟨s, h, .inl e⟩)
    have fb := fin (c := b) (fun s e h => ho ⟨s, h, .inr e⟩)
    have ft : ∀ {p : Bool} {c : Option Sh} {t : Ty}, (c = none ∨ c = some .uw ∨ c = some .nt ∨ c = some .b8 ∨ c = some .big) → ShT p c t →
        t = .bot ∨ t = .lit ∨ t = .s .uw ∨ t = .s .nt ∨ t = .s .b8 ∨ t = .s .big := by
      intro p c t hc h
      cases t with
      | bot => simp
      | lit => simp
      | inp => exact h.elim
      | s s => rcases h with h | ⟨rfl, -⟩
               · subst h; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp
               · simp
    have ga := ft fa ha; have gb := ft fb hb
    clear fin ft other ho
    rcases fa with rfl | rfl | rfl | rfl | rfl <;> rcases fb with rfl | rfl | rfl | rfl | rfl <;>
      simp only [joinS, numJ, reduceCtorEq, ite_true, ite_false, Option.some.injEq, decide_true, decide_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or,
        Bool.false_eq_true] at h <;>
      first
      | (cases h; done)
      | (subst h
         rcases ga with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ShT] at ha <;> rcases gb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ShT] at hb <;>
           exact ⟨_, rfl, by simp_all [ShT]⟩)

/-- the join of the branch types, when neither branch is the input and the branch shapes agree -/
theorem join_rel {a b t e : RN} {tt te : Ty} (htt : TyRel t tt) (hte : TyRel e te) (hti : tt ≠ .inp) (hei : te ≠ .inp)
    {w : Option Sh} (hsh : joinS t.sh e.sh = some w) {c : Nat} :
    ∃ ty, tt.join te = some ty ∧ TyRel (RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e]) ty := by
  have ni : (RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e]).isInp = false := by simp [RN.isInp, RN.tag]
  have n1 : (RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e]).tag ≠ 1 := by simp [RN.tag]
  have n6 : (RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e]).tag ≠ 6 := by simp [RN.tag]
  obtain ⟨ty, hj, h⟩ := (htt.shT hti).join (hte.shT hei) hsh
  refine ⟨ty, hj, ?_⟩
  cases ty with
  | s s => exact ⟨h, fun h => (by rw [ni] at h; cases h), fun h => absurd h n1⟩
  | lit => exact ⟨ni, n6, h⟩
  | inp => exact h.elim
  | bot => exact h

/-- the operands of a comparison: two numbers of one type -/
theorem cmp_rel {a b : RN} {ta tb : Ty} (hta : TyRel a ta) (htb : TyRel b tb) (hna : ta ≠ .bot) (hnb : tb ≠ .bot) (hpa : a.pend = false) (hpb : b.pend = false)
    {c1 : Option Sh} (hj : joinS a.sh b.sh = some c1) (h1 : c1 = none ∨ c1 = some .uw ∨ c1 = some .nt ∨ c1 = some .b8 ∨ c1 = some .big) :
    isNum ta = true ∧ (isNum tb && (ta.join tb).isSome) = true := by
  have ea := hta.shE hna hpa
  have eb := htb.shE hnb hpb
  rw [ea, eb] at hj
  clear ea eb hta htb hpa hpb
  have key : ∀ {t : Ty} {s : Sh}, tyS t = some s → (s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big) → (joinS (tyS ta) (tyS tb) = some (some s)) → False := by
    intro t s _ hs h; rw [hj] at h; cases h; simp [hs] at h1
  have num : ∀ {t : Ty}, t ≠ .bot → (∀ s, tyS t = some s → ¬(s ≠ .uw ∧ s ≠ .nt ∧ s ≠ .b8 ∧ s ≠ .big)) → t = .lit ∨ t = .s .uw ∨ t = .s .nt ∨ t = .s .b8 ∨ t = .s .big := by
    intro t hb h
    cases t with
    | bot => exact absurd rfl hb
    | lit => simp
    | inp => exact absurd (by simp) (h _ rfl)
    | s s => rcases Sh.num_or s with rfl | rfl | rfl | rfl | h' <;> simp; exact (h s rfl h').elim
  have na := num hna (fun s e hs => by rw [e] at hj; have := joinS_other hs (.inl hj); rw [this.2] at h1; simp [hs] at h1)
  have nb := num hnb (fun s e hs => by rw [e] at hj; have := joinS_other hs (.inr hj); rw [this.2] at h1; simp [hs] at h1)
  clear key num
  rcases na with rfl | rfl | rfl | rfl | rfl <;> rcases nb with rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | (simp [tyS, joinS, numJ] at hj; done)

theorem ShNN.join {a b w : Option Sh} (ha : ShNN a) (hb : ShNN b) (h : joinS a b = some w) : ShNN w := by
  rcases joinS_some h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption

theorem binLoop_stop0 {ks st fin n} (h : StarN (n + 1) (.binLoop 0 :: ks, st) ([], fin)) (hs : Stop 0 st.toks) :
    StarN n (ks, st) ([], fin) := by
  obtain ⟨k, st1, hs1, h1⟩ := h.head
  rcases binLoop_inv hs1 with ⟨rfl, rfl, _⟩ | ⟨t, r, op, p, _, _, ht, hop, _⟩
  · exact h1
  · exact absurd (hs t r op p ht hop) (by omega)

theorem pExpr_if {f cx tl r nx} : pExpr (f + 1) cx tl (.k 32 :: r) nx =
    (pBin f cx false 0 r nx).bind fun (a, ta, r1, nx1) =>
      match isNum ta, r1 with
      | true, .k c :: r2 =>
        if c = 23 ∨ c = 20 ∨ c = 60 then
          (pBin f cx false 0 r2 nx1).bind fun (b, tb, r3, nx2) =>
            match isNum tb && (ta.join tb).isSome, r3 with
            | true, .k 33 :: r4 =>
              (pExpr f cx tl r4 nx2).bind fun (t, tt, r5, nx3) =>
                match r5 with
                | .k 34 :: r6 =>
                  (pExpr f cx tl r6 nx3).bind fun (e, te, r7, nx4) =>
                    (tt.join te).map fun ty => (.ite (if c = 23 then 1 else if c = 20 then 2 else 4) a b t e, ty, r7, nx4)
                | _ => none
            | _, _ => none
        else none
      | _, _ => none := by
  simp only [pExpr]; rfl


theorem expr_if {n : Nat} (hB : ∀ n' < n, BinSpec n') (hE : ∀ n' < n, ExprSpec n') {md ks st fin cx r} (hmd : md < 2)
    (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) (ht : st.toks = .k 32 :: r) :
    ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop 0 st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks →
        pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx)) := by
  classical
  -- expr 0 md, then the primary sees `if`
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  match n, h1 with
  | 0, h1 => exact absurd h1.zero_nil.1 (by simp)
  | n + 1, h1 =>
  obtain ⟨k, st2, hs2, h2⟩ := h1.head
  have hpc := prim_inv hs2
  cases hpc with
  | ifs _ ht' =>
    rw [ht] at ht'; injection ht' with _ hr; subst hr
    simp only [List.cons_append, List.nil_append] at h2
    -- condition A
    obtain ⟨a, stA, nA, hnA, hpA, hltA, hA, _, _, hspA⟩ := hB n (by omega) 0 _ _ fin cx h2 (CxRel.transport hc rfl rfl rfl rfl)
      (CxNN.transport hnn rfl rfl rfl)
    match nA, hA with
    | 0, hA => exact absurd hA.zero_nil.1 (by simp)
    | nA + 1, hA =>
    obtain ⟨k3, stA', hs3, hA'⟩ := hA.head
    obtain ⟨c, r2, hcr, rfl, rfl⟩ := ifCmp_inv hs3
    simp only [List.cons_append, List.nil_append] at hA'
    -- condition B
    obtain ⟨b, stB, nB, hnB, hpB, hltB, hBr, _, _, hspB⟩ :=
      hB nA (by omega) 0 _ _ fin cx hA' (CxRel.transport hc (by simp [hpA.binds]) (by simp [hpA.defs]) (by simp [hpA.cur]) (by simp [hpA.arm]))
        (CxNN.transport hnn (by simp [hpA.binds]) (by simp [hpA.defs]) (by simp [hpA.cur]))
    match nB, hBr with
    | 0, hBr => exact absurd hBr.zero_nil.1 (by simp)
    | nB + 1, hBr =>
    obtain ⟨k4, stB', hs4, hB'⟩ := hBr.head
    obtain ⟨r4, hr4, rfl, rfl⟩ := ifThen_inv hs4
    simp only [List.cons_append, List.nil_append] at hB'
    -- then branch
    obtain ⟨t, stT, nT, hnT, hpT, hltT, hT, _, hnT', hspT⟩ :=
      hE nB (by omega) (bm (md == 1)) _ _ fin cx (by cases md == 1 <;> simp [bm]) hB'
        (CxRel.transport hc (by simp [hpB.binds, hpA.binds]) (by simp [hpB.defs, hpA.defs]) (by simp [hpB.cur, hpA.cur]) (by simp [hpB.arm, hpA.arm]))
        (CxNN.transport hnn (by simp [hpB.binds, hpA.binds]) (by simp [hpB.defs, hpA.defs]) (by simp [hpB.cur, hpA.cur]))
    match nT, hT with
    | 0, hT => exact absurd hT.zero_nil.1 (by simp)
    | nT + 1, hT =>
    obtain ⟨k5, stT', hs5, hT'⟩ := hT.head
    obtain ⟨r6, hr6, rfl, rfl⟩ := ifElse_inv hs5
    simp only [List.nil_append] at hT'
    -- else branch
    obtain ⟨e, stE, nE, hnE, hpE, hltE, hEr, hstopE, hnE', hspE⟩ :=
      hE nT (by omega) (bm (md == 1)) _ _ fin cx (by cases md == 1 <;> simp [bm]) hT'
        (CxRel.transport hc (by simp [hpT.binds, hpB.binds, hpA.binds]) (by simp [hpT.defs, hpB.defs, hpA.defs]) (by simp [hpT.cur, hpB.cur, hpA.cur]) (by simp [hpT.arm, hpB.arm, hpA.arm]))
        (CxNN.transport hnn (by simp [hpT.binds, hpB.binds, hpA.binds]) (by simp [hpT.defs, hpB.defs, hpA.defs])
          (by simp [hpT.cur, hpB.cur, hpA.cur]))
    match nE, hEr with
    | 0, hEr => exact absurd hEr.zero_nil.1 (by simp)
    | nE + 1, hEr =>
    obtain ⟨k6, stI, hs6, hI⟩ := hEr.head
    obtain ⟨e', t', b', a', rest, w6, hv6, ⟨c1, hcj, hc1⟩, htsh, rfl, hstI⟩ := mkIte_inv hs6
    rw [hpE.vals] at hv6; simp only at hv6
    rw [hpT.vals, hpB.vals, hpA.vals] at hv6
    simp only [List.cons.injEq] at hv6
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv6
    simp only [List.nil_append] at hI
    -- the operator loop after the `if` stops at once (the else branch consumed all operators)
    match nE, hI with
    | 0, hI => exact absurd hI.zero_nil.1 (by simp)
    | nE + 1, hI =>
    have hI' := binLoop_stop0 hI (by rw [hstI]; exact hstopE)
    have hsI : stI.toks = stE.toks := by rw [hstI]
    have l1 : r2.length + 1 = stA.toks.length := by rcases hcr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have l2 : r4.length + 1 = stB.toks.length := by simp [hr4]
    have l3 : r6.length + 1 = stT.toks.length := by simp [hr6]
    have l0 : st.toks.length = r.length + 1 := by simp [ht]
    simp only at hltA hltB hltT hltE
    refine ⟨_, stI, nE, by omega, ⟨by rw [hstI], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hstI]; simp [hpE.out, hpT.out, hpB.out, hpA.out]⟩, ?_, hI', by rw [hsI]; exact hstopE,
      by simpa [RN.sh] using hnT'.join hnE' htsh, fun hvt => ?_⟩
    · rw [hstI]; simp [hpE.binds, hpT.binds, hpB.binds, hpA.binds]
    · rw [hstI]; simp [hpE.defs, hpT.defs, hpB.defs, hpA.defs]
    · rw [hstI]; simp [hpE.cur, hpT.cur, hpB.cur, hpA.cur]
    · rw [hstI]; simp [hpE.arm, hpT.arm, hpB.arm, hpA.arm]
    · rw [hstI]; simp [hpE.all, hpT.all, hpB.all, hpA.all]
    · rw [hsI]; omega
    · rw [hstI]; have := hpE.nx; have := hpT.nx; have := hpB.nx; have := hpA.nx; simp at *; omega
    · rw [hsI]; omega
    -- the spec side
    have hok := hvt.self
    have hni := nodeOK_noInp (by decide) hok
    have hna := hni a (by simp); have hnb := hni b (by simp); have hnt := hni t (by simp); have hne := hni e (by simp)
    have key : ∀ x : St, x.defs = st.defs → x.cur = st.cur → rows x = rows st := fun x hd hcu => by
      unfold ParRun.rows; rw [hd, hcu]
    have dA := hpA.defs; have cA := hpA.cur; have dB := hpB.defs; have cB := hpB.cur
    have dT := hpT.defs; have cT := hpT.cur
    simp only at dA cA dB cB dT cT
    obtain ⟨ta, hta, hptA, hfA⟩ := hspA (by have := hvt.kid (k := a) (by simp); simpa [ParRun.rows] using this)
    obtain ⟨tb, htb, hptB, hfB⟩ := hspB (by have := hvt.kid (k := b) (by simp); simpa [ParRun.rows, dA, cA] using this)
    obtain ⟨tt, htt, hptt, hSPt, hfT⟩ := hspT (by have := hvt.kid (k := t) (by simp); simpa [ParRun.rows, dB, cB, dA, cA] using this)
    obtain ⟨te, hte, hpte, hSPe, hfE⟩ := hspE (by have := hvt.kid (k := e) (by simp); simpa [ParRun.rows, dT, cT, dB, cB, dA, cA] using this)
    have hti : tt ≠ .inp := by rintro rfl; rw [htt.1] at hnt; cases hnt
    have hei : te ≠ .inp := by rintro rfl; rw [hte.1] at hne; cases hne
    obtain ⟨ty, hjoin, hty⟩ := join_rel (a := a) (b := b) (c := c) htt hte hti hei htsh
    refine ⟨ty, hty, ?_, ?_, fun f hf hG => ?_⟩
    · show _ = (t.pend || e.pend)
      rw [iteNode_toNd hna hnb hnt hne]
      simp only [Nd.tailCont]
      rw [show t.toNd.tailCont = t.pend from hptt, show e.toNd.tailCont = e.pend from hpte]
    · intro hm1
      rw [iteNode_toNd hna hnb hnt hne]
      have hb1 : bm (md == 1) = 1 := bm_eq_one.mpr hm1
      exact ⟨by simpa using hSPt (by simp [bm, hm1]), by simpa using hSPe (by simp [bm, hm1])⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have pA := hfA g (by simp; omega)
    have pB := hfB g (by simp; omega)
    have hopT : tlS (bm (md == 1)) stT.toks = (md == 1) := by rw [hr6]; cases md == 1 <;> simp [tlS, bm, opNext]
    have hopE : tlS (bm (md == 1)) stE.toks = tlS md stI.toks := by rw [hsI]; simp [tlS, bm_eq]
    have hGE : Gd (bm (md == 1)) e stE.toks := by
      intro ⟨h1, h2, h3⟩; apply hG; refine ⟨bm_eq_one.mp h1, by rw [hsI]; exact h2, ?_⟩
      show (t.pend || e.pend) = true; rw [h3]; simp
    have hGT : Gd (bm (md == 1)) t stT.toks := by
      intro ⟨h1, h2, h3⟩; rw [hr6] at h2; simp [opNext] at h2
    have pT := hfT g (by simp; omega) hGT
    have pE := hfE g (by simp; omega) hGE
    rw [hopT] at pT
    rw [hopE] at pE
    simp only at pA pB pT pE
    -- the then branch is parsed with the flag the whole `if` is (a CONTINUE-free branch needs no flag)
    have pT : pExpr g cx (tlS md stI.toks) r4 stB.nx = some (t.toNd, tt, stT.toks, stT.nx) := by
      by_cases hon : (md == 1 && opNext stI.toks) = true
      · have hmd1 : md = 1 := by simpa using (Bool.and_eq_true_iff.mp hon).1
        have hpt : t.pend = false := by
          cases hpp : t.pend
          · rfl
          · exact absurd ⟨hmd1, (Bool.and_eq_true_iff.mp hon).2, by show (t.pend || e.pend) = true; rw [hpp]; rfl⟩ hG
        have hn : t.toNd.tailCont = false := hptt.trans hpt
        have e1 : tlS md stI.toks = false := by
          have := Bool.and_eq_true_iff.mp hon
          simp only [tlS, this.1, this.2]; rfl
        rw [e1]; subst hmd1
        exact (tl_down g).1 _ _ _ _ pT hn
      · have e1 : tlS md stI.toks = (md == 1) := by
          unfold tlS
          cases h1 : (md == 1)
          · rfl
          · cases h2 : opNext stI.toks
            · rfl
            · exact absurd (by rw [h1, h2]; rfl) hon
        rw [e1]; exact pT
    have hnbA : ta ≠ .bot := (nobot g).2.1 _ _ _ _ _ pA
    have hnbB : tb ≠ .bot := (nobot g).2.1 _ _ _ _ _ pB
    obtain ⟨huA, huB⟩ := cmp_rel hta htb hnbA hnbB (pend_ofB hptA pA) (pend_ofB hptB pB) hcj hc1
    rw [ht, pExpr_if, pA]; simp only [Option.bind_some, huA]
    rcases hcr with ⟨hcA, rfl⟩ | ⟨hcA, rfl⟩ | ⟨hcA, rfl⟩
    · rw [hcA]; simp only [ite_true]
      rw [pB]; simp only [Option.bind_some, huB, hr4]
      rw [pT]; simp only [Option.bind_some, hr6]
      rw [pE]; simp only [Option.bind_some, hjoin, Option.map_some, iteNode_toNd hna hnb hnt hne, hsI]
      simp [hstI]
    · rw [hcA]; simp only
      rw [pB]; simp only [Option.bind_some, huB, hr4]
      rw [pT]; simp only [Option.bind_some, hr6]
      rw [pE]; simp only [Option.bind_some, hjoin, Option.map_some, iteNode_toNd hna hnb hnt hne, hsI]
      simp [hstI]
    · rw [hcA]; simp only
      rw [pB]; simp only [Option.bind_some, huB, hr4]
      rw [pT]; simp only [Option.bind_some, hr6]
      rw [pE]; simp only [Option.bind_some, hjoin, Option.map_some, iteNode_toNd hna hnb hnt hne, hsI]
      simp [hstI]
  | lets _ ht' => rw [ht] at ht'; cases ht'
  | leaf hl _ => cases hl <;> simp_all
  | paren ht' => rw [ht] at ht'; cases ht'
  | self ht' => rw [ht] at ht'; cases ht'
  | call ht' => rw [ht] at ht'; cases ht'
  | primTok ht' h1 h2 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega
  | mark ht' h1 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega


theorem findB_push (bs : List Bd) (bd : Bd) (y : List Nat) :
    findB (bs ++ [bd]) y = if bd.name == y then some bd else findB bs y := by
  unfold findB; simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.find?_cons]
  split <;> simp_all

theorem findEnv_cons (env : List (List Nat × Nat × Ps)) (x : List Nat) (slot : Nat) (p : Ps) (y : List Nat) :
    findEnv ((x, slot, p) :: env) y = if x == y then some (slot, p) else findEnv env y := by
  unfold findEnv; simp only [List.find?_cons]; split <;> simp_all

/-- a typed, non-input binding extends the context relation -/
theorem CxRel.push {st st' : St} {cx : Cx} {x : List Nat} {slot : Nat} {s : Sh} (hc : CxRel st cx)
    (hb : st'.binds = st.binds ++ [⟨x, slot, some s, false⟩]) (hd : st'.defs = st.defs)
    (hcu : st'.cur = st.cur) (har : st'.arm = st.arm) :
    CxRel st' { cx with env := (x, slot, .sh s) :: cx.env } := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have hps : bdPs ⟨x, slot, some s, false⟩ = some (.sh s) := by
    simp [bdPs]
  refine ⟨?_, ?_, by rw [hd]; exact h4, by rw [hd]; exact h5, h6, by rw [hcu, har]; exact h7, by rw [hd]; exact h8⟩
  · intro y bd hy hi; rw [hb, findB_push] at hy; split at hy
    · cases hy; cases hi
    · exact h2 y bd hy hi
  · intro y
    rw [hb, findB_push, findEnv_cons]
    by_cases hxy : x = y
    · subst hxy; simp [hps]
    · have : (x == y) = false := by simpa using hxy
      simp only [this, Bool.false_eq_true, ite_false]; exact h3 y

theorem CxNN.push {st st' : St} {bd : Bd} (h : CxNN st) (hbd : ShNN bd.sh) (hb : st'.binds = st.binds ++ [bd])
    (hd : st'.defs = st.defs) (hcu : st'.cur = st.cur) : CxNN st' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun b hm => ?_, by unfold ParRun.rows at *; rw [hd, hcu]; exact h2⟩
  rw [hb] at hm; rcases List.mem_append.mp hm with hm | hm
  · exact h1 b hm
  · simp at hm; subst hm; exact hbd


theorem pExpr_let {f cx tl x r nx} : pExpr (f + 1) cx tl (.k 2 :: .id x :: .k 9 :: r) nx =
    (pExpr f cx false r nx).bind fun (v, tv, r1, nx1) =>
      match tyLet tv, r1 with
      | some s, .k 13 :: r2 =>
        (pExpr f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width)).bind fun (b, tb, r3, nx3) =>
          if tb = .inp then none else some (.letE nx1 s.width v b, tb, r3, nx3)
      | _, _ => none := by
  simp only [pExpr]; rfl

theorem letNode_toNd {s w : Nat} {sh : Option Sh} {p : Bool} {v b : RN} (hv : v.isInp = false) (hb : b.isInp = false) :
    (RN.mk 5 s w sh p [v, b]).toNd = .letE s w v.toNd b.toNd := by
  rw [RN.toNd_mk]; simp [RN.toNdL, hv, hb]

/-- a tuple's or a field's ParSpec shape is its machine shape (a plain number: UInt64) -/
theorem fld_shape {v : RN} {tv : Ty} (hrel : TyRel v tv)
    (hb : tv ≠ .bot) (hi : v.isInp = false) (hp : v.pend = false) : tyShape tv = some (uwS v.sh) := by
  have e := hrel.shE hb hp
  rw [e]
  cases tv with
  | s s => cases s <;> rfl
  | lit => rfl
  | inp => rw [hrel.1] at hi; cases hi
  | bot => exact absurd rfl hb

/-- the variable of a `let` has the value's machine shape (a plain number: Nat) -/
theorem let_shape {v : RN} {tv : Ty} (hrel : TyRel v tv)
    (hb : tv ≠ .bot) (hi : v.isInp = false) (hp : v.pend = false) : tyLet tv = some (ntS v.sh) := by
  have e := hrel.shE hb hp
  rw [e]
  cases tv with
  | s s => cases s <;> rfl
  | lit => rfl
  | inp => rw [hrel.1] at hi; cases hi
  | bot => exact absurd rfl hb

theorem cw_getD (o : Option Sh) : cw o = (o.getD .nt).width := by cases o <;> rfl

theorem cw_ntS (o : Option Sh) : cw o = (ntS o).width := by unfold ntS; split <;> rfl
theorem ntS_nnt {o : Option Sh} (h : ShNN o) : (ntS o).nnt = true := by unfold ntS; split <;> first | rfl | exact h _ rfl
theorem uwS_nnt {o : Option Sh} (h : ShNN o) : (uwS o).nnt = true := by unfold uwS; split <;> first | rfl | exact h _ rfl

theorem ShNN.getD {o : Option Sh} (h : ShNN o) {d : Sh} (hd : d.nnt = true) : (o.getD d).nnt = true := by
  cases o with
  | none => exact hd
  | some s => exact h s rfl

theorem body_rel {t a w : Nat} {sh : Option Sh} {p : Bool} {kids : List RN} {b : RN} {tb : Ty}
    (hrel : TyRel b tb) (hsh : sh = b.sh) (hp : p = b.pend) (hi : tb ≠ .inp) (ht : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 6) :
    TyRel (RN.mk t a w sh p kids) tb := by
  subst hsh hp
  cases tb with
  | s s => exact ⟨hrel.1, by simp [RN.isInp, RN.tag, ht.2.1], fun h => absurd h ht.1⟩
  | lit => exact ⟨by simp [RN.isInp, RN.tag, ht.2.1], by simp [RN.tag, ht.2.2], hrel.2.2⟩
  | inp => exact absurd rfl hi
  | bot => exact hrel


theorem expr_let {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md ks st fin cx x r}
    (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st) (ht : st.toks = .k 2 :: .id x :: .k 9 :: r) :
    ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop 0 st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks →
        pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx)) := by
  classical
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  match n, h1 with
  | 0, h1 => exact absurd h1.zero_nil.1 (by simp)
  | n + 1, h1 =>
  obtain ⟨k, st2, hs2, h2⟩ := h1.head
  have hpc := prim_inv hs2
  cases hpc with
  | lets _ ht' =>
    rw [ht] at ht'; injection ht' with _ hr; subst hr
    simp only [List.cons_append, List.nil_append] at h2
    match n, h2 with
    | 0, h2 => exact absurd h2.zero_nil.1 (by simp)
    | n + 1, h2 =>
    obtain ⟨k3, st3, hs3, h3⟩ := h2.head
    rcases letStart_inv hs3 with ⟨x', r', hx, rfl, rfl⟩ | ⟨r', hx, _, _⟩
    · simp only at hx; injection hx with hx1 hx2; injection hx1 with hx1; subst hx1; injection hx2 with _ hx2; subst hx2
      simp only [List.cons_append, List.nil_append] at h3
      -- the value
      obtain ⟨v, stV, nV, hnV, hpV, hltV, hV, _, hnvV, hspV⟩ :=
        hE n (by omega) 0 _ _ fin cx (by omega) h3 (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
      match nV, hV with
      | 0, hV => exact absurd hV.zero_nil.1 (by simp)
      | nV + 1, hV =>
      obtain ⟨k4, st4, hs4, h4⟩ := hV.head
      obtain ⟨r2, v', rest, hr2, hv4, rfl, rfl⟩ := letSemi_inv hs4
      rw [hpV.vals] at hv4; injection hv4 with hv4 hrest; subst hv4 hrest
      simp only [List.cons_append, List.nil_append] at h4
      -- the body, in the extended context
      have hcB : CxRel { stV with toks := r2, nx := stV.nx + cw v.sh, binds := stV.binds ++ [⟨x, stV.nx, some (ntS v.sh), false⟩] }
          { cx with env := (x, stV.nx, .sh (ntS v.sh)) :: cx.env } :=
        CxRel.push (CxRel.transport (st' := stV) hc (by rw [hpV.binds]) (by rw [hpV.defs]) (by rw [hpV.cur]) (by rw [hpV.arm])) rfl rfl rfl rfl
      have hnB : CxNN { stV with toks := r2, nx := stV.nx + cw v.sh, binds := stV.binds ++ [⟨x, stV.nx, some (ntS v.sh), false⟩] } :=
        CxNN.push (CxNN.transport (st' := stV) hnn hpV.binds hpV.defs hpV.cur) (fun s h => by cases h; exact ntS_nnt hnvV) rfl rfl rfl
      obtain ⟨b, stB, nB, hnB', hpB, hltB, hB, hstopB, hnvB, hspB⟩ :=
        hE nV (by omega) (bm (md == 1)) _ _ fin _ (by cases md == 1 <;> simp [bm]) h4 hcB hnB
      match nB, hB with
      | 0, hB => exact absurd hB.zero_nil.1 (by simp)
      | nB + 1, hB =>
      obtain ⟨k5, stL, hs5, hL⟩ := hB.head
      obtain ⟨body, v'', rest, hv5, rfl, hstL⟩ := letEnd_inv hs5
      rw [hpB.vals] at hv5; simp only [List.cons.injEq] at hv5; obtain ⟨rfl, hv5⟩ := hv5
      rw [hpV.vals] at hv5; simp only [List.cons.injEq] at hv5; obtain ⟨rfl, rfl⟩ := hv5
      simp only [List.nil_append] at hL
      match nB, hL with
      | 0, hL => exact absurd hL.zero_nil.1 (by simp)
      | nB + 1, hL =>
      have hL' := binLoop_stop0 hL (by rw [hstL]; exact hstopB)
      have hsL : stL.toks = stB.toks := by rw [hstL]
      have l0 : st.toks.length = r.length + 3 := by simp [ht]
      have l1 : r2.length + 1 = stV.toks.length := by simp [hr2]
      simp only at hltV hltB
      have hbB := hpB.binds; simp only at hbB
      refine ⟨_, stL, nB, by omega, ⟨by rw [hstL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hstL]; simp [hpB.out, hpV.out]⟩, by rw [hsL]; omega, hL', by rw [hsL]; exact hstopB,
        by simpa [RN.sh] using hnvB, fun hvt => ?_⟩
      · rw [hstL]; simp only; rw [hbB, hpV.binds]; simp
      · rw [hstL]; simp [hpB.defs, hpV.defs]
      · rw [hstL]; simp [hpB.cur, hpV.cur]
      · rw [hstL]; simp [hpB.arm, hpV.arm]
      · rw [hstL]; simp [hpB.all, hpV.all]
      · rw [hsL]; omega
      · rw [hstL]; have := hpB.nx; have := hpV.nx; simp at *; omega
      -- the spec side
      have hok := hvt.self
      have hni := nodeOK_noInp (by decide) hok
      have hnv := hni v (by simp); have hnb := hni b (by simp)
      have dV := hpV.defs; have cV := hpV.cur; have dB := hpB.defs; have cB := hpB.cur
      simp only at dV cV dB cB
      obtain ⟨tv, htv, hptv, _, hfV⟩ := hspV (by have := hvt.kid (k := v) (by simp); simpa [ParRun.rows] using this)
      obtain ⟨tb, htb, hptb, hSPb, hfB⟩ := hspB (by have := hvt.kid (k := b) (by simp); simpa [ParRun.rows, dV, cV] using this)
      have hbi : tb ≠ .inp := by rintro rfl; rw [htb.1] at hnb; cases hnb
      refine ⟨tb, body_rel htb rfl rfl hbi (by decide), ?_, ?_, fun f hf hG => ?_⟩
      · show _ = b.pend; rw [letNode_toNd hnv hnb]; exact hptb
      · intro hm1; rw [letNode_toNd hnv hnb]; exact hSPb (bm_eq_one.mpr hm1)
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hGV : Gd 0 v stV.toks := by simp [Gd]
      have hGB : Gd (bm (md == 1)) b stB.toks := by
        intro ⟨h1, h2, h3⟩; apply hG; refine ⟨bm_eq_one.mp h1, by rw [hsL]; exact h2, ?_⟩
        show b.pend = true; exact h3
      have pV := hfV g (by simp; omega) hGV
      have pB := hfB g (by simp; omega) hGB
      have hopB : tlS (bm (md == 1)) stB.toks = tlS md stL.toks := by rw [hsL]; simp [tlS, bm_eq]
      rw [hopB] at pB
      simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at pV
      have hvb : tv ≠ .bot := (nobot g).1 _ _ _ _ pV
      have hshape := let_shape htv hvb hnv (pend_of hptv pV)
      rw [ht, pExpr_let, pV]; simp only [Option.bind_some, hshape, hr2]
      rw [cw_ntS] at pB
      rw [pB]; simp only [Option.bind_some, hbi, ite_false, letNode_toNd hnv hnb, hsL, cw_ntS]
      simp [hstL]
    · simp at hx
  | ifs _ ht' => rw [ht] at ht'; cases ht'
  | leaf hl _ => cases hl <;> simp_all
  | paren ht' => rw [ht] at ht'; cases ht'
  | self ht' => rw [ht] at ht'; cases ht'
  | call ht' => rw [ht] at ht'; cases ht'
  | primTok ht' h1 h2 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega
  | mark ht' h1 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega


theorem pExpr_letpair {f cx tl x y r nx} :
    pExpr (f + 1) cx tl (.k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) nx =
    (pExpr f cx false r nx).bind fun (v, tv, r1, nx1) =>
      match tyShape tv, r1 with
      | some (.p l rr), .k 13 :: r2 =>
        (pExpr f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2 (nx1 + l.width + rr.width)).bind
          fun (b, tb, r3, nx3) => if tb = .inp then none else some (.letE nx1 (l.width + rr.width) v b, tb, r3, nx3)
      | _, _ => none := by
  simp only [pExpr]; rfl

theorem expr_letpair {n : Nat} (hE : ∀ n' < n, ExprSpec n') {md ks st fin cx x y r}
    (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (hc : CxRel st cx) (hnn : CxNN st)
    (ht : st.toks = .k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r) :
    ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop 0 st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧ (md = 1 → v.toNd.SP cx.defs.length) ∧
      ∀ f, 4 * st.toks.length + 4 ≤ f → Gd md v st'.toks →
        pExpr f cx (tlS md st'.toks) st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx)) := by
  classical
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  match n, h1 with
  | 0, h1 => exact absurd h1.zero_nil.1 (by simp)
  | n + 1, h1 =>
  obtain ⟨k, st2, hs2, h2⟩ := h1.head
  have hpc := prim_inv hs2
  cases hpc with
  | lets _ ht' =>
    rw [ht] at ht'; injection ht' with _ hr; subst hr
    simp only [List.cons_append, List.nil_append] at h2
    match n, h2 with
    | 0, h2 => exact absurd h2.zero_nil.1 (by simp)
    | n + 1, h2 =>
    obtain ⟨k3, st3, hs3, h3⟩ := h2.head
    rcases letStart_inv hs3 with ⟨x', r', hx, _, _⟩ | ⟨r', hx, rfl, rfl⟩
    · simp at hx
    simp only at hx; injection hx with _ hx; subst hx
    simp only [List.cons_append, List.nil_append] at h3
    match n, h3 with
    | 0, h3 => exact absurd h3.zero_nil.1 (by simp)
    | n + 1, h3 =>
    obtain ⟨k4, st4, hs4, h4⟩ := h3.head
    obtain ⟨x', r4, hx4, rfl, rfl⟩ := letPairX_inv hs4
    simp only [List.cons.injEq, Tok.id.injEq, true_and] at hx4; obtain ⟨rfl, rfl⟩ := hx4
    simp only [List.cons_append, List.nil_append] at h4
    match n, h4 with
    | 0, h4 => exact absurd h4.zero_nil.1 (by simp)
    | n + 1, h4 =>
    obtain ⟨k5, st5, hs5, h5⟩ := h4.head
    obtain ⟨y', r5, hy5, rfl, rfl⟩ := letPairY_inv hs5
    simp only [List.cons.injEq, Tok.id.injEq, true_and] at hy5; obtain ⟨rfl, rfl⟩ := hy5
    simp only [List.cons_append, List.nil_append] at h5
    -- the value
    obtain ⟨v, stV, nV, hnV, hpV, hltV, hV, _, hnvV, hspV⟩ :=
      hE n (by omega) 0 _ _ fin cx (by omega) h5 (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
    match nV, hV with
    | 0, hV => exact absurd hV.zero_nil.1 (by simp)
    | nV + 1, hV =>
    obtain ⟨k6, st6, hs6, h6⟩ := hV.head
    rw [stash_eq] at hs6; simp at hs6; obtain ⟨rfl, rfl⟩ := hs6
    simp only [List.nil_append] at h6
    match nV, h6 with
    | 0, h6 => exact absurd h6.zero_nil.1 (by simp)
    | nV + 1, h6 =>
    obtain ⟨k7, st7, hs7, h7⟩ := h6.head
    obtain ⟨r2, v', rest, l, rr, x', hr2, hv7, hx', hsv, rfl, rfl⟩ := letPairSemi_inv hs7
    simp only [Option.some.injEq] at hv7 hr2 hx'; subst hx'
    rw [hpV.vals] at hv7; injection hv7 with hv7 hrest; subst hv7 hrest
    simp only [List.cons_append, List.nil_append] at h7
    -- the body, in the context extended by both components
    have hc1 : CxRel { stV with binds := stV.binds ++ [⟨x, stV.nx, some l, false⟩] } { cx with env := (x, stV.nx, .sh l) :: cx.env } :=
      CxRel.push (CxRel.transport (st' := stV) hc (by rw [hpV.binds]) (by rw [hpV.defs]) (by rw [hpV.cur]) (by rw [hpV.arm])) rfl rfl rfl rfl
    have hcB := CxRel.push (x := y) (slot := stV.nx + l.width) (s := rr) hc1
      (st' := { stV with toks := r2, nx := stV.nx + cw v.sh, stash := some x, binds := stV.binds ++ [⟨x, stV.nx, some l, false⟩, ⟨y, stV.nx + l.width, some rr, false⟩] }) (by simp) rfl rfl rfl
    have hn1 : CxNN { stV with binds := stV.binds ++ [⟨x, stV.nx, some l, false⟩] } :=
      CxNN.push (CxNN.transport (st' := stV) hnn hpV.binds hpV.defs hpV.cur) (fun s h => rfl) rfl rfl rfl
    have hnB := CxNN.push (bd := ⟨y, stV.nx + l.width, some rr, false⟩) hn1 (fun s h => rfl)
      (st' := { stV with toks := r2, nx := stV.nx + cw v.sh, stash := some x, binds := stV.binds ++ [⟨x, stV.nx, some l, false⟩, ⟨y, stV.nx + l.width, some rr, false⟩] }) (by simp) rfl rfl
    obtain ⟨b, stB, nB, hnB', hpB, hltB, hB, hstopB, hnvB, hspB⟩ :=
      hE nV (by omega) (bm (md == 1)) _ _ fin _ (by cases md == 1 <;> simp [bm]) h7 hcB hnB
    match nB, hB with
    | 0, hB => exact absurd hB.zero_nil.1 (by simp)
    | nB + 1, hB =>
    obtain ⟨k8, stL, hs8, hL⟩ := hB.head
    obtain ⟨body, v'', rest, hv8, rfl, hstL⟩ := letEnd_inv hs8
    rw [hpB.vals] at hv8; simp only [List.cons.injEq] at hv8; obtain ⟨rfl, hv8⟩ := hv8
    rw [hpV.vals] at hv8; simp only [List.cons.injEq] at hv8; obtain ⟨rfl, rfl⟩ := hv8
    simp only [List.nil_append] at hL
    match nB, hL with
    | 0, hL => exact absurd hL.zero_nil.1 (by simp)
    | nB + 1, hL =>
    have hL' := binLoop_stop0 hL (by rw [hstL]; exact hstopB)
    have hsL : stL.toks = stB.toks := by rw [hstL]
    have l0 : st.toks.length = r.length + 7 := by simp [ht]
    have l1 : r2.length + 1 = stV.toks.length := by simp [hr2]
    simp only at hltV hltB
    have hbB := hpB.binds; simp only at hbB
    refine ⟨_, stL, nB, by omega, ⟨by rw [hstL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hstL]; simp [hpB.out, hpV.out]⟩, by rw [hsL]; omega, hL', by rw [hsL]; exact hstopB,
      by simpa [RN.sh] using hnvB, fun hvt => ?_⟩
    · rw [hstL]; simp only; rw [hbB, hpV.binds]; simp
    · rw [hstL]; simp [hpB.defs, hpV.defs]
    · rw [hstL]; simp [hpB.cur, hpV.cur]
    · rw [hstL]; simp [hpB.arm, hpV.arm]
    · rw [hstL]; simp [hpB.all, hpV.all]
    · rw [hsL]; omega
    · rw [hstL]; have := hpB.nx; have := hpV.nx; simp at *; omega
    have hok := hvt.self
    have hni := nodeOK_noInp (by decide) hok
    have hnv := hni v (by simp); have hnb := hni b (by simp)
    have dV := hpV.defs; have cV := hpV.cur
    simp only at dV cV
    obtain ⟨tv, htv, hptv, _, hfV⟩ := hspV (by have := hvt.kid (k := v) (by simp); simpa [ParRun.rows] using this)
    obtain ⟨tb, htb, hptb, hSPb, hfB⟩ := hspB (by have := hvt.kid (k := b) (by simp); simpa [ParRun.rows, dV, cV] using this)
    have hbi : tb ≠ .inp := by rintro rfl; rw [htb.1] at hnb; cases hnb
    refine ⟨tb, body_rel htb rfl rfl hbi (by decide), ?_, ?_, fun f hf hG => ?_⟩
    · show _ = b.pend; rw [letNode_toNd hnv hnb]; exact hptb
    · intro hm1; rw [letNode_toNd hnv hnb]; exact hSPb (bm_eq_one.mpr hm1)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hGV : Gd 0 v stV.toks := by simp [Gd]
    have hGB : Gd (bm (md == 1)) b stB.toks := by
      intro ⟨h1, h2, h3⟩; apply hG; refine ⟨bm_eq_one.mp h1, by rw [hsL]; exact h2, ?_⟩
      show b.pend = true; exact h3
    have pV := hfV g (by simp; omega) hGV
    have pB := hfB g (by simp; omega) hGB
    have hopB : tlS (bm (md == 1)) stB.toks = tlS md stL.toks := by rw [hsL]; simp [tlS, bm_eq]
    rw [hopB] at pB
    simp only [tlS_not_one (by omega : (0 : Nat) ≠ 1)] at pV
    have hvb : tv ≠ .bot := (nobot g).1 _ _ _ _ pV
    have hshape := fld_shape htv hvb hnv (pend_of hptv pV)
    rw [hsv] at hshape; simp only [uwS] at hshape
    rw [ht, pExpr_letpair, pV]; simp only [Option.bind_some, hshape, hr2]
    rw [hsv] at pB; simp only [cw, Sh.width] at pB
    simp only [Nat.add_assoc]
    rw [pB]; simp only [Option.bind_some, hbi, ite_false, letNode_toNd hnv hnb, hsL, hsv, cw, Sh.width]
    simp [hstL]
  | ifs _ ht' => rw [ht] at ht'; cases ht'
  | leaf hl _ => cases hl <;> simp_all
  | paren ht' => rw [ht] at ht'; cases ht'
  | self ht' => rw [ht] at ht'; cases ht'
  | call ht' => rw [ht] at ht'; cases ht'
  | primTok ht' h1 h2 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega
  | mark ht' h1 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega


/-- a run through `let` reaches one of the two let forms -/
theorem let_forms {n md ks st fin r} (h : StarN n (.expr 0 md :: ks, st) ([], fin)) (ht : st.toks = .k 2 :: r) :
    (∃ x r', r = .id x :: .k 9 :: r') ∨ (∃ x y r', r = .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r') := by
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rw [expr_eq] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
  match n, h1 with
  | 0, h1 => exact absurd h1.zero_nil.1 (by simp)
  | n + 1, h1 =>
  obtain ⟨k, st2, hs2, h2⟩ := h1.head
  cases prim_inv hs2 with
  | lets _ ht' =>
    rw [ht] at ht'; injection ht' with _ hr; subst hr
    match n, h2 with
    | 0, h2 => exact absurd h2.zero_nil.1 (by simp)
    | n + 1, h2 =>
    obtain ⟨k3, st3, hs3, h3⟩ := h2.head
    rcases letStart_inv hs3 with ⟨x, r', hx, _, _⟩ | ⟨r', hx, rfl, rfl⟩
    · exact Or.inl ⟨x, r', hx⟩
    simp only [List.cons_append, List.nil_append] at h3
    match n, h3 with
    | 0, h3 => exact absurd h3.zero_nil.1 (by simp)
    | n + 1, h3 =>
    obtain ⟨k4, st4, hs4, h4⟩ := h3.head
    obtain ⟨x, r4, hx4, rfl, rfl⟩ := letPairX_inv hs4
    simp only [List.cons_append, List.nil_append] at h4
    match n, h4 with
    | 0, h4 => exact absurd h4.zero_nil.1 (by simp)
    | n + 1, h4 =>
    obtain ⟨k5, st5, hs5, _⟩ := h4.head
    obtain ⟨y, r5, hy5, _, _⟩ := letPairY_inv hs5
    simp only at hx hx4 hy5
    exact Or.inr ⟨x, y, r5, by rw [hx, hx4, hy5]⟩
  | ifs _ ht' => rw [ht] at ht'; cases ht'
  | leaf hl _ => cases hl <;> simp_all
  | paren ht' => rw [ht] at ht'; cases ht'
  | self ht' => rw [ht] at ht'; cases ht'
  | call ht' => rw [ht] at ht'; cases ht'
  | primTok ht' h1 h2 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega
  | mark ht' h1 => rw [ht] at ht'; injection ht' with ht'; injection ht' with ht'; omega

theorem expr_sound {n : Nat} (hB : ∀ n' < n, BinSpec n') (hE : ∀ n' < n, ExprSpec n') (hP : ∀ n' < n, PrimSpec n')
    (hL : ∀ n' < n, LoopSpec n') : ExprSpec n := by
  intro md ks st fin cx hmd h hc hnn
  by_cases h32 : ∃ r, st.toks = .k 32 :: r
  · obtain ⟨r, ht⟩ := h32; exact expr_if hB hE hmd h hc hnn ht
  by_cases h2 : ∃ r, st.toks = .k 2 :: r
  · obtain ⟨r, ht⟩ := h2
    rcases let_forms h ht with ⟨x, r', rfl⟩ | ⟨x, y, r', rfl⟩
    · exact expr_let hE h hc hnn ht
    · exact expr_letpair hE h hc hnn ht
  exact expr_other hP hL hmd h hc hnn (fun r h' => h32 ⟨r, h'⟩) (fun r h' => h2 ⟨r, h'⟩)

end ParRun
