/- Nano/Parser/ParRunExpr: Layer 2 → ParSpec for EXPRESSIONS (box B).  Frame inversions and the binary-operator loop. -/
import Nano.Parser.ParRunAtom
import Nano.Parser.ParTreeOK
import Nano.Parser.ParSpecTail
import Nano.Parser.ParRunTy
namespace ParRun
open ParSpec

/-- the deferred validation (v209 at the next `defs`) holds for every node of `v` -/
def VT (ds : List DefR) (v : RN) : Prop := ∀ u ∈ nodes v, nodeOK ds u = true

/-- the effect of an expression-like run on the state: one value replaces `base`'s top part; tables unchanged -/
structure Post (st st' : St) (base : List RN) (v : RN) : Prop where
  vals : st'.vals = v :: base
  binds : st'.binds = st.binds
  defs : st'.defs = st.defs
  cur : st'.cur = st.cur
  arm : st'.arm = st.arm
  all : st'.all = st.all
  toks : st'.toks.length ≤ st.toks.length
  nx : st.nx ≤ st'.nx
  out : st'.out = st.out

theorem binLoop_inv {m st k st'} (h : stepF (.binLoop m) st = some (k, st')) :
    (k = [] ∧ st' = st ∧ ∀ t r op p, st.toks = .k t :: r → opInfo t = some (op, p) → p < m) ∨
    (∃ t r op p top rest, st.toks = .k t :: r ∧ opInfo t = some (op, p) ∧ m ≤ p ∧ st.vals = top :: rest ∧ top.pend = false ∧
      st' = { st with toks := r } ∧
      k = [.expr (p + 1) 2, .mkBin op, .binLoop m]) := by
  simp only [stepF] at h
  split at h
  · rename_i t r ht
    split at h
    · rename_i hop
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, fun t' r' op p he ho => by rw [ht] at he; cases he; rw [hop] at ho; cases ho⟩
    · rename_i op p hop
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨rfl, rfl, fun t' r' op' p' he ho => by rw [ht] at he; cases he; rw [hop] at ho; cases ho; assumption⟩
      · rename_i hp
        split at h
        · rename_i top rest hv
          split at h
          · simp at h
          · rename_i hpend
            simp at h; obtain ⟨rfl, rfl⟩ := h
            exact Or.inr ⟨t, r, op, p, top, rest, ht, hop, by omega, hv, by simpa using hpend, rfl, rfl⟩
        · simp at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    rename_i hne
    exact Or.inl ⟨rfl, rfl, fun t r op p he _ => absurd he (hne t r)⟩


theorem CxRel.transport {st st' : St} {cx : Cx} (h : CxRel st cx) (hb : st'.binds = st.binds) (hd : st'.defs = st.defs)
    (hcu : st'.cur = st.cur) (har : st'.arm = st.arm) : CxRel st' cx := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [hb]; exact h2, by rw [hb]; exact h3, by rw [hd]; exact h4, by rw [hd]; exact h5, h6,
    by rw [hcu, har]; exact h7, by rw [hd]; exact h8⟩

/-- the shape code of a type that is no `bot` -/
def tyS : Ty → Option Sh | .s s => some s | .inp => some .ls | _ => none

theorem TyRel.shE {v : RN} {ty : Ty} (h : TyRel v ty) (hb : ty ≠ .bot) (hp : v.pend = false) : v.sh = tyS ty := by
  cases ty with
  | s s => exact h.1.elim id fun h => by rw [hp] at h; exact absurd h.2.1 (by simp)
  | lit => rcases h.2.2 with h | ⟨h, _⟩
           · exact h
           · rw [hp] at h; cases h
  | inp => exact h.2
  | bot => exact absurd rfl hb

theorem TyRel.notInp {v : RN} {ty : Ty} (h : TyRel v ty) (hu : isUS v.sh = true) (hb : ty ≠ .bot) : v.isInp = false := by
  cases ty with
  | s s =>
    cases hi : v.isInp
    · rfl
    · obtain ⟨l, r, rfl⟩ := h.2.1 hi; rw [h.1.resolve_right (fun h => by cases h.1)] at hu; simp [isUS] at hu
  | lit => exact h.1
  | inp => rw [h.2] at hu; simp [isUS] at hu
  | bot => exact absurd rfl hb

theorem TyRel.isU {v : RN} {ty : Ty} (h : TyRel v ty) (hu : isUS v.sh = true) (hp : v.pend = false) : isU ty = true := by
  cases ty with
  | s s => rw [h.shE (by simp) hp] at hu; simp [tyS, isUS] at hu; rcases hu with rfl | rfl <;> rfl
  | lit => rfl
  | inp => rw [h.2] at hu; simp [isUS] at hu
  | bot => have := h; simp [TyRel] at this; rw [this] at hp; cases hp

theorem pLoop_stop {f cx m a ta ts nx} (hf : 1 ≤ f) (hs : ∀ t r op p, ts = .k t :: r → opInfo t = some (op, p) → p < m) :
    pLoop f cx m a ta ts nx = some (a, ta, ts, nx) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [pLoop.eq_def]; simp only
  split
  · rename_i t r
    split
    · rw [ite_eq_left (hs t r _ _ rfl ‹opInfo _ = some _›)]
    · rfl
  · rfl


def ShNN (o : Option Sh) : Prop := ∀ s, o = some s → s.nnt = true
/-- a name's shape; a loop's counter (no code) is a Nat -/
theorem getD_nnt {o : Option Sh} (h : ShNN o) : ShNN (some (o.getD .nt)) := by
  intro s e; cases e
  cases o with
  | none => rfl
  | some t => exact h t rfl

/-- the tables hold no nested Nat -/
def CxNN (st : St) : Prop := (∀ bd ∈ st.binds, ShNN bd.sh) ∧ (∀ d ∈ rows st, ShNN d.res ∧ ∀ p ∈ d.params, p.nnt = true)

theorem CxNN.transport {st st' : St} (h : CxNN st) (hb : st'.binds = st.binds) (hd : st'.defs = st.defs) (hc : st'.cur = st.cur) :
    CxNN st' := by
  unfold CxNN ParRun.rows at *; rw [hb, hd, hc]; exact h

/-- `v` is pending iff it has a tail CONTINUE inside (what `binLoop` / `mkPair` test instead of the spec's tail flag) -/
def PT (v : RN) : Prop := v.toNd.tailCont = v.pend

theorem pend_of {v : RN} (h : PT v) {f cx ts nx ty r nx'} (hp : pExpr f cx false ts nx = some (v.toNd, ty, r, nx')) : v.pend = false :=
  h.symm.trans ((notail f).1 _ _ _ _ hp)
theorem pend_ofB {v : RN} (h : PT v) {f cx m ts nx ty r nx'} (hp : pBin f cx false m ts nx = some (v.toNd, ty, r, nx')) : v.pend = false :=
  h.symm.trans ((notail f).2.1 _ _ _ _ _ hp)

/-- G5: the tail flag the machine's result corresponds to: a tail primary is parsed as a non-tail one when an operator, a comma,
or `)` + one of those follows (`opNext`, the lookahead of `mkCont`) -/
def tlS (md : Nat) (ts : List Tok) : Bool := md == 1 && !opNext ts

/-- the equation `pApp / pExpr … (tlS …) = v` is claimed unless a tail CONTINUE inside `v` is followed by `opNext` (the run then
fails later: operators / commas test `pend`) -/
def Gd (md : Nat) (v : RN) (ts : List Tok) : Prop := ¬ (md = 1 ∧ opNext ts = true ∧ v.pend = true)

theorem tlS_not_one {md : Nat} (h : md ≠ 1) (ts : List Tok) : tlS md ts = false := by simp [tlS, h]

/-- the operator loop stopped: no operator of precedence ≥ m follows -/
def Stop (m : Nat) (ts : List Tok) : Prop := ∀ t r op p, ts = .k t :: r → opInfo t = some (op, p) → p < m

/-- the operand parse (`expr m 2` ↔ `pBin f cx false m`) for runs of length `n` -/
def BinSpec (n : Nat) : Prop := ∀ m ks st fin cx, StarN n (.expr m 2 :: ks, st) ([], fin) → CxRel st cx → CxNN st →
  ∃ v st' n', n' < n ∧ Post st st' st.vals v ∧ st'.toks.length < st.toks.length ∧ StarN n' (ks, st') ([], fin) ∧ Stop m st'.toks ∧
    ShNN v.sh ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧
      ∀ f, 4 * st.toks.length + 3 ≤ f → pBin f cx false m st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

/-- the operator loop (`binLoop m` with `a` on top ↔ `pLoop f cx m a.toNd ta`) -/
def LoopSpec (n : Nat) : Prop := ∀ m ks st fin cx a rest ta, StarN n (.binLoop m :: ks, st) ([], fin) → st.vals = a :: rest →
  CxRel st cx → CxNN st → ShNN a.sh → (VT (rows st) a → TyRel a ta ∧ PT a) →
  ∃ v st' n', n' < n ∧ Post st st' rest v ∧ (∀ u ∈ nodes a, u ∈ nodes v) ∧ StarN n' (ks, st') ([], fin) ∧ Stop m st'.toks ∧
    ShNN v.sh ∧ (Stop m st.toks → v = a ∧ st'.toks = st.toks ∧ st'.nx = st.nx) ∧
    (VT (rows st) v → ∃ ty, TyRel v ty ∧ PT v ∧
      ∀ f, 4 * st.toks.length + 1 ≤ f → pLoop f cx m a.toNd ta st.toks st.nx = some (v.toNd, ty, st'.toks, st'.nx))

theorem binNode_toNd {op : Nat} {x y : RN} (hx : x.isInp = false) (hy : y.isInp = false) :
    (RN.mk 3 op 0 (some .uw) false [x, y]).toNd = .bin op x.toNd y.toNd := by
  rw [RN.toNd_mk]; simp [RN.toNdL, hx, hy]

theorem PT_bin (op : Nat) (x y : RN) : PT (RN.mk 3 op 0 (some .uw) false [x, y]) := by
  show _ = false
  rw [RN.toNd_mk]
  simp only [show ¬ (3 = 9 ∧ op < 4) by omega, ite_false, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, ite_true]
  generalize RN.toNdL [x, y] = l
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [Nd.tailCont]

theorem VT.kid {ds : List DefR} {t a b : Nat} {s : Option Sh} {p : Bool} {ks : List RN} {k : RN} (h : VT ds (.mk t a b s p ks))
    (hk : k ∈ ks) : VT ds k := fun u hu => h u (kid_nodes_sub hk hu)

/-- a byte operand's type -/
theorem TyRel.b8 {v : RN} {ty : Ty} (h : TyRel v ty) (hb : ty ≠ .bot) (hp : v.pend = false) (hs : v.sh = none ∨ v.sh = some .b8) :
    (v.sh = none → ty = .lit) ∧ (v.sh = some .b8 → ty = .s .b8) ∧ v.isInp = false := by
  have e := h.shE hb hp
  cases ty with
  | bot => exact absurd rfl hb
  | inp => rw [e] at hs; simp [tyS] at hs
  | lit => exact ⟨fun _ => rfl, fun h => (by rw [e] at h; cases h), h.1⟩
  | s s =>
    refine ⟨fun h => (by rw [e] at h; cases h), fun h => (by rw [e] at h; cases h; rfl), ?_⟩
    cases hi : v.isInp
    · rfl
    · obtain ⟨l, r, rfl⟩ := h.2.1 hi; rw [e] at hs; simp [tyS] at hs

theorem joinS_b8_inv {a b : Option Sh} (h : joinS a b = some (some .b8)) :
    (a = none ∧ b = some .b8) ∨ (a = some .b8 ∧ b = none) ∨ (a = some .b8 ∧ b = some .b8) := by
  unfold joinS at h
  split at h
  · rename_i e; cases h; exact .inr (.inr ⟨rfl, e.symm⟩)
  split at h
  · rename_i e; cases h; unfold numJ at e; split at e
    · rename_i e'; exact .inl ⟨e', rfl⟩
    · split at e <;> simp at e
  split at h
  · rename_i e; cases h; unfold numJ at e; split at e
    · rename_i e'; exact .inr (.inl ⟨rfl, e'⟩)
    · split at e <;> simp at e
  · cases h

theorem TyRel.nat {v : RN} {ty : Ty} (h : TyRel v ty) (hb : ty ≠ .bot) (hp : v.pend = false) (hs : v.sh = none ∨ v.sh = some .big ∨ v.sh = some .nt) :
    (v.sh = none → ty = .lit) ∧ (v.sh = some .big → ty = .s .big) ∧ (v.sh = some .nt → ty = .s .nt) ∧ v.isInp = false := by
  have e := h.shE hb hp
  cases ty with
  | bot => exact absurd rfl hb
  | inp => rw [e] at hs; simp [tyS] at hs
  | lit => exact ⟨fun _ => rfl, fun h => (by rw [e] at h; cases h), fun h => (by rw [e] at h; cases h), h.1⟩
  | s s =>
    refine ⟨fun h => (by rw [e] at h; cases h), fun h => (by rw [e] at h; cases h; rfl), fun h => (by rw [e] at h; cases h; rfl), ?_⟩
    cases hi : v.isInp
    · rfl
    · obtain ⟨l, r, rfl⟩ := h.2.1 hi; rw [e] at hs; simp [tyS] at hs

theorem joinS_nt_inv {a b : Option Sh} (h : joinS a b = some (some .nt)) :
    ((a = none ∨ a = some .big) ∧ b = some .nt) ∨ (a = some .nt ∧ (b = none ∨ b = some .big)) ∨ (a = some .nt ∧ b = some .nt) := by
  unfold joinS at h
  split at h
  · rename_i e; cases h; exact .inr (.inr ⟨rfl, e.symm⟩)
  split at h
  · rename_i e; cases h; unfold numJ at e; split at e
    · rename_i e'; exact .inl ⟨.inl e', rfl⟩
    · split at e
      · rename_i e'; exact .inl ⟨.inr e', rfl⟩
      · cases e
  split at h
  · rename_i e; cases h; unfold numJ at e; split at e
    · rename_i e'; exact .inr (.inl ⟨rfl, .inl e'⟩)
    · split at e
      · rename_i e'; exact .inr (.inl ⟨rfl, .inr e'⟩)
      · cases e
  · cases h

/-- the node of an operator between two Nats is the rules' -/
theorem natRN_toNd {op : Nat} {x y : RN} (ho : (op = 1 ∨ op = 2 ∨ op = 3) ∨ (9 ≤ op ∧ op ≤ 10)) (hx : x.isInp = false) (hy : y.isInp = false) :
    natNd op x.toNd y.toNd = some (natRN op x y).toNd ∧ (natRN op x y).toNd.tailCont = false := by
  have bi : (RN.mk 3 op 0 (some .uw) false [x, y]).isInp = false := by simp [RN.isInp, RN.tag]
  have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 9 ∨ op = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    simp [natNd, natRN, RN.toNd_mk, RN.toNdL, hx, hy, bi, Nd.tailCont]

theorem natRN_rel (op : Nat) (x y : RN) : TyRel (natRN op x y) (.s .nt) ∧ (natRN op x y).sh = some .nt ∧ (natRN op x y).pend = false := by
  unfold natRN; split <;> exact ⟨⟨.inl rfl, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, rfl, rfl⟩

theorem byteRN_toNd {op : Nat} {x y : RN} (hx : x.isInp = false) (hy : y.isInp = false) : (byteRN op x y).toNd = byteOp op x.toNd y.toNd := by
  have a : ∀ {k : Nat} {z : RN}, z.isInp = false → (andRN k z).toNd = .bin 4 z.toNd (.const k.toUInt64) := fun {k z} hz => by
    have hl : (lfRN k).isInp = false := by simp [lfRN, RN.isInp, RN.tag]
    have hl2 : (lfRN k).toNd = .const k.toUInt64 := by simp [lfRN, RN.toNd]
    unfold andRN; rw [RN.toNd_mk]; simp only [RN.toNdL, hz, hl, hl2]; rfl
  have ai : ∀ {k : Nat} {z : RN}, (andRN k z).isInp = false := by intros; simp [andRN, RN.isInp, RN.tag]
  have b : ∀ {z : RN}, z.isInp = false → (RN.mk 3 op 0 (some .b8) false [x, z]).toNd = .bin op x.toNd z.toNd := fun hz => by
    rw [RN.toNd_mk]; simp [RN.toNdL, hx, hz]
  have bi : ∀ {z : RN}, (RN.mk 3 op 0 (some .b8) false [x, z]).isInp = false := by intros; simp [RN.isInp, RN.tag]
  unfold byteRN byteOp
  by_cases c : op = 6 ∨ op = 7 <;> by_cases d : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 <;> simp only [c, d, ite_true, ite_false]
  · rw [a bi, b ai, a hy]; rfl
  · rw [b ai, a hy]; rfl
  · rw [a bi, b hy]; rfl
  · rw [b hy]

theorem byteOp_noTail (op : Nat) (a b : Nd) : (byteOp op a b).tailCont = false := by
  unfold byteOp; simp only; split <;> rfl

theorem byteRN_rel (op : Nat) (x y : RN) : TyRel (byteRN op x y) (.s .b8) ∧ (byteRN op x y).sh = some .b8 ∧ (byteRN op x y).pend = false := by
  unfold byteRN; simp only; split <;> exact ⟨⟨.inl rfl, by simp [andRN, RN.isInp, RN.tag], by simp [andRN, RN.tag]⟩, rfl, rfl⟩

theorem kids_nodes {t a b : Nat} {s : Option Sh} {p : Bool} {ks : List RN} {k : RN} (hk : k ∈ ks) {u : RN} (hu : u ∈ nodes k) : u ∈ nodes (.mk t a b s p ks) :=
  kid_nodes_sub hk hu

theorem byteRN_nodes {op : Nat} {x y u : RN} (h : u ∈ nodes x ∨ u ∈ nodes y) : u ∈ nodes (byteRN op x y) := by
  unfold byteRN; simp only
  have h1 : u ∈ nodes (RN.mk 3 op 0 (some .b8) false [x, if op = 6 ∨ op = 7 then andRN 7 y else y]) := by
    rcases h with h | h
    · exact kid_nodes_sub (List.mem_cons_self ..) h
    · refine kid_nodes_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
      split
      · exact kid_nodes_sub (List.mem_cons_self ..) h
      · exact h
  split
  · exact kid_nodes_sub (List.mem_cons_self ..) h1
  · exact h1

theorem natRN_nodes {op : Nat} {x y u : RN} (h : u ∈ nodes x ∨ u ∈ nodes y) : u ∈ nodes (natRN op x y) := by
  unfold natRN
  split
  · exact h.elim (kid_nodes_sub (List.mem_cons_self ..)) (kid_nodes_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact kid_nodes_sub (List.mem_cons_self ..) (h.elim (kid_nodes_sub (List.mem_cons_self ..)) (kid_nodes_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- **an operator's node**: its shape, its type, and that the rules make the same one -/
theorem mkBin_node {op : Nat} {st st' : St} {k : List Frame} (h10 : op ≤ 10) (h : stepF (.mkBin op) st = some (k, st')) :
    k = [] ∧ ∃ y x r w ar, st.vals = y :: x :: r ∧ st' = { st with vals := w :: r, arena := st.arena ++ ar } ∧ ShNN w.sh ∧ w.pend = false ∧
      (∀ u, u ∈ nodes x ∨ u ∈ nodes y → u ∈ nodes w) ∧
      ∀ {tx ty}, TyRel x tx → TyRel y ty → x.pend = false → y.pend = false → tx ≠ .bot → ty ≠ .bot →
        isNum tx = true ∧ ∃ t, binTy op x.toNd tx y.toNd ty = some (w.toNd, t) ∧ TyRel w t ∧ PT w := by
  obtain ⟨rfl, y, x, r, e, ⟨⟨hx, hy⟩, rfl⟩ | ⟨-, hj, rfl⟩ | ⟨hj, ho, rfl⟩⟩ := mkBin_inv h
  · refine ⟨rfl, y, x, r, _, _, e, rfl, fun s h => by cases h; rfl, rfl, fun u h => ?_, fun rx ry px py bx by' => ?_⟩
    · exact h.elim (kid_nodes_sub (List.mem_cons_self ..)) (kid_nodes_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · have ux := rx.isU hx px; have uy := ry.isU hy py
      refine ⟨by unfold isNum; split <;> simp_all, .s .uw, ?_, ⟨.inl rfl, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, PT_bin _ _ _⟩
      rw [binNode_toNd (rx.notInp hx bx) (ry.notInp hy by')]; simp [binTy, ux, uy]
  · obtain ⟨hr, hs, hp⟩ := byteRN_rel op x y
    refine ⟨rfl, y, x, r, _, _, e, rfl, fun s h => by rw [hs] at h; cases h; rfl, hp, fun u h => byteRN_nodes h, fun {tx ty} rx ry px py bx by' => ?_⟩
    have hj' := joinS_b8_inv hj
    obtain ⟨x1, x2, x3⟩ := rx.b8 bx px (by rcases hj' with h | h | h <;> simp [h.1])
    obtain ⟨y1, y2, y3⟩ := ry.b8 by' py (by rcases hj' with h | h | h <;> simp [h.2])
    have key : ∃ t, binTy op x.toNd tx y.toNd ty = some ((byteRN op x y).toNd, t) ∧ t = .s .b8 := by
      refine ⟨_, ?_, rfl⟩
      rw [byteRN_toNd x3 y3]
      rcases hj' with h | h | h
      · rw [x1 h.1, y2 h.2]; rfl
      · rw [x2 h.1, y1 h.2]; rfl
      · rw [x2 h.1, y2 h.2]; rfl
    obtain ⟨t, k1, rfl⟩ := key
    refine ⟨by rcases hj' with h | h | h; rw [x1 h.1]; rfl; rw [x2 h.1]; rfl; rw [x2 h.1]; rfl, _, k1, hr, ?_⟩
    show _ = _
    rw [byteRN_toNd x3 y3, byteOp_noTail, hp]
  · obtain ⟨hr, hs, hp⟩ := natRN_rel op x y
    refine ⟨rfl, y, x, r, _, _, e, rfl, fun s h => by rw [hs] at h; cases h; rfl, hp, fun u h => natRN_nodes h, fun {tx ty} rx ry px py bx by' => ?_⟩
    have hj' := joinS_nt_inv hj
    obtain ⟨x0, x1, x2, x3⟩ := rx.nat bx px (by rcases hj' with ⟨h | h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> simp [h])
    obtain ⟨y0, y1, y2, y3⟩ := ry.nat by' py (by rcases hj' with ⟨h | h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> simp [h'])
    obtain ⟨k1, k2⟩ := natRN_toNd (op := op) (by omega) x3 y3
    have key : isNum tx = true ∧ isNum ty = true ∧ tx.join ty = some (.s .nt) ∧ ¬ (isU tx = true ∧ isU ty = true) := by
      rcases hj' with ⟨h | h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩
      · rw [x0 h, y2 h']; decide
      · rw [x1 h, y2 h']; decide
      · rw [x2 h, y0 h']; decide
      · rw [x2 h, y1 h']; decide
      · rw [x2 h, y2 h']; decide
    obtain ⟨n1, n2, n3, n4⟩ := key
    refine ⟨n1, .s .nt, ?_, hr, ?_⟩
    · unfold binTy
      rw [ite_eq_right n4, n3, ite_eq_right (by simp), ite_eq_left ⟨n2, rfl⟩, k1]; rfl
    · show _ = _
      rw [k2, hp]

theorem loop_sound : ∀ n, (∀ n' < n, BinSpec n') → LoopSpec n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihL =>
  intro IHB m ks st fin cx a rest ta h hv hc hnn hna ha
  match n, h with
  | 0, h => exact absurd h.zero_nil.1 (by simp)
  | n + 1, h =>
  obtain ⟨k, st1, hs, h1⟩ := h.head
  rcases binLoop_inv hs with ⟨hk0, hst, hlt⟩ | ⟨t, r, op, p, top, rest', ht, hop, hmp, hv', hpend, rfl, hk⟩
  · -- no operator of precedence ≥ m: the loop returns `a`
    rw [hk0, hst] at h1
    refine ⟨a, st, n, by omega, ⟨hv, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩, fun u hu => hu, h1, hlt, hna, fun _ => ⟨rfl, rfl, rfl⟩,
      fun hvt => ⟨ta, (ha hvt).1, (ha hvt).2, fun f hf => ?_⟩⟩
    exact pLoop_stop (by omega) hlt
  · rw [hv] at hv'; injection hv' with htop hrest; subst htop hrest
    subst hk
    -- operator with a parsed right operand
    simp only [List.cons_append, List.nil_append] at h1
    obtain ⟨y, st2, n2, hn2, hp2, hlt2, h2, _, _, hspec2⟩ :=
      IHB n (by omega) (p + 1) (.mkBin op :: .binLoop m :: ks) _ fin cx h1 (CxRel.transport hc rfl rfl rfl rfl) (CxNN.transport hnn rfl rfl rfl)
    match n2, h2 with
    | 0, h2 => exact absurd h2.zero_nil.1 (by simp)
    | n2 + 1, h2 =>
    obtain ⟨k3, st3, hs3, h3⟩ := h2.head
    obtain ⟨hk3, y', x, rest3, w, ar, hv3, hst3, hnw, hpw, hsubw, hrw⟩ := mkBin_node (by have := hop; unfold opInfo at this; split at this <;> simp at this <;> omega) hs3
    subst hk3
    rw [hp2.vals] at hv3
    simp only [hv, List.cons.injEq] at hv3
    obtain ⟨rfl, rfl, rfl⟩ := hv3
    simp only [List.nil_append] at h3
    have hc3 : CxRel st3 cx := CxRel.transport hc (by rw [hst3]; exact hp2.binds) (by rw [hst3]; exact hp2.defs) (by rw [hst3]; exact hp2.cur) (by rw [hst3]; exact hp2.arm)
    have hv3' : st3.vals = w :: rest := by rw [hst3]
    have hrows1 : rows ({ st with toks := r } : St) = rows st := rfl
    have hrows : rows st3 = rows st := by simp [hst3, rows, hp2.defs, hp2.cur]
    -- the type the rules give the node
    have hty3 : ∃ t3, VT (rows st3) w → TyRel w t3 ∧ PT w ∧ isNum ta = true ∧
        ∃ tyy, (∀ f, 4 * r.length + 3 ≤ f → pBin f cx false (p + 1) r st.nx = some (y.toNd, tyy, st2.toks, st2.nx)) ∧ binTy op a.toNd ta y.toNd tyy = some (w.toNd, t3) := by
      by_cases hvb : VT (rows st) w
      · obtain ⟨hta, -⟩ := ha (fun u hu => hvb u (hsubw u (.inl hu)))
        obtain ⟨tyy, htyy, hpty, hfy⟩ := hspec2 (by rw [hrows1]; exact fun u hu => hvb u (hsubw u (.inr hu)))
        have hpy := hfy _ (Nat.le_refl _)
        obtain ⟨q1, t3, q2, q3, q4⟩ := hrw hta htyy hpend (pend_ofB hpty hpy) (by rintro rfl; have := hta; simp [TyRel] at this; rw [this] at hpend; cases hpend)
          ((nobot _).2.1 _ _ _ _ _ hpy)
        exact ⟨t3, fun _ => ⟨q3, q4, q1, tyy, hfy, q2⟩⟩
      · exact ⟨.lit, fun h => absurd (hrows ▸ h) hvb⟩
    obtain ⟨t3, hty3⟩ := hty3
    obtain ⟨v, st', n', hn', hp, hsub, hrun, hstop, hnv, hstay, hspec⟩ :=
      ihL n2 (by omega) (fun n'' hn'' => IHB n'' (by omega)) m ks _ fin cx _ _ t3 h3 hv3' hc3
        (CxNN.transport hnn (by rw [hst3]; exact hp2.binds) (by rw [hst3]; exact hp2.defs) (by rw [hst3]; exact hp2.cur))
        hnw (fun h => ⟨(hty3 h).1, (hty3 h).2.1⟩)
    rw [hrows] at hspec
    have hsubb : ∀ u ∈ nodes w, u ∈ nodes v := hsub
    refine ⟨v, st', n', by omega, ⟨hp.vals, by rw [hp.binds, hst3]; exact hp2.binds, by rw [hp.defs, hst3]; exact hp2.defs,
      by rw [hp.cur, hst3]; exact hp2.cur, by rw [hp.arm, hst3]; exact hp2.arm, by rw [hp.all, hst3]; exact hp2.all, ?_, ?_, by rw [hp.out, hst3]; exact hp2.out⟩,
      fun u hu => hsubb u (hsubw u (.inl hu)), hrun, hstop, hnv, (fun hS => absurd (hS t _ op p ht hop) (by omega)), fun hvt => ?_⟩
    · have h1' := hp.toks; have h2' := hp2.toks; rw [hst3] at h1'; simp [ht] at h1' h2' hlt2 ⊢; omega
    · have h1' := hp.nx; have h2' := hp2.nx; rw [hst3] at h1'; simp at h1' h2' ⊢; omega
    obtain ⟨ty, hty, hpt, hf⟩ := hspec hvt
    refine ⟨ty, hty, hpt, fun f hf' => ?_⟩
    obtain ⟨-, -, hu, tyy, hfy, hbt⟩ := hty3 (by rw [hrows]; exact fun u hu => hvt u (hsubb u hu))
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hpy := hfy g (by simp [ht] at hf' ⊢; omega)
    rw [ht, pLoop.eq_def]; simp only [hop]
    rw [ite_eq_right (by omega), ite_eq_left hu, hpy]; simp only [Option.bind_some, hbt]
    have := hf g (by rw [hst3]; simp [ht] at hf' hlt2 ⊢; omega)
    rw [hst3] at this
    exact this

end ParRun
