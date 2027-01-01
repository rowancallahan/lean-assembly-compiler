/- **Why a push asks for no room.**  A def's start and new list memory leave 2,000 bytes free below the stack, and no def has more than 250 words
open at once (`Dp`, checked by Gen's width pass g53), so the next push always fits.
`svG` is the kinded semantics `svF` with one difference: a push without room is `.stuck`, not `.room` (the code has no question there, so the node
theorem promises nothing for it).  `op_sv`: while 2,000 bytes less the open words are free, the two are equal. -/
import Nano.SelfHost.Bridge.SemX
namespace Templates
open CallProbe ParSpec

/-! ## the semantics where a push without room is `.stuck` -/
def leafG (V : Env → UInt64) : SemWX := fun env sp H => if H.top + 8 ≤ sp then .ok ([V env], H) else .error .stuck
def localG (k : Nat) : Nat → SemWX
  | 0 => nilF
  | w + 1 => pairF 1 (leafG (fun env => env k)) (localG (k + 1) w)
def primSG (K : SC) (pn : Nat) (SA : SemWX) : SemWX := if pn = 1 ∨ pn = 3 then leafG (fun _ => K.c29) else primSF K pn SA
mutual
def svG (K : SC) (fsX : Nat → SemDX) : Nd → SemWX
  | .const v => leafG (fun _ => v)
  | .loc s w => localG s w
  | .bin op a b => fin2F (pairF 1 (svG K fsX a) (rightF b (svG K fsX b))) (fun a b sp H => ofO .stuck (aluF2 op a b sp H))
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifF 3 (pairF 1 (localG s 1) (rightF (.loc s' 1) (localG s' 1))) (svG K fsX t) (svG K fsX e)
    | none => ifF c (pairF 1 (svG K fsX a) (rightF b (svG K fsX b))) (svG K fsX t) (svG K fsX e)
  | .letE s w v b => letF s w (letVF K.hb (frV w v) (svG K fsX v)) (svG K fsX b)
  | .pair cs => svLG K fsX cs
  | .call id as => callF (K.npwOf id) (svLG K fsX as) (fsX id)
  | .prim pn as => primSG K pn (svLG K fsX as)
  | .loop z s => loopF K.p (stG K fsX z) (stG K fsX s)
  | .cont _ => fun _ _ _ => .error .stuck
def stG (K : SC) (fsX : Nat → SemDX) : Nd → SemTX
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifTF 3 (pairF 1 (localG s 1) (rightF (.loc s' 1) (localG s' 1))) (stG K fsX t) (stG K fsX e)
    | none => ifTF c (pairF 1 (svG K fsX a) (rightF b (svG K fsX b))) (stG K fsX t) (stG K fsX e)
  | .letE s w v b => letTF s w (letVF K.hb (frV w v) (svG K fsX v)) (stG K fsX b)
  | .cont e => contF (svG K fsX e)
  | e => exitF (svG K fsX e)
def svLG (K : SC) (fsX : Nat → SemDX) : List Nd → SemWX
  | [] => nilF
  | c :: cs => pairF (wd K c) (svG K fsX c) (svLG K fsX cs)
end

/-! ## the same outcomes with the kind forgotten -/
theorem oW_leafG (V : Env → UInt64) : oW (leafG V) = leafS V := by
  funext env sp H; simp only [oW, leafG, leafS]; split <;> rfl
theorem oW_localG (k : Nat) : ∀ w, oW (localG k w) = localS k w
  | 0 => rfl
  | w + 1 => by simp only [localG, localS, oW_pair, oW_leafG, oW_localG (k + 1) w]
theorem oW_primSG (K : SC) (pn : Nat) (SA : SemWX) : oW (primSG K pn SA) = primS K pn (oW SA) := by
  unfold primSG; split
  · rename_i h; rw [oW_leafG]; simp [primS, h]
  · exact oW_primS K pn SA
mutual
theorem oW_svG (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) : ∀ e : Nd, oW (svG K fsX e) = sv K e
  | .const v => by simp only [svG, sv, oW_leafG]
  | .loc s w => by simp only [svG, sv, oW_localG]
  | .bin op a b => by simp only [svG, sv, oW_fin2, oW_pair, oW_right, oW_svG K fsX hf a, oW_svG K fsX hf b, toO_ofO]
  | .ite c a b t e => by
    simp only [svG, sv]
    split
    next s s' hs => simp only [hs, oW_if, oW_pair, oW_right, oW_localG, oW_svG K fsX hf t, oW_svG K fsX hf e]
    next hs => simp only [hs, oW_if, oW_pair, oW_right, oW_svG K fsX hf a, oW_svG K fsX hf b, oW_svG K fsX hf t, oW_svG K fsX hf e]
  | .letE s w v b => by simp only [svG, sv, oW_let, oW_letV, oW_svG K fsX hf v, oW_svG K fsX hf b]
  | .pair cs => by simp only [svG, sv, oW_svLG K fsX hf cs]
  | .call id as => by simp only [svG, sv, oW_call, oW_svLG K fsX hf as, hf]
  | .prim pn as => by simp only [svG, sv, oW_primSG, oW_svLG K fsX hf as]
  | .loop z s => by simp only [svG, sv, oW_loop, oT_stG K fsX hf z, oT_stG K fsX hf s]
  | .cont _ => by funext env sp H; simp [oW, svG, sv]
theorem oT_stG (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) : ∀ e : Nd, oT (stG K fsX e) = st K e
  | .ite c a b t e => by
    simp only [stG, st]
    split
    next s s' hs => simp only [hs, oT_if, oW_pair, oW_right, oW_localG, oT_stG K fsX hf t, oT_stG K fsX hf e]
    next hs => simp only [hs, oT_if, oW_pair, oW_right, oW_svG K fsX hf a, oW_svG K fsX hf b, oT_stG K fsX hf t, oT_stG K fsX hf e]
  | .letE s w v b => by simp only [stG, st, oT_let, oW_letV, oW_svG K fsX hf v, oT_stG K fsX hf b]
  | .cont e => by simp only [stG, st, oT_cont, oW_svG K fsX hf e]
  | .const v => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.const v)]
  | .loc s w => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.loc s w)]
  | .bin op a b => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.bin op a b)]
  | .pair cs => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.pair cs)]
  | .call id as => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.call id as)]
  | .prim pn as => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.prim pn as)]
  | .loop z s => by simp only [stG, st, oT_exit, oW_svG K fsX hf (.loop z s)]
theorem oW_svLG (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) : ∀ cs : List Nd, oW (svLG K fsX cs) = svL K cs
  | [] => by simp only [svLG, svL, oW_nil]
  | c :: cs => by simp only [svLG, svL, oW_pair, oW_svG K fsX hf c, oW_svLG K fsX hf cs]
end

/-! ## what stays free -/
theorem keep_give {hb : Nat} {b : UInt64} {H H' : Hp} (h : giveS hb b H = some H') : H'.top = H.top := by
  unfold giveS at h; split at h
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, e1⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e1; rfl
  · cases h
theorem Kept.refl {sp : Nat} {H : Hp} : Kept sp H H := .inl (Nat.le_refl _)
theorem Kept.trans {sp sp' : Nat} {H H1 H2 : Hp} (a : Kept sp H H1) (b : Kept sp' H1 H2) (h : sp' ≤ sp) : Kept sp H H2 := by unfold Kept at *; omega
/-- `o` words are open: with them, 2,000 bytes are free -/
def Gap (o sp : Nat) (H : Hp) : Prop := H.top + 2000 ≤ sp + 8 * o
theorem Gap.kept {o sp : Nat} {H H' : Hp} (g : Gap o sp H) (k : Kept sp H H') : Gap o sp H' := by unfold Gap Kept at *; omega
theorem Gap.push {o sp : Nat} {H : Hp} (g : Gap o sp H) (w : Nat) : Gap (o + w) (sp - 8 * w) H := by unfold Gap at *; omega

/-- with `o` words open `S` and `S'` have the same outcomes, and what `S'` leaves is kept -/
structure Cl {α : Type} (o : Nat) (S S' : Env → Nat → Hp → Except Fail (α × Hp)) : Prop where
  eq : ∀ env sp H, Gap o sp H → S env sp H = S' env sp H
  keep : ∀ env sp H r, S' env sp H = .ok r → Kept sp H r.2

theorem ok_bind {α β : Type} {x : Except Fail α} {f : α → Except Fail β} {b : β} (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h
theorem ok_map {α β : Type} {x : Except Fail α} {f : α → β} {b : β} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩
  | error e => cases h
theorem ok_ofO {α : Type} {f : Fail} {x : Option α} {a : α} (h : ofO f x = .ok a) : x = some a := by
  cases x with
  | some b => cases h; rfl
  | none => cases h

/-- the two run alike up to a point, and then go on alike -/
theorem bind_eq {α β : Type} {x y : Except Fail α} {f g : α → Except Fail β} (h : x = y) (hf : ∀ a, y = .ok a → f a = g a) : x.bind f = y.bind g := by
  subst h; cases x with
  | ok a => exact hf a rfl
  | error e => rfl

section
variable {α : Type} {o : Nat} {S S' SA SA' SB SB' : SemWX} {T T' TB TB' : SemTX}

theorem Cl.same (h : ∀ env sp H r, S env sp H = .ok r → Kept sp H r.2) : Cl o S S := ⟨fun _ _ _ _ => rfl, h⟩
theorem cl_leaf (V : Env → UInt64) (h : o + 1 ≤ 250) : Cl o (leafG V) (leafF V) :=
  ⟨fun env sp H g => by unfold Gap at g; simp only [leafG, leafF]; rw [ite_eq_left (by omega), ite_eq_left (by omega)],
   fun env sp H r e => by unfold leafF at e; split at e <;> cases e; exact .refl⟩
theorem cl_nil : Cl o nilF nilF := .same fun _ _ _ _ e => by cases e; exact .refl
theorem cl_pair {w : Nat} (a : Cl o SA SA') (b : Cl (o + w) SB SB') : Cl o (pairF w SA SB) (pairF w SA' SB') where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun r e => bind_eq (b.eq _ _ _ ((g.kept (a.keep _ _ _ _ e)).push w)) fun _ _ => rfl
  keep := fun env sp H r e => by
    obtain ⟨r1, e1, e⟩ := ok_bind e; obtain ⟨r2, e2, e⟩ := ok_bind e; cases e
    exact (a.keep _ _ _ _ e1).trans (show Kept (sp - 8 * w) r1.2 r2.2 from b.keep _ _ _ _ e2) (by omega)
theorem cl_local : ∀ (w k o : Nat), o + w ≤ 250 → Cl o (localG k w) (localF k w)
  | 0, _, _, _ => cl_nil
  | w + 1, k, o, h => cl_pair (cl_leaf _ (by omega)) (cl_local w (k + 1) (o + 1) (by omega))
theorem cl_right (b : Nd) (h : Cl o S S') : Cl o (rightF b S) (rightF b S') := by
  unfold rightF; split
  · exact .same fun _ _ _ _ e => by cases e; exact .refl
  · exact h
theorem cl_letV (hb : Nat) (j : Option Nat) (h : Cl o S S') : Cl o (letVF hb j S) (letVF hb j S') := by
  cases j with
  | none => exact h
  | some j =>
    refine .same fun env sp H r e => ?_
    obtain ⟨_, -, e1⟩ := Option.bind_eq_some_iff.1 (ok_ofO e); obtain ⟨H', e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    exact .inl (Nat.le_of_eq (keep_give e2))
theorem cl_call {pa : Nat} {Sd : SemDX} (a : Cl o S S') (hd : ∀ xs sp H r, Sd xs sp H = .ok r → Kept sp H r.2) : Cl o (callF pa S Sd) (callF pa S' Sd) where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun _ _ => rfl
  keep := fun env sp H r e => by
    obtain ⟨r1, e1, e⟩ := ok_bind e
    exact (a.keep _ _ _ _ e1).trans (hd _ (sp - 8 * pa) _ _ e) (by omega)
theorem cl_fin1 {F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (a : Cl o S S') (hF : ∀ x sp H r, F x sp H = .ok r → Kept sp H r.2) :
    Cl o (fin1F S F) (fin1F S' F) where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun _ _ => rfl
  keep := fun env sp H r e => by
    obtain ⟨⟨l, H1⟩, e1, e⟩ := ok_bind e; simp only at e; split at e
    · obtain ⟨x, e2, rfl⟩ := ok_map e; exact (a.keep _ _ _ _ e1).trans (hF _ _ _ _ e2) (by omega)
    · cases e
theorem cl_fin2 {F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (a : Cl o S S') (hF : ∀ x y sp H r, F x y sp H = .ok r → Kept sp H r.2) :
    Cl o (fin2F S F) (fin2F S' F) where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun _ _ => rfl
  keep := fun env sp H r e => by
    obtain ⟨⟨l, H1⟩, e1, e⟩ := ok_bind e; simp only at e; split at e
    · obtain ⟨x, e2, rfl⟩ := ok_map e; exact (a.keep _ _ _ _ e1).trans (hF _ _ _ _ _ e2) (by omega)
    · cases e
theorem cl_fin3 {F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (a : Cl o S S')
    (hF : ∀ x y z sp H r, F x y z sp H = .ok r → Kept sp H r.2) : Cl o (fin3F S F) (fin3F S' F) where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun _ _ => rfl
  keep := fun env sp H r e => by
    obtain ⟨⟨l, H1⟩, e1, e⟩ := ok_bind e; simp only at e; split at e
    · obtain ⟨x, e2, rfl⟩ := ok_map e; exact (a.keep _ _ _ _ e1).trans (hF _ _ _ _ _ _ e2) (by omega)
    · cases e
theorem cl_if {c : Nat} (p : Cl o S S') (a : Cl o SA SA') (b : Cl o SB SB') : Cl o (ifF c S SA SB) (ifF c S' SA' SB') where
  eq := fun env sp H g => bind_eq (p.eq env sp H g) fun r e => by
    have g' := g.kept (p.keep _ _ _ _ e)
    split
    · split
      · exact a.eq _ _ _ g'
      · exact b.eq _ _ _ g'
    · rfl
  keep := fun env sp H r e => by
    obtain ⟨⟨l, H1⟩, e1, e⟩ := ok_bind e; have k := p.keep _ _ _ _ e1; simp only at e; split at e
    · split at e
      · exact k.trans (a.keep _ _ _ _ e) (Nat.le_refl _)
      · exact k.trans (b.keep _ _ _ _ e) (Nat.le_refl _)
    · cases e
theorem cl_ifT {c : Nat} (p : Cl o S S') (a : Cl o T T') (b : Cl o TB TB') : Cl o (ifTF c S T TB) (ifTF c S' T' TB') where
  eq := fun env sp H g => bind_eq (p.eq env sp H g) fun r e => by
    have g' := g.kept (p.keep _ _ _ _ e)
    split
    · split
      · exact a.eq _ _ _ g'
      · exact b.eq _ _ _ g'
    · rfl
  keep := fun env sp H r e => by
    obtain ⟨⟨l, H1⟩, e1, e⟩ := ok_bind e; have k := p.keep _ _ _ _ e1; simp only at e; split at e
    · split at e
      · exact k.trans (a.keep _ _ _ _ e) (Nat.le_refl _)
      · exact k.trans (b.keep _ _ _ _ e) (Nat.le_refl _)
    · cases e
theorem cl_let {k w : Nat} (a : Cl o SA SA') (b : Cl o SB SB') : Cl o (letF k w SA SB) (letF k w SA' SB') where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun r e => b.eq _ _ _ (g.kept (a.keep _ _ _ _ e))
  keep := fun env sp H r e => by
    obtain ⟨r1, e1, e⟩ := ok_bind e; exact (a.keep _ _ _ _ e1).trans (b.keep _ _ _ _ e) (Nat.le_refl _)
theorem cl_letT {k w : Nat} (a : Cl o SA SA') (b : Cl o T T') : Cl o (letTF k w SA T) (letTF k w SA' T') where
  eq := fun env sp H g => bind_eq (a.eq env sp H g) fun r e => b.eq _ _ _ (g.kept (a.keep _ _ _ _ e))
  keep := fun env sp H r e => by
    obtain ⟨r1, e1, e⟩ := ok_bind e; exact (a.keep _ _ _ _ e1).trans (b.keep _ _ _ _ e) (Nat.le_refl _)
theorem cl_exit (a : Cl o S S') : Cl o (exitF S) (exitF S') where
  eq := fun env sp H g => by simp only [exitF, a.eq env sp H g]
  keep := fun env sp H r e => by obtain ⟨x, e1, rfl⟩ := ok_map e; exact a.keep _ _ _ _ e1
theorem cl_cont (a : Cl o S S') : Cl o (contF S) (contF S') where
  eq := fun env sp H g => by simp only [contF, a.eq env sp H g]
  keep := fun env sp H r e => by obtain ⟨x, e1, rfl⟩ := ok_map e; exact a.keep _ _ _ _ e1
theorem cl_loopGo {p : Nat} (a : Cl o T T') (b : Cl o TB TB') (sp : Nat) : ∀ (n : Nat) (env : Env) (H : Hp),
    (Gap o sp H → loopGoF p T TB sp n env H = loopGoF p T' TB' sp n env H) ∧ ∀ r, loopGoF p T' TB' sp n env H = .ok r → Kept sp H r.2 := by
  have ex : ∀ (env : Env) (H : Hp), (Gap o sp H → (T env sp H).bind exitOnlyF = (T' env sp H).bind exitOnlyF) ∧
      ∀ r, (T' env sp H).bind exitOnlyF = .ok r → Kept sp H r.2 := fun env H =>
    ⟨fun g => bind_eq (a.eq env sp H g) fun _ _ => rfl, fun r e => by
      obtain ⟨⟨t, H1⟩, e1, e⟩ := ok_bind e; cases t with
      | inl vs => cases e; exact a.keep _ _ _ _ e1
      | inr st => cases e⟩
  intro n; induction n with
  | zero =>
    intro env H; unfold loopGoF; split
    · exact ex env H
    · exact ⟨fun _ => rfl, fun _ e => by cases e⟩
  | succ n ih =>
    intro env H; unfold loopGoF; split
    · exact ex env H
    · refine ⟨fun g => bind_eq (b.eq _ sp H g) fun r e => ?_, fun r e => ?_⟩
      · obtain ⟨t, H1⟩ := r; cases t with
        | inl vs => rfl
        | inr st => exact (ih _ H1).1 (g.kept (b.keep _ _ _ _ e))
      · obtain ⟨⟨t, H1⟩, e1, e⟩ := ok_bind e; have k := b.keep _ _ _ _ e1; cases t with
        | inl vs => cases e; exact k
        | inr st => exact k.trans ((ih _ H1).2 _ e) (Nat.le_refl _)
theorem cl_loop {p : Nat} (a : Cl o T T') (b : Cl o TB TB') : Cl o (loopF p T TB) (loopF p T' TB') :=
  ⟨fun env sp H => (cl_loopGo a b sp _ env H).1, fun env sp H => (cl_loopGo a b sp _ env H).2⟩
end

/-! ## the prims -/
theorem keep_take {hb i sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : takeF hb i sp H = .ok r) : Kept sp H r.2 := by
  have h : takeS hb i sp H = some r := by rw [← takeF_ok, h]; rfl
  unfold takeS at h; split at h
  case isFalse => cases h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · unfold newS at h; split at h
    · rename_i c; cases h; exact .inr c.1
    · cases h
  · split at h
    · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact .refl
    · cases h
theorem copyH_top (a b r : Nat) (H : Hp) : (copyH a b r H).top = H.top := rfl
theorem keep_grow {hb : Nat} {b : UInt64} {n sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : growF hb b n sp H = .ok r) : Kept sp H r.2 := by
  obtain ⟨i, -, h⟩ := ok_bind h; split at h
  · obtain ⟨t, ht, h⟩ := ok_bind h
    have h1 := ok_ofO h; unfold moveS at h1; split at h1
    · obtain ⟨H', h2, rfl⟩ := Option.map_eq_some_iff.1 h1
      have := keep_give h2; have k := keep_take ht; rw [copyH_top] at this; unfold Kept at *; simp only; omega
    · cases h1
  · cases h
theorem keep_push {hb : Nat} {b x : UInt64} {sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : bpushFF hb b x sp H = .ok r) : Kept sp H r.2 := by
  obtain ⟨lc, -, h⟩ := ok_bind h; split at h
  · cases h; exact .refl
  split at h
  · cases h
  · obtain ⟨t, ht, rfl⟩ := ok_map h; exact (keep_grow ht : Kept sp H t.2)
theorem cl_prim {K : SC} {o : Nat} {S S' : SemWX} (pn : Nat) (h : o + 1 ≤ 250) (a : Cl o S S') : Cl o (primSG K pn S) (primSF K pn S') := by
  unfold primSG; split
  · rename_i q; unfold primSF; rw [ite_eq_left q]; exact cl_leaf _ h
  rename_i q; unfold primSF; rw [ite_eq_right q, ite_eq_right q]
  split
  · exact .same fun env sp H r e => by obtain ⟨x, e1, rfl⟩ := ok_map e; exact keep_take e1
  split
  · refine cl_fin1 a fun x sp H r e => ?_
    have e := ok_ofO e; unfold primF1 at e; split at e
    · cases e; exact .refl
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact .refl
  split
  · refine cl_fin3 a fun x y z sp H r e => ?_
    obtain ⟨lc, -, e⟩ := Option.bind_eq_some_iff.1 (ok_ofO e); split at e
    · split at e <;> cases e; exact .refl
    · cases e; exact .refl
  · refine cl_fin2 a fun x y sp H r e => ?_
    unfold primF2F at e; split at e
    · obtain ⟨n, -, e⟩ := Option.bind_eq_some_iff.1 (ok_ofO e); split at e
      · split at e
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact .refl
        · cases e
      · cases e; exact .refl
    · split at e
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (ok_ofO e); exact .refl
      · exact keep_push e

/-! ## the nodes -/
section
variable (K : SC) {fsX : Nat → SemDX} (hf : ∀ id xs sp H r, fsX id xs sp H = .ok r → Kept sp H r.2)
include hf
mutual
/-- **no push of a node runs out of room**, when with the words open 2,000 bytes are free and at most 250 words are ever open -/
theorem op_sv : ∀ (e : Nd) (o : Nat), o + Dp K e ≤ 250 → Cl o (svG K fsX e) (svF K fsX e)
  | .const v, o, h => by simp only [svG, svF, Dp] at h ⊢; exact cl_leaf _ h
  | .loc s w, o, h => by simp only [svG, svF, Dp] at h ⊢; exact cl_local w s o h
  | .bin op a b, o, h => by
    simp only [svG, svF, Dp] at h ⊢
    exact cl_fin2 (cl_pair (op_sv a o (by omega)) (cl_right b (op_sv b (o + 1) (by omega)))) fun _ _ _ _ _ e => by cases ok_ofO e; exact .refl
  | .ite c a b t e, o, h => by
    simp only [svG, svF, Dp] at h ⊢
    split
    next s s' hs =>
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hs; simp only [Dp] at h
      exact cl_if (cl_pair (cl_local 1 s o (by omega)) (cl_right _ (cl_local 1 s' (o + 1) (by omega)))) (op_sv t o (by omega)) (op_sv e o (by omega))
    next hs => simp only [hs]; exact cl_if (cl_pair (op_sv a o (by omega)) (cl_right b (op_sv b (o + 1) (by omega)))) (op_sv t o (by omega)) (op_sv e o (by omega))
  | .letE s w v b, o, h => by
    simp only [svG, svF, Dp] at h ⊢; exact cl_let (cl_letV _ _ (op_sv v o (by omega))) (op_sv b o (by omega))
  | .pair cs, o, h => by simp only [svG, svF, Dp] at h ⊢; exact op_svL cs o h
  | .call id as, o, h => by simp only [svG, svF, Dp] at h ⊢; exact cl_call (op_svL as o h) (hf id)
  | .prim pn as, o, h => by simp only [svG, svF, Dp] at h ⊢; exact cl_prim pn (by omega) (op_svL as o (by omega))
  | .loop z s, o, h => by simp only [svG, svF, Dp] at h ⊢; exact cl_loop (op_st z o (by omega)) (op_st s o (by omega))
  | .cont _, o, h => by simp only [svG, svF]; exact .same fun _ _ _ _ e => by cases e
termination_by e => 2 * sizeOf e
theorem op_st : ∀ (e : Nd) (o : Nat), o + Dp K e ≤ 250 → Cl o (stG K fsX e) (stF K fsX e)
  | .ite c a b t e, o, h => by
    simp only [stG, stF, Dp] at h ⊢
    split
    next s s' hs =>
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hs; simp only [Dp] at h
      exact cl_ifT (cl_pair (cl_local 1 s o (by omega)) (cl_right _ (cl_local 1 s' (o + 1) (by omega)))) (op_st t o (by omega)) (op_st e o (by omega))
    next hs => simp only [hs]; exact cl_ifT (cl_pair (op_sv a o (by omega)) (cl_right b (op_sv b (o + 1) (by omega)))) (op_st t o (by omega)) (op_st e o (by omega))
  | .letE s w v b, o, h => by
    simp only [stG, stF, Dp] at h ⊢; exact cl_letT (cl_letV _ _ (op_sv v o (by omega))) (op_st b o (by omega))
  | .cont e, o, h => by simp only [stG, stF, Dp] at h ⊢; exact cl_cont (op_sv e o h)
  | .const v, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .loc s w, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .bin op a b, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .pair cs, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .call id as, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .prim pn as, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
  | .loop z s, o, h => by simp only [stG, stF]; exact cl_exit (op_sv _ o h)
termination_by e => 2 * sizeOf e + 1
theorem op_svL : ∀ (cs : List Nd) (o : Nat), o + DpL K cs ≤ 250 → Cl o (svLG K fsX cs) (svLF K fsX cs)
  | [], _, _ => by simp only [svLG, svLF]; exact cl_nil
  | c :: cs, o, h => by
    simp only [svLG, svLF, DpL] at h ⊢; exact cl_pair (op_sv c o (by omega)) (op_svL cs (o + wd K c) (by omega))
termination_by cs => 2 * sizeOf cs
end
end

/-! ## a def -/

/-- a def keeps the room, whatever its body has open -/
theorem keep_def {p nl : Nat} {S S' : SemWX} {o : Nat} (h : Cl o S S') {xs : List UInt64} {sp : Nat} {H : Hp} {r : List UInt64 × Hp}
    (e : defSF p nl S' xs sp H = .ok r) : Kept sp H r.2 := by
  unfold defSF at e; split at e
  · exact Kept.trans .refl (h.keep _ _ _ _ e) (by omega)
  · cases e
/-- **a def whose body has at most 250 words open**: its start leaves the room that all its pushes need -/
theorem def_open {p nl : Nat} {S S' : SemWX} (h : Cl 0 S S') : defSF p nl S = defSF p nl S' := by
  funext xs sp H; unfold defSF; split
  · exact h.eq _ _ _ (by unfold Gap; omega)
  · rfl
end Templates
