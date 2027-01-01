/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The box's program never runs out of work memory: 1000000 bytes are enough for every input. Only
`out` (def 3) and `blk` (def 6) make lists, and they are called only in tail position, so all other
parts leave the heap as it is. -/
import Link.Parses
import Nano.Tests.AuditSpace

set_option maxRecDepth 100000

namespace Link
open Templates NanoMain ParSpec Proven.Top

/-- the result is the given heap with some values, or a failure that is not `room` -/
def Keep (H : Hp) (r : Except Fail (List UInt64 × Hp)) : Prop :=
  (∃ vs, r = .ok (vs, H)) ∨ ∃ f, f ≠ Fail.room ∧ r = .error f
def KeepT (H : Hp) (r : Except Fail (TRes × Hp)) : Prop :=
  (∃ t, r = .ok (t, H)) ∨ ∃ f, f ≠ Fail.room ∧ r = .error f

theorem Keep.ok (H : Hp) (vs : List UInt64) : Keep H (.ok (vs, H)) := .inl ⟨vs, rfl⟩
theorem Keep.stuck (H : Hp) : Keep H (.error .stuck) := .inr ⟨_, by decide, rfl⟩
theorem KeepT.stuck (H : Hp) : KeepT H (.error .stuck) := .inr ⟨_, by decide, rfl⟩

theorem Keep.bind {H : Hp} {r : Except Fail (List UInt64 × Hp)}
    {k : List UInt64 × Hp → Except Fail (List UInt64 × Hp)} (h : Keep H r) (g : ∀ vs, Keep H (k (vs, H))) :
    Keep H (r.bind k) := by
  rcases h with ⟨vs, rfl⟩ | ⟨f, hf, rfl⟩
  · exact g vs
  · exact .inr ⟨f, hf, rfl⟩
theorem Keep.bindT {H : Hp} {r : Except Fail (List UInt64 × Hp)}
    {k : List UInt64 × Hp → Except Fail (TRes × Hp)} (h : Keep H r) (g : ∀ vs, KeepT H (k (vs, H))) :
    KeepT H (r.bind k) := by
  rcases h with ⟨vs, rfl⟩ | ⟨f, hf, rfl⟩
  · exact g vs
  · exact .inr ⟨f, hf, rfl⟩

theorem keep_fin2 {H : Hp} {SP : SemWX} {F env sp} (h : Keep H (SP env sp H))
    (g : ∀ a b s, (∃ x, F a b s H = .ok (x, H)) ∨ F a b s H = .error .stuck) : Keep H (fin2F SP F env sp H) := by
  refine h.bind fun vs => ?_
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> dsimp only <;> try exact Keep.stuck _
  rcases g a b (sp - 16) with ⟨x, e⟩ | e <;> rw [e]
  · exact Keep.ok _ _
  · exact Keep.stuck _

theorem keep_fin1 {H : Hp} {SP : SemWX} {F env sp} (h : Keep H (SP env sp H))
    (g : ∀ a s, (∃ x, F a s H = .ok (x, H)) ∨ F a s H = .error .stuck) : Keep H (fin1F SP F env sp H) := by
  refine h.bind fun vs => ?_
  rcases vs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> dsimp only <;> try exact Keep.stuck _
  rcases g a (sp - 8) with ⟨x, e⟩ | e <;> rw [e]
  · exact Keep.ok _ _
  · exact Keep.stuck _

theorem ofO_keep (H : Hp) (o : Option (UInt64 × Hp)) (h : ∀ p, o = some p → p.2 = H) :
    (∃ x, ofO Fail.stuck o = .ok (x, H)) ∨ ofO Fail.stuck o = .error .stuck := by
  cases o with
  | none => exact .inr rfl
  | some p =>
    obtain ⟨x, H'⟩ := p
    obtain rfl : H' = H := h _ rfl
    exact .inl ⟨x, rfl⟩

/-- the defs that make no list -/
def quiet (i : Nat) : Bool := i == 0 || i == 1 || i == 4 || i == 5

/-- no list is made, and only quiet defs are called -/
def Quiet : Nd → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => Quiet a && Quiet b
  | .ite _ a b t e => Quiet a && Quiet b && Quiet t && Quiet e
  | .letE _ w v b => (frV w v).isNone && Quiet v && Quiet b
  | .pair cs => QuietL cs
  | .call i as => quiet i && QuietL as
  | .prim pn as => (pn == 1 || pn == 2) && QuietL as
  | .loop z s => Quiet z && Quiet s
  | .cont e => Quiet e
where QuietL : List Nd → Bool
  | [] => true
  | c :: cs => Quiet c && QuietL cs

/-- stack that `e` needs, if a call of def `i` needs `N i` -/
def need (K : SC) (N : Nat → Nat) : Nd → Nat
  | .const _ => 8
  | .loc _ w => 8 * w + 8
  | .bin _ a b => need K N a + need K N b + 16
  | .ite _ a b t e => need K N a + need K N b + need K N t + need K N e + 32
  | .letE _ _ v b => need K N v + need K N b
  | .pair cs => needL K N cs
  | .call i as => needL K N as + 8 * K.npwOf i + N i
  | .prim _ as => needL K N as + 8
  | .loop z s => need K N z + need K N s
  | .cont e => need K N e
where needL (K : SC) (N : Nat → Nat) : List Nd → Nat
  | [] => 0
  | c :: cs => need K N c + 8 * wd K c + needL K N cs

variable (K : SC) (N : Nat → Nat) (fsX : Nat → SemDX) (H : Hp)
  (calls : ∀ i, quiet i = true → ∀ args sp, H.top + N i ≤ sp → Keep H (fsX i args sp H))
  (rd : K.c29 = K.c29)

theorem keep_leaf (V : Env → UInt64) (env : Env) (sp : Nat) (h : H.top + 8 ≤ sp) :
    Keep H (leafF V env sp H) := by
  unfold leafF; rw [ite_eq_left h]; exact Keep.ok _ _

theorem keep_local : ∀ w k env sp, H.top + (8 * w + 8) ≤ sp → Keep H (localF k w env sp H)
  | 0, _, _, _, _ => Keep.ok _ _
  | w + 1, k, env, sp, h => by
    refine (keep_leaf H _ env sp (by omega)).bind fun vs => ?_
    exact (keep_local w (k + 1) env (sp - 8 * 1) (by omega)).bind fun _ => Keep.ok _ _

theorem keep_right (b : Nd) (S : SemWX) (env : Env) (sp : Nat) (h : Keep H (S env sp H)) :
    Keep H (rightF b S env sp H) := by
  cases e : leafR b with
  | none => rw [rightF_none e]; exact h
  | some V => rw [rightF_some e]; exact Keep.ok _ _

theorem keep_cmp {SA SB : SemWX} {env sp} (b : Nd) (a : Keep H (SA env sp H))
    (c : Keep H (SB env (sp - 8 * 1) H)) : Keep H (pairF 1 SA (rightF b SB) env sp H) :=
  a.bind fun _ => (keep_right H b SB env _ c).bind fun _ => Keep.ok _ _

include calls

mutual
theorem keep_sv : ∀ e : Nd, Quiet e = true → ∀ env sp, H.top + need K N e ≤ sp → Keep H (svF K fsX e env sp H)
  | .const v, _, env, sp, h => by
    rw [svF]; exact keep_leaf H _ env sp (by simpa [need] using h)
  | .loc s w, _, env, sp, h => by
    rw [svF]; exact keep_local H w s env sp (by simpa [need] using h)
  | .bin op a b, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true] at q; simp only [need] at h
    rw [svF]
    refine keep_fin2 (keep_cmp H b (keep_sv a q.1 env sp (by omega)) (keep_sv b q.2 env _ (by omega))) ?_
    intro x y s
    exact ofO_keep H _ fun p e => by cases e; rfl
  | .ite c a b t f, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true] at q; simp only [need] at h
    obtain ⟨⟨⟨qa, qb⟩, qt⟩, qf⟩ := q
    have T := keep_sv t qt env sp (by omega)
    have F := keep_sv f qf env sp (by omega)
    have branch : ∀ (SP : SemWX) (c' : Nat), Keep H (SP env sp H) →
        Keep H (ifF c' SP (svF K fsX t) (svF K fsX f) env sp H) := fun SP c' p => by
      refine p.bind fun vs => ?_
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> dsimp only <;> try exact Keep.stuck _
      split
      · exact T
      · exact F
    rw [svF]
    rcases sigS c a b with _ | ⟨s, s'⟩ <;> dsimp only
    · exact branch _ _ (keep_cmp H b (keep_sv a qa env sp (by omega)) (keep_sv b qb env _ (by omega)))
    · refine branch _ _ ((keep_local H 1 _ env sp (by omega)).bind fun _ => ?_)
      exact (keep_right H _ _ env _ (keep_local H 1 _ env _ (by omega))).bind fun _ => Keep.ok _ _
  | .letE s w v b, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true, Option.isNone_iff_eq_none] at q; simp only [need] at h
    rw [svF, q.1.1]
    exact (keep_sv v q.1.2 env sp (by omega)).bind fun _ => keep_sv b q.2 _ sp (by omega)
  | .pair cs, q, env, sp, h => by
    simp only [Quiet] at q; simp only [need] at h
    rw [svF]; exact keep_svL cs q env sp h
  | .call i as, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true] at q; simp only [need] at h
    rw [svF]
    refine (keep_svL as q.2 env sp (by omega)).bind fun vs => ?_
    exact calls i q.1 vs _ (by omega)
  | .prim pn as, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at q; simp only [need] at h
    rw [svF]
    unfold primSF
    rcases q.1 with rfl | rfl
    · rw [ite_eq_left (.inl rfl)]; exact keep_leaf H _ env sp (by omega)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (.inl rfl)]
      refine keep_fin1 (keep_svL as q.2 env sp (by omega)) fun a s => ?_
      exact ofO_keep H _ fun p e => by
        simp only [primF1, if_true, rdF1] at e; cases e; rfl
  | .loop z s, q, env, sp, h => by
    simp only [Quiet, Bool.and_eq_true] at q; simp only [need] at h
    rw [svF]
    have Z := fun env => keep_st z q.1 env sp (by omega)
    have S := fun env => keep_st s q.2 env sp (by omega)
    have exit : ∀ env, Keep H ((stF K fsX z env sp H).bind exitOnlyF) := fun env => by
      rcases Z env with ⟨t, e⟩ | ⟨f, hf, e⟩ <;> rw [e]
      · cases t
        · exact Keep.ok _ _
        · exact Keep.stuck _
      · exact .inr ⟨f, hf, rfl⟩
    have go : ∀ n env, Keep H (loopGoF K.p (stF K fsX z) (stF K fsX s) sp n env H) := by
      intro n
      induction n with
      | zero =>
        intro env; unfold loopGoF; split
        · exact exit env
        · exact Keep.stuck _
      | succ n ih =>
        intro env; unfold loopGoF; split
        · exact exit env
        · rcases S (decE env) with ⟨t, e⟩ | ⟨f, hf, e⟩ <;> dsimp only <;> rw [e]
          · cases t
            · exact Keep.ok _ _
            · exact ih _
          · exact .inr ⟨f, hf, rfl⟩
    exact go _ env
  | .cont _, _, _, _, _ => by rw [svF]; exact Keep.stuck _
theorem keep_st : ∀ e : Nd, Quiet e = true → ∀ env sp, H.top + need K N e ≤ sp → KeepT H (stF K fsX e env sp H)
  | e, q, env, sp, h => by
    have exit : ∀ S : SemWX, Keep H (S env sp H) → KeepT H (exitF S env sp H) := fun S k => by
      rcases k with ⟨vs, x⟩ | ⟨f, hf, x⟩ <;> unfold exitF <;> rw [x]
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨f, hf, rfl⟩
    match e, q, h with
    | .ite c a b t f, q, h =>
      simp only [Quiet, Bool.and_eq_true] at q; simp only [need] at h
      obtain ⟨⟨⟨qa, qb⟩, qt⟩, qf⟩ := q
      have T := keep_st t qt env sp (by omega)
      have F := keep_st f qf env sp (by omega)
      have branch : ∀ (SP : SemWX) (c' : Nat), Keep H (SP env sp H) →
          KeepT H (ifTF c' SP (stF K fsX t) (stF K fsX f) env sp H) := fun SP c' p => by
        refine p.bindT fun vs => ?_
        rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> dsimp only <;> try exact KeepT.stuck _
        split
        · exact T
        · exact F
      rw [stF]
      rcases sigS c a b with _ | ⟨s, s'⟩ <;> dsimp only
      · exact branch _ _ (keep_cmp H b (keep_sv a qa env sp (by omega)) (keep_sv b qb env _ (by omega)))
      · refine branch _ _ ((keep_local H 1 _ env sp (by omega)).bind fun _ => ?_)
        exact (keep_right H _ _ env _ (keep_local H 1 _ env _ (by omega))).bind fun _ => Keep.ok _ _
    | .letE s w v b, q, h =>
      simp only [Quiet, Bool.and_eq_true, Option.isNone_iff_eq_none] at q; simp only [need] at h
      rw [stF, q.1.1]
      exact (keep_sv v q.1.2 env sp (by omega)).bindT fun _ => keep_st b q.2 _ sp (by omega)
    | .cont c, q, h =>
      simp only [Quiet] at q; simp only [need] at h
      rw [stF]
      rcases keep_sv c q env sp (by omega) with ⟨vs, x⟩ | ⟨f, hf, x⟩ <;> unfold contF <;> rw [x]
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨f, hf, rfl⟩
    | .const v, q, h => simp only [stF]; exact exit _ (keep_sv (.const v) q env sp h)
    | .loc s w, q, h => simp only [stF]; exact exit _ (keep_sv (.loc s w) q env sp h)
    | .bin o a b, q, h => simp only [stF]; exact exit _ (keep_sv (.bin o a b) q env sp h)
    | .pair cs, q, h => simp only [stF]; exact exit _ (keep_sv (.pair cs) q env sp h)
    | .call i as, q, h => simp only [stF]; exact exit _ (keep_sv (.call i as) q env sp h)
    | .prim pn as, q, h => simp only [stF]; exact exit _ (keep_sv (.prim pn as) q env sp h)
    | .loop z s, q, h => simp only [stF]; exact exit _ (keep_sv (.loop z s) q env sp h)
theorem keep_svL : ∀ cs : List Nd, Quiet.QuietL cs = true → ∀ env sp, H.top + need.needL K N cs ≤ sp →
    Keep H (svLF K fsX cs env sp H)
  | [], _, _, _, _ => by rw [svLF]; exact Keep.ok _ _
  | c :: cs, q, env, sp, h => by
    simp only [Quiet.QuietL, Bool.and_eq_true] at q; simp only [need.needL] at h
    rw [svLF]
    exact (keep_sv c q.1 env sp (by omega)).bind fun _ =>
      (keep_svL cs q.2 env _ (by omega)).bind fun _ => Keep.ok _ _
end

end Link
