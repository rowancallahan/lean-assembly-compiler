/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- So `decide` needs at most 1000032 bytes of work memory, for every input. -/
import Link.Memory
import Lean.Elab.Tactic.Basic

set_option maxRecDepth 100000

namespace Link
open Templates NanoMain ParSpec Proven.Top BoxCert.PC

open Lean Elab Tactic Meta in
/-- `b = true` by evaluation in the kernel only, with variables; the kernel checks the proof -/
elab "kernel_true" : tactic => do
  let g ← getMainGoal
  g.assign (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← g.getType))

def NR (r : Except Fail (List UInt64 × Hp)) : Prop := r ≠ .error .room

theorem Keep.nr {H r} (h : Keep H r) : NR r := by
  rcases h with ⟨vs, rfl⟩ | ⟨f, hf, rfl⟩
  · intro e; cases e
  · intro e; cases e; exact hf rfl

theorem Keep.nrBind {H : Hp} {r : Except Fail (List UInt64 × Hp)}
    {k : List UInt64 × Hp → Except Fail (List UInt64 × Hp)} (h : Keep H r) (g : ∀ vs, NR (k (vs, H))) :
    NR (r.bind k) := by
  rcases h with ⟨vs, rfl⟩ | ⟨f, hf, rfl⟩
  · exact g vs
  · intro e; cases e; exact hf rfl

/-- lists are made only by calls of defs 3 and 6, in tail position -/
def Tail : Nd → Bool
  | .ite _ a b t e => Quiet a && Quiet b && Tail t && Tail e
  | .letE _ w v b => (frV w v).isNone && Quiet v && Tail b
  | .call i as => (quiet i || i == 3 || i == 6) && Quiet.QuietL as
  | e => Quiet e

theorem tail_sv (K : SC) (N : Nat → Nat) (fsX : Nat → SemDX) (H : Hp)
    (calls : ∀ i, quiet i = true → ∀ args sp, H.top + N i ≤ sp → Keep H (fsX i args sp H))
    (sp : Nat) (allocs : ∀ i, i = 3 ∨ i = 6 → ∀ args, NR (fsX i args (sp - 8 * K.npwOf i) H)) :
    ∀ (e : Nd), Tail e = true → ∀ env, H.top + need K N e ≤ sp → NR (svF K fsX e env sp H)
  | .ite c a b t f, q, env, h => by
    simp only [Tail, Bool.and_eq_true] at q; simp only [need] at h
    obtain ⟨⟨⟨qa, qb⟩, qt⟩, qf⟩ := q
    have T := tail_sv K N fsX H calls sp allocs t qt env (by omega)
    have F := tail_sv K N fsX H calls sp allocs f qf env (by omega)
    have branch : ∀ (SP : SemWX) (c' : Nat), Keep H (SP env sp H) →
        NR (ifF c' SP (svF K fsX t) (svF K fsX f) env sp H) := fun SP c' p => by
      refine p.nrBind fun vs => ?_
      dsimp only
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> dsimp only <;> try exact (Keep.stuck H).nr
      split
      · exact T
      · exact F
    rw [svF]
    rcases sigS c a b with _ | ⟨s, s'⟩ <;> dsimp only
    · exact branch _ _ (keep_cmp H b (keep_sv K N fsX H calls a qa env sp (by omega))
        (keep_sv K N fsX H calls b qb env _ (by omega)))
    · refine branch _ _ ((keep_local H 1 _ env sp (by omega)).bind fun _ => ?_)
      exact (keep_right H _ _ env _ (keep_local H 1 _ env _ (by omega))).bind fun _ => Keep.ok _ _
  | .letE s w v b, q, env, h => by
    simp only [Tail, Bool.and_eq_true, Option.isNone_iff_eq_none] at q; simp only [need] at h
    rw [svF, q.1.1]
    exact (keep_sv K N fsX H calls v q.1.2 env sp (by omega)).nrBind fun _ =>
      tail_sv K N fsX H calls sp allocs b q.2 _ (by omega)
  | .call i as, q, env, h => by
    simp only [Tail, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at q; simp only [need] at h
    rw [svF]
    refine (keep_svL K N fsX H calls as q.2 env sp (by omega)).nrBind fun vs => ?_
    rcases q.1 with (q1 | q1) | q1
    · exact (calls i q1 vs _ (by omega)).nr
    · exact allocs i (.inl q1) vs
    · exact allocs i (.inr q1) vs
  | .const v, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .loc s w, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .bin o a b, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .pair cs, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .prim p as, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .loop z s, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr
  | .cont e, q, env, h => (keep_sv K N fsX H calls _ q env sp h).nr

def H0 : Hp := startH (2 ^ 31)
theorem top0 : H0.top = 2147483872 := by decide

/-- stack that a call of a quiet def needs -/
def N (i : Nat) : Nat := if i = 0 then 1000 else if i = 1 then 1000 else 20000

variable (c29 : UInt64) (inp : Nat → UInt64) (T : Nat → Nat)
def P : Templates.PC := ⟨κC, 2 ^ 31, c29, inp, T, fun _ => none⟩

/-- a def whose body is quiet keeps the heap -/
theorem keep_def (K : SC) (fsX : Nat → SemDX) (p nl : Nat) (body : Nd) (q : Quiet body = true)
    (calls : ∀ i, quiet i = true → ∀ args sp, H0.top + N i ≤ sp → Keep H0 (fsX i args sp H0))
    (args : List UInt64) (sp : Nat) (h : H0.top + 16 + 8 * (nl - p) + need K N body ≤ sp) :
    Keep H0 (defSF p nl (svF K fsX body) args sp H0) := by
  unfold defSF
  rw [ite_eq_left (by omega)]
  exact keep_sv K N fsX H0 calls body q _ _ (by omega)

abbrev S (i : Nat) := semAtF (P c29 inp T) all i
def Quietly (i : Nat) : Prop := ∀ args sp, H0.top + N i ≤ sp → Keep H0 (S c29 inp T i args sp H0)

theorem dflt_keep (args : List UInt64) (sp : Nat) : Keep H0 (dfltF args sp H0) := Keep.stuck _

mutual
theorem wd_congr (K K' : SC) (h : K.nresOf = K'.nresOf) (hq : K.q = K'.q) : ∀ e : Nd, wd K e = wd K' e
  | .const _ => by simp only [wd]
  | .loc _ _ => by simp only [wd]
  | .bin _ _ _ => by simp only [wd]
  | .ite _ _ _ t _ => by simp only [wd]; exact wd_congr K K' h hq t
  | .letE _ _ _ b => by simp only [wd]; exact wd_congr K K' h hq b
  | .pair cs => by simp only [wd]; exact wdL_congr K K' h hq cs
  | .call _ _ => by simp only [wd, h]
  | .prim _ _ => by simp only [wd]
  | .loop _ _ => by simp only [wd, hq]
  | .cont _ => by simp only [wd]
theorem wdL_congr (K K' : SC) (h : K.nresOf = K'.nresOf) (hq : K.q = K'.q) : ∀ cs : List Nd, wdL K cs = wdL K' cs
  | [] => by simp only [wdL]
  | c :: cs => by simp only [wdL, wd_congr K K' h hq c, wdL_congr K K' h hq cs]
end

mutual
theorem need_congr (K K' : SC) (h : K.nresOf = K'.nresOf) (h' : K.npwOf = K'.npwOf) (hq : K.q = K'.q) :
    ∀ e : Nd, need K N e = need K' N e
  | .const _ => by simp only [need]
  | .loc _ _ => by simp only [need]
  | .bin _ a b => by simp only [need, need_congr K K' h h' hq a, need_congr K K' h h' hq b]
  | .ite _ a b t e => by
    simp only [need, need_congr K K' h h' hq a, need_congr K K' h h' hq b, need_congr K K' h h' hq t,
      need_congr K K' h h' hq e]
  | .letE _ _ v b => by simp only [need, need_congr K K' h h' hq v, need_congr K K' h h' hq b]
  | .pair cs => by simp only [need]; exact needL_congr K K' h h' hq cs
  | .call i as => by simp only [need, needL_congr K K' h h' hq as, h']
  | .prim _ as => by simp only [need, needL_congr K K' h h' hq as]
  | .loop z s => by simp only [need, need_congr K K' h h' hq z, need_congr K K' h h' hq s]
  | .cont e => by simp only [need]; exact need_congr K K' h h' hq e
theorem needL_congr (K K' : SC) (h : K.nresOf = K'.nresOf) (h' : K.npwOf = K'.npwOf) (hq : K.q = K'.q) :
    ∀ cs : List Nd, need.needL K N cs = need.needL K' N cs
  | [] => by simp only [need.needL]
  | c :: cs => by
    simp only [need.needL, need_congr K K' h h' hq c, wd_congr K K' h hq c, needL_congr K K' h h' hq cs]
end

/-- the parts of def `i`'s context that `need` reads, with no variable in them -/
def K0 (i : Nat) : SC := ⟨(dA all i).npw, (dA all i).nslots, 0, 0, 0, fun _ => 0, fun _ _ _ _ => none,
  fun n => (dA all n).npw, fun n => (dA all n).nres, fun _ => 0, i + 1, (dA all i).nres⟩
theorem need0 (i : Nat) (e : Nd) : need (scAt (P c29 inp T) all i) N e = need (K0 i) N e :=
  by apply need_congr <;> rfl

/-- one quiet def, from the ones below it -/
theorem quiet_def (i : Nat) (q : Quiet (dA all i).body = true)
    (below : ∀ n, n < i → quiet n = true → Quietly c29 inp T n)
    (fit : 16 + 8 * ((dA all i).nslots - (dA all i).npw) + need (K0 i) N (dA all i).body ≤ N i) :
    Quietly c29 inp T i := by
  rw [← need0 c29 inp T] at fit
  have lower : ∀ n, quiet n = true → ∀ a s, H0.top + N n ≤ s →
      Keep H0 ((if _h : n < i then semAtF (P c29 inp T) all n else dfltF) a s H0) := fun n hn a s hs => by
    split
    · next h => exact below n h hn a s hs
    · exact dflt_keep _ _
  have deep : ∀ j args sp, H0.top + N i ≤ sp → Keep H0 (semAtDF (P c29 inp T) all i j args sp H0) := by
    intro j
    induction j with
    | zero =>
      intro args sp h
      rw [semAtDF]
      exact keep_def _ _ _ _ _ q lower args sp (by omega)
    | succ j ih =>
      intro args sp h
      rw [semAtDF]
      have e : need (scW (P c29 inp T) all i (fun n => if _h : n < i then semAt (P c29 inp T) all n else dflt)
          (semAtD (P c29 inp T) all i j)) N (dA all i).body =
          need (scAt (P c29 inp T) all i) N (dA all i).body :=
        by apply need_congr <;> rfl
      refine keep_def (scW (P c29 inp T) all i _ _) _ _ _ _ q (fun n hn a s hs => ?_) args sp (by rw [e]; omega)
      split
      · next h' => exact below n h' hn a s hs
      · split
        · next e => subst e; exact ih a s hs
        · exact dflt_keep _ _
  intro args sp h
  unfold S
  rw [semAtF_eq _ _ rfl]
  exact deep _ args sp h

theorem q0 : Quietly c29 inp T 0 :=
  quiet_def c29 inp T 0 (by decide) (fun n h => absurd h (Nat.not_lt_zero _)) ((by decide +kernel))
theorem q1 : Quietly c29 inp T 1 :=
  quiet_def c29 inp T 1 (by decide) (fun n h hn => by
    obtain rfl : n = 0 := by omega
    exact q0 c29 inp T) ((by decide +kernel))
theorem below4 (n : Nat) (h : n < 4) (hn : quiet n = true) : Quietly c29 inp T n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact q0 c29 inp T
  · exact q1 c29 inp T
  · cases hn
  · cases hn
theorem q4 : Quietly c29 inp T 4 :=
  quiet_def c29 inp T 4 (by decide) (below4 c29 inp T) ((by decide +kernel))
theorem q5 : Quietly c29 inp T 5 :=
  quiet_def c29 inp T 5 (by decide) (fun n h hn => by
    by_cases e : n = 4
    · subst e; exact q4 c29 inp T
    · exact below4 c29 inp T n (by omega) hn) ((by decide +kernel))
theorem all_quiet (i : Nat) (h : quiet i = true) : Quietly c29 inp T i := by
  simp only [quiet, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact q0 c29 inp T
  · exact q1 c29 inp T
  · exact q4 c29 inp T
  · exact q5 c29 inp T

/-- `out` (def 3) at the two places of the stack where it is called: run by the kernel -/
theorem out_at (args : List UInt64) : NR (S c29 inp T 3 args (2148483600) H0) ∧
    NR (S c29 inp T 3 args (2148483544) H0) := by
  unfold S
  rw [← NanoMain.AuditSpace.tab_eq (P c29 inp T) all (fun _ => rfl) 4 3 (by omega)]
  have ok : ∀ r : Except Fail (List UInt64 × Hp), NanoMain.AuditSpace.notRoom r = true → NR r := by
    intro r h e; subst e; cases h
  exact ⟨ok _ (by kernel_true), ok _ (by kernel_true)⟩

/-- `blk` (def 6) where main calls it -/
theorem blk_at (args : List UInt64) : NR (S c29 inp T 6 args 2148483600 H0) := by
  unfold S
  rw [semAtF_eq _ _ rfl, show depthUD (dA all 6) args = 0 from rfl, semAtDF]
  unfold defSF
  have t := top0
  rw [ite_eq_left (by change H0.top + 16 + 8 * 2 ≤ 2148483600; omega)]
  refine tail_sv (scAt (P c29 inp T) all 6) N _ H0 (fun n hn a s hs => ?_) _ (fun n hn a => ?_)
    (dA all 6).body (by decide) _ ?_
  · split
    · exact all_quiet c29 inp T n hn a s hs
    · exact dflt_keep _ _
  · rcases hn with rfl | rfl
    · exact (out_at c29 inp T a).2
    · exact (Keep.stuck H0).nr
  · have fit : need (scAt (P c29 inp T) all 6) N (dA all 6).body ≤ 500000 := by rw [need0]; decide +kernel
    change H0.top + need (scAt (P c29 inp T) all 6) N (dA all 6).body ≤ 2148483600 - 16 - 8 * 2
    omega

/-- main -/
theorem main_at : NR (S c29 inp T 7 [] (2 ^ 31 + 1000000) H0) := by
  unfold S
  rw [semAtF_eq _ _ rfl, show depthUD (dA all 7) [] = 0 from rfl, semAtDF]
  unfold defSF
  have t := top0
  rw [ite_eq_left (by change H0.top + 16 + 8 * 1 ≤ 2 ^ 31 + 1000000; omega)]
  refine tail_sv (scAt (P c29 inp T) all 7) N _ H0 (fun n hn a s hs => ?_) _ (fun n hn a => ?_)
    (dA all 7).body (by decide) _ ?_
  · split
    · exact all_quiet c29 inp T n hn a s hs
    · exact dflt_keep _ _
  · rcases hn with rfl | rfl
    · exact (out_at c29 inp T a).1
    · exact blk_at c29 inp T a
  · have fit : need (scAt (P c29 inp T) all 7) N (dA all 7).body ≤ 500000 := by rw [need0]; decide +kernel
    change H0.top + need (scAt (P c29 inp T) all 7) N (dA all 7).body ≤ 2 ^ 31 + 1000000 - 16 - 8 * 1
    omega

/-- **the memory that `decide` needs**, for every input -/
theorem msp (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : Msp all x ≤ 1000032 := by
  have good : GoodU (fun _ => none) all x 1000000 := by
    intro Tb hb h8 h31 h32 hr
    have := (shiftInv (OvShT.none (genp parses)) x hx Tb hb (2 ^ 31) 1000000 h8 (by decide) h31
      (Nat.le_refl _) h32 (by decide)).1 hr
    unfold RSV at this
    exact main_at _ _ _ this
  have := lfind_le (GoodU (fun _ => none) all x) (2 ^ 32) 0 1000000 (Nat.zero_le _) (by decide) good
  unfold Msp MspV thr; omega

end Link
