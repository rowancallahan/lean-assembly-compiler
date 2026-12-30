/- Nano/SelfHost/Bridge/TyFree: **the kind discipline of a program with frees**, and its progress.  `TyG` is `TyN` (MainTy) with one more right side of a `let`:
`free` of a slot that holds a list.  `unF` puts the constant 0 for each `free`: `unF e` is well-kinded in the old sense (`TyG.un`) and means what `e` means (`evF_un`), so
progress, and all that is proved about `Sem`, holds for programs with frees too. -/
import Nano.SelfHost.Bridge.MainTy
import Nano.SelfHost.Bridge.EraseSem
namespace NanoMain
open ParSpec Templates

mutual
inductive TyG (D : List Sig) (G : Nat → Prop) (g : Prop) : List (Option Kd) → Option (List Kd) → Nd → List Kd → Prop
  | const {Γ S v} : TyG D G g Γ S (.const v) [.w]
  | loc {Γ S s w ks} : known Γ s w ks → TyG D G g Γ S (.loc s w) ks
  | bin {Γ S op a b} : OpTab.OpOk op → TyG D G g Γ none a [.w] → TyG D G g Γ none b [.w] → TyG D G g Γ S (.bin op a b) [.w]
  | ite {Γ S c a b t e ks} : CmpTab.CmpOk c → TyG D G g Γ none a [.w] → TyG D G g Γ none b [.w] →
      TyG D G g Γ S t ks → TyG D G g Γ S e ks → TyG D G g Γ S (.ite c a b t e) ks
  | letE {Γ S s w v b vs ks} : TyGH D G g Γ v vs → vs.length = w → s + w ≤ Γ.length →
      (∀ k, s ≤ k → k < s + w → Γ[k]? = some none) →
      TyG D G g (setK Γ s vs) S b ks → TyG D G g Γ S (.letE s w v b) ks
  | pair {Γ S cs ks} : TyGL D G g Γ cs ks → TyG D G g Γ S (.pair cs) ks
  | call {Γ S i as ps rs} : TyGL D G g Γ as ps → D[i]? = some (ps, rs) → (g → G i) → TyG D G g Γ S (.call i as) rs
  | prim {Γ S p as ps rs} : TyGL D G g Γ as ps → primK p ps = some rs → ((p = 1 ∨ p = 3 ∨ p = 5) → as = []) →
      TyG D G g Γ S (.prim p as) rs
  | cont {Γ sk e ks} : TyG D G g Γ none e sk → TyG D G g Γ (some sk) (.cont e) ks
/-- the right side of a `let`: a value, or `free` of a known slot, which holds a list if `g` -/
inductive TyGH (D : List Sig) (G : Nat → Prop) (g : Prop) : List (Option Kd) → Nd → List Kd → Prop
  | val {Γ v vs} : TyG D G g Γ none v vs → TyGH D G g Γ v vs
  | free {Γ j k} : Γ[j]? = some (some k) → (g → k = .b) → TyGH D G g Γ (.prim 10 [.loc j 1]) [.w]
inductive TyGL (D : List Sig) (G : Nat → Prop) (g : Prop) : List (Option Kd) → List Nd → List Kd → Prop
  | nil {Γ} : TyGL D G g Γ [] []
  | cons {Γ n r k ks} : TyG D G g Γ none n k → TyGL D G g Γ r ks → k ≠ [] → TyGL D G g Γ (n :: r) (k ++ ks)
end

inductive TyGB (D : List Sig) (G : Nat → Prop) (g : Prop) : List (Option Kd) → Nd → List Kd → Prop
  | plain {Γ e ks} : TyG D G g Γ none e ks → TyGB D G g Γ e ks
  | loop {Γ z s sk n ks} : Γ = some .w :: sk.map some ++ List.replicate n none →
      TyG D G g Γ none z ks → TyG D G g Γ (some sk) s ks → TyGB D G g Γ (.loop z s) ks

/-- a value is no `free` -/
theorem TyG.frV {D G g Γ S v vs} (h : TyG D G g Γ S v vs) (w : Nat) : frV w v = none := by
  cases hf : Templates.frV w v with
  | none => rfl
  | some j => obtain ⟨-, rfl⟩ := frV_some hf; cases h with | prim _ hp _ => simp [primK] at hp

/-- the operand of a `free` is a known slot -/
theorem known_one {Γ : List (Option Kd)} {j : Nat} {k : Kd} (h : Γ[j]? = some (some k)) : known Γ j 1 [k] := by
  have hj := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨hj, ?_⟩
  rw [List.drop_eq_getElem_cons hj, (List.getElem?_eq_some_iff.1 h).2]; rfl

mutual
/-- `e` with the constant 0 for each `free` -/
def unF : Nd → Nd
  | .const v => .const v
  | .loc s w => .loc s w
  | .bin op a b => .bin op (unF a) (unF b)
  | .ite c a b t e => .ite c (unF a) (unF b) (unF t) (unF e)
  | .letE s w v b => .letE s w (match frV w v with | some _ => .const 0 | none => unF v) (unF b)
  | .pair cs => .pair (unFL cs)
  | .call i as => .call i (unFL as)
  | .prim p as => .prim p (unFL as)
  | .loop z s => .loop (unF z) (unF s)
  | .cont e => .cont (unF e)
def unFL : List Nd → List Nd
  | [] => []
  | c :: cs => unF c :: unFL cs
end

theorem unFL_nil {as : List Nd} (h : as = []) : unFL as = [] := by subst h; rfl

mutual
theorem TyG.un {D G g} : ∀ {Γ S e ks}, TyG D G g Γ S e ks → TyN D Γ S (unF e) ks
  | _, _, _, _, .const => .const
  | _, _, _, _, .loc h => .loc h
  | _, _, _, _, .bin o a b => .bin o a.un b.un
  | _, _, _, _, .ite o a b t e => .ite o a.un b.un t.un e.un
  | _, _, _, _, .letE (w := w) hv hw hs hf hb => by
    simp only [unF]
    refine .letE ?_ hw hs hf hb.un
    cases hv with
    | val h => rw [h.frV w]; exact h.un
    | free _ _ => subst hw; exact .const
  | _, _, _, _, .pair h => .pair h.un
  | _, _, _, _, .call h d _ => .call h.un d
  | _, _, _, _, .prim h p n => .prim h.un p fun q => unFL_nil (n q)
  | _, _, _, _, .cont h => .cont h.un
theorem TyGL.un {D G g} : ∀ {Γ cs ks}, TyGL D G g Γ cs ks → TyL D Γ (unFL cs) ks
  | _, _, _, .nil => .nil
  | _, _, _, .cons h r n => .cons h.un r.un n
end

theorem setSlots_len {env env' : List W} {s : Nat} {x : List W} (h : setSlots env s x = .ok env') : env'.length = env.length := (setSlots_get h).1

/-- the only prim that `primF` adds is no value of kind discipline `TyG` -/
theorem primF_prim {cx : Ctx} {p : Nat} {ps rs : List Kd} (h : primK p ps = some rs) (as : List W) : primF cx p as = prim cx p as := by
  unfold primF; rw [ite_eq_right]; rintro rfl; simp [primK] at h

/-- `free` of a list gives 0 -/
theorem evF_free {cx : Ctx} {j : Nat} {env : List W} (h : j < env.length) : evF cx (.prim 10 [.loc j 1]) env = .ok (.inl [.w 0]) := by
  simp only [evF, evFL]; rw [ite_eq_left (show j + 1 ≤ env.length from h)]
  have : (env.drop j).take 1 = [env[j]] := by rw [List.drop_eq_getElem_cons h]; rfl
  simp [val, this, primF, bind, Except.bind, pure, Except.pure]

mutual
/-- **`free` for 0 changes no meaning** -/
theorem evF_un (cx : Ctx) {D G g} : ∀ {Γ S e ks}, TyG D G g Γ S e ks → ∀ env, env.length = Γ.length → evF cx e env = ev cx (unF e) env
  | _, _, _, _, .const, _, _ => by simp only [evF, unF, ev]
  | _, _, _, _, .loc _, _, _ => by simp only [evF, unF, ev]
  | _, _, _, _, .bin _ a b, env, h => by simp only [evF, unF, ev, evF_un cx a env h, evF_un cx b env h]; rfl
  | _, _, _, _, .ite _ a b t e, env, h => by simp only [evF, unF, ev, evF_un cx a env h, evF_un cx b env h, evF_un cx t env h, evF_un cx e env h]; rfl
  | Γ, _, _, _, .letE (s := s) (w := w) (v := v) (b := b) (vs := vs) hv hw hs _ hb, env, h => by
    have hv' : evF cx v env = ev cx (match frV w v with | some _ => .const 0 | none => unF v) env := by
      cases hv with
      | val q => rw [q.frV w]; exact evF_un cx q env h
      | free q _ =>
        subst hw
        rw [evF_free (by rw [h]; exact (List.getElem?_eq_some_iff.1 q).1)]; rfl
    simp only [evF, unF, ev]; rw [hv']
    congr 1; funext x; split
    · rename_i hx
      cases e : setSlots env s x with
      | error _ => rfl
      | ok env' => exact evF_un cx hb env' (by rw [setSlots_len e, h]; simp [setK]; omega)
    · rfl
  | _, _, _, _, .pair a, env, h => by simp only [evF, unF, ev, evFL_un cx a env h]
  | _, _, _, _, .call a _ _, env, h => by simp only [evF, unF, ev, evFL_un cx a env h]; rfl
  | _, _, _, _, .prim a hp _, env, h => by simp only [evF, unF, ev, evFL_un cx a env h, primF_prim hp]
  | _, _, _, _, .cont a, env, h => by simp only [evF, unF, ev, evF_un cx a env h]
theorem evFL_un (cx : Ctx) {D G g} : ∀ {Γ cs ks}, TyGL D G g Γ cs ks → ∀ env, env.length = Γ.length → evFL cx cs env = evL cx (unFL cs) env
  | _, _, _, .nil, _, _ => by simp only [evFL, unFL, evL]
  | _, _, _, .cons a r _, env, h => by simp only [evFL, unFL, evL, evF_un cx a env h, evFL_un cx r env h]
end

theorem loopRun_len {fz fs gz gs : List W → Out} {n : Nat} (hz : ∀ env, env.length = n → fz env = gz env) (hs : ∀ env, env.length = n → fs env = gs env) :
    ∀ m env, env.length = n → loopRun fz fs m env = loopRun gz gs m env
  | 0, env, h => by simp only [loopRun, hz env h]
  | m + 1, env, h => by
    simp only [loopRun]
    cases e1 : setSlots env 0 [.w (UInt64.ofNat m)] with
    | error _ => rfl
    | ok env1 =>
      have h1 := (setSlots_len e1).trans h
      simp only [bind, Except.bind, hs env1 h1]
      cases gs env1 with
      | error _ => rfl
      | ok r =>
        cases r with
        | inl _ => rfl
        | inr st =>
          simp only
          cases e2 : setSlots env1 1 st with
          | error _ => rfl
          | ok env2 => exact loopRun_len hz hs m env2 ((setSlots_len e2).trans h1)

theorem TyGB.un {D G g Γ e ks} (h : TyGB D G g Γ e ks) : TyB D Γ (unF e) ks := by
  cases h with
  | plain h => exact .plain h.un
  | loop q a b => exact .loop q a.un b.un

theorem evFB_un (cx : Ctx) {D G g Γ e ks} (h : TyGB D G g Γ e ks) (env : List W) (hl : env.length = Γ.length) : evF cx e env = ev cx (unF e) env := by
  cases h with
  | plain h => exact evF_un cx h env hl
  | loop q a b =>
    match env, hl with
    | [], _ => rfl
    | .b _ :: _, _ => rfl
    | .w n :: l, hl => simp only [evF, unF, ev]; rw [loopRun_len (fun e h => evF_un cx a e h) (fun e h => evF_un cx b e h) _ _ hl]

/-! ## progress -/
theorem evF_ok {cx : Ctx} {D : List Sig} {G : Nat → Prop} {g : Prop} (hc : CtxOK cx D) {Γ S e ks} (h : TyG D G g Γ S e ks) (env : List W) (he : EnvOK env Γ) : OutOK S ks (evF cx e env) := by
  rw [evF_un cx h env he.length_eq]; exact ev_ok hc h.un env he
theorem evFL_ok {cx : Ctx} {D : List Sig} {G : Nat → Prop} {g : Prop} (hc : CtxOK cx D) {Γ cs ks} (h : TyGL D G g Γ cs ks) (env : List W) (he : EnvOK env Γ) :
    evFL cx cs env ≠ .error .stuck ∧ ∀ v, evFL cx cs env = .ok v → kOf v = ks := by
  rw [evFL_un cx h env he.length_eq]; exact evL_ok hc h.un env he
theorem evFH_ok {cx : Ctx} {D : List Sig} {G : Nat → Prop} {g : Prop} (hc : CtxOK cx D) {Γ v vs} (h : TyGH D G g Γ v vs) (env : List W) (he : EnvOK env Γ) : OutOK none vs (evF cx v env) := by
  cases h with
  | val h => exact evF_ok hc h env he
  | free q _ => rw [evF_free (by rw [he.length_eq]; exact (List.getElem?_eq_some_iff.1 q).1)]; exact ⟨by simp, by simp [kOf, W.k], by simp⟩

theorem evF_ite_w {cx : Ctx} {c : Nat} {a b t e : Nd} {env : List W} {x y : UInt64} (hc : CmpTab.CmpOk c)
    (ha : evF cx a env = .ok (.inl [.w x])) (hb : evF cx b env = .ok (.inl [.w y])) :
    evF cx (.ite c a b t e) env = (if CmpTab.sem c x y then evF cx t env else evF cx e env) := by
  simp only [evF, ha, hb, val, bind, Except.bind, ite_eq_left hc]

/-! ## programs -/
def unD (d : DefA) : DefA := { d with body := unF d.body }

def TyGDef (D : List Sig) (G : Nat → Prop) (g : Prop) (d : DefA) (sg : Sig) : Prop :=
  d.npw = sg.1.length ∧ d.npw ≤ d.nslots ∧ sg.2.length = d.nres ∧
  TyGB D G g (sg.1.map some ++ List.replicate (d.nslots - d.npw) none) d.body sg.2
def TyGProg (p : List DefA) (sigs : List Sig) (G : Nat → Prop) : Prop :=
  sigs.length = p.length ∧ (∀ (i : Nat) d sg, p[i]? = some d → sigs[i]? = some sg → TyGDef (sigs.take (i + 1)) G (G i) d sg) ∧
  sigs.getLast? = some ([], [.b]) ∧ G (p.length - 1)

theorem TyGDef.tru {D G g d sg} (h : TyGDef D G g d sg) (hg : g) : TyGDef D G True d sg := eq_true hg ▸ h
theorem TyGDef.un {D G g d sg} (h : TyGDef D G g d sg) : TyDef D (unD d) sg := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.un⟩
theorem TyGProg.un {p sigs G} (h : TyGProg p sigs G) : TyProg (p.map unD) sigs := by
  refine ⟨by simp [h.1], fun i d sg hd hs => ?_, h.2.2.1⟩
  rw [List.getElem?_map] at hd
  obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 hd
  exact (h.2.1 i d0 sg h0 hs).un

theorem defMeanF_un {D G g d sg} (h : TyGDef D G g d sg) (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) :
    defMeanF inp κ ms d = defMean inp κ ms (unD d) := by
  funext ps; simp only [defMeanF, defMean, unD]
  by_cases hp : ps.length = d.npw ∧ d.npw ≤ d.nslots
  · rw [ite_eq_left hp, evFB_un _ h.2.2.2 _ (by simp [hp.1, h.1])]; exact (ite_eq_left hp).symm
  · rw [ite_eq_right hp]; exact (ite_eq_right hp).symm
theorem depthD_un (d : DefA) (ps : List W) : depthD (unD d) ps = depthD d ps := by
  unfold depthD unD; cases d.body <;> rfl
theorem defMeanRF_un {D G g d sg} (h : TyGDef D G g d sg) (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) :
    ∀ j, defMeanRF inp κ ms d j = defMeanR inp κ ms (unD d) j
  | 0 => by rw [defMeanRF, defMeanR, defMeanF_un h]
  | j + 1 => by rw [defMeanRF, defMeanR, defMeanF_un h, defMeanRF_un h inp κ ms j]
theorem defMeanXF_un {D G g d sg} (h : TyGDef D G g d sg) (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) :
    defMeanXF inp κ ms d = defMeanX inp κ ms (unD d) := by
  funext ps; unfold defMeanXF defMeanX; rw [defMeanRF_un h, depthD_un]
theorem meansF_un (inp : List UInt8) (κ : Nat) : ∀ (p : List DefA) (ms : List (List W → Except Stop (List W))),
    (∀ d ∈ p, ∃ D G g sg, TyGDef D G g d sg) → meansF inp κ ms p = means inp κ ms (p.map unD)
  | [], _, _ => rfl
  | d :: r, ms, h => by
    obtain ⟨D, G, g, sg, hd⟩ := h d (by simp)
    simp only [meansF, List.map_cons, means, defMeanXF_un hd]
    exact meansF_un inp κ r _ fun d hd => h d (by simp [hd])
theorem defMeanRF_ok {inp κ ms D G g d sg} (hc : CtxOK ⟨inp, κ, ms⟩ D) (hd : TyGDef (D ++ [sg]) G g d sg) (j : Nat) : Resp (defMeanRF inp κ ms d j) sg := by
  rw [defMeanRF_un hd]; exact defMeanR_ok hc hd.un j
theorem meansF_ok (inp : List UInt8) (κ : Nat) (p : List DefA) (ms : List (List W → Except Stop (List W))) (D sigs : List Sig) (G : Nat → Prop) (hc : CtxOK ⟨inp, κ, ms⟩ D)
    (hl : sigs.length = p.length) (ht : ∀ (i : Nat) d sg, p[i]? = some d → sigs[i]? = some sg → TyGDef (D ++ sigs.take (i + 1)) G (G i) d sg) :
    CtxOK ⟨inp, κ, meansF inp κ ms p⟩ (D ++ sigs) := by
  rw [meansF_un inp κ p ms fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    exact ⟨_, _, _, _, ht i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by rw [hl]; exact hi))⟩]
  refine means_ok inp κ _ ms D sigs hc (by simp [hl]) fun i d sg hd hs => ?_
  rw [List.getElem?_map] at hd
  obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 hd
  exact (ht i d0 sg h0 hs).un
theorem TyGProg.mem {p sigs G} (h : TyGProg p sigs G) : ∀ d ∈ p, ∃ D G g sg, TyGDef D G g d sg := fun d hd => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact ⟨_, _, _, _, h.2.1 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by rw [h.1]; exact hi))⟩
/-- **the meaning of a program with frees is that of the program with 0 for each `free`** -/
theorem SemF_un {p sigs G} (h : TyGProg p sigs G) (κ : Nat) (inp : List UInt8) : SemF κ p inp = Sem κ (p.map unD) inp := by
  unfold SemF Sem; rw [meansF_un inp κ p [] h.mem]
  cases (means inp κ [] (p.map unD)).getLast? <;> rfl

/-! ## a program of the parser has no `free` -/
mutual
theorem TyN.g {D} : ∀ {Γ S e ks}, TyN D Γ S e ks → TyG D (fun _ => True) True Γ S e ks ∧ unF e = e
  | _, _, _, _, .const => ⟨.const, rfl⟩
  | _, _, _, _, .loc h => ⟨.loc h, rfl⟩
  | _, _, _, _, .bin o a b => ⟨.bin o a.g.1 b.g.1, by simp only [unF, a.g.2, b.g.2]⟩
  | _, _, _, _, .ite o a b t e => ⟨.ite o a.g.1 b.g.1 t.g.1 e.g.1, by simp only [unF, a.g.2, b.g.2, t.g.2, e.g.2]⟩
  | _, _, _, _, .letE (w := w) hv hw hs hf hb => ⟨.letE (.val hv.g.1) hw hs hf hb.g.1, by simp only [unF, hv.g.1.frV w, hv.g.2, hb.g.2]⟩
  | _, _, _, _, .pair h => ⟨.pair h.g.1, by simp only [unF, h.g.2]⟩
  | _, _, _, _, .call h d => ⟨.call h.g.1 d fun _ => trivial, by simp only [unF, h.g.2]⟩
  | _, _, _, _, .prim h p n => ⟨.prim h.g.1 p n, by simp only [unF, h.g.2]⟩
  | _, _, _, _, .cont h => ⟨.cont h.g.1, by simp only [unF, h.g.2]⟩
theorem TyL.g {D} : ∀ {Γ cs ks}, TyL D Γ cs ks → TyGL D (fun _ => True) True Γ cs ks ∧ unFL cs = cs
  | _, _, _, .nil => ⟨.nil, rfl⟩
  | _, _, _, .cons h r n => ⟨.cons h.g.1 r.g.1 n, by simp only [unFL, h.g.2, r.g.2]⟩
end
theorem TyB.g {D Γ e ks} (h : TyB D Γ e ks) : TyGB D (fun _ => True) True Γ e ks ∧ unF e = e := by
  cases h with
  | plain h => exact ⟨.plain h.g.1, h.g.2⟩
  | loop q a b => exact ⟨.loop q a.g.1 b.g.1, by simp only [unF, a.g.2, b.g.2]⟩
theorem TyDef.g {D d sg} (h : TyDef D d sg) : TyGDef D (fun _ => True) True d sg ∧ unD d = d :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.g.1⟩, by unfold unD; rw [h.2.2.2.g.2]⟩
theorem TyProg.g {p sigs} (h : TyProg p sigs) : TyGProg p sigs (fun _ => True) ∧ p.map unD = p := by
  refine ⟨⟨h.1, fun i d sg hd hs => (h.2.1 i d sg hd hs).g.1, h.2.2, trivial⟩, ?_⟩
  apply List.ext_getElem? ; intro i
  rw [List.getElem?_map]
  cases hd : p[i]? with
  | none => rfl
  | some d =>
    have hi : i < sigs.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.1 hd).1
    rw [Option.map_some, (h.2.1 i d _ hd (List.getElem?_eq_getElem hi)).g.2]

theorem SemF_ty {p sigs} (h : TyProg p sigs) (κ : Nat) (inp : List UInt8) : SemF κ p inp = Sem κ p inp := by rw [SemF_un h.g.1, h.g.2]

/-- the example: a list is made, then freed; the other list is the result -/
def exF : Nd := .letE 0 1 (.prim 5 []) (.letE 1 1 (.prim 10 [.loc 0 1]) (.prim 5 []))
theorem exF_ty {D : List Sig} {G : Nat → Prop} {g : Prop} : TyG D G g [none, none] none exF [.b] := by
  have h : ∀ (Γ : List (Option Kd)) s, Γ[s]? = some none → ∀ k, s ≤ k → k < s + 1 → Γ[k]? = some none := fun Γ s e k _ _ => by
    have : k = s := by omega
    rw [this, e]
  exact .letE (.val (.prim .nil rfl fun _ => rfl)) rfl (by decide) (h _ _ rfl)
    (.letE (.free rfl fun _ => rfl) rfl (by decide) (h _ _ rfl) (.prim .nil rfl fun _ => rfl))
theorem exF_ev (cx : Ctx) : evF cx exF [.w 0, .w 0] = .ok (.inl [.b []]) := by rw [evF_un cx (exF_ty (D := []) (G := fun _ => True) (g := True)) _ rfl]; rfl
end NanoMain
