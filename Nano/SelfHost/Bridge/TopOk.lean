/- Nano/SelfHost/Bridge/TopOk: **the heap stays below the start of the stack, and a list is full only when its block fits there**.  `L` is the stack pointer at the program's start.  One induction
over the kinded semantics, like the one for `MoX` (MainConvX). -/
import Nano.SelfHost.Bridge.MainConvX
namespace NanoMain
open Templates

/-- a result below `L`; a full list has the largest block, and it lies between the heap's start and `L` -/
def Lo {α : Type} (hb L : Nat) : Except Fail (α × Hp) → Prop
  | .ok r => r.2.top ≤ L
  | .error f => f = .cap → hb + 16 + 8 * maxRoom ≤ L

section
variable {α β : Type} {hb L : Nat}
theorem Lo.ok {H : Hp} (a : α) (h : H.top ≤ L) : Lo hb L (.ok (a, H)) := h
theorem Lo.err {f : Fail} (h : f ≠ .cap) : Lo (α := α) hb L (.error f) := fun e => absurd e h
theorem Lo.bind {x : Except Fail (α × Hp)} {f : α × Hp → Except Fail (β × Hp)} (h : Lo hb L x) (hf : ∀ r, r.2.top ≤ L → Lo hb L (f r)) : Lo hb L (x.bind f) := by
  cases x with
  | error e => exact h
  | ok r => exact hf r h
theorem Lo.map {x : Except Fail (α × Hp)} {f : α × Hp → β × Hp} (h : Lo hb L x) (hf : ∀ r, (f r).2.top = r.2.top) : Lo hb L (x.map f) := by
  cases x with
  | error e => exact h
  | ok r => show (f r).2.top ≤ L; rw [hf]; exact h
theorem Lo.ofO {f : Fail} {o : Option (α × Hp)} (hf : f ≠ .cap) (h : ∀ r, o = some r → r.2.top ≤ L) : Lo hb L (ofO f o) := by
  cases o with
  | none => exact .err hf
  | some r => exact h r rfl

/-- a semantics that keeps the heap below `L` -/
def LoS (hb L : Nat) (S : Nat → Hp → Except Fail (α × Hp)) : Prop := ∀ sp H, sp ≤ L → H.top ≤ L → Lo hb L (S sp H)

theorem leafF_lo (V : Env → UInt64) (env : Env) : LoS hb L (leafF V env) := by
  intro sp H _ h; unfold leafF; split
  · exact h
  · exact .err (by decide)
theorem nilF_lo (env : Env) : LoS hb L (nilF env) := fun _ _ _ h => h
theorem pairF_lo {wa : Nat} {SA SB : SemWX} (ha : ∀ env, LoS hb L (SA env)) (hb' : ∀ env, LoS hb L (SB env)) (env : Env) : LoS hb L (pairF wa SA SB env) := fun sp H h1 h2 =>
  (ha env sp H h1 h2).bind fun r hr => (hb' env _ r.2 (by omega) hr).bind fun _ hq => hq
theorem rightF_lo (b : ParSpec.Nd) {S : SemWX} (h : ∀ env, LoS hb L (S env)) (env : Env) : LoS hb L (rightF b S env) := by
  cases hl : leafR b with
  | none => rw [rightF_none hl]; exact h env
  | some V => rw [rightF_some hl]; exact fun _ _ _ h => h
theorem localF_lo : ∀ (w k : Nat) (env : Env), LoS hb L (localF k w env)
  | 0, _, env => nilF_lo env
  | w + 1, k, env => pairF_lo (fun e => leafF_lo _ e) (fun e => localF_lo w (k + 1) e) env

theorem takeS_lo {i sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : takeS hb i sp H = some r) (h1 : sp ≤ L) (h2 : H.top ≤ L) : r.2.top ≤ L := by
  unfold takeS at h; split at h
  case isFalse => cases h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · unfold newS at h; split at h
    · cases h; simp only; omega
    · cases h
  · split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact h2
    · cases h
theorem takeF_lo (i : Nat) : LoS hb L (takeF hb i) := by
  intro sp H h1 h2
  cases e : takeF hb i sp H with
  | error f => exact .err fun q => takeF_cap hb i sp H (by rw [e, q])
  | ok r => exact takeS_lo (by rw [← takeF_ok, e]; rfl) h1 h2
theorem giveS_lo {b : UInt64} {H H' : Hp} (h : giveS hb b H = some H') : H'.top = H.top := by
  unfold giveS at h; split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h; rfl
  · cases h

/-- **the push**: a larger block lies below the stack pointer; the exit for a full list is taken only for a block of the largest size, which lies in the heap -/
theorem bpushFF_lo (a v : UInt64) : LoS hb L (bpushFF hb a v) := by
  intro sp H h1 h2
  unfold bpushFF
  cases hi : bufInfo hb H a with
  | none => exact .err (by decide)
  | some lc =>
    obtain ⟨i1, -, -, -, i5⟩ := bufInfo_spec (len := lc.1) (cap := lc.2) hi
    simp only [Templates.ofO, Except.bind]
    split
    · exact h2
    split
    · intro _; omega
    · refine Lo.map (β := UInt64) ?_ fun _ => rfl
      unfold growF
      cases sizeFrom nSizes 0 lc.2.toNat with
      | none => exact .err (by decide)
      | some i =>
        simp only [Templates.ofO, Except.bind]; split
        · refine (takeF_lo (i + 1) sp H h1 h2).bind fun r hr => Lo.ofO (by decide) fun q hq => ?_
          unfold moveS at hq; split at hq
          · obtain ⟨H2, g, rfl⟩ := Option.map_eq_some_iff.1 hq
            rw [giveS_lo g]; exact hr
          · cases hq
        · exact .err (by decide)

theorem oneF_lo {S : Sem1X} (h : ∀ env, LoS hb L (S env)) (env : Env) : LoS hb L (oneF S env) := fun sp H h1 h2 => (h env sp H h1 h2).map fun _ => rfl
theorem ifF_lo {c : Nat} {SP ST SE : SemWX} (hp : ∀ env, LoS hb L (SP env)) (ht : ∀ env, LoS hb L (ST env)) (he : ∀ env, LoS hb L (SE env)) (env : Env) :
    LoS hb L (ifF c SP ST SE env) := fun sp H h1 h2 => (hp env sp H h1 h2).bind fun r hr => by
  split
  · split
    · exact ht env sp _ h1 hr
    · exact he env sp _ h1 hr
  · exact .err (by decide)
theorem ifTF_lo {c : Nat} {SP : SemWX} {ST SE : SemTX} (hp : ∀ env, LoS hb L (SP env)) (ht : ∀ env, LoS hb L (ST env)) (he : ∀ env, LoS hb L (SE env)) (env : Env) :
    LoS hb L (ifTF c SP ST SE env) := fun sp H h1 h2 => (hp env sp H h1 h2).bind fun r hr => by
  split
  · split
    · exact ht env sp _ h1 hr
    · exact he env sp _ h1 hr
  · exact .err (by decide)
theorem letVF_lo {o : Option Nat} {S : SemWX} (h : ∀ env, LoS hb L (S env)) (env : Env) : LoS hb L (letVF hb o S env) := by
  cases o with
  | none => exact h env
  | some j =>
    intro sp H _ h2
    refine Lo.ofO (by decide) fun r hr => ?_
    unfold freeS at hr
    obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨H', g, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [giveS_lo g]; exact h2
theorem letF_lo {k w : Nat} {SV SB : SemWX} (hv : ∀ env, LoS hb L (SV env)) (hb' : ∀ env, LoS hb L (SB env)) (env : Env) : LoS hb L (letF k w SV SB env) :=
  fun sp H h1 h2 => (hv env sp H h1 h2).bind fun _ hr => hb' _ sp _ h1 hr
theorem letTF_lo {k w : Nat} {SV : SemWX} {SB : SemTX} (hv : ∀ env, LoS hb L (SV env)) (hb' : ∀ env, LoS hb L (SB env)) (env : Env) : LoS hb L (letTF k w SV SB env) :=
  fun sp H h1 h2 => (hv env sp H h1 h2).bind fun _ hr => hb' _ sp _ h1 hr
theorem fin1F_lo {SP : SemWX} {F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (hp : ∀ env, LoS hb L (SP env)) (hF : ∀ a, LoS hb L (F a)) (env : Env) :
    LoS hb L (fin1F SP F env) := fun sp H h1 h2 => (hp env sp H h1 h2).bind fun r hr => by
  split
  · exact (hF _ _ _ (by omega) hr).map fun _ => rfl
  · exact .err (by decide)
theorem fin2F_lo {SP : SemWX} {F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (hp : ∀ env, LoS hb L (SP env)) (hF : ∀ a b, LoS hb L (F a b)) (env : Env) :
    LoS hb L (fin2F SP F env) := fun sp H h1 h2 => (hp env sp H h1 h2).bind fun r hr => by
  split
  · exact (hF _ _ _ _ (by omega) hr).map fun _ => rfl
  · exact .err (by decide)
theorem fin3F_lo {SP : SemWX} {F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (hp : ∀ env, LoS hb L (SP env)) (hF : ∀ a b c, LoS hb L (F a b c)) (env : Env) :
    LoS hb L (fin3F SP F env) := fun sp H h1 h2 => (hp env sp H h1 h2).bind fun r hr => by
  split
  · exact (hF _ _ _ _ _ (by omega) hr).map fun _ => rfl
  · exact .err (by decide)
theorem callF_lo {pa : Nat} {SA : SemWX} {g : SemDX} (ha : ∀ env, LoS hb L (SA env)) (hg : ∀ args, LoS hb L (g args)) (env : Env) : LoS hb L (callF pa SA g env) :=
  fun sp H h1 h2 => (ha env sp H h1 h2).bind fun _ hr => hg _ _ _ (by omega) hr
theorem exitF_lo {S : SemWX} (h : ∀ env, LoS hb L (S env)) (env : Env) : LoS hb L (exitF S env) := fun sp H h1 h2 => (h env sp H h1 h2).map fun _ => rfl
theorem contF_lo {S : SemWX} (h : ∀ env, LoS hb L (S env)) (env : Env) : LoS hb L (contF S env) := fun sp H h1 h2 => (h env sp H h1 h2).map fun _ => rfl

theorem loopGoF_lo {p : Nat} {SZ SS : SemTX} (hz : ∀ env, LoS hb L (SZ env)) (hs : ∀ env, LoS hb L (SS env)) :
    ∀ (n : Nat) (env : Env), LoS hb L (loopGoF p SZ SS · n env ·)
  | n, env, sp, H, h1, h2 => by
    show Lo hb L (loopGoF p SZ SS sp n env H)
    unfold loopGoF; split
    · refine (hz env sp H h1 h2).bind fun r hr => ?_
      unfold exitOnlyF; split
      · exact hr
      · exact .err (by decide)
    · cases n with
      | zero => exact .err (by decide)
      | succ n =>
        refine (hs _ sp H h1 h2).bind fun r hr => ?_
        split
        · exact hr
        · exact loopGoF_lo hz hs n _ sp _ h1 hr
theorem loopF_lo {p : Nat} {SZ SS : SemTX} (hz : ∀ env, LoS hb L (SZ env)) (hs : ∀ env, LoS hb L (SS env)) (env : Env) : LoS hb L (loopF p SZ SS env) :=
  fun sp H h1 h2 => loopGoF_lo hz hs _ env sp H h1 h2
theorem defSF_lo {p nl : Nat} {Sb : SemWX} (h : ∀ env, LoS hb L (Sb env)) (args : List UInt64) : LoS hb L (defSF p nl Sb args) := by
  intro sp H h1 h2; unfold defSF; split
  · exact h _ _ _ (by omega) h2
  · exact .err (by decide)
/-- the prims that change no heap top -/
theorem same_lo {F : Nat → Hp → Option (UInt64 × Hp)} (h : ∀ sp H r, F sp H = some r → r.2.top = H.top) : LoS hb L (fun sp H => ofO .stuck (F sp H)) :=
  fun sp H _ h2 => Lo.ofO (by decide) fun r hr => by rw [h sp H r hr]; exact h2
end

theorem bgetF_top {hb : Nat} {a b : UInt64} {sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : bgetF hb a b sp H = some r) : r.2.top = H.top := by
  simp only [bgetF, Option.bind_eq_some_iff] at h
  obtain ⟨l, -, h⟩ := h
  split at h
  · split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  · cases h; rfl
theorem bsetF_top {hb : Nat} {a b c : UInt64} {sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : bsetF hb a b c sp H = some r) : r.2.top = H.top := by
  simp only [bsetF, Option.bind_eq_some_iff] at h
  obtain ⟨l, -, h⟩ := h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem primSF_lo {K : SC} {pn L : Nat} {SA : SemWX} (h : ∀ env, LoS K.hb L (SA env)) (env : Env) : LoS K.hb L (primSF K pn SA env) := by
  unfold primSF
  split
  · exact leafF_lo _ env
  split
  · exact oneF_lo (fun _ => takeF_lo iniSize) env
  split
  · refine fin1F_lo h (fun a => same_lo fun sp H r e => ?_) env
    unfold primF1 at e; split at e
    · cases e; rfl
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  split
  · exact fin3F_lo h (fun a b c => same_lo fun sp H r e => bsetF_top e) env
  · refine fin2F_lo h (fun a b => ?_) env
    unfold primF2F; split
    · exact same_lo fun sp H r e => bgetF_top e
    split
    · exact fun sp H _ h2 => Lo.ofO (by decide) fun r hr => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hr; exact h2
    · exact bpushFF_lo a b

mutual
theorem svF_lo (K : SC) (L : Nat) (fsX : Nat → SemDX) (hfs : ∀ i args, LoS K.hb L (fsX i args)) : ∀ (e : ParSpec.Nd) (env : Env), LoS K.hb L (svF K fsX e env)
  | .const _, env => by simp only [svF]; exact leafF_lo _ env
  | .loc s w, env => by simp only [svF]; exact localF_lo w s env
  | .bin op a b, env => by
    simp only [svF]
    exact fin2F_lo (pairF_lo (svF_lo K L fsX hfs a) (rightF_lo b (svF_lo K L fsX hfs b))) (fun x y => same_lo fun sp H r e => by cases e; rfl) env
  | .ite c a b t e, env => by
    simp only [svF]; cases hsig : sigS c a b with
    | some q => obtain ⟨s, s'⟩ := q; exact ifF_lo (pairF_lo (localF_lo 1 _) (rightF_lo _ (localF_lo 1 _))) (svF_lo K L fsX hfs t) (svF_lo K L fsX hfs e) env
    | none => exact ifF_lo (pairF_lo (svF_lo K L fsX hfs a) (rightF_lo b (svF_lo K L fsX hfs b))) (svF_lo K L fsX hfs t) (svF_lo K L fsX hfs e) env
  | .letE s w v b, env => by simp only [svF]; exact letF_lo (letVF_lo (svF_lo K L fsX hfs v)) (svF_lo K L fsX hfs b) env
  | .pair cs, env => by simp only [svF]; exact svLF_lo K L fsX hfs cs env
  | .call i as, env => by simp only [svF]; exact callF_lo (svLF_lo K L fsX hfs as) (hfs i) env
  | .prim pn as, env => by simp only [svF]; exact primSF_lo (svLF_lo K L fsX hfs as) env
  | .loop z s, env => by simp only [svF]; exact loopF_lo (stF_lo K L fsX hfs z) (stF_lo K L fsX hfs s) env
  | .cont _, env => fun _ _ _ _ => by simp only [svF]; exact .err (by decide)
theorem stF_lo (K : SC) (L : Nat) (fsX : Nat → SemDX) (hfs : ∀ i args, LoS K.hb L (fsX i args)) : ∀ (e : ParSpec.Nd) (env : Env), LoS K.hb L (stF K fsX e env)
  | .ite c a b t e, env => by
    simp only [stF]; cases hsig : sigS c a b with
    | some q => obtain ⟨s, s'⟩ := q; exact ifTF_lo (pairF_lo (localF_lo 1 _) (rightF_lo _ (localF_lo 1 _))) (stF_lo K L fsX hfs t) (stF_lo K L fsX hfs e) env
    | none => exact ifTF_lo (pairF_lo (svF_lo K L fsX hfs a) (rightF_lo b (svF_lo K L fsX hfs b))) (stF_lo K L fsX hfs t) (stF_lo K L fsX hfs e) env
  | .letE s w v b, env => by simp only [stF]; exact letTF_lo (letVF_lo (svF_lo K L fsX hfs v)) (stF_lo K L fsX hfs b) env
  | .cont e, env => by simp only [stF]; exact contF_lo (svF_lo K L fsX hfs e) env
  | .const v, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.const v)) env
  | .loc s w, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.loc s w)) env
  | .bin op a b, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.bin op a b)) env
  | .pair cs, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.pair cs)) env
  | .call i as, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.call i as)) env
  | .prim p as, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.prim p as)) env
  | .loop z s, env => by simp only [stF]; exact exitF_lo (svF_lo K L fsX hfs (.loop z s)) env
theorem svLF_lo (K : SC) (L : Nat) (fsX : Nat → SemDX) (hfs : ∀ i args, LoS K.hb L (fsX i args)) : ∀ (cs : List ParSpec.Nd) (env : Env), LoS K.hb L (svLF K fsX cs env)
  | [], env => by simp only [svLF]; exact nilF_lo env
  | c :: cs, env => by simp only [svLF]; exact pairF_lo (svF_lo K L fsX hfs c) (svLF_lo K L fsX hfs cs) env
end

/-- **every def keeps the heap below `L`** (a routine written by hand must do so itself) -/
theorem semAtF_lo (P : Templates.PC) (ds : List ParSpec.DefA) (L : Nat) (hov : ∀ k g, P.ov k = some g → ∀ args, LoS P.hb L (g.run P.hb args)) :
    ∀ (k : Nat) (args : List UInt64), LoS P.hb L (semAtF P ds k args)
  | k, args => by
    have hD : ∀ j a, LoS P.hb L (semAtDF P ds k j a) := by
      intro j
      induction j with
      | zero =>
        intro a; rw [semAtDF]
        refine defSF_lo (svF_lo (scAt P ds k) L _ (fun n b => ?_) _) a
        split
        · exact semAtF_lo P ds L hov n b
        · exact fun _ _ _ _ => .err (by decide)
      | succ j ih =>
        intro a; rw [semAtDF]
        refine defSF_lo (svF_lo (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) L _ (fun n b => ?_) _) a
        split
        · exact semAtF_lo P ds L hov n b
        · split
          · exact ih b
          · exact fun _ _ _ _ => .err (by decide)
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho]; exact hov k g ho args
    | none => rw [semAtF_eq P ds ho]; exact hD _ args
termination_by k => k
end NanoMain
