/- Nano/SelfHost/Bridge/SemX: E's semantics with the failure kind (`Fail`: capacity, room, stuck), for the capacity /
out-of-memory exits.  Each combinator `…X` returns `Except Fail`; `toO` (lifted: `oW`, `oT`, `o1`, `oD`) forgets the kind. -/
import Nano.Run.NdProg
namespace Templates
open CallProbe ParSpec

abbrev SemWX := Env → Nat → Hp → Except Fail (List UInt64 × Hp)
abbrev SemTX := Env → Nat → Hp → Except Fail (TRes × Hp)
abbrev Sem1X := Env → Nat → Hp → Except Fail (UInt64 × Hp)

theorem toO_bind {α β : Type} (x : Except Fail α) (f : α → Except Fail β) :
    toO (x.bind f) = (toO x).bind fun a => toO (f a) := by cases x <;> rfl
theorem toO_map {α β : Type} (x : Except Fail α) (f : α → β) : toO (x.map f) = (toO x).map f := by cases x <;> rfl

/-! ## the combinators -/

def oneF (S : Sem1X) : SemWX := fun env sp H => (S env sp H).map fun r => ([r.1], r.2)
def nilF : SemWX := fun _ _ H => .ok ([], H)
def pairF (wa : Nat) (SA SB : SemWX) : SemWX :=
  fun env sp H => (SA env sp H).bind fun r1 => (SB env (sp - 8 * wa) r1.2).bind fun r2 => .ok (r1.1 ++ r2.1, r2.2)
def ifF (cmp : Nat) (SP ST SE : SemWX) : SemWX :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b] => if cmpF cmp a b then ST env sp r.2 else SE env sp r.2
    | _ => .error .stuck
def letF (k0 w : Nat) (SV SB : SemWX) : SemWX :=
  fun env sp H => (SV env sp H).bind fun r => SB (setW env k0 w r.1) sp r.2
def leafF (V : Env → UInt64) : SemWX := fun env sp H => if H.top + 8 ≤ sp then .ok ([V env], H) else .error .room
def localF (k : Nat) : Nat → SemWX
  | 0 => nilF
  | w + 1 => pairF 1 (leafF (fun env => env k)) (localF (k + 1) w)
def fin1F (SP : SemWX) (F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) : SemWX :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a] => (F a (sp - 8) r.2).map fun x => ([x.1], x.2)
    | _ => .error .stuck
def fin2F (SP : SemWX) (F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) : SemWX :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b] => (F a b (sp - 16) r.2).map fun x => ([x.1], x.2)
    | _ => .error .stuck
def fin3F (SP : SemWX) (F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) : SemWX :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b, c] => (F a b c (sp - 24) r.2).map fun x => ([x.1], x.2)
    | _ => .error .stuck
def exitF (S : SemWX) : SemTX := fun env sp H => (S env sp H).map fun r => (.inl r.1, r.2)
def contF (S : SemWX) : SemTX := fun env sp H => (S env sp H).map fun r => (.inr r.1, r.2)
def ifTF (cmp : Nat) (SP : SemWX) (ST SE : SemTX) : SemTX :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b] => if cmpF cmp a b then ST env sp r.2 else SE env sp r.2
    | _ => .error .stuck
def letTF (k0 w : Nat) (SV : SemWX) (SB : SemTX) : SemTX :=
  fun env sp H => (SV env sp H).bind fun r => SB (setW env k0 w r.1) sp r.2
def exitOnlyF (r : TRes × Hp) : Except Fail (List UInt64 × Hp) :=
  match r.1 with | .inl vs => .ok (vs, r.2) | .inr _ => .error .stuck
def loopGoF (p : Nat) (SZ SS : SemTX) (sp : Nat) : Nat → Env → Hp → Except Fail (List UInt64 × Hp)
  | n, env, H =>
    if env 0 = 0 then (SZ env sp H).bind exitOnlyF
    else match n with
      | 0 => .error .stuck
      | n + 1 => (SS (decE env) sp H).bind fun r => match r.1 with
        | .inl vs => .ok (vs, r.2)
        | .inr st => loopGoF p SZ SS sp n (setW (decE env) 1 (p - 1) st) r.2
def loopF (p : Nat) (SZ SS : SemTX) : SemWX := fun env sp H => loopGoF p SZ SS sp (env 0).toNat env H
def defSF (p nl : Nat) (Sb : SemWX) : SemDX :=
  fun args sp H => if H.top + 16 + 8 * (nl - p) + 2000 ≤ sp then Sb (argEnv p args) (sp - 16 - 8 * (nl - p)) H else .error .room
def callF (pa : Nat) (SA : SemWX) (Sd : SemDX) : SemWX :=
  fun env sp H => (SA env sp H).bind fun r => Sd r.1 (sp - 8 * pa) r.2

/-! ## forgetting the kind -/

def oW (S : SemWX) : SemW := fun env sp H => toO (S env sp H)
def oT (S : SemTX) : SemT := fun env sp H => toO (S env sp H)
def o1 (S : Sem1X) : Env → Nat → Hp → Option (UInt64 × Hp) := fun env sp H => toO (S env sp H)

theorem oW_one (S : Sem1X) : oW (oneF S) = one (o1 S) := by
  funext env sp H; simp [oW, oneF, one, o1, toO_map]
theorem oW_nil : oW nilF = nilS := rfl
theorem oW_pair (wa : Nat) (SA SB : SemWX) : oW (pairF wa SA SB) = pairS wa (oW SA) (oW SB) := by
  funext env sp H; simp only [oW, pairF, pairS, toO_bind, toO_ok]
theorem oW_if (cmp : Nat) (SP ST SE : SemWX) : oW (ifF cmp SP ST SE) = ifS cmp (oW SP) (oW ST) (oW SE) := by
  funext env sp H; simp only [oW, ifF, ifS, toO_bind]; congr 1; funext r; obtain ⟨l, H'⟩ := r; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> dsimp only <;>
    first | rfl | (by_cases hc : cmpF cmp a b <;> simp [hc])
theorem oW_let (k0 w : Nat) (SV SB : SemWX) : oW (letF k0 w SV SB) = letS k0 w (oW SV) (oW SB) := by
  funext env sp H; simp only [oW, letF, letS, toO_bind]
theorem oW_leaf (V : Env → UInt64) : oW (leafF V) = leafS V := by
  funext env sp H; simp only [oW, leafF, leafS]; split <;> rfl
theorem oW_local (k : Nat) : ∀ w, oW (localF k w) = localS k w
  | 0 => rfl
  | w + 1 => by simp only [localF, localS, oW_pair, oW_leaf, oW_local (k + 1) w]
theorem oW_fin1 (SP : SemWX) (F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) :
    oW (fin1F SP F) = fin1S (oW SP) (fun a sp H => toO (F a sp H)) := by
  funext env sp H; simp only [oW, fin1F, fin1S, toO_bind]; congr 1; funext r; obtain ⟨l, H'⟩ := r; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [toO_map]
theorem oW_fin2 (SP : SemWX) (F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) :
    oW (fin2F SP F) = fin2S (oW SP) (fun a b sp H => toO (F a b sp H)) := by
  funext env sp H; simp only [oW, fin2F, fin2S, toO_bind]; congr 1; funext r; obtain ⟨l, H'⟩ := r; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [toO_map]
theorem oW_fin3 (SP : SemWX) (F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) :
    oW (fin3F SP F) = fin3S (oW SP) (fun a b c sp H => toO (F a b c sp H)) := by
  funext env sp H; simp only [oW, fin3F, fin3S, toO_bind]; congr 1; funext r; obtain ⟨l, H'⟩ := r; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [toO_map]
theorem oT_exit (S : SemWX) : oT (exitF S) = exitS (oW S) := by funext env sp H; simp [oT, oW, exitF, exitS, toO_map]
theorem oT_cont (S : SemWX) : oT (contF S) = contS (oW S) := by funext env sp H; simp [oT, oW, contF, contS, toO_map]
theorem oT_if (cmp : Nat) (SP : SemWX) (ST SE : SemTX) : oT (ifTF cmp SP ST SE) = ifTS cmp (oW SP) (oT ST) (oT SE) := by
  funext env sp H; simp only [oT, oW, ifTF, ifTS, toO_bind]; congr 1; funext r; obtain ⟨l, H'⟩ := r; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> dsimp only <;>
    first | rfl | (by_cases hc : cmpF cmp a b <;> simp [hc])
theorem oT_let (k0 w : Nat) (SV : SemWX) (SB : SemTX) : oT (letTF k0 w SV SB) = letTS k0 w (oW SV) (oT SB) := by
  funext env sp H; simp only [oT, oW, letTF, letTS, toO_bind]
theorem toO_loopGo (p : Nat) (SZ SS : SemTX) (sp : Nat) :
    ∀ n env H, toO (loopGoF p SZ SS sp n env H) = loopGo p (oT SZ) (oT SS) sp n env H := by
  intro n
  induction n with
  | zero =>
    intro env H; unfold loopGoF loopGo
    split
    · simp only [toO_bind, oT]; congr 1; funext r; obtain ⟨t, H'⟩ := r; rcases t with vs | st <;> rfl
    · rfl
  | succ n ih =>
    intro env H; unfold loopGoF loopGo
    split
    · simp only [toO_bind, oT]; congr 1; funext r; obtain ⟨t, H'⟩ := r; rcases t with vs | st <;> rfl
    · simp only [toO_bind, oT]; congr 1; funext r; obtain ⟨t, H'⟩ := r; rcases t with vs | st
      · rfl
      · exact ih _ _
theorem oW_loop (p : Nat) (SZ SS : SemTX) : oW (loopF p SZ SS) = loopS p (oT SZ) (oT SS) := by
  funext env sp H; simp only [oW, loopF, loopS, toO_loopGo]
theorem oD_def (p nl : Nat) (Sb : SemWX) : oD (defSF p nl Sb) = defS p nl (oW Sb) := by
  funext args sp H; simp only [oD, defSF, defS, oW]; split <;> rfl
theorem oW_call (pa : Nat) (SA : SemWX) (Sd : SemDX) : oW (callF pa SA Sd) = callS pa (oW SA) (oD Sd) := by
  funext env sp H; simp only [oW, callF, callS, oD, toO_bind]

/-! ## the prims: only BPUSH's full buffer is `cap`, BNEW's missing room is `room`; the rest cannot fail on a well-formed heap -/

/-- `takeS` with its two kinds of failure: no room, or (never on a well-formed heap) a broken list; that one first, for the routine writes to the free
block before it looks for room on the stack -/
def takeF (hb i sp : Nat) (H : Hp) : Except Fail (UInt64 × Hp) :=
  if DownOk hb H then (ofO .stuck (hread hb H (hb + 8 * i))).bind fun d =>
    if d = 0 then ofO .room (takeS hb i sp H) else (ofO .stuck (hread hb H (hb + d.toNat))).bind fun _ => ofO .room (takeS hb i sp H)
  else .error .stuck

theorem takeF_ok (hb i sp : Nat) (H : Hp) : toO (takeF hb i sp H) = takeS hb i sp H := by
  by_cases h : DownOk hb H
  · cases h0 : hread hb H (hb + 8 * i) with
    | none => simp [takeF, takeS, h, h0, ofO, toO, Except.bind]
    | some d =>
      simp only [takeF, h, h0, ofO, Except.bind, ite_true]
      split
      · cases takeS hb i sp H <;> rfl
      · rename_i h1
        cases h2 : hread hb H (hb + d.toNat) with
        | none => simp [takeS, h, h0, h1, h2, toO]
        | some n => cases takeS hb i sp H <;> rfl
  · simp [takeF, takeS, h, toO]

/-- a taken block is never a list that is full -/
theorem takeF_cap (hb i sp : Nat) (H : Hp) : takeF hb i sp H ≠ .error .cap := by
  have l : ∀ {α : Type} (o : Option α), ofO Fail.room o ≠ .error .cap := fun o e => by cases o <;> cases e
  unfold takeF; split
  · cases hread hb H (hb + 8 * i) with
    | none => intro e; cases e
    | some d =>
      simp only [ofO, Except.bind]; split
      · exact l _
      · cases hread hb H (hb + d.toNat) with
        | none => intro e; cases e
        | some n => exact l _
  · intro e; cases e

/-- `growS` with its kinds of failure -/
def growF (hb : Nat) (b : UInt64) (r sp : Nat) (H : Hp) : Except Fail (UInt64 × Hp) :=
  (ofO .stuck (sizeFrom nSizes 0 r)).bind fun i =>
    if i + 1 < nSizes then (takeF hb (i + 1) sp H).bind fun t => ofO .stuck (moveS hb b r (capOf (i + 1)) t.1 t.2) else .error .stuck

theorem growF_ok (hb : Nat) (b : UInt64) (r sp : Nat) (H : Hp) : toO (growF hb b r sp H) = growS hb b r sp H := by
  unfold growF growS; simp only [toO_bind, toO_ofO]; congr 1; funext i; split
  · simp only [toO_bind, takeF_ok, toO_ofO]
  · rfl

/-- `bpushF` with its kinds of failure: `cap` for a list of the largest size, `room` where a larger block finds no room -/
def bpushFF (hb : Nat) : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp) :=
  fun buf v sp H => (ofO .stuck (bufInfo hb H buf)).bind fun lc =>
    if lc.1.toNat < lc.2.toNat then .ok (putS buf lc.1 v H)
    else if maxRoom ≤ lc.2.toNat then .error .cap
    else (growF hb buf lc.2.toNat sp H).map fun r => putS r.1 lc.1 v r.2

/-- only a Nat's operation gives the stop `big` -/
theorem ofO_big {α : Type} {f : Fail} (hf : f ≠ .big) (o : Option α) : ofO f o ≠ .error .big := by cases o <;> simp [ofO, hf]
theorem bind_big {α β : Type} {x : Except Fail α} {f : α → Except Fail β} (h : x ≠ .error .big) (hf : ∀ a, f a ≠ .error .big) : x.bind f ≠ .error .big := by
  cases x with
  | error e => simpa [Except.bind] using h
  | ok a => exact hf a
theorem map_big {α β : Type} {x : Except Fail α} {f : α → β} (h : x ≠ .error .big) : x.map f ≠ .error .big := by
  cases x with
  | error e => simpa [Except.map] using h
  | ok a => simp [Except.map]
theorem takeF_big (hb i sp : Nat) (H : Hp) : takeF hb i sp H ≠ .error .big := by
  unfold takeF; split
  · refine bind_big (ofO_big (by decide) _) fun d => ?_
    split
    · exact ofO_big (by decide) _
    · exact bind_big (ofO_big (by decide) _) fun _ => ofO_big (by decide) _
  · simp
theorem growF_big (hb : Nat) (b : UInt64) (r sp : Nat) (H : Hp) : growF hb b r sp H ≠ .error .big := by
  unfold growF; refine bind_big (ofO_big (by decide) _) fun i => ?_
  split
  · exact bind_big (takeF_big _ _ _ _) fun _ => ofO_big (by decide) _
  · simp
theorem bpushFF_big (hb : Nat) (buf v : UInt64) (sp : Nat) (H : Hp) : bpushFF hb buf v sp H ≠ .error .big := by
  unfold bpushFF; refine bind_big (ofO_big (by decide) _) fun lc => ?_
  split
  · simp
  split
  · simp
  · exact map_big (growF_big _ _ _ _ _)

theorem toO_bpush (hb : Nat) (buf v : UInt64) (sp : Nat) (H : Hp) : toO (bpushFF hb buf v sp H) = bpushF hb buf v sp H := by
  unfold bpushFF bpushF; simp only [toO_bind, toO_ofO]; congr 1; funext lc; split
  · rfl
  split
  · rfl
  · rw [toO_map, growF_ok]

/-- the prims of two operands with their kinds -/
def primF2F (K : SC) (pn : Nat) : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp) :=
  if pn = 7 then fun a b sp H => ofO .stuck (bgetF K.hb a b sp H)
  else if 10 < pn then (fun a b _ H => ofO .big ((natW pn a b).map (·, H))) else bpushFF K.hb

theorem toO_primF2 (K : SC) (pn : Nat) : (fun a b sp H => toO (primF2F K pn a b sp H)) = primF2 K pn := by
  funext a b sp H; unfold primF2F primF2; split
  · simp
  split
  · simp
  · exact toO_bpush _ _ _ _ _

/-- a PRIM's kinded semantics on its operands' `SA` -/
def primSF (K : SC) (pn : Nat) (SA : SemWX) : SemWX :=
  if pn = 1 ∨ pn = 3 then leafF (fun _ => K.c29)
  else if pn = 5 then oneF (fun _ => takeF K.hb iniSize)
  else if pn = 2 ∨ pn = 6 then fin1F SA (fun a sp H => ofO .stuck (primF1 K pn a sp H))
  else if pn = 8 then fin3F SA (fun a b c sp H => ofO .stuck (bsetF K.hb a b c sp H))
  else fin2F SA (primF2F K pn)

theorem oW_primS (K : SC) (pn : Nat) (SA : SemWX) : oW (primSF K pn SA) = primS K pn (oW SA) := by
  unfold primSF primS
  split
  · exact oW_leaf _
  split
  · simp only [oW_one]; congr; funext env sp H; simp [o1, takeF_ok]
  split
  · simp only [oW_fin1]; congr; funext a sp H; simp
  split
  · simp only [oW_fin3]; congr; funext a b c sp H; simp
  · simp only [oW_fin2, toO_primF2]

theorem primSF_env {K : SC} {pn : Nat} {SA SB : SemWX} {env : Env} (h : SA env = SB env) :
    primSF K pn SA env = primSF K pn SB env := by
  unfold primSF
  repeat' split
  all_goals first
    | rfl
    | (funext sp H; simp only [fin1F, fin2F, fin3F, h])

/-! ## E's semantics with kinds; the callees' semantics `fsX` -/

/-- the right operand of a BIN or a compare: a leaf goes to a register, so there is no room check (`rightS`) -/
def rightF (b : Nd) (S : SemWX) : SemWX := match leafR b with
  | some V => fun env _ H => .ok ([V env], H)
  | none => S
theorem rightF_some {b : Nd} {S : SemWX} {V : Env → UInt64} (h : leafR b = some V) :
    rightF b S = fun env _ H => .ok ([V env], H) := by simp [rightF, h]
theorem rightF_none {b : Nd} {S : SemWX} (h : leafR b = none) : rightF b S = S := by simp [rightF, h]
theorem oW_right (b : Nd) (S : SemWX) : oW (rightF b S) = rightS b (oW S) := by
  cases h : leafR b with
  | none => rw [rightF_none h, rightS_none h]
  | some V => rw [rightF_some h, rightS_some h]; rfl

theorem rightF_env {b : Nd} {S S' : SemWX} {env : Env} (h : S env = S' env) : rightF b S env = rightF b S' env := by
  cases hl : leafR b with
  | none => rw [rightF_none hl, rightF_none hl]; exact h
  | some V => rw [rightF_some hl, rightF_some hl]

/-- what a LET's right side means, with kinds (`letV`); `free` is stuck where there is no block -/
def letVF (hb : Nat) : Option Nat → SemWX → SemWX
  | some j, _ => fun env sp H => ofO .stuck (freeS hb j env sp H)
  | none, S => S
theorem oW_letV (hb : Nat) (o : Option Nat) (S : SemWX) : oW (letVF hb o S) = letV hb o (oW S) := by
  cases o with
  | none => rfl
  | some j => funext env sp H; simp only [oW, letVF, letV, toO_ofO]

theorem letVF_env {hb : Nat} {o : Option Nat} {S S' : SemWX} {env : Env} (h : S env = S' env) : letVF hb o S env = letVF hb o S' env := by
  cases o with
  | none => exact h
  | some j => rfl

mutual
def svF (K : SC) (fsX : Nat → SemDX) : Nd → SemWX
  | .const v => leafF (fun _ => v)
  | .loc s w => localF s w
  | .bin op a b => fin2F (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) (fun a b sp H => ofO .stuck (aluF2 op a b sp H))
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) (svF K fsX t) (svF K fsX e)
    | none => ifF c (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) (svF K fsX t) (svF K fsX e)
  | .letE s w v b => letF s w (letVF K.hb (frV w v) (svF K fsX v)) (svF K fsX b)
  | .pair cs => svLF K fsX cs
  | .call id as => callF (K.npwOf id) (svLF K fsX as) (fsX id)
  | .prim pn as => primSF K pn (svLF K fsX as)
  | .loop z s => loopF K.p (stF K fsX z) (stF K fsX s)
  | .cont _ => fun _ _ _ => .error .stuck
def stF (K : SC) (fsX : Nat → SemDX) : Nd → SemTX
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifTF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) (stF K fsX t) (stF K fsX e)
    | none => ifTF c (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) (stF K fsX t) (stF K fsX e)
  | .letE s w v b => letTF s w (letVF K.hb (frV w v) (svF K fsX v)) (stF K fsX b)
  | .cont e => contF (svF K fsX e)
  | e => exitF (svF K fsX e)
def svLF (K : SC) (fsX : Nat → SemDX) : List Nd → SemWX
  | [] => nilF
  | c :: cs => pairF (wd K c) (svF K fsX c) (svLF K fsX cs)
end

mutual
theorem oW_sv (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) :
    ∀ e : Nd, oW (svF K fsX e) = sv K e
  | .const v => by simp only [svF, sv, oW_leaf]
  | .loc s w => by simp only [svF, sv, oW_local]
  | .bin op a b => by
    simp only [svF, sv, oW_fin2, oW_pair, oW_right, oW_sv K fsX hf a, oW_sv K fsX hf b, toO_ofO]
  | .ite c a b t e => by
    simp only [svF, sv]
    split
    next s s' hs => simp only [hs, oW_if, oW_pair, oW_right, oW_local, oW_sv K fsX hf t, oW_sv K fsX hf e]
    next hs => simp only [hs, oW_if, oW_pair, oW_right, oW_sv K fsX hf a, oW_sv K fsX hf b, oW_sv K fsX hf t, oW_sv K fsX hf e]
  | .letE s w v b => by simp only [svF, sv, oW_let, oW_letV, oW_sv K fsX hf v, oW_sv K fsX hf b]
  | .pair cs => by simp only [svF, sv, oW_svL K fsX hf cs]
  | .call id as => by simp only [svF, sv, oW_call, oW_svL K fsX hf as, hf]
  | .prim pn as => by simp only [svF, sv, oW_primS, oW_svL K fsX hf as]
  | .loop z s => by simp only [svF, sv, oW_loop, oT_st K fsX hf z, oT_st K fsX hf s]
  | .cont _ => by funext env sp H; simp [oW, svF, sv]
theorem oT_st (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) :
    ∀ e : Nd, oT (stF K fsX e) = st K e
  | .ite c a b t e => by
    simp only [stF, st]
    split
    next s s' hs => simp only [hs, oT_if, oW_pair, oW_right, oW_local, oT_st K fsX hf t, oT_st K fsX hf e]
    next hs => simp only [hs, oT_if, oW_pair, oW_right, oW_sv K fsX hf a, oW_sv K fsX hf b, oT_st K fsX hf t, oT_st K fsX hf e]
  | .letE s w v b => by simp only [stF, st, oT_let, oW_letV, oW_sv K fsX hf v, oT_st K fsX hf b]
  | .cont e => by simp only [stF, st, oT_cont, oW_sv K fsX hf e]
  | .const v => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.const v)]
  | .loc s w => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.loc s w)]
  | .bin op a b => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.bin op a b)]
  | .pair cs => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.pair cs)]
  | .call id as => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.call id as)]
  | .prim pn as => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.prim pn as)]
  | .loop z s => by simp only [stF, st, oT_exit, oW_sv K fsX hf (.loop z s)]
theorem oW_svL (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) :
    ∀ cs : List Nd, oW (svLF K fsX cs) = svL K cs
  | [] => by simp only [svLF, svL, oW_nil]
  | c :: cs => by simp only [svLF, svL, oW_pair, oW_sv K fsX hf c, oW_svL K fsX hf cs]
end

def dfltF : SemDX := fun _ _ _ => .error .stuck

mutual
/-- def k's semantics with kinds: `semAtDF` at the call's own depth (G5) -/
def semAtF (P : PC) (ds : List DefA) (k : Nat) : SemDX :=
  match P.ov k with
  | some g => g.run P.hb
  | none => fun xs => semAtDF P ds k (depthUD (dA ds k) xs) xs
termination_by (k, 1, 0)
/-- def k's semantics with kinds, self-calls at depth `j` (depth 0: `dfltF`) -/
def semAtDF (P : PC) (ds : List DefA) (k : Nat) : Nat → SemDX
  | 0 => defSF (dA ds k).npw (dA ds k).nslots
      (svF (scAt P ds k) (fun n => if _h : n < k then semAtF P ds n else dfltF) (dA ds k).body)
  | j + 1 => defSF (dA ds k).npw (dA ds k).nslots
      (svF (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j))
        (fun n => if _h : n < k then semAtF P ds n else if n = k then semAtDF P ds k j else dfltF) (dA ds k).body)
termination_by j => (k, 0, j)
end

theorem semAtF_eq (P : PC) (ds : List DefA) {k : Nat} (h : P.ov k = none) (xs : List UInt64) :
    semAtF P ds k xs = semAtDF P ds k (depthUD (dA ds k) xs) xs := by
  rw [semAtF]; simp only [h]

theorem semAtF_ov (P : PC) (ds : List DefA) {k : Nat} {g : HandRun} (h : P.ov k = some g) : semAtF P ds k = g.run P.hb := by
  rw [semAtF]; simp only [h]

/-- a stack pointer below the heap's top: the def's own room check fails -/
theorem semAtF_low (P : PC) (ds : List DefA) (k : Nat) (xs : List UInt64) {sp : Nat} {H : Hp} (h : sp < H.top) : semAtF P ds k xs sp H = .error .room := by
  cases ho : P.ov k with
  | some g => rw [semAtF_ov P ds ho]; exact g.low _ _ _ _ h
  | none => rw [semAtF_eq P ds ho]; cases depthUD (dA ds k) xs <;> rw [semAtDF] <;> simp only [defSF] <;> rw [ite_eq_right (by omega)]

theorem oD_dfltF : oD dfltF = dflt := rfl

/-- **forgetting the kind gives E's semantics**, at every depth and at the call's own depth -/
theorem oD_semAt_both (P : PC) (ds : List DefA) (k : Nat) :
    oD (semAtF P ds k) = semAt P ds k ∧ ∀ j, oD (semAtDF P ds k j) = semAtD P ds k j := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hD : ∀ j, oD (semAtDF P ds k j) = semAtD P ds k j := by
      intro j
      induction j with
      | zero =>
        rw [semAtDF, semAtD_zero, oD_def, oW_sv]
        intro n
        simp only [scAt, scW]
        by_cases h : n < k
        · simp only [h, dite_true, ite_true, (ih n h).1]
        · simp only [h, dite_false, ite_false, oD_dfltF]; split <;> rfl
      | succ j ihj =>
        rw [semAtDF, semAtD_succ, oD_def, oW_sv]
        intro n
        simp only [scW]
        by_cases h : n < k
        · simp only [h, dite_true, ite_true, (ih n h).1]
        · by_cases e : n = k
          · subst e; simp only [h, dite_false, ite_false, ite_true, ihj]
          · simp only [h, e, dite_false, ite_false, oD_dfltF]
    refine ⟨?_, hD⟩
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho, semAt_ov P ds ho]
    | none =>
    funext xs sp H
    rw [semAt_eq P ds ho, ← hD]
    show toO (semAtF P ds k xs sp H) = toO (semAtDF P ds k (depthUD (dA ds k) xs) xs sp H)
    rw [semAtF_eq P ds ho]

theorem oD_semAt (P : PC) (ds : List DefA) (k : Nat) : oD (semAtF P ds k) = semAt P ds k := (oD_semAt_both P ds k).1
theorem oD_semAtD (P : PC) (ds : List DefA) (k j : Nat) : oD (semAtDF P ds k j) = semAtD P ds k j :=
  (oD_semAt_both P ds k).2 j

end Templates
