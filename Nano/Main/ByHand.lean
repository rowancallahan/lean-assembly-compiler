/- Nano/Main/ByHand: **routines written by hand**.  A routine (`ByHand`) is a def together with machine code for it and the proofs that this code does what the def says; there
is no way to write one down without the proofs.  `codeWith enc B x` compiles the text `x` with the routines `B`: the compiler as it is, but a def that is in `B` runs its
routine.  It refuses, with a reason, a routine that no def of the text has, and one whose types or kinds of the arguments differ from what the compiler has found.
`with_correct`, `with_runs`: the compiler's theorems (Spec's `CompileCorrect`, `CompileRuns`) hold of it, for every target (`_g`; x86-64: Testing/x86/X86K/XByHand).  Testing/notes/MEMORY_INTERFACE.md shows an example.
NOT part of the compiled compiler: `codeWith` is a Lean function. -/
import Nano.Main.NatStop
import Nano.Main.TopOn
import Nano.Run.HandCode
import Nano.SelfHost.Bridge.Decode
import Nano.Parser.DefEq
import Nano.Run.CjUnique
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- what a routine leaves of the lists `σ` (address to list) that it was called with: the heap holds the lists `σ'`; a result that is a list is new or one that was given
to the routine, no two results are the same list, and every list that was not given to it is as before -/
structure Left (hb : Nat) (P R : List Nat) (σ : AH) (args : List W) (ws : List UInt64) (res : List W) (rs : List UInt64) (H' : Hp) (σ' : AH) : Prop where
  heap : AHeap hb κC H' σ'
  top8 : H'.top % 8 = 0
  top : hb ≤ H'.top
  len : res.length = R.length ∧ rs.length = R.length
  results : ∀ (j e : Nat) (x : W) (u : UInt64), R[j]? = some e → res[j]? = some x → rs[j]? = some u → VR σ' x u ∧
      (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → σ u.toNat = none ∨
        ∃ (j' : Nat) (l' : List UInt64), P[j']? = some 1 ∧ args[j']? = some (W.b l') ∧ ws[j']? = some u)
  own : ∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → R[j]? = some 1 → R[j']? = some 1 →
      res[j]? = some (W.b l) → res[j']? = some (W.b l') → rs[j]? = some u → rs[j']? = some u' → u ≠ u'
  rest : ∀ a, (σ a).isSome → (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → args[j]? = some (W.b l) →
      ws[j]? = some u → u.toNat ≠ a) → σ' a = σ a

/-- **`run` does on memory what the def's meaning `f` says**: called with values `args` that lie in the heap as `ws`, it gives f's value, or stops because a list is full
where f does, or it lacks room, which must end when the stack is far enough from the heap -/
def Does (hb : Nat) (Pk : List Kd) (P R : List Nat) (f : List W → Except Stop (List W)) (run : SemDX) : Prop :=
  ∀ σ args ws H, AHeap hb κC H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws → ∃ N, ∀ sp,
    (run ws sp H = .error .room ∧ (sp < H.top + N ∨ 2 ^ 62 ≤ sp)) ∨
    (∃ res rs H' σ', f args = .ok res ∧ run ws sp H = .ok (rs, H') ∧ Left hb P R σ args ws res rs H' σ') ∨
    (f args = .error .cap ∧ run ws sp H = .error .cap)

section
variable {hb : Nat} {Pk : List Kd} {P R : List Nat} {f f' : List W → Except Stop (List W)} {run : SemDX}
theorem Does.congr (h : ∀ a, kOf a = Pk → f' a = f a) (H : Does hb Pk P R f run) : Does hb Pk P R f' run := by
  intro σ args ws H0 a1 a2 a3 a4 a5; rw [h args a4]; exact H σ args ws H0 a1 a2 a3 a4 a5
/-- only the modes of the lists matter -/
theorem Does.modes {P' : List Nat} (h : Does hb Pk P R f run) (hl : P'.length = P.length) (hm : ∀ j : Nat, Pk[j]? = some .b → P'[j]? = P[j]?) : Does hb Pk P' R f run := by
  intro σ args ws H a1 a2 a3 a4 ⟨l1, l2, l3, l4, l5⟩
  have kb : ∀ (j : Nat) (l : List UInt64), args[j]? = some (W.b l) → P'[j]? = P[j]? := fun j l q => hm j (by rw [← a4, kOf, List.getElem?_map, q]; rfl)
  obtain ⟨N, hN⟩ := h σ args ws H a1 a2 a3 a4 ⟨by omega, by omega, l3, fun j x q1 q2 => by
    match x, q2 with
    | .w y, _ => exact ⟨y, rfl⟩
    | .b l, q2 => exact l4 j _ (by rw [kb j l q2]; exact q1) q2, fun j j' l l' u u' ne q1 q2 => l5 j j' l l' u u' ne (by rw [kb j l q2]; exact q1) q2⟩
  refine ⟨N, fun sp => ?_⟩
  rcases hN sp with q | ⟨res, rs, H', σ', e1, e2, L⟩ | q
  · exact .inl q
  · refine .inr (.inl ⟨res, rs, H', σ', e1, e2, ⟨L.heap, L.top8, L.top, L.len, fun j e x u q1 q2 q3 => ?_, L.own, fun y hy hn => L.rest y hy fun j l u q1 q2 =>
      hn j l u (by rw [kb j l q2]; exact q1) q2⟩⟩)
    obtain ⟨r1, r2, r3⟩ := L.results j e x u q1 q2 q3
    exact ⟨r1, r2, fun he l hl => (r3 he l hl).imp id fun ⟨j', l', q, q', q''⟩ => ⟨j', l', by rw [kb j' l' q']; exact q, q', q''⟩⟩
  · exact .inr (.inr q)
theorem Does.value (h : Does hb Pk P R f run) : DefR hb κC Pk P R f (oD run) := by
  intro σ args ws sp H rs H' a1 a2 a3 a4 a5 hs
  obtain ⟨N, hN⟩ := h σ args ws H a1 a2 a3 a4 a5
  simp only [oD] at hs
  rcases hN sp with ⟨e, -⟩ | ⟨res, rs', H1, σ', e1, e, L⟩ | ⟨-, e⟩ <;> rw [e] at hs
  · cases hs
  · cases hs; exact ⟨σ', res, e1, L.heap, L.top8, L.top, L.len.1, L.len.2, L.results, L.own, L.rest⟩
  · cases hs
theorem Does.enough (h : Does hb Pk P R f run) : DefEx hb κC Pk P f (oD run) := by
  intro σ args ws H res a1 a2 a3 a4 a5 hf
  obtain ⟨N, hN⟩ := h σ args ws H a1 a2 a3 a4 a5
  refine ⟨N, fun sp h1 h2 => ?_⟩
  rcases hN sp with ⟨-, e⟩ | ⟨res, rs', H1, σ', -, e, -⟩ | ⟨e, -⟩
  · omega
  · exact ⟨(rs', H1), by simp only [oD, e]; rfl⟩
  · rw [hf] at e; cases e
theorem Does.full {xk : EStop} (h : Does hb Pk P R f run) : DefExC xk hb κC Pk P f run := by
  intro σ args ws H a1 a2 a3 a4 a5 hf
  obtain ⟨N, hN⟩ := h σ args ws H a1 a2 a3 a4 a5
  refine ⟨N, fun sp h1 h2 => ?_⟩
  rcases hN sp with ⟨-, e⟩ | ⟨res, rs', H1, σ', e, -, -⟩ | ⟨e0, e⟩
  · omega
  · rw [hf] at e; cases e
  · rw [hf] at e0
    obtain rfl : xk = .cap := by cases xk <;> first | rfl | cases e0
    exact e
theorem Does.fails (h : Does hb Pk P R f run) : DefFail hb κC Pk P f run := by
  intro σ args ws sp H fl a1 a2 a3 a4 a5 hs
  obtain ⟨N, hN⟩ := h σ args ws H a1 a2 a3 a4 a5
  rcases hN sp with ⟨e, -⟩ | ⟨res, rs', H1, σ', -, e, -⟩ | ⟨e1, e⟩ <;> rw [e] at hs <;> cases hs
  · exact .inl rfl
  · exact .inr ⟨.cap, rfl, e1⟩
end

/-- **a routine written by hand**, for the def `d` (as the parser gives it; its `id` does not matter).  `sig`: the types of the arguments and of the results, a word or a
list; `take`: 0 a word, 1 a list that the routine is given, 2 one that is only lent to it; `give`: 0 a word, 1 a list, new or one it was given.  `run`: what the routine
does to memory -/
structure ByHand where
  name : String
  d : DefA
  sig : Sig
  take : List Nat
  give : List Nat
  code : RCode
  run : HandRun
  /-- the machine code does what `run` says, in the calling convention, inside its stack and the heap -/
  placed : Placed d.npw d.nres code run
  /-- `run` does what the def says: its value, and no harm to other lists -/
  does : ∀ inp ms hb, Does hb sig.1 take give (defMeanX inp κC ms d) (run.run hb)
  /-- `run` does the same wherever the heap lies -/
  place : ∀ hb δ, δ % 8 = 0 → δ ≤ 2 ^ 32 → SimD δ hb sig.1 sig.2 (run.run hb) (run.run (hb + δ))

def anyId (d : DefA) : DefA := { d with id := 0 }
/-- the routine for a def -/
def routineOf (B : List ByHand) (d : DefA) : Option ByHand := B.find? fun e => defEq (anyId e.d) (anyId d)

/-! ## the kinds of the slots, found once more by the ownership stage's inference (not trusted: `codeWith` checks them with `OwnSpec.progOk`) -/
def kindsGo : Nat → Buf → Buf → Buf → Buf → Buf → Buf → UInt64 → UInt64 → List (List Nat)
  | 0, _, _, _, _, _, _, _, _ => []
  | m + 1, x, s, f, v, t, h, i, d =>
    if bsize x ≤ i then [] else
    let p := bget x (i + 2)
    let n := bget x (i + 3)
    let u := bsize t
    let (s2, f0, v2) := C.w41 x s f v t h i d u
    let f2 := C.o50 16777216 f0 p n
    let t1 := C.w37 (C.w47 x t f2 i d u) f2 v2 p (bget x (i + 5))
    (f2.take n.toNat).map (fun k => min k.toNat 2) :: kindsGo m x s2 f2 v2 t1 h (C.w3 1099511627776 x (i + 6) 1 + 1) (d + 1)
/-- the parameters that only their callers show to be lists, as `C.w31` finds them for the program `x` -/
def listsOf : Nat → Buf → UInt64 → Buf → Buf
  | 0, _, _, h => h
  | n + 1, x, g, h =>
    let (_, r) := C.w30 16777216 x (bpush bnew 2) (C.o40 64 bnew 16) bnew bnew (bset (C.o40 64 bnew 16) 0 1) bnew bnew (C.o40 8192 bnew 8192) h g
    let q := if r == 1 then 0 else if r == 0 then 0 else C.w43 16777216 x (C.o40 64 bnew 16) bnew bnew (C.o40 8192 bnew 8192) h 1 0 (r - 4096) 0
    if q < 3 then h else listsOf n x g (bpush h q)
/-- x: the program's words before the ownership stage, y: after it -/
def kindsOf (x y : Buf) (n : Nat) (g : UInt64) : List (List Nat) :=
  kindsGo n y (C.o40 64 bnew 16) bnew bnew (C.o40 8192 bnew 8192) (listsOf 1000 x g bnew) 1 0
def kindsOk (Ks : List (List Nat)) (p : List DefA) : Bool := OwnSpec.progOk [] [] Ks p && Ks.all fun K => K.all fun k => k ≤ 2

/-! ## the compiler with routines -/
/-- the modes for a message: 0 for a word -/
def modesOf (Pk : List Kd) (ks : List Nat) : List Nat := (Pk.zip ks).map fun x => if x.1 = .b then x.2 else 0
/-- the modes `a` and `b` say the same of every argument that is a list -/
def sameModes (Pk : List Kd) (a b : List Nat) : Bool := a.length = b.length && (List.range Pk.length).all fun j => Pk[j]? ≠ some .b || a[j]? = b[j]?
theorem sameModes_iff {Pk : List Kd} {a b : List Nat} (h : sameModes Pk a b = true) : a.length = b.length ∧ ∀ j : Nat, Pk[j]? = some .b → a[j]? = b[j]? := by
  simp only [sameModes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  exact ⟨h.1, fun j hj => (h.2 j (List.getElem?_eq_some_iff.1 hj).1).resolve_left fun q => q hj⟩
/-- why the routine `e` does not fit to def k, if it does not -/
def misfit (p p' : List DefA) (sigs : List Sig) (Ks : List (List Nat)) (k : Nat) (e : ByHand) : Option String :=
  if OwnSpec.isId (dA p' k) then some "a def that gives back its arguments has no code of its own"
  else if sigs.getD k ([], []) ≠ e.sig then some "the def has other types"
  else if sameModes e.sig.1 ((Ks.getD k []).take (dA p' k).npw) e.take = false then some s!"the compiler has the arguments as {modesOf e.sig.1 (Ks.getD k [])} (0 a word, 1 given, 2 lent), the routine as {e.take}"
  else if resultsOf Ks p' k ≠ some e.give then some s!"the compiler has the results as {resultsOf Ks p' k} (0 a word, 1 a list), the routine as {e.give}"
  else if (dA p' k).npw ≠ e.d.npw ∨ (dA p' k).nres ≠ e.d.nres then some "the def has other sizes"
  else if !(p.take (k + 1)).all fun d => nb d.body then some "it has `+` or `*` on `Nat`s, or a def in front of it has: the frees change which of two stops comes first"
  else none
def misfits (B : List ByHand) (p p' : List DefA) (sigs : List Sig) (Ks : List (List Nat)) : List String :=
  (List.range p.length).filterMap fun k => (routineOf B (dA p k)).bind fun e => (misfit p p' sigs Ks k e).map (e.name ++ ": " ++ ·)
/-- the routines that no def of the program has; of two for the same def, one is never used -/
def unused (B : List ByHand) (p : List DefA) : List String :=
  (B.filter fun e => !p.any fun d => defEq (anyId e.d) (anyId d)).map (·.name ++ ": no def of the program is this one") ++
  if (B.map fun e => (serialize [anyId e.d])).Nodup then [] else ["two routines for one def"]

def ovOf (B : List ByHand) (p : List DefA) (k : Nat) : Option HandRun := if k < p.length then (routineOf B (dA p k)).map (·.run) else none
def codesOf (B : List ByHand) (p : List DefA) : List (Nat × RCode) := (List.range p.length).filterMap fun k => (routineOf B (dA p k)).map fun e => (k, e.code)

/-- the parser's program, the one with the frees, and the code, or the reason why there is none -/
def handProg (B : List ByHand) (x : List UInt8) : Except String (List DefA × List DefA × List CallProbe.J) :=
  if mC x = [] then .error "nano refuses the text" else
  let ts := C.t10 (C.s10 x)
  let a := C.u10 (C.y16 ts)
  let b := C.o41 a
  match refParse ts, undo b with
  | some p, some p' =>
    let Ks := let K := kindsOf a b p.length 1; if kindsOk K p' then K else kindsOf a b p.length 0
    if kindsOk Ks p' = false then .error "the kinds of the arguments were not found again" else
    match unused B p ++ misfits B p p' (sigsOf ts) Ks with
    | [] =>
      let c := handJ p' (codesOf B p)
      if c.length < 2 ^ 18 then .ok (p, p', c) else .error "the code is too long"
    | e :: _ => .error e
  | _, _ => .error "not read back"

/-- **the compiler with routines**: the text `x` to code, or the reason why there is none.  `enc`: from nano's RISC-V bytes to the target's (`id`, `rv2arm`) -/
def codeWith (enc : List UInt8 → List UInt8) (B : List ByHand) (x : List UInt8) : Except String (List UInt8) :=
  if 2 ^ 20 < x.length then .error "the text is too long" else
  match B with
  | [] => if enc (mC x) = [] then .error "nano refuses the text" else .ok (enc (mC x))
  | _ => match handProg B x with
    | .error e => .error e
    | .ok (_, _, c) => let y := enc (C.g40 16777216 x (c.map CallProbe.encG) 0 []); if y = [] then .error "the target's encoder refuses the code" else .ok y

/-- the work memory that the code needs: that of the program with its routines -/
noncomputable def spaceWith (B : List ByHand) (x : List UInt8) (inp : List UInt8) : Nat :=
  match B with
  | [] => spaceC x inp
  | _ => match handProg B x with
    | .ok (p, p', _) => max 16 (MspV (ovOf B p) p' inp)
    | .error _ => 0
noncomputable def compileWith (enc : List UInt8 → List UInt8) (B : List ByHand) (s : SrcC) : Option CompiledA :=
  match codeWith enc B s.text with
  | .ok y => some ⟨y, 1, fun inp => [.alloc (spaceWith B s.text inp)]⟩
  | .error _ => none

/-- **without routines it is the compiler** -/
theorem with_none (enc : List UInt8 → List UInt8) : compileWith enc [] = compileOn enc := by
  funext ⟨x⟩
  unfold compileWith codeWith compileOn spaceWith
  by_cases h1 : x.length ≤ 2 ^ 20
  · by_cases h2 : enc (mC x) = []
    · simp [h2, Nat.not_lt.2 h1]
    · simp [h1, h2, Nat.not_lt.2 h1]
  · simp [h1, Nat.lt_of_not_le h1]
theorem code_none (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : mC x ≠ []) : codeWith id [] x = .ok (mC x) := by
  simp [codeWith, h, Nat.not_lt.2 hx]

/-! ## the theorems -/
theorem meansX_len (inp : List UInt8) (κ : Nat) : ∀ (ds : List DefA) (ms : List (List W → Except Stop (List W))), (means inp κ ms ds).length = ms.length + ds.length
  | [], ms => by simp [means]
  | d :: r, ms => by rw [means, meansX_len inp κ r]; simp; omega
theorem meansX_pre (inp : List UInt8) (κ : Nat) : ∀ (ds : List DefA) (ms : List (List W → Except Stop (List W))), ∃ r, means inp κ ms ds = ms ++ r
  | [], ms => ⟨[], by simp [means]⟩
  | d :: r, ms => by obtain ⟨q, h⟩ := meansX_pre inp κ r (ms ++ [defMeanX inp κ ms d]); exact ⟨_, by rw [means, h, List.append_assoc]⟩
theorem meansX_get (inp : List UInt8) (κ : Nat) : ∀ (ds : List DefA) (ms : List (List W → Except Stop (List W))) (k : Nat) (hk : k < ds.length),
    (means inp κ ms ds)[ms.length + k]? = some (defMeanX inp κ ((means inp κ ms ds).take (ms.length + k)) ds[k])
  | [], _, k, hk => by simp at hk
  | d :: r, ms, 0, _ => by
    obtain ⟨q, h⟩ := meansX_pre inp κ r (ms ++ [defMeanX inp κ ms d])
    rw [means, h]; simp
  | d :: r, ms, k + 1, hk => by
    have := meansX_get inp κ r (ms ++ [defMeanX inp κ ms d]) k (by simpa using hk)
    rw [List.length_append, List.length_singleton, show ms.length + 1 + k = ms.length + (k + 1) by omega] at this
    simpa [means] using this

theorem anyId_mean {d e : DefA} (h : anyId d = anyId e) (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) : defMeanX inp κ ms d = defMeanX inp κ ms e := by
  have key : ∀ d : DefA, defMeanX inp κ ms d = defMeanX inp κ ms (anyId d) := fun d => by
    have : ∀ j, defMeanR inp κ ms d j = defMeanR inp κ ms (anyId d) j := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => simp only [defMeanR]; rw [ih]; rfl
    funext ps; simp only [defMeanX]; rw [this]; rfl
  rw [key d, key e, h]

theorem routineOf_eq {B : List ByHand} {d : DefA} {e : ByHand} (h : routineOf B d = some e) : anyId e.d = anyId d := defEq_eq (by simpa using List.find?_some h)

theorem codes_get (B : List ByHand) (p : List DefA) (k : Nat) :
    (codesOf B p).lookup k = if k < p.length then (routineOf B (dA p k)).map (·.code) else none := by
  have key : ∀ (l : List Nat), (l.filterMap fun k => (routineOf B (dA p k)).map fun e => (k, e.code)).lookup k = if k ∈ l then (routineOf B (dA p k)).map (·.code) else none := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.filterMap_cons]
      cases h : routineOf B (dA p j) with
      | none =>
        simp only [Option.map_none]; rw [ih]
        by_cases e : k = j
        · subst e; simp [h]
        · simp [e]
      | some r =>
        simp only [Option.map_some, List.lookup]
        by_cases e : k = j
        · subst e; simp [h]
        · rw [show (k == j) = false by simp [e]]; simp only; rw [ih]; simp [e]
  unfold codesOf; rw [key]; simp

/-- what is known of `handProg`'s program -/
structure HandFacts (B : List ByHand) (x : List UInt8) (p p' : List DefA) (c : List CallProbe.J) : Prop where
  prog : pOf x = some p
  stage : StageOut p p'
  bytes : mC x = C.g41 x (serialize p') ∧ mC x ≠ []
  ov : OvOK (ovOf B p) p'
  code : HasCode (ovOf B p) p' fun Cj => Cj.map CallProbe.encG = c.map CallProbe.encG

/-- the meaning of def k in the program with frees is, on arguments of its types, that of the def of the text -/
theorem mean_same {ts : List UInt64} {p p' : List DefA} (hp : ParsesProgram ts p) (hS : StageOut p p') (inp : List UInt8) {k : Nat} (hk : k < p.length) (hn : ∀ d ∈ p.take (k + 1), nb d.body = true) {f : List W → Except Stop (List W)}
    (hf : (meansF inp κC [] p')[k]? = some f) : ∀ a, kOf a = ((sigsOf ts).getD k ([], [])).1 → f a = defMeanX inp κC ((means inp κC [] p).take k) (dA p k) a := by
  intro a ha
  have hT := refParse_sigs hp
  obtain ⟨G, hTy⟩ := hS.ty _ hT
  have hks : k < (sigsOf ts).length := by rw [hT.1]; exact hk
  have hsg : (sigsOf ts)[k]? = some ((sigsOf ts).getD k ([], [])) := by simp [List.getD_eq_getElem?_getD, hks]
  have hC := meansF_ok inp κC p' [] [] (sigsOf ts) G ⟨rfl, by simp⟩ hTy.1 (by simpa using hTy.2.1)
  have hC0 := fun κ => means_ok inp κ p [] [] (sigsOf ts) ⟨rfl, by simp⟩ hT.1 (by simpa using hT.2.1)
  simp only [List.nil_append] at hC hC0
  have hl : (means inp κC [] p).length = (sigsOf ts).length := (hC0 κC).1
  have h0 : (means inp κC [] p)[k]? = some (defMeanX inp κC ((means inp κC [] p).take k) (dA p k)) := by
    have := meansX_get inp κC p [] k hk
    simpa [dA_get p k hk] using this
  have r1 := (hC.2 k f _ hf hsg a ha).1
  have r2 := ((hC0 κC).2 k _ _ h0 hsg a ha).1
  rcases (hS.defs inp κC).2 k f _ hf h0 a with e | ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩
  · exact e
  · rw [h1] at r1 ⊢; rw [h2] at r2 ⊢
    -- the def of the text has no stop for a big Nat; the one with the frees has none, either
    obtain ⟨g0, n0, m0⟩ := means_at noBigC hk (fun d hd => .inr (hn d hd)) (genp hp).self inp
    have q2 : ∀ κ, g0 κ a ≠ .error .big := n0 a
    have ne2 : e2 ≠ .big := fun e => by
      have := m0 κC; rw [h0] at this; exact q2 κC (by rw [← Option.some.inj this, h2, e])
    have ne1 : e1 ≠ .big := fun e => by
      obtain ⟨g, n, m⟩ := means_at settlesC hk (fun _ _ => .inl trivial) (genp hp).self inp
      have hlen : p'.length = p.length := by
        have := (hS.defs inp κC).1; rwa [means_len, meansX_len, List.length_nil, Nat.zero_add, Nat.zero_add] at this
      have hun : ∀ κ, meansF inp κ [] p' = means inp κ [] (p'.map unD) := fun κ => meansF_un inp κ p' [] hTy.mem
      obtain ⟨g', n', m'⟩ := means_at (p := p'.map unD) settlesC (by rw [List.length_map, hlen]; exact hk) (fun _ _ => .inl trivial) (fun i d hd => by
        rw [List.getElem?_map] at hd; obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.1 hd; exact SelfOK_un (hS.gen.self i d0 hd0)) inp
      have hg' : ∀ κ, (meansF inp κ [] p')[k]? = some (g' κ) := fun κ => by rw [hun]; exact m' κ
      obtain ⟨κ', hb⟩ := settles_big (x := fun κ => g κ a) (x' := fun κ => g' κ a) (n a) (n' a) (fun κ => ((hC0 κ).2 k _ _ (m κ) hsg a ha).1) (fun κ out ho => by
        rcases (hS.defs inp κ).2 k _ _ (hg' κ) (m κ) a with e | ⟨-, ⟨_, h⟩⟩
        · exact e.trans ho
        · rw [ho] at h; cases h) (κ := κC) (by
          have := hg' κC; rw [hf] at this; show g' κC a = _; rw [← Option.some.inj this, h1, e])
      exact q2 κ' (by have := m κ'; rw [m0 κ'] at this; rw [Option.some.inj this]; exact hb)
    cases e1 <;> cases e2 <;> first | rfl | exact absurd rfl r1 | exact absurd rfl r2 | exact absurd rfl ne1 | exact absurd rfl ne2

theorem hand_facts {B : List ByHand} {x : List UInt8} {p p' : List DefA} {c : List CallProbe.J} (hx : x.length ≤ 2 ^ 20) (h : handProg B x = .ok (p, p', c)) :
    HandFacts B x p p' c := by
  unfold handProg at h
  split at h; · cases h
  rename_i hne
  obtain ⟨ts, q, q', hL, hp, -, hpo, hS, -, ho, hm⟩ := compiler_correctG (fun _ _ => Templates.parsed_bnd) x hx hne
  obtain rfl := lexesD_det hL (lexes_of hx hne)
  simp only at h
  rw [show refParse (C.t10 (C.s10 x)) = some q from hp, ho, undo_ser fun d hd => ⟨hS.db d hd, hS.wa d hd⟩] at h
  simp only at h
  generalize hKs : (if kindsOk (kindsOf (C.u10 (C.y16 (C.t10 (C.s10 x)))) (serialize q') q.length 1) q' = true then
    kindsOf (C.u10 (C.y16 (C.t10 (C.s10 x)))) (serialize q') q.length 1 else kindsOf (C.u10 (C.y16 (C.t10 (C.s10 x)))) (serialize q') q.length 0) = Ks at h
  split at h; · cases h
  rename_i hk
  split at h
  rotate_left; · cases h
  rename_i hnil
  split at h
  rotate_left; · cases h
  rename_i h18
  cases h
  -- the kinds
  simp only [Bool.not_eq_false, kindsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hO, hK2⟩ := hk
  have hlen : p'.length = p.length := by
    have := (hS.defs [] κC).1; rwa [means_len, meansX_len, List.length_nil, Nat.zero_add, Nat.zero_add] at this
  -- a routine fits to its def
  have fit : ∀ k e, k < p.length → routineOf B (dA p k) = some e → misfit p p' (sigsOf (C.t10 (C.s10 x))) Ks k e = none := by
    intro k e hk he
    cases hm : misfit p p' (sigsOf (C.t10 (C.s10 x))) Ks k e with
    | none => rfl
    | some r =>
      have : e.name ++ ": " ++ r ∈ misfits B p p' (sigsOf (C.t10 (C.s10 x))) Ks :=
        List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, by simp [he, hm]⟩
      rw [(List.append_eq_nil_iff.1 hnil).2] at this; cases this
  have ovs : ∀ k g, ovOf B p k = some g → k < p.length ∧ ∃ e, routineOf B (dA p k) = some e ∧ e.run = g ∧ OwnSpec.isId (dA p' k) = false ∧
      (sigsOf (C.t10 (C.s10 x))).getD k ([], []) = e.sig ∧ sameModes e.sig.1 ((Ks.getD k []).take (dA p' k).npw) e.take = true ∧ resultsOf Ks p' k = some e.give ∧
      (dA p' k).npw = e.d.npw ∧ (dA p' k).nres = e.d.nres ∧ (∀ d ∈ p.take (k + 1), nb d.body = true) := by
    intro k g hg
    unfold ovOf at hg
    split at hg
    rotate_left; · cases hg
    rename_i hk
    obtain ⟨e, he, hr⟩ := Option.map_eq_some_iff.1 hg
    have hf := fit k e hk he
    unfold misfit at hf
    split at hf; · cases hf
    rename_i f1; split at hf; · cases hf
    rename_i f2; split at hf; · cases hf
    rename_i f3; split at hf; · cases hf
    rename_i f4; split at hf; · cases hf
    rename_i f5; split at hf; · cases hf
    rename_i f6
    exact ⟨hk, e, he, hr, by simpa using f1, by simpa using f2, by simpa using f3, by simpa using f4, by omega, by omega, by simpa using f6⟩
  -- the meaning of the def
  have mean : ∀ inp k e f, k < p.length → (∀ d ∈ p.take (k + 1), nb d.body = true) → routineOf B (dA p k) = some e → (sigsOf (C.t10 (C.s10 x))).getD k ([], []) = e.sig → (meansF inp κC [] p')[k]? = some f →
      ∃ ms, ∀ a, kOf a = e.sig.1 → f a = defMeanX inp κC ms e.d a := by
    intro inp k e f hk hn he hs hf
    refine ⟨(means inp κC [] p).take k, fun a ha => ?_⟩
    rw [mean_same hp hS inp hk hn hf a (by rw [hs]; exact ha), anyId_mean (routineOf_eq he)]
  have hov : OvOKs (ovOf B p) (sigsOf (C.t10 (C.s10 x))) Ks p' := {
    ty := hS.ty _ (refParse_sigs hp)
    lin := hO
    k2 := hK2
    val := fun inp k g hg => by
      obtain ⟨hk, e, he, rfl, i1, i2, i3, i4, -, -, hn⟩ := ovs k g hg
      refine ⟨i1, fun hb R f hR hf => ?_⟩
      obtain ⟨ms, hmf⟩ := mean inp k e f hk hn he i2 hf
      rw [hR] at i4; cases i4; rw [i2]; have i3 := sameModes_iff i3
      exact (((e.does inp ms hb).modes i3.1 i3.2).congr hmf).value
    ex := fun inp k g hg => by
      obtain ⟨hk, e, he, rfl, i1, i2, i3, i4, -, -, hn⟩ := ovs k g hg
      refine ⟨i1, fun hb R f hR hf => ?_⟩
      obtain ⟨ms, hmf⟩ := mean inp k e f hk hn he i2 hf
      rw [i2]; have i3 := sameModes_iff i3
      exact (((e.does inp ms hb).modes i3.1 i3.2).congr hmf).enough
    exC := fun xk inp k g hg => by
      obtain ⟨hk, e, he, rfl, i1, i2, i3, i4, -, -, hn⟩ := ovs k g hg
      refine ⟨i1, fun hb R f hR hf => ?_⟩
      obtain ⟨ms, hmf⟩ := mean inp k e f hk hn he i2 hf
      rw [i2]; have i3 := sameModes_iff i3
      exact (((e.does inp ms hb).modes i3.1 i3.2).congr hmf).full
    fail := fun inp k g hg => by
      obtain ⟨hk, e, he, rfl, i1, i2, i3, i4, -, -, hn⟩ := ovs k g hg
      refine ⟨i1, fun hb R f hR hf => ?_⟩
      obtain ⟨ms, hmf⟩ := mean inp k e f hk hn he i2 hf
      rw [i2]; have i3 := sameModes_iff i3
      exact (((e.does inp ms hb).modes i3.1 i3.2).congr hmf).fails
    sh := fun k g hg hb δ h1 h2 => by
      obtain ⟨hk, e, he, rfl, i1, i2, -⟩ := ovs k g hg
      rw [i2]; exact e.place hb δ h1 h2 }
  refine ⟨hpo, hS, ⟨hm, hne⟩, ⟨_, _, hov⟩, ?_⟩
  refine hand_code (c := x) hS.gen hS.len (by rw [← hm]; exact hne) hS.db ⟨_, Ks, hov.ty, hO, hK2, fun inp => hov.val inp⟩ (fun k => ⟨fun h0 => ?_, fun g hg => ?_⟩) ?_ h18
  · rw [codes_get]
    unfold ovOf at h0
    split at h0
    · rename_i hk; rw [ite_eq_left hk]
      cases hr : routineOf B (dA p k) with
      | none => rfl
      | some e => rw [hr] at h0; cases h0
    · rename_i hk; rw [ite_eq_right hk]
  · obtain ⟨hk, e, he, rfl, -, -, -, -, i5, i6, -⟩ := ovs k g hg
    refine ⟨e.code, by rw [codes_get, ite_eq_left hk, he]; rfl, ?_⟩
    rw [i5, i6]; exact e.placed
  · intro y hy L j hj
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hy
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨e.placed.good L j hj, List.all_eq_true.1 (e.placed.keeps L) j hj⟩

theorem codeWith_ok {enc : List UInt8 → List UInt8} {b : ByHand} {B : List ByHand} {x y : List UInt8} (h : codeWith enc (b :: B) x = .ok y) :
    x.length ≤ 2 ^ 20 ∧ ∃ p p' c, handProg (b :: B) x = .ok (p, p', c) ∧ y = enc (C.g40 16777216 x (c.map CallProbe.encG) 0 []) ∧ y ≠ [] := by
  unfold codeWith at h
  split at h; · cases h
  rename_i hx
  simp only at h
  split at h; · cases h
  rename_i p p' c hp
  split at h; · cases h
  rename_i hy
  cases h
  exact ⟨by omega, p, p', c, hp, rfl, hy⟩

/-- `enc` turns Gen's bytes for a J program into code of the target, or gives nothing.  Every target is one, x86-64 with its blocks of different lengths too -/
def EncOKG (T : GTarget) (enc : List UInt8 → List UInt8) : Prop :=
  enc [] = [] ∧ ∀ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 → (∀ j ∈ Cj, SimW.JOK j) → enc (C.g40 16777216 c (Cj.map CallProbe.encG) 0 []) ≠ [] →
    ∃ I : Img, I.code = enc (C.g40 16777216 c (Cj.map CallProbe.encG) 0 []) ∧ T.valid Cj I
theorem encOK_toG {T : JTarget} {enc : List UInt8 → List UInt8} (hE : EncOK T enc) : EncOKG T.toG enc :=
  ⟨hE.1, fun c Cj h1 h2 h3 => by
    obtain ⟨e, hv⟩ := hE.2 c Cj h1 h2 h3
    exact ⟨⟨_, CallProbe.LinkLay.lin (T.blockLen - 1), fun _ => True, fun _ _ => False⟩, rfl, by unfold JTarget.uimg; rw [← e], hv⟩⟩
/-- one image for all J programs with the same bytes: there is only one -/
theorem EncOKG.image {T : GTarget} {enc : List UInt8 → List UInt8} (hE : EncOKG T enc) {y : List UInt8} (hy : enc y ≠ []) :
    ∃ I : Img, I.code = enc y ∧ ∀ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 → (∀ j ∈ Cj, SimW.JOK j) →
      y = C.g40 16777216 c (Cj.map CallProbe.encG) 0 [] → T.valid Cj I := by
  by_cases hex : ∃ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 ∧ (∀ j ∈ Cj, SimW.JOK j) ∧ y = C.g40 16777216 c (Cj.map CallProbe.encG) 0 []
  · obtain ⟨c, Cj, hl, hj, e⟩ := hex
    obtain ⟨I, hI, hV⟩ := hE.2 c Cj hl hj (by rw [← e]; exact hy)
    refine ⟨I, by rw [hI, ← e], fun c' Cj' h1 h2 h3 => ?_⟩
    rw [cjUnique c' c Cj' Cj h1 hl h2 hj (h3.symm.trans e)]; exact hV
  · exact ⟨⟨enc y, CallProbe.LinkLay.lin 0, fun _ => True, fun _ _ => False⟩, rfl, fun c Cj h1 h2 h3 => absurd ⟨c, Cj, h1, h2, h3⟩ hex⟩
theorem genOKG_of_enc {T : GTarget} {enc : List UInt8 → List UInt8} (hE : EncOKG T enc) : GenOKG T (enc ∘ mC) := fun x hx =>
  ⟨fun e => hx (by simp only [Function.comp, e]; exact hE.1), fun _ => hE.image hx⟩

/-- **the compiler with routines is correct** on every target -/
theorem with_correct_g {T : GTarget} (L : T.Laws) (enc : List UInt8 → List UInt8) (hE : EncOKG T enc) (hwin : 2 ^ 31 ≤ T.M.ramStart) (B : List ByHand) :
    CompileCorrectP T.M T.loader (compileWith enc B) := by
  match B with
  | [] => rw [with_none, show compileOn enc = compileGen (enc ∘ mC) from rfl]; intro α β; exact C_correct_g L _ (genOKG_of_enc hE) hwin
  | b :: B =>
  intro α β program compiled f encodeInput encodeOutput argument startState call compiles computes startsRight loads outputFits enough
  obtain ⟨x⟩ := program
  unfold compileWith at compiles
  split at compiles
  rotate_left; · cases compiles
  rename_i y hy
  cases compiles
  obtain ⟨hx, p, p', c, hp, rfl, hne⟩ := codeWith_ok hy
  have F := hand_facts hx hp
  have hSem : SemF κC p' (encodeInput argument) = .ok (encodeOutput (f argument)) := by
    refine (F.stage.sem _ _ _).2 ?_
    have := computes argument
    change srcRun ⟨x⟩ (encodeInput argument) = _ at this
    simp only [srcRun, F.prog, Option.bind_some] at this
    exact toOption_some this
  obtain ⟨I, hI, hV⟩ := hE.image hne
  have hC : HasCode (ovOf (b :: B) p) p' fun Cj => T.valid Cj I := F.code.mono fun Cj h1 h2 h3 => hV x Cj h1 h2 (by rw [h3])
  rw [← hI] at startsRight loads
  have hmem : max 16 (MspV (ovOf (b :: B) p) p' (encodeInput argument)) ≤ call.workLength := by
    have := enough; simp only [memoryNeeded, peak, inUse, spaceWith, hp] at this; simpa using this
  obtain ⟨s', r, pc, st, rest⟩ := code_ok L hwin hC F.stage.gen F.ov startsRight loads hSem outputFits hmem
  exact ⟨s', r, pc, st, rest⟩

/-- **it runs correctly with any work block**: it reports lack of memory exactly when the block is smaller than what the program with its routines needs -/
theorem with_runs_g {T : GTarget} (L : T.Laws) (enc : List UInt8 → List UInt8) (hE : EncOKG T enc) (hwin : 2 ^ 31 ≤ T.M.ramStart) (B : List ByHand) :
    CompileRunsP T.M T.loader (compileWith enc B) := by
  match B with
  | [] => rw [with_none, show compileOn enc = compileGen (enc ∘ mC) from rfl]; intro α β; exact C_runs_g L _ (genOKG_of_enc hE) hwin
  | b :: B =>
  intro α β program compiled f encodeInput encodeOutput argument startState call compiles computes startsRight loads outputFits
  obtain ⟨x⟩ := program
  unfold compileWith at compiles
  split at compiles
  rotate_left; · cases compiles
  rename_i y hy
  cases compiles
  obtain ⟨hx, p, p', c, hp, rfl, hne⟩ := codeWith_ok hy
  have F := hand_facts hx hp
  have hSem : SemF κC p' (encodeInput argument) = .ok (encodeOutput (f argument)) := by
    refine (F.stage.sem _ _ _).2 ?_
    have := computes argument
    change srcRun ⟨x⟩ (encodeInput argument) = _ at this
    simp only [srcRun, F.prog, Option.bind_some] at this
    exact toOption_some this
  obtain ⟨I, hI, hV⟩ := hE.image hne
  have hC : HasCode (ovOf (b :: B) p) p' fun Cj => T.valid Cj I := F.code.mono fun Cj h1 h2 h3 => hV x Cj h1 h2 (by rw [h3])
  rw [← hI] at startsRight loads
  have hMN : memoryNeeded ⟨enc (C.g40 16777216 x (c.map CallProbe.encG) 0 []), 1, fun inp => [.alloc (spaceWith (b :: B) x inp)]⟩ (encodeInput argument) =
      max 16 (MspV (ovOf (b :: B) p) p' (encodeInput argument)) := by simp [memoryNeeded, peak, inUse, spaceWith, hp]
  unfold OutOfMemory; rw [hMN]
  by_cases hlt : call.workLength < max 16 (MspV (ovOf (b :: B) p) p' (encodeInput argument))
  · obtain ⟨s', r, pc, st, -, fr, kp, cf⟩ := code_room L hwin hC F.stage.gen F.ov startsRight loads hlt
    exact ⟨s', r, pc, fun a _ hw => fr a hw, ⟨fun _ => hlt, fun _ => st⟩, kp, cf⟩
  · obtain ⟨s', r, pc, st, -, -, fr, kp, cf⟩ := code_ok L hwin hC F.stage.gen F.ov startsRight loads hSem outputFits (by omega)
    exact ⟨s', r, pc, fr, ⟨fun h => absurd (st.symm.trans h) ok_ne_oom, fun h => absurd h hlt⟩, kp, cf⟩
/-- the same for a uniform target (RISC-V as it is, ARM through `rv2arm`) -/
theorem with_correct {T : JTarget} (L : T.Laws) (enc : List UInt8 → List UInt8) (hE : EncOK T enc) (hwin : 2 ^ 31 ≤ T.M.ramStart) (B : List ByHand) :
    CompileCorrectP T.M T.loader (compileWith enc B) := with_correct_g (laws_toG L) enc (encOK_toG hE) hwin B
theorem with_runs {T : JTarget} (L : T.Laws) (enc : List UInt8 → List UInt8) (hE : EncOK T enc) (hwin : 2 ^ 31 ≤ T.M.ramStart) (B : List ByHand) :
    CompileRunsP T.M T.loader (compileWith enc B) := with_runs_g (laws_toG L) enc (encOK_toG hE) hwin B
end NanoMain
