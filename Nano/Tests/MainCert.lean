/- Nano/Tests/MainCert: PER-PROGRAM MEANING CERTIFICATES.  For a concrete source text `x` and the Lean function `f`
written in it: `∀ inp, srcRun ⟨x⟩ inp = some (f inp)` — the meaning that `C_correctLO` talks about IS the Lean function.
Method: the lexer run `C.s10 x = ts` (kernel; sound by `s10_sound`), the reference parse checked by a Boolean equality
`progEq (refParse ts) P = true` (kernel; `progEq_eq`), and `Sem κC P inp = .ok (f inp)` for symbolic `inp` (definitional
unfolding, or induction for loops). -/
import Nano.Main.SemSelf
import Nano.Main.Compile
import Nano.Lexer.WildSound
import Nano.Parser.DefEq

namespace NanoMain
open ParSpec
def progEq : Option (List DefA) → List DefA → Bool
  | some l, m => l.length == m.length && (l.zip m).all fun (a, b) => defEq a b
  | none, _ => false

theorem progEq_eq : ∀ {o : Option (List DefA)} {m : List DefA}, progEq o m = true → o = some m
  | none, _, h => by simp [progEq] at h
  | some l, m, h => by
    simp only [progEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hl, ha⟩ := h
    congr 1
    induction l generalizing m with
    | nil => cases m <;> simp_all
    | cons a l ih =>
      cases m with
      | nil => simp at hl
      | cons b m =>
        simp at hl
        have h1 : defEq a b = true := ha (a, b) (by simp)
        rw [defEq_eq h1, ih m hl (fun x hx => ha x (List.mem_cons_of_mem _ hx))]

/-- **the certificate rule** -/
theorem cert_of {x : List UInt8} {ts : List UInt64} {p : List DefA} (f : List UInt8 → List UInt8) (hx : x.length < 2 ^ 31)
    (hl : C.s10 x = ts) (hd : DsSpec.ds ts = some ts) (hts : ts ≠ []) (hp : progEq (refParse ts) p = true) (hn : NumSpec.numOkP p = true) (hs : ∀ inp, Sem κC p inp = .ok (f inp)) :
    ∀ inp, srcRun ⟨x⟩ inp = some (f inp) := by
  intro inp
  have hpo := pOf_eq ⟨ts, LexSpec.s10_sound x hx ts hl hts, hd⟩ (progEq_eq hp) hn
  simp [srcRun, hpo, hs inp, Except.toOption]

/-- the certificate rule for inputs of bounded length (fuel loops count input bytes in a 64-bit word) -/
theorem cert_of' {x : List UInt8} {ts : List UInt64} {p : List DefA} (f : List UInt8 → List UInt8) (hx : x.length < 2 ^ 31)
    (hl : C.s10 x = ts) (hd : DsSpec.ds ts = some ts) (hts : ts ≠ []) (hp : progEq (refParse ts) p = true) (hn : NumSpec.numOkP p = true)
    (hs : ∀ inp, inp.length < 2 ^ 64 → Sem κC p inp = .ok (f inp)) :
    ∀ inp, inp.length < 2 ^ 64 → srcRun ⟨x⟩ inp = some (f inp) := by
  intro inp hi
  have hpo := pOf_eq ⟨ts, LexSpec.s10_sound x hx ts hl hts, hd⟩ (progEq_eq hp) hn
  simp [srcRun, hpo, hs inp hi, Except.toOption]

end NanoMain

/-! ## example 1: ParSpec's `ex1` (two defs, a call, prims) -/
namespace NanoMain.Ex1
open ParSpec
def a (p q : UInt64) : UInt64 := p + q * 3
def m (x : List UInt8) : List UInt8 := put [] (a (rd x 0) 2)

def P : List DefA :=
  [{ id := 0, npw := 2, nslots := 2, kind := 0, nres := 1, body := .bin 1 (.loc 0 1) (.bin 3 (.loc 1 1) (.const 3)) },
   { id := 1, npw := 0, nslots := 0, kind := 0, nres := 1,
     body := .prim 4 [.prim 5 [], .call 0 [.prim 2 [.const 0], .const 2]] }]

theorem cert : ∀ inp, srcRun ⟨ex1.toUTF8.toList⟩ inp = some (m inp) :=
  cert_of (p := P) m (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl)

end NanoMain.Ex1

/-! ## example 2: ParSpec's `ex3` (fuel loop, CONTINUE, `len'`, `len`) -/
namespace NanoMain.Ex3
open ParSpec
def g : Nat → List UInt8 → UInt64 → UInt64
  | 0, _, p => p
  | n + 1, x, p => if p < len x then g n x (p + 1) else p
def m (x : List UInt8) : List UInt8 := put [] (g (len' x) x 0)
def Z : Nd := .loc 1 1
def S : Nd := .ite 2 (.loc 1 1) (.prim 3 []) (.cont (.bin 1 (.loc 1 1) (.const 1))) (.loc 1 1)
def P : List DefA :=
  [{ id := 0, npw := 2, nslots := 2, kind := 1, nres := 1, body := .loop Z S },
   { id := 1, npw := 0, nslots := 0, kind := 0, nres := 1, body := .prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0]] }]
theorem stepS (cx : Ctx) (n p : UInt64) :
    ev cx S [.w n, .w p] = if p < len cx.inp then .ok (.inr [.w (p + 1)]) else .ok (.inl [.w p]) := by
  by_cases h : p < len cx.inp
  · have h' : p < UInt64.ofNat cx.inp.length := h
    simp [S, ev, val, evL, prim, binop, h, h', bind, Except.bind, pure, Except.pure]
  · have h' : ¬ p < UInt64.ofNat cx.inp.length := h
    simp [S, ev, val, evL, prim, h, h', bind, Except.bind, pure, Except.pure]
theorem loop (cx : Ctx) : ∀ n p F, loopRun (fun e => ev cx Z e) (fun e => ev cx S e) n [.w F, .w p] = .ok [.w (g n cx.inp p)]
  | 0, p, F => rfl
  | n + 1, p, F => by
    have e1 : setSlots [W.w F, W.w p] 0 [.w (UInt64.ofNat n)] = .ok [.w (UInt64.ofNat n), .w p] := rfl
    have e2 : setSlots [W.w (UInt64.ofNat n), W.w p] 1 [.w (p + 1)] = .ok [.w (UInt64.ofNat n), .w (p + 1)] := rfl
    simp only [loopRun, e1, bind, Except.bind, stepS]
    by_cases h : p < len cx.inp
    · simp only [h, ite_true, e2]; rw [loop cx n (p + 1)]; simp [g, h]
    · simp only [h, ite_false, pure, Except.pure]; simp [g, h]
theorem f0 (inp : List UInt8) (hl : inp.length < 2 ^ 64) :
    defMean inp κC [] (P[0]'(by decide)) [.w (UInt64.ofNat inp.length), .w 0] = .ok [.w (g inp.length inp 0)] := by
  have := loop ⟨inp, κC, []⟩ (UInt64.ofNat inp.length).toNat 0 (UInt64.ofNat inp.length)
  have ht : (UInt64.ofNat inp.length).toNat = inp.length := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl]
  rw [ht] at this
  unfold defMean
  rw [ite_eq_left ⟨rfl, by decide⟩]
  have hb : (P[0]'(by decide)).body = .loop Z S := rfl
  have hn : (P[0]'(by decide)).nslots - (P[0]'(by decide)).npw = 0 := rfl
  have hr : (P[0]'(by decide)).nres = 1 := rfl
  rw [hb, hn, hr, List.replicate_zero, List.append_nil]
  have e : ev ⟨inp, κC, []⟩ (.loop Z S) [.w (UInt64.ofNat inp.length), .w 0] =
      bind (loopRun (fun e => ev ⟨inp, κC, []⟩ Z e) (fun e => ev ⟨inp, κC, []⟩ S e)
        (UInt64.ofNat inp.length).toNat [.w (UInt64.ofNat inp.length), .w 0]) (fun v => pure (Sum.inl v)) := rfl
  rw [e, ht, this]
  rfl

theorem sem (inp : List UInt8) (hl : inp.length < 2 ^ 64) : Sem κC P inp = .ok (m inp) := by
  have h0 := f0 inp hl
  have hx0 : defMeanX inp κC [] (P[0]'(by decide)) = defMean inp κC [] (P[0]'(by decide)) := defMeanX_noself _ _ _ _ rfl
  have hx1 : defMeanX inp κC [defMean inp κC [] (P[0]'(by decide))] (P[1]'(by decide)) =
      defMean inp κC [defMean inp κC [] (P[0]'(by decide))] (P[1]'(by decide)) := defMeanX_noself _ _ _ _ rfl
  have hm : means inp κC [] P = [defMean inp κC [] (P[0]'(by decide)), defMean inp κC [defMean inp κC [] (P[0]'(by decide))] (P[1]'(by decide))] := by
    rw [← hx1, ← hx0]; rfl
  unfold Sem; rw [hm]
  simp only [List.getLast?_cons_cons, List.getLast?_singleton]
  generalize defMean inp κC [] (P[0]'(by decide)) = F at h0 ⊢
  have h0' : F [.w inp.length.toUInt64, .w 0] = .ok [.w (g inp.length inp 0)] := h0
  unfold defMean
  rw [ite_eq_left ⟨rfl, by decide⟩]
  have hb : (P[1]'(by decide)).body = .prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0]] := rfl
  have hn : (P[1]'(by decide)).nslots - (P[1]'(by decide)).npw = 0 := rfl
  rw [hb, hn, List.replicate_zero, List.append_nil]
  simp only [ev, evL, val, prim, bind, Except.bind, pure, Except.pure, List.getElem?_cons_zero, List.append_nil,
    List.cons_append, List.nil_append, h0']
  rfl

/-- **certificate**: ParSpec's `ex3` text (a fuel loop with CONTINUE) means `m` -/
theorem cert : ∀ inp, inp.length < 2 ^ 64 → srcRun ⟨ex3.toUTF8.toList⟩ inp = some (m inp) :=
  cert_of' (p := P) m (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) sem

end NanoMain.Ex3
