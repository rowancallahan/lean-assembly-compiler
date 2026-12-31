/- Nano/Tests/ByHand/Applies: the assumptions of the theorem about the compiler with routines (`with_correct`), met by one real program with the table [swap01].  The program's
main makes a list, gives it to `swap01`, reads what comes back and, as the ownership stage has written it, frees it.  As in Nano/Tests/AuditWitness one fact is checked by running
it only, the parser's run `hy` (Lean's kernel cannot do that run).  AppliesRv: the theorem for this program, on the RISC-V model. -/
import Nano.Tests.MainCert
import Nano.Tests.ByHand.Swap
import Nano.Run.GenWords
namespace NanoMain.ByHandApplies
open Proven Proven.Top Proven.Top.Alloc ParSpec

def text : List UInt8 := "def swap01 (b : Buf) : Buf := if bsize b < 2 then b else (let x := bget b 0; let y := bget b 1; bset (bset b 0 y) 1 x)
def m (x : List UInt8) : List UInt8 := put [] (bget (swap01 (bpush (bpush bnew (rd x 0)) 7)) 0)".toUTF8.toList
/-- the program, as the parser gives it -/
def p : List DefA := [ByHandSwap.d, ⟨1, 0, 0, 0, 1, .prim 4 [.prim 5 [], .prim 7 [.call 0 [.prim 9 [.prim 9 [.prim 5 [], .prim 2 [.const 0]], .const 7]], .const 0]]⟩]
def B : List ByHand := [ByHandSwap.swap01]
/-- the program with the free -/
def p' : List DefA := [ByHandSwap.d, ⟨1, 0, 3, 0, 1, .prim 4 [.prim 5 [], .letE 0 1 (.call 0 [.prim 9 [.prim 9 [.prim 5 [], .prim 2 [.const 0]], .const 7]])
  (.letE 2 1 (.prim 7 [.loc 0 1, .const 0]) (.letE 1 1 (.prim 10 [.loc 0 1]) (.loc 2 1)))]⟩]
def Ks : List (List Nat) := [[1, 0, 0], [1, 0, 0]]
theorem parses : refParse (C.t10 (C.s10 text)) = some p := by exact progEq_eq (by decide +kernel)
theorem u : C.u10 (serialize p) = serialize p := by decide +kernel
/-- **the stage writes the free**, behind the last use of the list that `swap01` gave back -/
theorem o : C.o41 (serialize p) = serialize p' := by decide +kernel
open Templates in
theorem places_sum (ds : List DefA) (T : Nat → Nat) (a : Nat → Option Nat) : ∀ n k, (placesOf ds T a k n).length = ((List.range' k n).map fun j => (codeOf ds (fun _ => 0) j).length).sum
  | 0, _ => rfl
  | n + 1, k => by simp only [placesOf, List.length_append, place_len, places_sum ds T a n (k + 1), code_len ds T (fun _ => 0) k, List.range'_succ, List.map_cons, List.sum_cons]
set_option linter.unusedSimpArgs false in
open Templates CallProbe PushW in
theorem l0 : (codeOf p' (fun _ => 0) 0).length < 1000 := by
  simp +decide only [codeOf, defT, tm_len, dA, p', ByHandSwap.d, lnV, lnR, List.length_append, List.getD_cons_zero, List.getD_cons_succ, leafN, cap, ldN, ite_true, ite_false, Nat.zero_add, Nat.add_zero, slotsW, popL]
set_option linter.unusedSimpArgs false in
open Templates CallProbe PushW in
theorem l1 : (codeOf p' (fun _ => 0) 1).length < 1000 := by
  simp +decide only [codeOf, defT, tm_len, dA, p', ByHandSwap.d, lnV, lnR, List.length_append, List.getD_cons_zero, List.getD_cons_succ, leafN, cap, ldN, ite_true, ite_false, Nat.zero_add, Nat.add_zero, slotsW, popL]
open Templates CallProbe PushW in
theorem shortC : (handJ p' (codesOf B p)).length < 2 ^ 18 := by
  have e : codesOf B p = [(0, ByHandSwap.code)] := rfl
  have h0 := l0; have h1 := l1
  have h2 : stubT.length < 1000 := by decide +kernel
  simp only [handJ, e, List.length_append, places_sum, show p'.length = 2 from rfl, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tailAt]
  simp [stubJ, startJ, exitT, ByHandSwap.code]
  omega
theorem back : undo (serialize p') = some p' := by exact progEq_eq (by decide +kernel)
theorem kinds : kindsOf (serialize p) (serialize p') p.length 1 = Ks := by
  unfold kindsOf; rw [show listsOf 1000 (serialize p) 1 bnew = [] by decide +kernel]; decide +kernel
theorem fits : misfits B p p' (sigsOf (C.t10 (C.s10 text))) Ks = [] := by
  rw [show sigsOf (C.t10 (C.s10 text)) = [([.b], [.b]), ([], [.b])] by decide +kernel]; decide +kernel
theorem accepted (hy : C.y16 (C.t10 (C.s10 text)) = serialize p) : mC text ≠ [] := by
  have hl : (C.l10 text == 1) = true := by decide +kernel
  have hg : (C.g41 text (serialize p')).isEmpty = false := by decide +kernel
  intro e; simp only [mC, hl, ite_true, hy, u, o] at e; rw [e] at hg; cases hg
theorem hand (hy : C.y16 (C.t10 (C.s10 text)) = serialize p) : handProg B text = .ok (p, p', Templates.handJ p' (codesOf B p)) := by
  have hu : unused B p = [] := by decide +kernel
  have hk : kindsOk Ks p' = true := by decide +kernel
  unfold handProg
  rw [ite_eq_right (accepted hy)]
  simp only [hy, u, o, parses, back, kinds, hk, ite_true, hu, fits, List.append_nil, shortC, Bool.true_eq_false, ite_false]
/-- `codeWith` from what `handProg` gives -/
theorem code_ok {b : ByHand} {B : List ByHand} {x : List UInt8} {p p' : List DefA} {c : List CallProbe.J} (hx : ¬ 2 ^ 20 < x.length) (h : handProg (b :: B) x = .ok (p, p', c))
    (hc : c ≠ []) (hl : c.length < 2 ^ 18) : ∃ y, codeWith id (b :: B) x = .ok y := by
  have hne : C.g40 16777216 x (c.map CallProbe.encG) 0 [] ≠ [] := NanoMain.g40_first _ _ 16777215 fun e => by
    have e := congrArg UInt64.toNat e
    rw [GenRef.bsize_u, U64.toU_toNat _ (by rw [List.length_map]; omega), List.length_map] at e
    exact hc (List.length_eq_zero_iff.1 e)
  simp only [codeWith, ite_eq_right hx, h, id]
  exact ⟨_, ite_eq_right hne⟩
/-- **the compiler accepts the text and the table** -/
theorem compiles (hy : C.y16 (C.t10 (C.s10 text)) = serialize p) : ∃ y, codeWith id B text = .ok y :=
  code_ok (by decide +kernel) (hand hy) (by simp [Templates.handJ, Templates.stubJ]) shortC
theorem means_it (inp : List UInt8) : Sem κC p inp = .ok [7] := rfl
theorem computes : Computes (⟨text⟩ : SrcC) (fun _ : List UInt8 => ([7] : List UInt8)) id id := fun inp => by
  have hL : DsSpec.LexesD text (C.s10 text) := ⟨_, LexSpec.s10_sound text (by decide +kernel) _ rfl (by decide +kernel), by decide +kernel⟩
  have hp : pOf text = some p := pOf_eq hL (progEq_eq (by decide +kernel)) (by decide +kernel)
  change srcRun ⟨text⟩ inp = _
  simp [srcRun, hp, means_it, Except.toOption]
end NanoMain.ByHandApplies
