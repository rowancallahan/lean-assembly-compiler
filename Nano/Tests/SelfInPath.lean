/- Nano/Tests/SelfInPath: step C towards `Nonempty SelfIn`: on the EMPTY input the meaning of C's source
does not report `cap`.  The push-free defs (`SelfInQuiet.S`) are exact by `SelfInQuiet.quiet` + the certificate; the
defs on the empty-input path that contain or reach a push are evaluated by hand below (`X<i>`). -/
import Nano.Tests.SelfInQuiet
import Nano.SelfHost.Cert.All
import Nano.Parser.ParLayout

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Cert.CapFree
open NanoMain ParSpec

theorem allOk_take (inp : List UInt8) (κ : Nat) (specs : List (Fn → Prop)) : ∀ (p : List DefA) (k n : Nat),
    AllOk inp κ specs k p → AllOk inp κ specs k (p.take n)
  | [], k, n, _ => by simp [AllOk]
  | d :: p, k, 0, _ => by simp [AllOk]
  | d :: p, k, n + 1, h => ⟨h.1, allOk_take inp κ specs p (k + 1) n h.2⟩

/-- the certificate for the prefix of length `j` -/
theorem good (j : Nat) (hj : j ≤ PC.all.length) : Good (specs []) (Pre [] j) j := by
  have h := means_all [] κC (specs []) (PC.all.take j) [] 0 ⟨rfl, by simp⟩ (allOk_take _ _ _ _ _ _ (all_ok [] (by decide)))
    (callsAll_take 0 j PC.all rfl)
  simpa [Pre, Nat.min_eq_left hj] using h

theorem exact {α : Type} {r : Except Stop α} {v : α} (h : Ref r v) (hn : r ≠ .error .cap) : r = .ok v := h.resolve_left hn

/-- a callee's meaning, as `ev` sees it in def `j` (`cal i j d rfl` with `d` the named def) -/
theorem cal (i j : Nat) (d : DefA) (hd : PC.all[i]? = some d) (hij : i < j := by decide) (hj : j ≤ PC.all.length := by decide) :
    (Pre [] j)[i]? = some (F [] i d) := by
  have h := pre_get [] hij hj
  rw [List.getElem?_eq_getElem (by omega)] at hd
  cases hd; exact h

/-! the push-free callees used on the path, exact -/
theorem X8 (p : UInt64) : F [] 11 PC.d11 [.w p] = .ok [.w (C.s4 [] p)] :=
  exact (ok_11 [] _ (by decide) (good 11 (by decide)) p) (quiet [] 11 (by decide) (by decide) _)
theorem X181 : F [] 479 PC.d479 [] = .ok [.w C.g_999] :=
  exact (ok_479 [] _ (by decide) (good 479 (by decide))) (quiet [] 479 (by decide) (by decide) _)

/-! the path.  Each def is first evaluated over ABSTRACT callees (`g<i>`: a list `ms` and functions `G…` with their
lookup and value as hypotheses), then instantiated (`X<i>`).  With the concrete callee in the goal the kernel, checking
`simp`'s definitional steps, may unfold it and run a `ly%tok`-step loop. -/

/-- one step of a fuel loop at the fuel literal C uses (stated so that `simp` never unrolls a loop by itself) -/
theorem loopRun_big (fz fs : List W → Out) (env : List W) :
    loopRun fz fs 16777216 env = (do
      let env1 ← setSlots env 0 [.w (UInt64.ofNat 16777215)]
      match ← fs env1 with
      | .inl v => pure v
      | .inr st => loopRun fz fs 16777215 (← setSlots env1 1 st)) := rfl
theorem loopRun_big2 (fz fs : List W → Out) (env : List W) :
    loopRun fz fs 16777215 env = (do
      let env1 ← setSlots env 0 [.w (UInt64.ofNat 16777214)]
      match ← fs env1 with
      | .inl v => pure v
      | .inr st => loopRun fz fs 16777214 (← setSlots env1 1 st)) := rfl

theorem X44 (w : List UInt64) (j p : UInt64) : F [] 45 PC.d45 [.b w, .w j, .w p] = .ok [.w (C.s44 w j p)] :=
  exact (ok_45 [] _ (by decide) (good 45 (by decide)) w j p) (quiet [] 45 (by decide) (by decide) _)

/-! the raw lexer on no input: no `;` offset is due (`s44` answers 0), the kind is 91 (end), and all offsets are used -/
theorem g13 (ms : List Fn) (G8 G44 : Fn) (h8 : ms[11]? = some G8) (e8 : G8 [.w 0] = .ok [.w 91])
    (h44 : ms[45]? = some G44) (e44 : G44 [.b [0], .w 0, .w 0] = .ok [.w 0]) :
    defMean [] κC ms PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] := by
  simp only [defMean, PC.d46, ev]
  simp [loopRun_big, PC.z46, PC.s46, ev, evL, NanoMain.val, prim, binop, setSlots, h8, e8, h44, e44, bind, Except.bind, pure,
    Except.pure]
theorem X13 : F [] 46 PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] :=
  g13 _ _ _ (cal 11 46 PC.d11 rfl) (by rw [X8]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))
    (cal 45 46 PC.d45 rfl) (by rw [X44]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))

theorem g14a (ms : List Fn) (G13 : Fn) (h13 : ms[46]? = some G13)
    (e13 : G13 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []]) : defMean [] κC ms PC.d47 [] = .ok [.b []] := by
  simp only [defMean, PC.d47]
  simp [PC.b47, ev, evL, NanoMain.val, prim, push, κC, h13, e13, bind, Except.bind, pure, Except.pure]
theorem X14a : F [] 47 PC.d47 [] = .ok [.b []] := g14a _ _ (cal 46 47 PC.d46 rfl) X13

/-! no tokens are balanced (`l27`, push-free), so the lexer `s10` returns the raw lexer's words -/
theorem X14b : F [] 79 PC.d79 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_79 [] _ (by decide) (good 79 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 79 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[47]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[79]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d80 [] = .ok [.b []] := by
  simp only [defMean, PC.d80]
  simp [PC.b80, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 80 PC.d80 [] = .ok [.b []] := g14 _ _ _ (cal 47 80 PC.d47 rfl) X14a (cal 79 80 PC.d79 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 113 PC.d113 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_113 [] _ (by decide) (good 113 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 113 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t97` and `t128` -/
theorem X27b : F [] 117 PC.d117 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_117 [] _ (by decide) (good 117 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 117 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 115 PC.d115 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_115 [] _ (by decide) (good 115 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 115 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[113]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[115]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d116 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d116]
  simp [PC.b116, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 116 PC.d116 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 113 116 PC.d113 rfl) X27 (cal 115 116 PC.d115 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 129 PC.d129 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_129 [] _ (by decide) (good 129 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 129 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[129]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d130 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d130]
  simp [PC.b130, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 130 PC.d130 [.b []] = .ok [.b []] := g28b _ _ (cal 129 130 PC.d129 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 134 PC.d134 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_134 [] _ (by decide) (good 134 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 134 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[134]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d141 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d141]
  simp [PC.b141, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 141 PC.d141 [.b []] = .ok [.b []] := g28d _ _ (cal 134 141 PC.d134 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 170 PC.d170 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_170 [] _ (by decide) (good 170 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 170 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[170]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d173 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d173]
  simp [PC.b173, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 173 PC.d173 [.b []] = .ok [.b []] := g28f _ _ (cal 170 173 PC.d170 rfl) X28e

/-! the counter stage on no tokens: `t11` finds no `match`, so `t152` returns its input -/
theorem g28h (ms : List Fn) (G11 : Fn) (h11 : ms[113]? = some G11) (e11 : G11 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d190 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d190]
  simp [PC.b190, ev, evL, NanoMain.val, prim, h11, e11, bind, Except.bind, pure, Except.pure]
theorem X28h : F [] 190 PC.d190 [.b []] = .ok [.b []] := g28h _ _ (cal 113 190 PC.d113 rfl) X27

/-! `t128`: the definition forms, the counter stage, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 G152 : Fn)
    (h45 : ms[116]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[130]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[141]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[173]? = some G127) (e127 : G127 [.b []] = .ok [.b []])
    (h152 : ms[190]? = some G152) (e152 : G152 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d191 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d191]
  simp [PC.b191, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, h152, e152, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 191 PC.d191 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ _ (cal 116 191 PC.d116 rfl) X28a (cal 130 191 PC.d130 rfl) X28b (cal 141 191 PC.d141 rfl) X28d
    (cal 173 191 PC.d173 rfl) X28f (cal 190 191 PC.d190 rfl) X28h

/-! the operator pass on no tokens: `t96` (push-free) finds no operator form, so `t97` returns its input -/
theorem X96 : F [] 152 PC.d152 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_152 [] _ (by decide) (good 152 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 152 (by decide) (by decide) _)
  have e : C.t96 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g97 (ms : List Fn) (G96 : Fn) (h96 : ms[152]? = some G96) (e96 : G96 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d153 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d153]
  simp [PC.b153, ev, evL, NanoMain.val, prim, setSlots, h96, e96, bind, Except.bind, pure, Except.pure]
theorem X97 : F [] 153 PC.d153 [.b []] = .ok [.b []] := g97 _ _ (cal 152 153 PC.d152 rfl) X96

/-! the names with dots on no tokens: `t163` and `t161` end at once, so `t162` returns the empty Buf -/
theorem X161 : F [] 193 PC.d193 [.w 16777216, .b [], .w 0, .w 0, .b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d193, ev]
  simp [loopRun_big, PC.z193, PC.s193, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]
theorem X163 : F [] 198 PC.d198 [.w 16777216, .b [], .w 0, .b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d198, ev]
  simp [loopRun_big, PC.z198, PC.s198, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]
theorem g162 (ms : List Fn) (G161 G163 : Fn) (h161 : ms[193]? = some G161)
    (e161 : G161 [.w 16777216, .b [], .w 0, .w 0, .b []] = .ok [.b []]) (h163 : ms[198]? = some G163) (e163 : G163 [.w 16777216, .b [], .w 0, .b []] = .ok [.b []]) :
    defMean [] κC ms PC.d199 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d199]
  simp [PC.b199, ev, evL, NanoMain.val, prim, setSlots, h161, e161, h163, e163, bind, Except.bind, pure, Except.pure]
theorem X162 : F [] 199 PC.d199 [.b []] = .ok [.b []] := g162 _ _ _ (cal 193 199 PC.d193 rfl) X161 (cal 198 199 PC.d198 rfl) X163

/-! the projections on no tokens: `t272` (push-free) finds none, so `t273` returns its input -/
theorem X272 : F [] 211 PC.d211 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_211 [] _ (by decide) (good 211 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 211 (by decide) (by decide) _)
  have e : C.t272 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g273 (ms : List Fn) (G272 : Fn) (h272 : ms[211]? = some G272) (e272 : G272 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d212 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d212]
  simp [PC.b212, ev, evL, NanoMain.val, prim, h272, e272, bind, Except.bind, pure, Except.pure]
theorem X273 : F [] 212 PC.d212 [.b []] = .ok [.b []] := g273 _ _ (cal 211 212 PC.d211 rfl) X272

theorem g28 (ms : List Fn) (G46 G162 G273 G97 G128 : Fn) (h273 : ms[212]? = some G273) (e273 : G273 [.b []] = .ok [.b []]) (h162 : ms[199]? = some G162) (e162 : G162 [.b []] = .ok [.b []]) (h46 : ms[117]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h97 : ms[153]? = some G97) (e97 : G97 [.b []] = .ok [.b []]) (h128 : ms[191]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d213 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d213]
  simp [PC.b213, ev, evL, NanoMain.val, prim, h46, e46, h162, e162, h273, e273, h97, e97, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 213 PC.d213 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ _ _ (cal 212 213 PC.d212 rfl) X273 (cal 199 213 PC.d199 rfl) X162 (cal 117 213 PC.d117 rfl) X27b (cal 153 213 PC.d153 rfl) X97 (cal 191 213 PC.d191 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 219 PC.d219 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_219 [] _ (by decide) (good 219 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 219 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 214 PC.d214 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_214 [] _ (by decide) (good 214 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 214 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[219]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d222 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d222]
  simp [PC.b222, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 222 PC.d222 [.b []] = .ok [.b []] := g28s _ _ (cal 219 222 PC.d219 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[214]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d217 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d217]
  simp [PC.b217, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 217 PC.d217 [.b []] = .ok [.b []] := g28w _ _ (cal 214 217 PC.d214 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 223 PC.d223 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_223 [] _ (by decide) (good 223 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 223 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[213]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[222]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[217]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[223]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d224 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d224]
  simp [PC.b224, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 224 PC.d224 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 213 224 PC.d213 rfl) X28 (cal 222 224 PC.d222 rfl) X28S (cal 217 224 PC.d217 rfl) X28W
    (cal 223 224 PC.d223 rfl) X80

/-! the ascription stage on no tokens: `t133` (push-free) finds no ascribed let, so `t137` returns its input -/
theorem X133 : F [] 226 PC.d226 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_226 [] _ (by decide) (good 226 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 226 (by decide) (by decide) _)
  have e : C.t133 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g137 (ms : List Fn) (G133 : Fn) (h133 : ms[226]? = some G133) (e133 : G133 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d230 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d230]
  simp [PC.b230, ev, evL, NanoMain.val, h133, e133, bind, Except.bind, pure, Except.pure]
theorem X137 : F [] 230 PC.d230 [.b []] = .ok [.b []] := g137 _ _ (cal 226 230 PC.d226 rfl) X133

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t137 (t92 (t138 t))` returns -/
theorem X27j : F [] 88 PC.d88 [.b []] = .ok [.w 1] := by
  have h := exact (ok_88 [] _ (by decide) (good 88 (by decide)) []) (quiet [] 88 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the propositional spellings on no tokens: `t138` (push-free) returns its input -/
theorem X138 : F [] 232 PC.d232 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_232 [] _ (by decide) (good 232 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 232 (by decide) (by decide) _)
  have e : C.t138 16777216 [] 0 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the types on no tokens: `t254` (push-free) finds nothing for it, so `t255` returns its input -/
theorem X254 : F [] 289 PC.d289 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_289 [] _ (by decide) (good 289 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 289 (by decide) (by decide) _)
  have e : C.t254 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g255 (ms : List Fn) (G254 : Fn) (h254 : ms[289]? = some G254) (e254 : G254 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d292 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d292]
  simp [PC.b292, ev, evL, NanoMain.val, prim, h254, e254, bind, Except.bind, pure, Except.pure]
theorem X255 : F [] 292 PC.d292 [.b []] = .ok [.b []] := g255 _ _ (cal 289 292 PC.d289 rfl) X254

theorem g28n (ms : List Fn) (G138 G70 G137 G10 G255 : Fn) (h255 : ms[292]? = some G255) (e255 : G255 [.b []] = .ok [.b []]) (h138 : ms[232]? = some G138)
    (e138 : G138 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []]) (h70 : ms[224]? = some G70) (e70 : G70 [.b []] = .ok [.b []])
    (h137 : ms[230]? = some G137) (e137 : G137 [.b []] = .ok [.b []])
    (h10 : ms[88]? = some G10) (e10 : G10 [.b []] = .ok [.w 1]) :
    defMean [] κC ms PC.d293 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d293]
  simp [PC.b293, ev, evL, NanoMain.val, prim, setSlots, h138, e138, h70, e70, h137, e137, h10, e10, h255, e255, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 293 PC.d293 [.b []] = .ok [.b []] :=
  g28n _ _ _ _ _ _ (cal 292 293 PC.d292 rfl) X255 (cal 232 293 PC.d232 rfl) X138 (cal 224 293 PC.d224 rfl) X28T (cal 230 293 PC.d230 rfl) X137 (cal 88 293 PC.d88 rfl) X27j

/-- a loop that pushes one 0 per step: `n` pushes, below the capacity -/
theorem push_loop {fz fs : List W → Out} (hz : ∀ w l, fz [.w w, .b l] = .ok (.inl [.b l]))
    (hs : ∀ w l, l.length < κC → fs [.w w, .b l] = .ok (.inr [.b (l ++ [0])])) :
    ∀ (n : Nat) (l : List UInt64) (w0 : UInt64), l.length + n < κC →
      loopRun fz fs n [.w w0, .b l] = .ok [.b (l ++ List.replicate n 0)]
  | 0, l, w0, _ => by simp [loopRun, hz, NanoMain.val]
  | n + 1, l, w0, h => by
    have ih := push_loop hz hs n (l ++ [0]) (UInt64.ofNat n) (by simp; omega)
    simp only [List.append_assoc, List.singleton_append, ← List.replicate_succ] at ih
    simp [loopRun, setSlots, hs _ l (by omega), ih, bind, Except.bind]

/-- the parser's initial heap: `ly%tok` zero words (never unfolded below) -/
def H0 : List UInt64 := List.replicate ly%tok 0
theorem H0_eq : H0 = [] ++ List.replicate ly%tok 0 := (List.nil_append _).symm
theorem H0_len : H0.length = ly%tok := List.length_replicate
theorem H0_get (i : Nat) : H0[i]?.getD 0 = 0 := by
  unfold H0; rw [List.getElem?_replicate]; split <;> rfl
attribute [irreducible] H0

/-- a loop def's meaning from its loop run (no `simp` over the fuel literal) -/
theorem defMean_loop_ok {ms : List Fn} {d : DefA} {z s : Nd} {w0 : UInt64} {rest v : List W} (hb : d.body = .loop z s)
    (hlen : (W.w w0 :: rest).length = d.npw) (hk : d.npw ≤ d.nslots) (hv : v.length = d.nres)
    (hr : loopRun (fun e => ev ⟨[], κC, ms⟩ z e) (fun e => ev ⟨[], κC, ms⟩ s e) w0.toNat
      (W.w w0 :: (rest ++ List.replicate (d.nslots - d.npw) (.w 0))) = .ok v) :
    defMean [] κC ms d (W.w w0 :: rest) = .ok v := by
  unfold defMean
  rw [ite_eq_left ⟨hlen, hk⟩, hb]
  simp only [List.cons_append, ev, hr, NanoMain.val, bind, Except.bind, pure, Except.pure, hv, ite_true]

theorem X15 : F [] 294 PC.d294 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 68⟩ PC.z294 e) (fs := fun e => ev ⟨[], κC, Pre [] 68⟩ PC.s294 e)
    (fun w l => by simp [PC.z294, ev]) (fun w l hl => by
      simp [PC.s294, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z294) (s := PC.s294) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[294]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d310 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d310]
  simp [PC.b310, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 310 PC.d310 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 294 310 PC.d294 rfl) X15

theorem X38 (h : List UInt64) : F [] 317 PC.d317 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d317, ev]
  simp [loopRun_big, PC.z317, PC.s317, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X160 : F [] 458 PC.d458 [.b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d458]
  simp [PC.b458, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X231 (u : UInt64) : F [] 543 PC.d543 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d543]
  simp [PC.b543, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[479]? = some G181) (h231 : ms[543]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d544 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d544]
  simp [PC.b544, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 544 PC.d544 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 479 544 PC.d479 rfl) (cal 543 544 PC.d543 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 295 PC.d295 [] = .ok [.w C.d1] :=
  exact (ok_295 [] _ (by decide) (good 295 (by decide))) (quiet [] 295 (by decide) (by decide) _)
theorem X26 : F [] 305 PC.d305 [] = .ok [.w C.d11] :=
  exact (ok_305 [] _ (by decide) (good 305 (by decide))) (quiet [] 305 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 335 PC.d335 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_335 [] _ (by decide) (good 335 (by decide)) h c a b) (quiet [] 335 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 380 PC.d380 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_380 [] _ (by decide) (good 380 (by decide)) h a b) (quiet [] 380 (by decide) (by decide) _)

/-- a plain def's meaning from its body's value -/
theorem defMean_plain_ok {ms : List Fn} {d : DefA} {e : Nd} {ps v : List W} (hb : d.body = e) (hlen : ps.length = d.npw)
    (hk : d.npw ≤ d.nslots) (hv : v.length = d.nres)
    (hr : ev ⟨[], κC, ms⟩ e (ps ++ List.replicate (d.nslots - d.npw) (.w 0)) = .ok (.inl v)) : defMean [] κC ms d ps = .ok v := by
  unfold defMean
  rw [ite_eq_left ⟨hlen, hk⟩, hb]
  simp only [hr, NanoMain.val, bind, Except.bind, pure, Except.pure, hv, ite_true]

/-- an `==` test that fails / succeeds: step into the branch without looking at the other one -/
theorem ev_ite_ne {cx : Ctx} {a b t e : Nd} {env : List W} {x y : UInt64} (ha : ev cx a env = .ok (.inl [.w x]))
    (hb : ev cx b env = .ok (.inl [.w y])) (hxy : x ≠ y) : ev cx (.ite 1 a b t e) env = ev cx e env := by
  simp [ev, ha, hb, hxy, NanoMain.val, bind, Except.bind]
theorem ev_ite_eq {cx : Ctx} {a b t e : Nd} {env : List W} {x y : UInt64} (ha : ev cx a env = .ok (.inl [.w x]))
    (hb : ev cx b env = .ok (.inl [.w y])) (hxy : x = y) : ev cx (.ite 1 a b t e) env = ev cx t env := by
  simp [ev, ha, hb, hxy, NanoMain.val, bind, Except.bind]
theorem ev_const (cx : Ctx) (c : UInt64) (env : List W) : ev cx (.const c) env = .ok (.inl [.w c]) := by simp [ev]

/-- the dispatcher at task 60 calls `v127` (id 97) -/
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[380]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d407 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b407) rfl rfl (by decide) rfl ?_
  show ev _ PC.b407 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b407
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[295]? = some G16)
    (h117 : ms[407]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d408 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z408) (s := PC.s408) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z408, PC.s408, PC.d408, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[305]? = some G26) (h31 : ms[310]? = some G31) (h38 : ms[317]? = some G38) (h56 : ms[335]? = some G56)
    (h118 : ms[408]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d410 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b410) rfl rfl (by decide) rfl ?_
  simp [PC.b410, PC.d410, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
    e118, hR12, hZ, bind, Except.bind, pure, Except.pure]

/-! Lean facts about the heap the task loop starts from -/
theorem bget_eq (h : List UInt64) (i : UInt64) : bget h i = h[i.toNat]?.getD 0 := by simp [bget]

/-- the heap after `v99`'s set-up, before the first task is pushed -/
def HA : List UInt64 := (H0.set 7 0).set 0 1 ++ [0, 2]
theorem HA_len : HA.length = ly%(tok + 2) := by simp [HA, H0_len]
theorem HA_0 : HA[0]?.getD 0 = 1 := by
  simp [HA, H0_len]
theorem HA_z (i : Nat) (h1 : 0 < i) (h2 : i < ly%tok) : HA[i]?.getD 0 = 0 := by
  have := H0_get i
  simp only [HA, List.getElem?_append, List.length_set, H0_len, h2, ite_true, List.getElem?_set]
  split
  · omega
  · split
    · split <;> rfl
    · exact this

/-- the heap with task 60 pushed -/
theorem H5_eq : C.v1 HA 60 0 0 = (((HA.set 64 60).set 65 0).set 66 0).set 5 1 := by
  have a5 : bget HA 5 = 0 := by rw [bget_eq]; exact HA_z 5 (by decide) (by decide)
  have dj : C.d1 + 3 * (0 : UInt64) = 64 := by decide
  have g5 : (((HA.set 64 60).set 65 0).set 66 0)[5]?.getD 0 = 0 := by
    simp only [List.getElem?_set, List.length_set, HA_len]
    simpa using HA_z 5 (by decide) (by decide)
  unfold C.v1
  rw [a5, ite_eq_left (by decide)]
  simp only [dj]
  have e1 : (64 : UInt64) + 1 = 65 := by decide
  have e2 : (64 : UInt64) + 2 = 66 := by decide
  simp only [e1, e2, bget_eq, bset]
  show ((((HA.set 64 60).set 65 0).set 66 0).set 5 ((((HA.set 64 60).set 65 0).set 66 0)[5]?.getD 0 + 1)) = _
  rw [g5]; rfl

/-- the heap task 60 runs on (the loop has popped the task) -/
def HT : List UInt64 := ((((HA.set 64 60).set 65 0).set 66 0).set 5 1).set 5 0
theorem HT_len : HT.length = ly%(tok + 2) := by simp [HT, HA_len]
theorem H5_0 : (C.v1 HA 60 0 0)[0]?.getD 0 = 1 := by
  rw [H5_eq]; simp only [List.getElem?_set, List.length_set, HA_len]; simpa using HA_0
theorem H5_5 : (C.v1 HA 60 0 0)[5]?.getD 0 = 1 := by
  rw [H5_eq]; simp [HA_len]
theorem H5_64 : (C.v1 HA 60 0 0)[64]?.getD 0 = 60 := by
  rw [H5_eq]; simp [HA_len]
theorem H5_65 : (C.v1 HA 60 0 0)[65]?.getD 0 = 0 := by
  rw [H5_eq]; simp [HA_len]
theorem H5_66 : (C.v1 HA 60 0 0)[66]?.getD 0 = 0 := by
  rw [H5_eq]; simp [HA_len]
theorem HT_z (i : Nat) (h1 : 0 < i) (h2 : i < 64) : HT[i]?.getD 0 = 0 := by
  have := HA_z i h1 (by omega)
  simp only [HT, List.getElem?_set, List.length_set, HA_len]
  repeat' split
  all_goals first | rfl | omega | exact this

/-- task 60 leaves status 0 or 2 when the cursor is at the end (cells 3 and 7 agree) -/
theorem v127_cases (h : List UInt64) (a b : UInt64) (e : bget h 3 = bget h 7) :
    C.v127 h a b = bset h 0 0 ∨ C.v127 h a b = bset h 0 2 := by
  unfold C.v127
  split
  · exact Or.inl rfl
  · rw [ite_eq_left (by rw [e]; exact beq_self_eq_true _)]; exact Or.inr rfl

theorem R_facts : (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)[0]?.getD 0 ≠ 1 ∧ (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)[12]?.getD 0 = 0 := by
  have eT : (C.v1 HA 60 0 0).set 5 0 = HT := by rw [H5_eq]; rfl
  rw [eT]
  have e37 : bget HT 3 = bget HT 7 := by
    rw [bget_eq, bget_eq]; exact (HT_z 3 (by decide) (by decide)).trans (HT_z 7 (by decide) (by decide)).symm
  have h12 := HT_z 12 (by decide) (by decide)
  have hl := HT_len
  rcases v127_cases HT 0 0 e37 with h | h <;> rw [h] <;> simp [bset, hl] <;> simpa [hl] using h12

/-! ### the path, instantiated -/
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 407 PC.d407 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 380 407 PC.d380 rfl) X95 h a b

theorem X118 : F [] 408 PC.d408 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 295 408 PC.d295 rfl) (cal 407 408 PC.d407 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 410 PC.d410 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 305 410 PC.d305 rfl) (cal 310 410 PC.d310 rfl) (cal 317 410 PC.d317 rfl)
    (cal 335 410 PC.d335 rfl) (cal 408 410 PC.d408 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[410]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d412 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b412) rfl rfl (by decide) rfl ?_
  simp [PC.b412, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 412 PC.d412 [.b []] = .ok [.b []] := g122 _ _ (cal 410 412 PC.d410 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails, no Nat slots; `u10`: the empty Buf back) -/
theorem X338 : F [] 573 PC.d573 [.b []] = .ok [.w 0, .b []] := by
  simp only [F, defMean, PC.d573]
  simp [PC.b573, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[573]? = some G338) (e338 : G338 [.b []] = .ok [.w 0, .b []]) :
    defMean [] κC ms PC.d574 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d574]
  simp [PC.b574, ev, evL, NanoMain.val, prim, setSlots, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 574 PC.d574 [.b []] = .ok [.b []] := g339 _ _ (cal 573 574 PC.d573 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 76 PC.d76 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z76) (s := PC.s76) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z76, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[76]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d77 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d77]
  simp [PC.b77, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 77 PC.d77 [] = .ok [.b [1]] := g49a _ _ (cal 76 77 PC.d76 rfl) X48

theorem g49 (ms : List Fn) (G49a : Fn) (h49a : ms[77]? = some G49a) (e49a : G49a [] = .ok [.b [1]]) :
    defMean [] κC ms PC.d78 [] = .ok [.w 1] := by
  simp only [defMean, PC.d78]
  simp [PC.b78, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 78 PC.d78 [] = .ok [.w 1] := g49 _ _ (cal 77 78 PC.d77 rfl) X49a

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[78]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[80]? = some G14) (h28 : ms[293]? = some G28)
    (h122 : ms[412]? = some G122)
    (h160 : ms[458]? = some G160) (h232 : ms[544]? = some G232) (h339 : ms[574]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d575 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b575) rfl rfl (by decide) rfl ?_
  simp [PC.b575, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 575 PC.d575 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 78 575 PC.d78 rfl) X49 (cal 80 575 PC.d80 rfl) (cal 293 575 PC.d293 rfl) (cal 412 575 PC.d412 rfl) (cal 458 575 PC.d458 rfl)
    (cal 544 575 PC.d544 rfl) (cal 574 575 PC.d574 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 576 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 575 PC.d575) := by
  have h := cal 575 576 PC.d575 rfl
  have hn := pre_length [] 576 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
