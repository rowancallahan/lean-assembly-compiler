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
theorem X181 : F [] 561 PC.d561 [] = .ok [.w C.g_999] :=
  exact (ok_561 [] _ (by decide) (good 561 (by decide))) (quiet [] 561 (by decide) (by decide) _)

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
    defMean [] κC ms PC.d47 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] := by
  simp only [defMean, PC.d47, ev]
  simp [loopRun_big, PC.z47, PC.s47, ev, evL, NanoMain.val, prim, binop, setSlots, h8, e8, h44, e44, bind, Except.bind, pure,
    Except.pure]
theorem X13 : F [] 47 PC.d47 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] :=
  g13 _ _ _ (cal 11 47 PC.d11 rfl) (by rw [X8]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))
    (cal 45 47 PC.d45 rfl) (by rw [X44]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))

theorem g14a (ms : List Fn) (G13 : Fn) (h13 : ms[47]? = some G13)
    (e13 : G13 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []]) : defMean [] κC ms PC.d48 [] = .ok [.b []] := by
  simp only [defMean, PC.d48]
  simp [PC.b48, ev, evL, NanoMain.val, prim, push, κC, h13, e13, bind, Except.bind, pure, Except.pure]
theorem X14a : F [] 48 PC.d48 [] = .ok [.b []] := g14a _ _ (cal 47 48 PC.d47 rfl) X13

/-! no tokens are balanced (`l27`, push-free), so the lexer `s10` returns the raw lexer's words -/
theorem X14b : F [] 80 PC.d80 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_80 [] _ (by decide) (good 80 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 80 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[48]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[80]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d81 [] = .ok [.b []] := by
  simp only [defMean, PC.d81]
  simp [PC.b81, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 81 PC.d81 [] = .ok [.b []] := g14 _ _ _ (cal 48 81 PC.d48 rfl) X14a (cal 80 81 PC.d80 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 123 PC.d123 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_123 [] _ (by decide) (good 123 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 123 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t97` and `t128` -/
theorem X27b : F [] 127 PC.d127 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_127 [] _ (by decide) (good 127 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 127 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 125 PC.d125 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_125 [] _ (by decide) (good 125 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 125 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[123]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[125]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d126 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d126]
  simp [PC.b126, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 126 PC.d126 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 123 126 PC.d123 rfl) X27 (cal 125 126 PC.d125 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 139 PC.d139 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_139 [] _ (by decide) (good 139 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 139 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[139]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d140 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d140]
  simp [PC.b140, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 140 PC.d140 [.b []] = .ok [.b []] := g28b _ _ (cal 139 140 PC.d139 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 144 PC.d144 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_144 [] _ (by decide) (good 144 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 144 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[144]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d151 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d151]
  simp [PC.b151, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 151 PC.d151 [.b []] = .ok [.b []] := g28d _ _ (cal 144 151 PC.d144 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 180 PC.d180 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_180 [] _ (by decide) (good 180 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 180 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[180]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d183 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d183]
  simp [PC.b183, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 183 PC.d183 [.b []] = .ok [.b []] := g28f _ _ (cal 180 183 PC.d180 rfl) X28e

/-! the counter stage on no tokens: `t11` finds no `match`, so `t152` returns its input -/
theorem g28h (ms : List Fn) (G11 : Fn) (h11 : ms[123]? = some G11) (e11 : G11 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d200 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d200]
  simp [PC.b200, ev, evL, NanoMain.val, prim, h11, e11, bind, Except.bind, pure, Except.pure]
theorem X28h : F [] 200 PC.d200 [.b []] = .ok [.b []] := g28h _ _ (cal 123 200 PC.d123 rfl) X27

/-! comparisons as values on no tokens: the scan `t350` (push-free) finds none, so `t344` returns its input -/
theorem X350 : F [] 215 PC.d215 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_215 [] _ (by decide) (good 215 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 215 (by decide) (by decide) _)
  have e : C.t350 16777216 [] 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g344 (ms : List Fn) (G : Fn) (h : ms[215]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d216 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d216]
  simp [PC.b216, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X344 : F [] 216 PC.d216 [.b []] = .ok [.b []] := g344 _ _ (cal 215 216 PC.d215 rfl) X350

/-! `t128`: the definition forms, the counter stage, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 G152 G344 : Fn)
    (h45 : ms[126]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[140]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[151]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[183]? = some G127) (e127 : G127 [.b []] = .ok [.b []])
    (h152 : ms[200]? = some G152) (e152 : G152 [.b []] = .ok [.b []])
    (h344 : ms[216]? = some G344) (e344 : G344 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d217 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d217]
  simp [PC.b217, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, h152, e152, h344, e344, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 217 PC.d217 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ _ _ (cal 126 217 PC.d126 rfl) X28a (cal 140 217 PC.d140 rfl) X28b (cal 151 217 PC.d151 rfl) X28d
    (cal 183 217 PC.d183 rfl) X28f (cal 200 217 PC.d200 rfl) X28h (cal 216 217 PC.d216 rfl) X344

/-! the operator pass on no tokens: `t96` (push-free) finds no operator form, so `t97` returns its input -/
theorem X96 : F [] 162 PC.d162 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_162 [] _ (by decide) (good 162 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 162 (by decide) (by decide) _)
  have e : C.t96 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g97 (ms : List Fn) (G96 : Fn) (h96 : ms[162]? = some G96) (e96 : G96 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d163 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d163]
  simp [PC.b163, ev, evL, NanoMain.val, prim, setSlots, h96, e96, bind, Except.bind, pure, Except.pure]
theorem X97 : F [] 163 PC.d163 [.b []] = .ok [.b []] := g97 _ _ (cal 162 163 PC.d162 rfl) X96

/-! the names with dots and the projections on no tokens: the scan `t351` (push-free) finds none, so `t352` returns its input -/
theorem X351 : F [] 254 PC.d254 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_254 [] _ (by decide) (good 254 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 254 (by decide) (by decide) _)
  have e : C.t351 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g352 (ms : List Fn) (G : Fn) (h : ms[254]? = some G) (e : G [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d255 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d255]
  simp [PC.b255, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X352 : F [] 255 PC.d255 [.b []] = .ok [.b []] := g352 _ _ (cal 254 255 PC.d254 rfl) X351

theorem g28 (ms : List Fn) (G46 G352 G97 G128 : Fn) (h352 : ms[255]? = some G352) (e352 : G352 [.b []] = .ok [.b []]) (h46 : ms[127]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h97 : ms[163]? = some G97) (e97 : G97 [.b []] = .ok [.b []]) (h128 : ms[217]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d256 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d256]
  simp [PC.b256, ev, evL, NanoMain.val, prim, h46, e46, h352, e352, h97, e97, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 256 PC.d256 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ _ (cal 255 256 PC.d255 rfl) X352 (cal 127 256 PC.d127 rfl) X27b (cal 163 256 PC.d163 rfl) X97 (cal 217 256 PC.d217 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 262 PC.d262 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_262 [] _ (by decide) (good 262 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 262 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 257 PC.d257 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_257 [] _ (by decide) (good 257 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 257 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[262]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d265 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d265]
  simp [PC.b265, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 265 PC.d265 [.b []] = .ok [.b []] := g28s _ _ (cal 262 265 PC.d262 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[257]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d260 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d260]
  simp [PC.b260, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 260 PC.d260 [.b []] = .ok [.b []] := g28w _ _ (cal 257 260 PC.d257 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 266 PC.d266 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_266 [] _ (by decide) (good 266 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 266 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[256]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[265]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[260]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[266]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d267 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d267]
  simp [PC.b267, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 267 PC.d267 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 256 267 PC.d256 rfl) X28 (cal 265 267 PC.d265 rfl) X28S (cal 260 267 PC.d260 rfl) X28W
    (cal 266 267 PC.d266 rfl) X80

/-! the ascription stage on no tokens: `t133` (push-free) finds no ascribed let, so `t137` returns its input -/
theorem X133 (c : UInt64) (hc : c = 64 ∨ c = 38) : F [] 269 PC.d269 [.w 16777216, .b [], .w 0, .w c] = .ok [.w 1] := by
  have h := exact (ok_269 [] _ (by decide) (good 269 (by decide)) 16777216 [] 0 c (by decide)) (quiet [] 269 (by decide) (by decide) _)
  have e : C.t133 16777216 [] 0 c = 1 := by rcases hc with rfl | rfl <;> decide
  simpa [enc, Enc.enc, e, F] using h
theorem g137 (ms : List Fn) (G133 : Fn) (h133 : ms[269]? = some G133) (e1 : G133 [.w 16777216, .b [], .w 0, .w 64] = .ok [.w 1]) (e2 : G133 [.w 16777216, .b [], .w 0, .w 38] = .ok [.w 1]) :
    defMean [] κC ms PC.d273 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d273]
  simp [PC.b273, ev, evL, NanoMain.val, prim, binop, setSlots, h133, e1, e2, bind, Except.bind, pure, Except.pure]
theorem X137 : F [] 273 PC.d273 [.b []] = .ok [.b []] := g137 _ _ (cal 269 273 PC.d269 rfl) (X133 _ (.inl rfl)) (X133 _ (.inr rfl))

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t137 (t92 (t138 t))` returns -/
theorem X27j : F [] 89 PC.d89 [.b []] = .ok [.w 1] := by
  have h := exact (ok_89 [] _ (by decide) (good 89 (by decide)) []) (quiet [] 89 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the propositional spellings on no tokens: `t138` (push-free) returns its input -/
theorem X138 : F [] 276 PC.d276 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_276 [] _ (by decide) (good 276 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 276 (by decide) (by decide) _)
  have e : C.t138 16777216 [] 0 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the types on no tokens: `t254` (push-free) finds nothing for it, so `t255` returns its input -/
theorem X254 : F [] 367 PC.d367 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_367 [] _ (by decide) (good 367 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 367 (by decide) (by decide) _)
  have e : C.t254 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g255 (ms : List Fn) (G254 : Fn) (h254 : ms[367]? = some G254) (e254 : G254 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d372 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d372]
  simp [PC.b372, ev, evL, NanoMain.val, prim, h254, e254, bind, Except.bind, pure, Except.pure]
theorem X255 : F [] 372 PC.d372 [.b []] = .ok [.b []] := g255 _ _ (cal 367 372 PC.d367 rfl) X254

theorem g28n (ms : List Fn) (G138 G70 G137 G10 G255 : Fn) (h255 : ms[372]? = some G255) (e255 : G255 [.b []] = .ok [.b []]) (h138 : ms[276]? = some G138)
    (e138 : G138 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []]) (h70 : ms[267]? = some G70) (e70 : G70 [.b []] = .ok [.b []])
    (h137 : ms[273]? = some G137) (e137 : G137 [.b []] = .ok [.b []])
    (h10 : ms[89]? = some G10) (e10 : G10 [.b []] = .ok [.w 1]) :
    defMean [] κC ms PC.d373 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d373]
  simp [PC.b373, ev, evL, NanoMain.val, prim, setSlots, h138, e138, h70, e70, h137, e137, h10, e10, h255, e255, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 373 PC.d373 [.b []] = .ok [.b []] :=
  g28n _ _ _ _ _ _ (cal 372 373 PC.d372 rfl) X255 (cal 276 373 PC.d276 rfl) X138 (cal 267 373 PC.d267 rfl) X28T (cal 273 373 PC.d273 rfl) X137 (cal 89 373 PC.d89 rfl) X27j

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

theorem X15 : F [] 374 PC.d374 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 69⟩ PC.z374 e) (fs := fun e => ev ⟨[], κC, Pre [] 69⟩ PC.s374 e)
    (fun w l => by simp [PC.z374, ev]) (fun w l hl => by
      simp [PC.s374, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z374) (s := PC.s374) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[374]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d390 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d390]
  simp [PC.b390, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 390 PC.d390 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 374 390 PC.d374 rfl) X15

theorem X38 (h : List UInt64) : F [] 397 PC.d397 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d397, ev]
  simp [loopRun_big, PC.z397, PC.s397, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X160 : F [] 540 PC.d540 [.b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d540]
  simp [PC.b540, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X231 (u : UInt64) : F [] 626 PC.d626 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d626]
  simp [PC.b626, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[561]? = some G181) (h231 : ms[626]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d627 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d627]
  simp [PC.b627, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 627 PC.d627 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 561 627 PC.d561 rfl) (cal 626 627 PC.d626 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 375 PC.d375 [] = .ok [.w C.d1] :=
  exact (ok_375 [] _ (by decide) (good 375 (by decide))) (quiet [] 375 (by decide) (by decide) _)
theorem X26 : F [] 385 PC.d385 [] = .ok [.w C.d11] :=
  exact (ok_385 [] _ (by decide) (good 385 (by decide))) (quiet [] 385 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 415 PC.d415 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_415 [] _ (by decide) (good 415 (by decide)) h c a b) (quiet [] 415 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 460 PC.d460 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_460 [] _ (by decide) (good 460 (by decide)) h a b) (quiet [] 460 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[460]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d488 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b488) rfl rfl (by decide) rfl ?_
  show ev _ PC.b488 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b488
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[375]? = some G16)
    (h117 : ms[488]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d489 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z489) (s := PC.s489) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z489, PC.s489, PC.d489, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[385]? = some G26) (h31 : ms[390]? = some G31) (h38 : ms[397]? = some G38) (h56 : ms[415]? = some G56)
    (h118 : ms[489]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d491 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b491) rfl rfl (by decide) rfl ?_
  simp [PC.b491, PC.d491, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 488 PC.d488 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 460 488 PC.d460 rfl) X95 h a b

theorem X118 : F [] 489 PC.d489 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 375 489 PC.d375 rfl) (cal 488 489 PC.d488 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 491 PC.d491 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 385 491 PC.d385 rfl) (cal 390 491 PC.d390 rfl) (cal 397 491 PC.d397 rfl)
    (cal 415 491 PC.d415 rfl) (cal 489 491 PC.d489 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[491]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d493 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b493) rfl rfl (by decide) rfl ?_
  simp [PC.b493, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 493 PC.d493 [.b []] = .ok [.b []] := g122 _ _ (cal 491 493 PC.d491 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails; `u10`: the empty Buf back) -/
theorem X338 : F [] 657 PC.d657 [.b []] = .ok [.w 0] := by
  simp only [F, defMean, PC.d657]
  simp [PC.b657, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[657]? = some G338) (e338 : G338 [.b []] = .ok [.w 0]) :
    defMean [] κC ms PC.d658 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d658]
  simp [PC.b658, ev, evL, NanoMain.val, prim, setSlots, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 658 PC.d658 [.b []] = .ok [.b []] := g339 _ _ (cal 657 658 PC.d657 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 77 PC.d77 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z77) (s := PC.s77) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z77, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[77]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d78 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d78]
  simp [PC.b78, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 78 PC.d78 [] = .ok [.b [1]] := g49a _ _ (cal 77 78 PC.d77 rfl) X48

theorem g49 (ms : List Fn) (G49a : Fn) (h49a : ms[78]? = some G49a) (e49a : G49a [] = .ok [.b [1]]) :
    defMean [] κC ms PC.d79 [] = .ok [.w 1] := by
  simp only [defMean, PC.d79]
  simp [PC.b79, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 79 PC.d79 [] = .ok [.w 1] := g49 _ _ (cal 78 79 PC.d78 rfl) X49a

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[79]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[81]? = some G14) (h28 : ms[373]? = some G28)
    (h122 : ms[493]? = some G122)
    (h160 : ms[540]? = some G160) (h232 : ms[627]? = some G232) (h339 : ms[658]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d659 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b659) rfl rfl (by decide) rfl ?_
  simp [PC.b659, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 659 PC.d659 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 79 659 PC.d79 rfl) X49 (cal 81 659 PC.d81 rfl) (cal 373 659 PC.d373 rfl) (cal 493 659 PC.d493 rfl) (cal 540 659 PC.d540 rfl)
    (cal 627 659 PC.d627 rfl) (cal 658 659 PC.d658 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 660 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 659 PC.d659) := by
  have h := cal 659 660 PC.d659 rfl
  have hn := pre_length [] 660 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
