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
  simpa [Pre, Nat.min_eq_left hj] using h

theorem exact {α : Type} {r : Except Stop α} {v : α} (h : Ref r v) (hn : r ≠ .error .cap) : r = .ok v := h.resolve_left hn

/-- a callee's meaning, as `ev` sees it in def `j` (`cal i j d rfl` with `d` the named def) -/
theorem cal (i j : Nat) (d : DefA) (hd : PC.all[i]? = some d) (hij : i < j := by decide) (hj : j ≤ PC.all.length := by decide)
    (hc : callsLt i d.body = true := by decide +kernel) : (Pre [] j)[i]? = some (F [] i d) := by
  rw [List.getElem?_eq_getElem (by omega)] at hd
  cases hd; exact pre_get [] hij hj hc

/-! the push-free callees used on the path, exact -/
theorem X8 (p : UInt64) : F [] 11 PC.d11 [.w p] = .ok [.w (C.s4 [] p)] :=
  exact (ok_11 [] _ (by decide) (good 11 (by decide)) p) (quiet [] 11 (by decide) (by decide) _)
theorem X181 : F [] 728 PC.d728 [] = .ok [.w C.g_999] :=
  exact (ok_728 [] _ (by decide) (good 728 (by decide))) (quiet [] 728 (by decide) (by decide) _)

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
    defMean [] κC ms PC.d53 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] := by
  simp only [defMean, PC.d53, ev]
  simp [loopRun_big, PC.z53, PC.s53, ev, evL, NanoMain.val, prim, binop, setSlots, h8, e8, h44, e44, bind, Except.bind, pure,
    Except.pure]
theorem X13 : F [] 53 PC.d53 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] :=
  g13 _ _ _ (cal 11 53 PC.d11 rfl) (by rw [X8]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))
    (cal 45 53 PC.d45 rfl) (by rw [X44]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))

theorem g14a (ms : List Fn) (G13 : Fn) (h13 : ms[53]? = some G13)
    (e13 : G13 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []]) : defMean [] κC ms PC.d54 [] = .ok [.b []] := by
  simp only [defMean, PC.d54]
  simp [PC.b54, ev, evL, NanoMain.val, prim, push, κC, h13, e13, bind, Except.bind, pure, Except.pure]
theorem X14a : F [] 54 PC.d54 [] = .ok [.b []] := g14a _ _ (cal 53 54 PC.d53 rfl) X13

/-! no tokens are balanced (`l27`, push-free), so the lexer `s10` returns the raw lexer's words -/
theorem X14b : F [] 89 PC.d89 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_89 [] _ (by decide) (good 89 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 89 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[54]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[89]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d90 [] = .ok [.b []] := by
  simp only [defMean, PC.d90]
  simp [PC.b90, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 90 PC.d90 [] = .ok [.b []] := g14 _ _ _ (cal 54 90 PC.d54 rfl) X14a (cal 89 90 PC.d89 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 132 PC.d132 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_132 [] _ (by decide) (good 132 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 132 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t97`, `t309`, `t430` and `t128` -/
theorem X27b : F [] 136 PC.d136 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_136 [] _ (by decide) (good 136 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 136 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 134 PC.d134 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_134 [] _ (by decide) (good 134 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 134 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[132]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[134]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d135 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d135]
  simp [PC.b135, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 135 PC.d135 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 132 135 PC.d132 rfl) X27 (cal 134 135 PC.d134 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 148 PC.d148 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_148 [] _ (by decide) (good 148 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 148 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[148]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d149 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d149]
  simp [PC.b149, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 149 PC.d149 [.b []] = .ok [.b []] := g28b _ _ (cal 148 149 PC.d148 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 153 PC.d153 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_153 [] _ (by decide) (good 153 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 153 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[153]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d160 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d160]
  simp [PC.b160, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 160 PC.d160 [.b []] = .ok [.b []] := g28d _ _ (cal 153 160 PC.d153 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 189 PC.d189 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_189 [] _ (by decide) (good 189 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 189 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[189]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d192 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d192]
  simp [PC.b192, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 192 PC.d192 [.b []] = .ok [.b []] := g28f _ _ (cal 189 192 PC.d189 rfl) X28e

/-! the counter stage on no tokens: `t11` finds no `match`, so `t152` returns its input -/
theorem g28h (ms : List Fn) (G11 : Fn) (h11 : ms[132]? = some G11) (e11 : G11 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d209 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d209]
  simp [PC.b209, ev, evL, NanoMain.val, prim, h11, e11, bind, Except.bind, pure, Except.pure]
theorem X28h : F [] 209 PC.d209 [.b []] = .ok [.b []] := g28h _ _ (cal 132 209 PC.d132 rfl) X27

/-! comparisons as values on no tokens: the scan `t350` (push-free) finds none, so `t344` returns its input -/
theorem X350 : F [] 224 PC.d224 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_224 [] _ (by decide) (good 224 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 224 (by decide) (by decide) _)
  have e : C.t350 16777216 [] 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g344 (ms : List Fn) (G : Fn) (h : ms[224]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d225 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d225]
  simp [PC.b225, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X344 : F [] 225 PC.d225 [.b []] = .ok [.b []] := g344 _ _ (cal 224 225 PC.d224 rfl) X350

/-! `t128`: the definition forms, the counter stage, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 G152 G344 : Fn)
    (h45 : ms[135]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[149]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[160]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[192]? = some G127) (e127 : G127 [.b []] = .ok [.b []])
    (h152 : ms[209]? = some G152) (e152 : G152 [.b []] = .ok [.b []])
    (h344 : ms[225]? = some G344) (e344 : G344 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d226 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d226]
  simp [PC.b226, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, h152, e152, h344, e344, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 226 PC.d226 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ _ _ (cal 135 226 PC.d135 rfl) X28a (cal 149 226 PC.d149 rfl) X28b (cal 160 226 PC.d160 rfl) X28d
    (cal 192 226 PC.d192 rfl) X28f (cal 209 226 PC.d209 rfl) X28h (cal 225 226 PC.d225 rfl) X344

/-! the operator pass on no tokens: `t96` (push-free) finds no operator form, so `t97` returns its input -/
theorem X96 : F [] 171 PC.d171 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_171 [] _ (by decide) (good 171 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 171 (by decide) (by decide) _)
  have e : C.t96 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g97 (ms : List Fn) (G96 : Fn) (h96 : ms[171]? = some G96) (e96 : G96 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d172 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d172]
  simp [PC.b172, ev, evL, NanoMain.val, prim, setSlots, h96, e96, bind, Except.bind, pure, Except.pure]
theorem X97 : F [] 172 PC.d172 [.b []] = .ok [.b []] := g97 _ _ (cal 171 172 PC.d171 rfl) X96

/-! the names with dots and the projections on no tokens: the scan `t351` (push-free) finds none, so `t352` returns its input -/
theorem X351 : F [] 267 PC.d267 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_267 [] _ (by decide) (good 267 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 267 (by decide) (by decide) _)
  have e : C.t351 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g352 (ms : List Fn) (G : Fn) (h : ms[267]? = some G) (e : G [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d268 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d268]
  simp [PC.b268, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X352 : F [] 268 PC.d268 [.b []] = .ok [.b []] := g352 _ _ (cal 267 268 PC.d267 rfl) X351

/-! the list stage on no tokens: the scan `t279` (push-free) finds no `::`, so `t309` returns its input -/
theorem X279 : F [] 269 PC.d269 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_269 [] _ (by decide) (good 269 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 269 (by decide) (by decide) _)
  have e : C.t279 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g309 (ms : List Fn) (G : Fn) (h : ms[269]? = some G) (e : G [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d294 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d294]
  simp [PC.b294, ev, evL, NanoMain.val, prim, setSlots, h, e, bind, Except.bind, pure, Except.pure]
theorem X309 : F [] 294 PC.d294 [.b []] = .ok [.b []] := g309 _ _ (cal 269 294 PC.d269 rfl) X279

/-! the building stage on no tokens: `t402` (no `::`, no `++`; push-free) and `t423` (no bare rest; its loop stops at once) give 0, so `t430` returns its input -/
theorem X402 : F [] 297 PC.d297 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0] := by
  have h := exact (ok_297 [] _ (by decide) (good 297 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 297 (by decide) (by decide) _)
  have e : C.t402 16777216 [] 0 0 = 0 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem X423 : F [] 325 PC.d325 [.w 16777216, .b [], .w 0] = .ok [.w 0] := by
  simp only [F, defMean, PC.d325]
  simp [PC.z325, PC.s325, ev, evL, NanoMain.val, prim, setSlots, loopRun_big, List.replicate, bind, Except.bind, pure, Except.pure]
theorem g430 (ms : List Fn) (G H : Fn) (h : ms[297]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0])
    (h' : ms[325]? = some H) (e' : H [.w 16777216, .b [], .w 0] = .ok [.w 0]) : defMean [] κC ms PC.d332 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d332]
  simp [PC.b332, ev, evL, NanoMain.val, prim, h, e, h', e', bind, Except.bind, pure, Except.pure]
theorem X430 : F [] 332 PC.d332 [.b []] = .ok [.b []] := g430 _ _ _ (cal 297 332 PC.d297 rfl) X402 (cal 325 332 PC.d325 rfl) X423

/-! `t446`, the pass over elements, on no tokens: `t402` gives 0, so it returns its input -/
theorem g446 (ms : List Fn) (G : Fn) (h : ms[297]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0]) :
    defMean [] κC ms PC.d341 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d341]
  simp [PC.b341, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X446 : F [] 341 PC.d341 [.b []] = .ok [.b []] := g446 _ _ (cal 297 341 PC.d297 rfl) X402

theorem g28 (ms : List Fn) (G446 G46 G352 G97 G309 G430 G128 : Fn) (h446 : ms[341]? = some G446) (e446 : G446 [.b []] = .ok [.b []]) (h430 : ms[332]? = some G430) (e430 : G430 [.b []] = .ok [.b []]) (h309 : ms[294]? = some G309) (e309 : G309 [.b []] = .ok [.b []]) (h352 : ms[268]? = some G352) (e352 : G352 [.b []] = .ok [.b []]) (h46 : ms[136]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h97 : ms[172]? = some G97) (e97 : G97 [.b []] = .ok [.b []]) (h128 : ms[226]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d344 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d344]
  simp [PC.b344, ev, evL, NanoMain.val, prim, h446, e446, h46, e46, h352, e352, h97, e97, h309, e309, h430, e430, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 344 PC.d344 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ _ _ _ _ (cal 341 344 PC.d341 rfl) X446 (cal 332 344 PC.d332 rfl) X430 (cal 294 344 PC.d294 rfl) X309 (cal 268 344 PC.d268 rfl) X352 (cal 136 344 PC.d136 rfl) X27b (cal 172 344 PC.d172 rfl) X97 (cal 226 344 PC.d226 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 350 PC.d350 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_350 [] _ (by decide) (good 350 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 350 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 345 PC.d345 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_345 [] _ (by decide) (good 345 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 345 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[350]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d353 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d353]
  simp [PC.b353, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 353 PC.d353 [.b []] = .ok [.b []] := g28s _ _ (cal 350 353 PC.d350 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[345]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d348 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d348]
  simp [PC.b348, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 348 PC.d348 [.b []] = .ok [.b []] := g28w _ _ (cal 345 348 PC.d345 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 354 PC.d354 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_354 [] _ (by decide) (good 354 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 354 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[344]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[353]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[348]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[354]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d355 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d355]
  simp [PC.b355, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 355 PC.d355 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 344 355 PC.d344 rfl) X28 (cal 353 355 PC.d353 rfl) X28S (cal 348 355 PC.d348 rfl) X28W
    (cal 354 355 PC.d354 rfl) X80

/-! the ascription stage on no tokens: `t133` (push-free) finds no ascribed let, so `t137` returns its input -/
theorem X133 (c : UInt64) (hc : c = 64 ∨ c = 38 ∨ c = 56) : F [] 358 PC.d358 [.w 16777216, .b [], .w 0, .w c] = .ok [.w 1] := by
  have h := exact (ok_358 [] _ (by decide) (good 358 (by decide)) 16777216 [] 0 c (by decide)) (quiet [] 358 (by decide) (by decide) _)
  have e : C.t133 16777216 [] 0 c = 1 := by rcases hc with rfl | rfl | rfl <;> decide
  simpa [enc, Enc.enc, e, F] using h
theorem g137 (ms : List Fn) (G133 : Fn) (h133 : ms[358]? = some G133) (e1 : G133 [.w 16777216, .b [], .w 0, .w 64] = .ok [.w 1]) (e2 : G133 [.w 16777216, .b [], .w 0, .w 38] = .ok [.w 1]) (e3 : G133 [.w 16777216, .b [], .w 0, .w 56] = .ok [.w 1]) :
    defMean [] κC ms PC.d362 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d362]
  simp [PC.b362, ev, evL, NanoMain.val, prim, binop, setSlots, h133, e1, e2, e3, bind, Except.bind, pure, Except.pure]
theorem X137 : F [] 362 PC.d362 [.b []] = .ok [.b []] := g137 _ _ (cal 358 362 PC.d358 rfl) (X133 _ (.inl rfl)) (X133 _ (.inr (.inl rfl))) (X133 _ (.inr (.inr rfl)))

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t137 (t92 (t138 t))` returns -/
theorem X27j : F [] 98 PC.d98 [.b []] = .ok [.w 1] := by
  have h := exact (ok_98 [] _ (by decide) (good 98 (by decide)) []) (quiet [] 98 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the propositional spellings on no tokens: `t138` (push-free) returns its input -/
theorem X138 : F [] 365 PC.d365 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_365 [] _ (by decide) (good 365 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 365 (by decide) (by decide) _)
  have e : C.t138 16777216 [] 0 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the types on no tokens: `t254` (push-free) finds nothing for it, so `t255` returns its input -/
theorem X254 : F [] 474 PC.d474 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_474 [] _ (by decide) (good 474 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 474 (by decide) (by decide) _)
  have e : C.t254 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g255 (ms : List Fn) (G254 : Fn) (h254 : ms[474]? = some G254) (e254 : G254 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d479 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d479]
  simp [PC.b479, ev, evL, NanoMain.val, prim, h254, e254, bind, Except.bind, pure, Except.pure]
theorem X255 : F [] 479 PC.d479 [.b []] = .ok [.b []] := g255 _ _ (cal 474 479 PC.d474 rfl) X254

/-! the first word on no tokens: `t392` (push-free) says that 0 begins no declaration, so `t10` returns the empty Buf at once -/
theorem X392 : F [] 242 PC.d242 [.w 0] = .ok [.w 0] := by
  have h := exact (ok_242 [] _ (by decide) (good 242 (by decide)) 0) (quiet [] 242 (by decide) (by decide) _)
  have e : C.t392 0 = 0 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! where the first word stands: `i14` (push-free) finds no scope line and says 1, the place behind it -/
theorem X28i : F [] 375 PC.d375 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_375 [] _ (by decide) (good 375 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 375 (by decide) (by decide) _)
  have e : C.i14 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28n (ms : List Fn) (G392 G14 : Fn) (h392 : ms[242]? = some G392) (e392 : G392 [.w 0] = .ok [.w 0]) (h14 : ms[375]? = some G14) (e14 : G14 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d480 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d480]
  simp [PC.b480, ev, evL, NanoMain.val, prim, binop, h392, e392, h14, e14, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 480 PC.d480 [.b []] = .ok [.b []] := g28n _ _ _ (cal 242 480 PC.d242 rfl) X392 (cal 375 480 PC.d375 rfl) X28i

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

theorem X15 : F [] 481 PC.d481 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 75⟩ PC.z481 e) (fs := fun e => ev ⟨[], κC, Pre [] 75⟩ PC.s481 e)
    (fun w l => by simp [PC.z481, ev]) (fun w l hl => by
      simp [PC.s481, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z481) (s := PC.s481) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[481]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d497 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d497]
  simp [PC.b497, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 497 PC.d497 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 481 497 PC.d481 rfl) X15

theorem X38 (h : List UInt64) : F [] 504 PC.d504 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d504, ev]
  simp [loopRun_big, PC.z504, PC.s504, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

/-! the ownership stage on the empty AST: the tag test calls `k0` (def 1, the constant 0) and fails -/
theorem XK0 : F [] 1 PC.d1 [] = .ok [.w 0] := by
  simp [F, defMean, PC.d1, PC.b1, ev, NanoMain.val, bind, Except.bind, pure, Except.pure]
theorem g160 (ms : List Fn) (K : Fn) (hk : ms[1]? = some K) (ek : K [] = .ok [.w 0]) :
    defMean [] κC ms PC.d705 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d705]
  simp [PC.b705, ev, evL, NanoMain.val, prim, setSlots, hk, ek, bind, Except.bind, pure, Except.pure]
theorem X160 : F [] 705 PC.d705 [.b []] = .ok [.b []] := g160 _ _ (cal 1 705 PC.d1 rfl) XK0

theorem X231 (u : UInt64) : F [] 802 PC.d802 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d802]
  simp [PC.b802, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[728]? = some G181) (h231 : ms[802]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d803 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d803]
  simp [PC.b803, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 803 PC.d803 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 728 803 PC.d728 rfl) (cal 802 803 PC.d802 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 482 PC.d482 [] = .ok [.w C.d1] :=
  exact (ok_482 [] _ (by decide) (good 482 (by decide))) (quiet [] 482 (by decide) (by decide) _)
theorem X26 : F [] 492 PC.d492 [] = .ok [.w C.d11] :=
  exact (ok_492 [] _ (by decide) (good 492 (by decide))) (quiet [] 492 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 524 PC.d524 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_524 [] _ (by decide) (good 524 (by decide)) h c a b) (quiet [] 524 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 575 PC.d575 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_575 [] _ (by decide) (good 575 (by decide)) h a b) (quiet [] 575 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[575]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d605 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b605) rfl rfl (by decide) rfl ?_
  show ev _ PC.b605 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b605
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[482]? = some G16)
    (h117 : ms[605]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d606 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z606) (s := PC.s606) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z606, PC.s606, PC.d606, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[492]? = some G26) (h31 : ms[497]? = some G31) (h38 : ms[504]? = some G38) (h56 : ms[524]? = some G56)
    (h118 : ms[606]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d608 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b608) rfl rfl (by decide) rfl ?_
  simp [PC.b608, PC.d608, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 605 PC.d605 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 575 605 PC.d575 rfl) X95 h a b

theorem X118 : F [] 606 PC.d606 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 482 606 PC.d482 rfl) (cal 605 606 PC.d605 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 608 PC.d608 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 492 608 PC.d492 rfl) (cal 497 608 PC.d497 rfl) (cal 504 608 PC.d504 rfl)
    (cal 524 608 PC.d524 rfl) (cal 606 608 PC.d606 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[608]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d610 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b610) rfl rfl (by decide) rfl ?_
  simp [PC.b610, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 610 PC.d610 [.b []] = .ok [.b []] := g122 _ _ (cal 608 610 PC.d608 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails; `u10`: the empty Buf back) -/
theorem X338 : F [] 835 PC.d835 [.b []] = .ok [.w 0] := by
  simp only [F, defMean, PC.d835]
  simp [PC.b835, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[835]? = some G338) (e338 : G338 [.b []] = .ok [.w 0]) :
    defMean [] κC ms PC.d836 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d836]
  simp [PC.b836, ev, evL, NanoMain.val, prim, setSlots, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 836 PC.d836 [.b []] = .ok [.b []] := g339 _ _ (cal 835 836 PC.d835 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 85 PC.d85 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z85) (s := PC.s85) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z85, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[85]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d86 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d86]
  simp [PC.b86, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 86 PC.d86 [] = .ok [.b [1]] := g49a _ _ (cal 85 86 PC.d85 rfl) X48

/-! no lone carriage return in no input (`l40` at fuel 0) -/
theorem X49b : F [] 87 PC.d87 [.w 0, .w 0] = .ok [.w 1] := by
  refine defMean_loop_ok (z := PC.z87) (s := PC.s87) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z87, ev, NanoMain.val]

theorem g49 (ms : List Fn) (G49a G49b : Fn) (h49a : ms[86]? = some G49a) (e49a : G49a [] = .ok [.b [1]])
    (h49b : ms[87]? = some G49b) (e49b : G49b [.w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d88 [] = .ok [.w 1] := by
  simp only [defMean, PC.d88]
  simp [PC.b88, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, h49b, e49b, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 88 PC.d88 [] = .ok [.w 1] := g49 _ _ _ (cal 86 88 PC.d86 rfl) X49a (cal 87 88 PC.d87 rfl) X49b

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[88]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[90]? = some G14) (h28 : ms[480]? = some G28)
    (h122 : ms[610]? = some G122)
    (h160 : ms[705]? = some G160) (h232 : ms[803]? = some G232) (h339 : ms[836]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d837 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b837) rfl rfl (by decide) rfl ?_
  simp [PC.b837, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 837 PC.d837 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 88 837 PC.d88 rfl) X49 (cal 90 837 PC.d90 rfl) (cal 480 837 PC.d480 rfl) (cal 610 837 PC.d610 rfl) (cal 705 837 PC.d705 rfl)
    (cal 803 837 PC.d803 rfl) (cal 836 837 PC.d836 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 838 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 837 PC.d837) := by
  have h := cal 837 838 PC.d837 rfl
  have hn := pre_length [] 838 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
