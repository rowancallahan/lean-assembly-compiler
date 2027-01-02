/- Nano/Tests/SelfInPath: step C towards `Nonempty SelfIn`: on the EMPTY input the meaning of C's source
does not report `cap`.  The push-free defs (`SelfInQuiet.S`) are exact by `SelfInQuiet.quiet` + the certificate; the
defs on the empty-input path that contain or reach a push are evaluated by hand below (`X<i>`).
When the numbers of C's defs move: Testing/nano/v2self/cert/renumber_selfin.py, and gen_selfin_S.lean for `S`. -/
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
theorem X181 : F [] 790 PC.d790 [] = .ok [.w C.g_999] :=
  exact (ok_790 [] _ (by decide) (good 790 (by decide))) (quiet [] 790 (by decide) (by decide) _)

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
theorem X14b : F [] 88 PC.d88 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_88 [] _ (by decide) (good 88 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 88 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[54]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[88]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d89 [] = .ok [.b []] := by
  simp only [defMean, PC.d89]
  simp [PC.b89, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 89 PC.d89 [] = .ok [.b []] := g14 _ _ _ (cal 54 89 PC.d54 rfl) X14a (cal 88 89 PC.d88 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 131 PC.d131 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_131 [] _ (by decide) (good 131 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 131 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t545`, `t97`, `t309`, `t430` and `t128` -/
theorem X27b : F [] 135 PC.d135 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_135 [] _ (by decide) (good 135 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 135 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 133 PC.d133 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_133 [] _ (by decide) (good 133 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 133 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[131]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[133]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d134 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d134]
  simp [PC.b134, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 134 PC.d134 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 131 134 PC.d131 rfl) X27 (cal 133 134 PC.d133 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 147 PC.d147 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_147 [] _ (by decide) (good 147 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 147 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[147]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d148 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d148]
  simp [PC.b148, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 148 PC.d148 [.b []] = .ok [.b []] := g28b _ _ (cal 147 148 PC.d147 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 152 PC.d152 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_152 [] _ (by decide) (good 152 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 152 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[152]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d159 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d159]
  simp [PC.b159, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 159 PC.d159 [.b []] = .ok [.b []] := g28d _ _ (cal 152 159 PC.d152 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 188 PC.d188 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_188 [] _ (by decide) (good 188 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 188 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[188]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d191 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d191]
  simp [PC.b191, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 191 PC.d191 [.b []] = .ok [.b []] := g28f _ _ (cal 188 191 PC.d188 rfl) X28e

/-! the counter stage on no tokens: `t11` finds no `match`, so `t152` returns its input -/
theorem g28h (ms : List Fn) (G11 : Fn) (h11 : ms[131]? = some G11) (e11 : G11 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d208 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d208]
  simp [PC.b208, ev, evL, NanoMain.val, prim, h11, e11, bind, Except.bind, pure, Except.pure]
theorem X28h : F [] 208 PC.d208 [.b []] = .ok [.b []] := g28h _ _ (cal 131 208 PC.d131 rfl) X27

/-! comparisons as values on no tokens: the scan `t350` (push-free) finds none, so `t344` returns its input -/
theorem X350 : F [] 223 PC.d223 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_223 [] _ (by decide) (good 223 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 223 (by decide) (by decide) _)
  have e : C.t350 16777216 [] 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g344 (ms : List Fn) (G : Fn) (h : ms[223]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d224 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d224]
  simp [PC.b224, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X344 : F [] 224 PC.d224 [.b []] = .ok [.b []] := g344 _ _ (cal 223 224 PC.d223 rfl) X350

/-! `t128`: the definition forms, the counter stage, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 G152 G344 : Fn)
    (h45 : ms[134]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[148]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[159]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[191]? = some G127) (e127 : G127 [.b []] = .ok [.b []])
    (h152 : ms[208]? = some G152) (e152 : G152 [.b []] = .ok [.b []])
    (h344 : ms[224]? = some G344) (e344 : G344 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d225 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d225]
  simp [PC.b225, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, h152, e152, h344, e344, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 225 PC.d225 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ _ _ (cal 134 225 PC.d134 rfl) X28a (cal 148 225 PC.d148 rfl) X28b (cal 159 225 PC.d159 rfl) X28d
    (cal 191 225 PC.d191 rfl) X28f (cal 208 225 PC.d208 rfl) X28h (cal 224 225 PC.d224 rfl) X344

/-! the operator pass on no tokens: `t96` (push-free) finds no operator form, so `t97` returns its input -/
theorem X96 : F [] 170 PC.d170 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_170 [] _ (by decide) (good 170 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 170 (by decide) (by decide) _)
  have e : C.t96 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g97 (ms : List Fn) (G96 : Fn) (h96 : ms[170]? = some G96) (e96 : G96 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d171 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d171]
  simp [PC.b171, ev, evL, NanoMain.val, prim, setSlots, h96, e96, bind, Except.bind, pure, Except.pure]
theorem X97 : F [] 171 PC.d171 [.b []] = .ok [.b []] := g97 _ _ (cal 170 171 PC.d170 rfl) X96

/-! the names with dots and the projections on no tokens: the scan `t351` (push-free) finds none, so `t352` returns its input -/
theorem X351 : F [] 266 PC.d266 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_266 [] _ (by decide) (good 266 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 266 (by decide) (by decide) _)
  have e : C.t351 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g352 (ms : List Fn) (G : Fn) (h : ms[266]? = some G) (e : G [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d267 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d267]
  simp [PC.b267, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X352 : F [] 267 PC.d267 [.b []] = .ok [.b []] := g352 _ _ (cal 266 267 PC.d266 rfl) X351

/-! the list stage on no tokens: the scan `t279` (push-free) finds no `::`, so `t309` returns its input -/
theorem X279 : F [] 268 PC.d268 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_268 [] _ (by decide) (good 268 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 268 (by decide) (by decide) _)
  have e : C.t279 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g309 (ms : List Fn) (G : Fn) (h : ms[268]? = some G) (e : G [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d293 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d293]
  simp [PC.b293, ev, evL, NanoMain.val, prim, setSlots, h, e, bind, Except.bind, pure, Except.pure]
theorem X309 : F [] 293 PC.d293 [.b []] = .ok [.b []] := g309 _ _ (cal 268 293 PC.d268 rfl) X279

/-! the building stage on no tokens: `t402` (no `::`, no `++`; push-free) and `t423` (no bare rest; its loop stops at once) give 0, so `t430` returns its input -/
theorem X402 : F [] 296 PC.d296 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0] := by
  have h := exact (ok_296 [] _ (by decide) (good 296 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 296 (by decide) (by decide) _)
  have e : C.t402 16777216 [] 0 0 = 0 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem X423 : F [] 324 PC.d324 [.w 16777216, .b [], .w 0] = .ok [.w 0] := by
  simp only [F, defMean, PC.d324]
  simp [PC.z324, PC.s324, ev, evL, NanoMain.val, prim, setSlots, loopRun_big, List.replicate, bind, Except.bind, pure, Except.pure]
theorem g430 (ms : List Fn) (G H : Fn) (h : ms[296]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0])
    (h' : ms[324]? = some H) (e' : H [.w 16777216, .b [], .w 0] = .ok [.w 0]) : defMean [] κC ms PC.d331 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d331]
  simp [PC.b331, ev, evL, NanoMain.val, prim, h, e, h', e', bind, Except.bind, pure, Except.pure]
theorem X430 : F [] 331 PC.d331 [.b []] = .ok [.b []] := g430 _ _ _ (cal 296 331 PC.d296 rfl) X402 (cal 324 331 PC.d324 rfl) X423

/-! `t446`, the pass over elements, on no tokens: `t402` gives 0, so it returns its input -/
theorem g446 (ms : List Fn) (G : Fn) (h : ms[296]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 0]) :
    defMean [] κC ms PC.d340 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d340]
  simp [PC.b340, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X446 : F [] 340 PC.d340 [.b []] = .ok [.b []] := g446 _ _ (cal 296 340 PC.d296 rfl) X402

/-! the small forms on no tokens: the one look `t558` (push-free) gives 1, so `t545` returns its input -/
theorem X558 : F [] 401 PC.d401 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_401 [] _ (by decide) (good 401 (by decide)) 16777216 [] 0 0 0 0 0 0 0 (by decide)) (quiet [] 401 (by decide) (by decide) _)
  have e : C.t558 16777216 [] 0 0 0 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h
theorem g545 (ms : List Fn) (G : Fn) (h : ms[401]? = some G) (e : G [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d402 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d402]
  simp [PC.b402, ev, evL, NanoMain.val, prim, h, e, bind, Except.bind, pure, Except.pure]
theorem X545 : F [] 402 PC.d402 [.b []] = .ok [.b []] := g545 _ _ (cal 401 402 PC.d401 rfl) X558

theorem g28 (ms : List Fn) (G545 G446 G46 G352 G97 G309 G430 G128 : Fn) (h545 : ms[402]? = some G545) (e545 : G545 [.b []] = .ok [.b []]) (h446 : ms[340]? = some G446) (e446 : G446 [.b []] = .ok [.b []]) (h430 : ms[331]? = some G430) (e430 : G430 [.b []] = .ok [.b []]) (h309 : ms[293]? = some G309) (e309 : G309 [.b []] = .ok [.b []]) (h352 : ms[267]? = some G352) (e352 : G352 [.b []] = .ok [.b []]) (h46 : ms[135]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h97 : ms[171]? = some G97) (e97 : G97 [.b []] = .ok [.b []]) (h128 : ms[225]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d403 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d403]
  simp [PC.b403, ev, evL, NanoMain.val, prim, h545, e545, h446, e446, h46, e46, h352, e352, h97, e97, h309, e309, h430, e430, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 403 PC.d403 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ _ _ _ _ _ (cal 402 403 PC.d402 rfl) X545 (cal 340 403 PC.d340 rfl) X446 (cal 331 403 PC.d331 rfl) X430 (cal 293 403 PC.d293 rfl) X309 (cal 267 403 PC.d267 rfl) X352 (cal 135 403 PC.d135 rfl) X27b (cal 171 403 PC.d171 rfl) X97 (cal 225 403 PC.d225 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 409 PC.d409 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_409 [] _ (by decide) (good 409 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 409 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 404 PC.d404 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_404 [] _ (by decide) (good 404 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 404 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[409]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d412 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d412]
  simp [PC.b412, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 412 PC.d412 [.b []] = .ok [.b []] := g28s _ _ (cal 409 412 PC.d409 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[404]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d407 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d407]
  simp [PC.b407, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 407 PC.d407 [.b []] = .ok [.b []] := g28w _ _ (cal 404 407 PC.d404 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 413 PC.d413 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_413 [] _ (by decide) (good 413 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 413 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[403]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[412]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[407]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[413]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d414 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d414]
  simp [PC.b414, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 414 PC.d414 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 403 414 PC.d403 rfl) X28 (cal 412 414 PC.d412 rfl) X28S (cal 407 414 PC.d407 rfl) X28W
    (cal 413 414 PC.d413 rfl) X80

/-! the ascription stage on no tokens: `t133` (push-free) finds no ascribed let, so `t137` returns its input -/
theorem X133 (c : UInt64) (hc : c = 64 ∨ c = 38 ∨ c = 56 ∨ c = 50) : F [] 417 PC.d417 [.w 16777216, .b [], .w 0, .w c] = .ok [.w 1] := by
  have h := exact (ok_417 [] _ (by decide) (good 417 (by decide)) 16777216 [] 0 c (by decide)) (quiet [] 417 (by decide) (by decide) _)
  have e : C.t133 16777216 [] 0 c = 1 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  simpa [enc, Enc.enc, e, F] using h
theorem g137 (ms : List Fn) (G133 : Fn) (h133 : ms[417]? = some G133) (e1 : G133 [.w 16777216, .b [], .w 0, .w 64] = .ok [.w 1]) (e2 : G133 [.w 16777216, .b [], .w 0, .w 38] = .ok [.w 1]) (e3 : G133 [.w 16777216, .b [], .w 0, .w 56] = .ok [.w 1])
    (e4 : G133 [.w 16777216, .b [], .w 0, .w 50] = .ok [.w 1]) :
    defMean [] κC ms PC.d421 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d421]
  simp [PC.b421, ev, evL, NanoMain.val, prim, binop, setSlots, h133, e1, e2, e3, e4, bind, Except.bind, pure, Except.pure]
theorem X137 : F [] 421 PC.d421 [.b []] = .ok [.b []] := g137 _ _ (cal 417 421 PC.d417 rfl) (X133 _ (.inl rfl)) (X133 _ (.inr (.inl rfl))) (X133 _ (.inr (.inr (.inl rfl)))) (X133 _ (.inr (.inr (.inr rfl))))

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t137 (t92 (t138 t))` returns -/
theorem X27j : F [] 97 PC.d97 [.b []] = .ok [.w 1] := by
  have h := exact (ok_97 [] _ (by decide) (good 97 (by decide)) []) (quiet [] 97 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the propositional spellings on no tokens: `t138` (push-free) returns its input -/
theorem X138 : F [] 424 PC.d424 [.w 16777216, .b [], .w 0, .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_424 [] _ (by decide) (good 424 (by decide)) 16777216 [] 0 0 0 (by decide)) (quiet [] 424 (by decide) (by decide) _)
  have e : C.t138 16777216 [] 0 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the types on no tokens: `t254` (push-free) finds nothing for it, so `t255` returns its input -/
theorem X254 : F [] 533 PC.d533 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_533 [] _ (by decide) (good 533 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 533 (by decide) (by decide) _)
  have e : C.t254 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g255 (ms : List Fn) (G254 : Fn) (h254 : ms[533]? = some G254) (e254 : G254 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d538 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d538]
  simp [PC.b538, ev, evL, NanoMain.val, prim, h254, e254, bind, Except.bind, pure, Except.pure]
theorem X255 : F [] 538 PC.d538 [.b []] = .ok [.b []] := g255 _ _ (cal 533 538 PC.d533 rfl) X254

/-! the first word on no tokens: `t392` (push-free) says that 0 begins no declaration, so `t10` returns the empty Buf at once -/
theorem X392 : F [] 241 PC.d241 [.w 0] = .ok [.w 0] := by
  have h := exact (ok_241 [] _ (by decide) (good 241 (by decide)) 0) (quiet [] 241 (by decide) (by decide) _)
  have e : C.t392 0 = 0 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! where the first word stands: `i14` (push-free) finds no scope line and says 1, the place behind it -/
theorem X28i : F [] 434 PC.d434 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_434 [] _ (by decide) (good 434 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 434 (by decide) (by decide) _)
  have e : C.i14 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28n (ms : List Fn) (G392 G14 : Fn) (h392 : ms[241]? = some G392) (e392 : G392 [.w 0] = .ok [.w 0]) (h14 : ms[434]? = some G14) (e14 : G14 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d539 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d539]
  simp [PC.b539, ev, evL, NanoMain.val, prim, binop, h392, e392, h14, e14, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 539 PC.d539 [.b []] = .ok [.b []] := g28n _ _ _ (cal 241 539 PC.d241 rfl) X392 (cal 434 539 PC.d434 rfl) X28i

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

theorem X15 : F [] 540 PC.d540 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 74⟩ PC.z540 e) (fs := fun e => ev ⟨[], κC, Pre [] 74⟩ PC.s540 e)
    (fun w l => by simp [PC.z540, ev]) (fun w l hl => by
      simp [PC.s540, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z540) (s := PC.s540) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[540]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d556 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d556]
  simp [PC.b556, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 556 PC.d556 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 540 556 PC.d540 rfl) X15

theorem X38 (h : List UInt64) : F [] 563 PC.d563 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d563, ev]
  simp [loopRun_big, PC.z563, PC.s563, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

/-! the ownership stage on the empty AST: the tag test calls `k0` (def 1, the constant 0) and fails -/
theorem XK0 : F [] 1 PC.d1 [] = .ok [.w 0] := by
  simp [F, defMean, PC.d1, PC.b1, ev, NanoMain.val, bind, Except.bind, pure, Except.pure]
theorem g160 (ms : List Fn) (K : Fn) (hk : ms[1]? = some K) (ek : K [] = .ok [.w 0]) :
    defMean [] κC ms PC.d767 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d767]
  simp [PC.b767, ev, evL, NanoMain.val, prim, setSlots, hk, ek, bind, Except.bind, pure, Except.pure]
theorem X160 : F [] 767 PC.d767 [.b []] = .ok [.b []] := g160 _ _ (cal 1 767 PC.d1 rfl) XK0

theorem X231 (u : UInt64) : F [] 866 PC.d866 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d866]
  simp [PC.b866, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[790]? = some G181) (h231 : ms[866]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d867 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d867]
  simp [PC.b867, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 867 PC.d867 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 790 867 PC.d790 rfl) (cal 866 867 PC.d866 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 541 PC.d541 [] = .ok [.w C.d1] :=
  exact (ok_541 [] _ (by decide) (good 541 (by decide))) (quiet [] 541 (by decide) (by decide) _)
theorem X26 : F [] 551 PC.d551 [] = .ok [.w C.d11] :=
  exact (ok_551 [] _ (by decide) (good 551 (by decide))) (quiet [] 551 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 584 PC.d584 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_584 [] _ (by decide) (good 584 (by decide)) h c a b) (quiet [] 584 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 637 PC.d637 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_637 [] _ (by decide) (good 637 (by decide)) h a b) (quiet [] 637 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[637]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d667 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b667) rfl rfl (by decide) rfl ?_
  show ev _ PC.b667 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b667
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[541]? = some G16)
    (h117 : ms[667]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d668 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z668) (s := PC.s668) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z668, PC.s668, PC.d668, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[551]? = some G26) (h31 : ms[556]? = some G31) (h38 : ms[563]? = some G38) (h56 : ms[584]? = some G56)
    (h118 : ms[668]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d670 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b670) rfl rfl (by decide) rfl ?_
  simp [PC.b670, PC.d670, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 667 PC.d667 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 637 667 PC.d637 rfl) X95 h a b

theorem X118 : F [] 668 PC.d668 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 541 668 PC.d541 rfl) (cal 667 668 PC.d667 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 670 PC.d670 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 551 670 PC.d551 rfl) (cal 556 670 PC.d556 rfl) (cal 563 670 PC.d563 rfl)
    (cal 584 670 PC.d584 rfl) (cal 668 670 PC.d668 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[670]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d672 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b672) rfl rfl (by decide) rfl ?_
  simp [PC.b672, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 672 PC.d672 [.b []] = .ok [.b []] := g122 _ _ (cal 670 672 PC.d670 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails; `u10`: the empty Buf back) -/
theorem X338 : F [] 901 PC.d901 [.b []] = .ok [.w 0] := by
  simp only [F, defMean, PC.d901]
  simp [PC.b901, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[901]? = some G338) (e338 : G338 [.b []] = .ok [.w 0]) :
    defMean [] κC ms PC.d902 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d902]
  simp [PC.b902, ev, evL, NanoMain.val, prim, setSlots, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 902 PC.d902 [.b []] = .ok [.b []] := g339 _ _ (cal 901 902 PC.d901 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 84 PC.d84 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z84) (s := PC.s84) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z84, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[84]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d85 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d85]
  simp [PC.b85, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 85 PC.d85 [] = .ok [.b [1]] := g49a _ _ (cal 84 85 PC.d84 rfl) X48

/-! no lone carriage return in no input (`l40` at fuel 0) -/
theorem X49b : F [] 86 PC.d86 [.w 0, .w 0] = .ok [.w 1] := by
  refine defMean_loop_ok (z := PC.z86) (s := PC.s86) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z86, ev, NanoMain.val]

theorem g49 (ms : List Fn) (G49a G49b : Fn) (h49a : ms[85]? = some G49a) (e49a : G49a [] = .ok [.b [1]])
    (h49b : ms[86]? = some G49b) (e49b : G49b [.w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d87 [] = .ok [.w 1] := by
  simp only [defMean, PC.d87]
  simp [PC.b87, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, h49b, e49b, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 87 PC.d87 [] = .ok [.w 1] := g49 _ _ _ (cal 85 87 PC.d85 rfl) X49a (cal 86 87 PC.d86 rfl) X49b

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[87]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[89]? = some G14) (h28 : ms[539]? = some G28)
    (h122 : ms[672]? = some G122)
    (h160 : ms[767]? = some G160) (h232 : ms[867]? = some G232) (h339 : ms[902]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d903 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b903) rfl rfl (by decide) rfl ?_
  simp [PC.b903, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 903 PC.d903 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 87 903 PC.d87 rfl) X49 (cal 89 903 PC.d89 rfl) (cal 539 903 PC.d539 rfl) (cal 672 903 PC.d672 rfl) (cal 767 903 PC.d767 rfl)
    (cal 867 903 PC.d867 rfl) (cal 902 903 PC.d902 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 904 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 903 PC.d903) := by
  have h := cal 903 904 PC.d903 rfl
  have hn := pre_length [] 904 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
