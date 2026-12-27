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
theorem X8 (p : UInt64) : F [] 9 PC.d9 [.w p] = .ok [.w (C.s4 [] p)] :=
  exact (ok_9 [] _ (by decide) (good 9 (by decide)) p) (quiet [] 9 (by decide) (by decide) _)
theorem X181 : F [] 358 PC.d358 [] = .ok [.w C.g_999] :=
  exact (ok_358 [] _ (by decide) (good 358 (by decide))) (quiet [] 358 (by decide) (by decide) _)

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
theorem g13 (ms : List Fn) (G8 G44 : Fn) (h8 : ms[9]? = some G8) (e8 : G8 [.w 0] = .ok [.w 91])
    (h44 : ms[45]? = some G44) (e44 : G44 [.b [0], .w 0, .w 0] = .ok [.w 0]) :
    defMean [] κC ms PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] := by
  simp only [defMean, PC.d46, ev]
  simp [loopRun_big, PC.z46, PC.s46, ev, evL, NanoMain.val, prim, binop, setSlots, h8, e8, h44, e44, bind, Except.bind, pure,
    Except.pure]
theorem X13 : F [] 46 PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] :=
  g13 _ _ _ (cal 9 46 PC.d9 rfl) (by rw [X8]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))
    (cal 45 46 PC.d45 rfl) (by rw [X44]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))

theorem g14a (ms : List Fn) (G13 : Fn) (h13 : ms[46]? = some G13)
    (e13 : G13 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []]) : defMean [] κC ms PC.d47 [] = .ok [.b []] := by
  simp only [defMean, PC.d47]
  simp [PC.b47, ev, evL, NanoMain.val, prim, push, κC, h13, e13, bind, Except.bind, pure, Except.pure]
theorem X14a : F [] 47 PC.d47 [] = .ok [.b []] := g14a _ _ (cal 46 47 PC.d46 rfl) X13

/-! no tokens are balanced (`l27`, push-free), so the lexer `s10` returns the raw lexer's words -/
theorem X14b : F [] 73 PC.d73 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_73 [] _ (by decide) (good 73 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 73 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[47]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[73]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d74 [] = .ok [.b []] := by
  simp only [defMean, PC.d74]
  simp [PC.b74, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 74 PC.d74 [] = .ok [.b []] := g14 _ _ _ (cal 47 74 PC.d47 rfl) X14a (cal 73 74 PC.d73 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 107 PC.d107 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_107 [] _ (by decide) (good 107 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 107 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t97` and `t128` -/
theorem X27b : F [] 111 PC.d111 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_111 [] _ (by decide) (good 111 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 111 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 109 PC.d109 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_109 [] _ (by decide) (good 109 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 109 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[107]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[109]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d110 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d110]
  simp [PC.b110, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 110 PC.d110 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 107 110 PC.d107 rfl) X27 (cal 109 110 PC.d109 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 123 PC.d123 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_123 [] _ (by decide) (good 123 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 123 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[123]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d124 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d124]
  simp [PC.b124, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 124 PC.d124 [.b []] = .ok [.b []] := g28b _ _ (cal 123 124 PC.d123 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 128 PC.d128 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_128 [] _ (by decide) (good 128 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 128 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[128]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d135 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d135]
  simp [PC.b135, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 135 PC.d135 [.b []] = .ok [.b []] := g28d _ _ (cal 128 135 PC.d128 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 163 PC.d163 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_163 [] _ (by decide) (good 163 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 163 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[163]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d166 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d166]
  simp [PC.b166, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 166 PC.d166 [.b []] = .ok [.b []] := g28f _ _ (cal 163 166 PC.d163 rfl) X28e

/-! `t128`: the definition forms, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 : Fn)
    (h45 : ms[110]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[124]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[135]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[166]? = some G127) (e127 : G127 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d167 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d167]
  simp [PC.b167, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 167 PC.d167 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ (cal 110 167 PC.d110 rfl) X28a (cal 124 167 PC.d124 rfl) X28b (cal 135 167 PC.d135 rfl) X28d
    (cal 166 167 PC.d166 rfl) X28f

/-! the operator pass on no tokens: `t96` (push-free) finds no operator form, so `t97` returns its input -/
theorem X96 : F [] 146 PC.d146 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_146 [] _ (by decide) (good 146 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 146 (by decide) (by decide) _)
  have e : C.t96 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g97 (ms : List Fn) (G96 : Fn) (h96 : ms[146]? = some G96) (e96 : G96 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d147 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d147]
  simp [PC.b147, ev, evL, NanoMain.val, prim, setSlots, h96, e96, bind, Except.bind, pure, Except.pure]
theorem X97 : F [] 147 PC.d147 [.b []] = .ok [.b []] := g97 _ _ (cal 146 147 PC.d146 rfl) X96

theorem g28 (ms : List Fn) (G46 G97 G128 : Fn) (h46 : ms[111]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h97 : ms[147]? = some G97) (e97 : G97 [.b []] = .ok [.b []]) (h128 : ms[167]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d168 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d168]
  simp [PC.b168, ev, evL, NanoMain.val, prim, h46, e46, h97, e97, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 168 PC.d168 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ (cal 111 168 PC.d111 rfl) X27b (cal 147 168 PC.d147 rfl) X97 (cal 167 168 PC.d167 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 173 PC.d173 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_173 [] _ (by decide) (good 173 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 173 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 169 PC.d169 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_169 [] _ (by decide) (good 169 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 169 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[173]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d176 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d176]
  simp [PC.b176, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 176 PC.d176 [.b []] = .ok [.b []] := g28s _ _ (cal 173 176 PC.d173 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[169]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d172 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d172]
  simp [PC.b172, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 172 PC.d172 [.b []] = .ok [.b []] := g28w _ _ (cal 169 172 PC.d169 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 177 PC.d177 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_177 [] _ (by decide) (good 177 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 177 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[168]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[176]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[172]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[177]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d178 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d178]
  simp [PC.b178, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 178 PC.d178 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 168 178 PC.d168 rfl) X28 (cal 176 178 PC.d176 rfl) X28S (cal 172 178 PC.d172 rfl) X28W
    (cal 177 178 PC.d177 rfl) X80

/-! the ascription stage on no tokens: `t133` (push-free) finds no ascribed let, so `t137` returns its input -/
theorem X133 : F [] 180 PC.d180 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_180 [] _ (by decide) (good 180 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 180 (by decide) (by decide) _)
  have e : C.t133 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g137 (ms : List Fn) (G133 : Fn) (h133 : ms[180]? = some G133) (e133 : G133 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d184 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d184]
  simp [PC.b184, ev, evL, NanoMain.val, h133, e133, bind, Except.bind, pure, Except.pure]
theorem X137 : F [] 184 PC.d184 [.b []] = .ok [.b []] := g137 _ _ (cal 180 184 PC.d180 rfl) X133

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t137 (t92 t)` returns -/
theorem X27j : F [] 82 PC.d82 [.b []] = .ok [.w 1] := by
  have h := exact (ok_82 [] _ (by decide) (good 82 (by decide)) []) (quiet [] 82 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28n (ms : List Fn) (G70 G137 G10 : Fn) (h70 : ms[178]? = some G70) (e70 : G70 [.b []] = .ok [.b []])
    (h137 : ms[184]? = some G137) (e137 : G137 [.b []] = .ok [.b []])
    (h10 : ms[82]? = some G10) (e10 : G10 [.b []] = .ok [.w 1]) :
    defMean [] κC ms PC.d185 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d185]
  simp [PC.b185, ev, evL, NanoMain.val, prim, setSlots, h70, e70, h137, e137, h10, e10, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 185 PC.d185 [.b []] = .ok [.b []] :=
  g28n _ _ _ _ (cal 178 185 PC.d178 rfl) X28T (cal 184 185 PC.d184 rfl) X137 (cal 82 185 PC.d82 rfl) X27j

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

theorem X15 : F [] 186 PC.d186 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 64⟩ PC.z186 e) (fs := fun e => ev ⟨[], κC, Pre [] 64⟩ PC.s186 e)
    (fun w l => by simp [PC.z186, ev]) (fun w l hl => by
      simp [PC.s186, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z186) (s := PC.s186) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[186]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d202 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d202]
  simp [PC.b202, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 202 PC.d202 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 186 202 PC.d186 rfl) X15

theorem X38 (h : List UInt64) : F [] 209 PC.d209 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d209, ev]
  simp [loopRun_big, PC.z209, PC.s209, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X160 : F [] 337 PC.d337 [.b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d337]
  simp [PC.b337, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X231 (u : UInt64) : F [] 422 PC.d422 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d422]
  simp [PC.b422, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[358]? = some G181) (h231 : ms[422]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d423 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d423]
  simp [PC.b423, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 423 PC.d423 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 358 423 PC.d358 rfl) (cal 422 423 PC.d422 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 187 PC.d187 [] = .ok [.w C.d1] :=
  exact (ok_187 [] _ (by decide) (good 187 (by decide))) (quiet [] 187 (by decide) (by decide) _)
theorem X26 : F [] 197 PC.d197 [] = .ok [.w C.d11] :=
  exact (ok_197 [] _ (by decide) (good 197 (by decide))) (quiet [] 197 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 227 PC.d227 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_227 [] _ (by decide) (good 227 (by decide)) h c a b) (quiet [] 227 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 268 PC.d268 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_268 [] _ (by decide) (good 268 (by decide)) h a b) (quiet [] 268 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[268]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d291 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b291) rfl rfl (by decide) rfl ?_
  show ev _ PC.b291 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b291
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[187]? = some G16)
    (h117 : ms[291]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d292 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z292) (s := PC.s292) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z292, PC.s292, PC.d292, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[197]? = some G26) (h31 : ms[202]? = some G31) (h38 : ms[209]? = some G38) (h56 : ms[227]? = some G56)
    (h118 : ms[292]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d294 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b294) rfl rfl (by decide) rfl ?_
  simp [PC.b294, PC.d294, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 291 PC.d291 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 268 291 PC.d268 rfl) X95 h a b

theorem X118 : F [] 292 PC.d292 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 187 292 PC.d187 rfl) (cal 291 292 PC.d291 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 294 PC.d294 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 197 294 PC.d197 rfl) (cal 202 294 PC.d202 rfl) (cal 209 294 PC.d209 rfl)
    (cal 227 294 PC.d227 rfl) (cal 292 294 PC.d292 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[294]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d296 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b296) rfl rfl (by decide) rfl ?_
  simp [PC.b296, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 296 PC.d296 [.b []] = .ok [.b []] := g122 _ _ (cal 294 296 PC.d294 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails, no Nat slots; `u10`: the empty Buf back) -/
theorem X338 : F [] 455 PC.d455 [.b []] = .ok [.w 0, .b []] := by
  simp only [F, defMean, PC.d455]
  simp [PC.b455, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[455]? = some G338) (e338 : G338 [.b []] = .ok [.w 0, .b []]) :
    defMean [] κC ms PC.d456 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d456]
  simp [PC.b456, ev, evL, NanoMain.val, prim, setSlots, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 456 PC.d456 [.b []] = .ok [.b []] := g339 _ _ (cal 455 456 PC.d455 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 70 PC.d70 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z70) (s := PC.s70) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z70, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[70]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d71 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d71]
  simp [PC.b71, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 71 PC.d71 [] = .ok [.b [1]] := g49a _ _ (cal 70 71 PC.d70 rfl) X48

theorem g49 (ms : List Fn) (G49a : Fn) (h49a : ms[71]? = some G49a) (e49a : G49a [] = .ok [.b [1]]) :
    defMean [] κC ms PC.d72 [] = .ok [.w 1] := by
  simp only [defMean, PC.d72]
  simp [PC.b72, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 72 PC.d72 [] = .ok [.w 1] := g49 _ _ (cal 71 72 PC.d71 rfl) X49a

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[72]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[74]? = some G14) (h28 : ms[185]? = some G28)
    (h122 : ms[296]? = some G122)
    (h160 : ms[337]? = some G160) (h232 : ms[423]? = some G232) (h339 : ms[456]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d457 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b457) rfl rfl (by decide) rfl ?_
  simp [PC.b457, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 457 PC.d457 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 72 457 PC.d72 rfl) X49 (cal 74 457 PC.d74 rfl) (cal 185 457 PC.d185 rfl) (cal 296 457 PC.d296 rfl) (cal 337 457 PC.d337 rfl)
    (cal 423 457 PC.d423 rfl) (cal 456 457 PC.d456 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 458 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 457 PC.d457) := by
  have h := cal 457 458 PC.d457 rfl
  have hn := pre_length [] 458 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
