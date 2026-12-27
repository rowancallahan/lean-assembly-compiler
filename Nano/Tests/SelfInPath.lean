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
theorem X8 (p : UInt64) : F [] 8 PC.d8 [.w p] = .ok [.w (C.s4 [] p)] :=
  exact (ok_8 [] _ (by decide) (good 8 (by decide)) p) (quiet [] 8 (by decide) (by decide) _)
theorem X181 : F [] 338 PC.d338 [] = .ok [.w C.g_999] :=
  exact (ok_338 [] _ (by decide) (good 338 (by decide))) (quiet [] 338 (by decide) (by decide) _)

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
theorem g13 (ms : List Fn) (G8 G44 : Fn) (h8 : ms[8]? = some G8) (e8 : G8 [.w 0] = .ok [.w 91])
    (h44 : ms[45]? = some G44) (e44 : G44 [.b [0], .w 0, .w 0] = .ok [.w 0]) :
    defMean [] κC ms PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] := by
  simp only [defMean, PC.d46, ev]
  simp [loopRun_big, PC.z46, PC.s46, ev, evL, NanoMain.val, prim, binop, setSlots, h8, e8, h44, e44, bind, Except.bind, pure,
    Except.pure]
theorem X13 : F [] 46 PC.d46 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []] :=
  g13 _ _ _ (cal 8 46 PC.d8 rfl) (by rw [X8]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))
    (cal 45 46 PC.d45 rfl) (by rw [X44]; exact congrArg (fun x => Except.ok [W.w x]) (by decide))

theorem g14a (ms : List Fn) (G13 : Fn) (h13 : ms[46]? = some G13)
    (e13 : G13 [.w 16777216, .w 0, .b [], .b [0], .w 0] = .ok [.b []]) : defMean [] κC ms PC.d47 [] = .ok [.b []] := by
  simp only [defMean, PC.d47]
  simp [PC.b47, ev, evL, NanoMain.val, prim, push, κC, h13, e13, bind, Except.bind, pure, Except.pure]
theorem X14a : F [] 47 PC.d47 [] = .ok [.b []] := g14a _ _ (cal 46 47 PC.d46 rfl) X13

/-! no tokens are balanced (`l27`, push-free), so the lexer `s10` returns the raw lexer's words -/
theorem X14b : F [] 72 PC.d72 [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_72 [] _ (by decide) (good 72 (by decide)) 16777216 [] 0 0 0 0 (by decide)) (quiet [] 72 (by decide) (by decide) _)
  have e : C.l27 16777216 [] 0 0 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g14 (ms : List Fn) (G14a G14b : Fn) (h14a : ms[47]? = some G14a) (e14a : G14a [] = .ok [.b []])
    (h14b : ms[72]? = some G14b) (e14b : G14b [.w 16777216, .b [], .w 0, .w 0, .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d73 [] = .ok [.b []] := by
  simp only [defMean, PC.d73]
  simp [PC.b73, ev, evL, NanoMain.val, prim, setSlots, h14a, e14a, h14b, e14b, bind, Except.bind, pure, Except.pure]
theorem X14 : F [] 73 PC.d73 [] = .ok [.b []] := g14 _ _ _ (cal 47 73 PC.d47 rfl) X14a (cal 72 73 PC.d72 rfl) X14b

/-! the match desugaring on no tokens: `t11` (push-free) finds no `match`, so `t10` returns its input -/
theorem X27 : F [] 106 PC.d106 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_106 [] _ (by decide) (good 106 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 106 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t50` hands its input to `t128` -/
theorem X27b : F [] 110 PC.d110 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_110 [] _ (by decide) (good 110 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 110 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 108 PC.d108 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_108 [] _ (by decide) (good 108 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 108 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[106]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[108]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d109 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d109]
  simp [PC.b109, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 109 PC.d109 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 106 109 PC.d106 rfl) X27 (cal 108 109 PC.d108 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 122 PC.d122 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_122 [] _ (by decide) (good 122 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 122 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[122]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d123 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d123]
  simp [PC.b123, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 123 PC.d123 [.b []] = .ok [.b []] := g28b _ _ (cal 122 123 PC.d122 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 127 PC.d127 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_127 [] _ (by decide) (good 127 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 127 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[127]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d134 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d134]
  simp [PC.b134, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 134 PC.d134 [.b []] = .ok [.b []] := g28d _ _ (cal 127 134 PC.d127 rfl) X28c

/-! the definition forms on no tokens: `t123` (push-free) finds nothing to rewrite, so `t127` returns its input -/
theorem X28e : F [] 150 PC.d150 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1] := by
  have h := exact (ok_150 [] _ (by decide) (good 150 (by decide)) 16777216 [] 0 0 1 (by decide)) (quiet [] 150 (by decide) (by decide) _)
  have e : C.t123 16777216 [] 0 0 1 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28f (ms : List Fn) (G123 : Fn) (h123 : ms[150]? = some G123)
    (e123 : G123 [.w 16777216, .b [], .w 0, .w 0, .w 1] = .ok [.w 1]) : defMean [] κC ms PC.d153 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d153]
  simp [PC.b153, ev, evL, NanoMain.val, prim, setSlots, h123, e123, bind, Except.bind, pure, Except.pure]
theorem X28f : F [] 153 PC.d153 [.b []] = .ok [.b []] := g28f _ _ (cal 150 153 PC.d150 rfl) X28e

/-! `t128`: the definition forms, the pipeline pass, the condition stage, the match desugaring -/
theorem g28g (ms : List Fn) (G45 G30 G41 G127 : Fn)
    (h45 : ms[109]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[123]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[134]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) (h127 : ms[153]? = some G127) (e127 : G127 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d154 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d154]
  simp [PC.b154, ev, evL, NanoMain.val, h45, e45, h30, e30, h41, e41, h127, e127, bind, Except.bind, pure, Except.pure]
theorem X28g : F [] 154 PC.d154 [.b []] = .ok [.b []] :=
  g28g _ _ _ _ _ (cal 109 154 PC.d109 rfl) X28a (cal 123 154 PC.d123 rfl) X28b (cal 134 154 PC.d134 rfl) X28d
    (cal 153 154 PC.d153 rfl) X28f

theorem g28 (ms : List Fn) (G46 G128 : Fn) (h46 : ms[110]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h128 : ms[154]? = some G128) (e128 : G128 [.b []] = .ok [.b []]) : defMean [] κC ms PC.d155 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d155]
  simp [PC.b155, ev, evL, NanoMain.val, prim, h46, e46, h128, e128, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 155 PC.d155 [.b []] = .ok [.b []] :=
  g28 _ _ _ (cal 110 155 PC.d110 rfl) X27b (cal 154 155 PC.d154 rfl) X28g

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 160 PC.d160 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_160 [] _ (by decide) (good 160 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 160 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 156 PC.d156 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_156 [] _ (by decide) (good 156 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 156 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[160]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d163 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d163]
  simp [PC.b163, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 163 PC.d163 [.b []] = .ok [.b []] := g28s _ _ (cal 160 163 PC.d160 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[156]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d159 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d159]
  simp [PC.b159, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 159 PC.d159 [.b []] = .ok [.b []] := g28w _ _ (cal 156 159 PC.d156 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 164 PC.d164 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_164 [] _ (by decide) (good 164 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 164 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[155]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[163]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[159]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[164]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d165 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d165]
  simp [PC.b165, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 165 PC.d165 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 155 165 PC.d155 rfl) X28 (cal 163 165 PC.d163 rfl) X28S (cal 159 165 PC.d159 rfl) X28W
    (cal 164 165 PC.d164 rfl) X80

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t92` returns -/
theorem X27j : F [] 81 PC.d81 [.b []] = .ok [.w 1] := by
  have h := exact (ok_81 [] _ (by decide) (good 81 (by decide)) []) (quiet [] 81 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28n (ms : List Fn) (G70 G10 : Fn) (h70 : ms[165]? = some G70) (e70 : G70 [.b []] = .ok [.b []])
    (h10 : ms[81]? = some G10) (e10 : G10 [.b []] = .ok [.w 1]) :
    defMean [] κC ms PC.d166 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d166]
  simp [PC.b166, ev, evL, NanoMain.val, prim, setSlots, h70, e70, h10, e10, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 166 PC.d166 [.b []] = .ok [.b []] :=
  g28n _ _ _ (cal 165 166 PC.d165 rfl) X28T (cal 81 166 PC.d81 rfl) X27j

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

theorem X15 : F [] 167 PC.d167 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 63⟩ PC.z167 e) (fs := fun e => ev ⟨[], κC, Pre [] 63⟩ PC.s167 e)
    (fun w l => by simp [PC.z167, ev]) (fun w l hl => by
      simp [PC.s167, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z167) (s := PC.s167) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[167]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d183 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d183]
  simp [PC.b183, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 183 PC.d183 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 167 183 PC.d167 rfl) X15

theorem X38 (h : List UInt64) : F [] 190 PC.d190 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d190, ev]
  simp [loopRun_big, PC.z190, PC.s190, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X160 : F [] 317 PC.d317 [.b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d317]
  simp [PC.b317, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X231 (u : UInt64) : F [] 401 PC.d401 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d401]
  simp [PC.b401, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[338]? = some G181) (h231 : ms[401]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d402 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d402]
  simp [PC.b402, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 402 PC.d402 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 338 402 PC.d338 rfl) (cal 401 402 PC.d401 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 168 PC.d168 [] = .ok [.w C.d1] :=
  exact (ok_168 [] _ (by decide) (good 168 (by decide))) (quiet [] 168 (by decide) (by decide) _)
theorem X26 : F [] 178 PC.d178 [] = .ok [.w C.d11] :=
  exact (ok_178 [] _ (by decide) (good 178 (by decide))) (quiet [] 178 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 208 PC.d208 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_208 [] _ (by decide) (good 208 (by decide)) h c a b) (quiet [] 208 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 249 PC.d249 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_249 [] _ (by decide) (good 249 (by decide)) h a b) (quiet [] 249 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[249]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d271 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b271) rfl rfl (by decide) rfl ?_
  show ev _ PC.b271 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b271
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[168]? = some G16)
    (h117 : ms[271]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d272 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z272) (s := PC.s272) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z272, PC.s272, PC.d272, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[178]? = some G26) (h31 : ms[183]? = some G31) (h38 : ms[190]? = some G38) (h56 : ms[208]? = some G56)
    (h118 : ms[272]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d274 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b274) rfl rfl (by decide) rfl ?_
  simp [PC.b274, PC.d274, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 271 PC.d271 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 249 271 PC.d249 rfl) X95 h a b

theorem X118 : F [] 272 PC.d272 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 168 272 PC.d168 rfl) (cal 271 272 PC.d271 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 274 PC.d274 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 178 274 PC.d178 rfl) (cal 183 274 PC.d183 rfl) (cal 190 274 PC.d190 rfl)
    (cal 208 274 PC.d208 rfl) (cal 272 274 PC.d272 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[274]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d276 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b276) rfl rfl (by decide) rfl ?_
  simp [PC.b276, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 276 PC.d276 [.b []] = .ok [.b []] := g122 _ _ (cal 274 276 PC.d274 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails; `u10`: the empty Buf back) -/
theorem X338 : F [] 499 PC.d499 [.b []] = .ok [.w 0] := by
  simp only [F, defMean, PC.d499]
  simp [PC.b499, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[499]? = some G338) (e338 : G338 [.b []] = .ok [.w 0]) :
    defMean [] κC ms PC.d500 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d500]
  simp [PC.b500, ev, evL, NanoMain.val, prim, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 500 PC.d500 [.b []] = .ok [.b []] := g339 _ _ (cal 499 500 PC.d499 rfl) X338

/-! the layout check on no input (`l9` at fuel 0 pushes the ok slot of its state; `l28`'s state has ok = 1; `l10`
reads that last word) -/
theorem X48 (h : List UInt64) : F [] 69 PC.d69 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]] := by
  refine defMean_loop_ok (z := PC.z69) (s := PC.s69) rfl rfl (by decide) rfl ?_
  simp [loopRun, PC.z69, ev, evL, NanoMain.val, prim, push, κC, bind, Except.bind, pure, Except.pure]

theorem g49a (ms : List Fn) (G48 : Fn) (h48 : ms[69]? = some G48)
    (e48 : ∀ h : List UInt64, G48 [.w 0, .b [], .w 0, .b h] = .ok [.b [h[7]?.getD 0]]) :
    defMean [] κC ms PC.d70 [] = .ok [.b [1]] := by
  simp only [defMean, PC.d70]
  simp [PC.b70, ev, evL, NanoMain.val, prim, push, κC, h48, e48, bind, Except.bind, pure, Except.pure]
theorem X49a : F [] 70 PC.d70 [] = .ok [.b [1]] := g49a _ _ (cal 69 70 PC.d69 rfl) X48

theorem g49 (ms : List Fn) (G49a : Fn) (h49a : ms[70]? = some G49a) (e49a : G49a [] = .ok [.b [1]]) :
    defMean [] κC ms PC.d71 [] = .ok [.w 1] := by
  simp only [defMean, PC.d71]
  simp [PC.b71, ev, evL, NanoMain.val, prim, binop, setSlots, h49a, e49a, bind, Except.bind, pure, Except.pure]
theorem X49 : F [] 71 PC.d71 [] = .ok [.w 1] := g49 _ _ (cal 70 71 PC.d70 rfl) X49a

theorem g233 (ms : List Fn) (G49 G14 G28 G122 G160 G232 G339 : Fn) (h49 : ms[71]? = some G49) (e49 : G49 [] = .ok [.w 1])
    (h14 : ms[73]? = some G14) (h28 : ms[166]? = some G28)
    (h122 : ms[276]? = some G122)
    (h160 : ms[317]? = some G160) (h232 : ms[402]? = some G232) (h339 : ms[500]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d501 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b501) rfl rfl (by decide) rfl ?_
  simp [PC.b501, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 501 PC.d501 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 71 501 PC.d71 rfl) X49 (cal 73 501 PC.d73 rfl) (cal 166 501 PC.d166 rfl) (cal 276 501 PC.d276 rfl) (cal 317 501 PC.d317 rfl)
    (cal 402 501 PC.d402 rfl) (cal 500 501 PC.d500 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 502 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 501 PC.d501) := by
  have h := cal 501 502 PC.d501 rfl
  have hn := pre_length [] 502 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
