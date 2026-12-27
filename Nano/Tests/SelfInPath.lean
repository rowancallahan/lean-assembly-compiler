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
theorem X181 : F [] 323 PC.d323 [] = .ok [.w C.g_999] :=
  exact (ok_323 [] _ (by decide) (good 323 (by decide))) (quiet [] 323 (by decide) (by decide) _)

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
theorem X27 : F [] 105 PC.d105 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_105 [] _ (by decide) (good 105 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 105 (by decide) (by decide) _)
  have e : C.t11 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! the scope frame on no tokens: `t19` (push-free) finds no marker, so `t10` hands its input to `t20` -/
theorem X27b : F [] 109 PC.d109 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_109 [] _ (by decide) (good 109 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 109 (by decide) (by decide) _)
  have e : C.t19 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

/-! no `let x := []` in no tokens: `t21` (push-free) accepts -/
theorem X27c : F [] 107 PC.d107 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_107 [] _ (by decide) (good 107 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 107 (by decide) (by decide) _)
  have e : C.t21 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28a (ms : List Fn) (G27 G21 : Fn) (h27 : ms[105]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h21 : ms[107]? = some G21) (e21 : G21 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d108 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d108]
  simp [PC.b108, ev, evL, NanoMain.val, prim, h27, e27, h21, e21, bind, Except.bind, pure, Except.pure]
theorem X28a : F [] 108 PC.d108 [.b []] = .ok [.b []] :=
  g28a _ _ _ (cal 105 108 PC.d105 rfl) X27 (cal 107 108 PC.d107 rfl) X27c

/-! the pipeline pass on no tokens: `t40` (push-free) finds no pipeline token, so `t30` returns its input -/
theorem X27d : F [] 121 PC.d121 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_121 [] _ (by decide) (good 121 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 121 (by decide) (by decide) _)
  have e : C.t40 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28b (ms : List Fn) (G40 : Fn) (h40 : ms[121]? = some G40) (e40 : G40 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d122 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d122]
  simp [PC.b122, ev, evL, NanoMain.val, prim, h40, e40, bind, Except.bind, pure, Except.pure]
theorem X28b : F [] 122 PC.d122 [.b []] = .ok [.b []] := g28b _ _ (cal 121 122 PC.d121 rfl) X27d

/-! the condition stage on no tokens: `t27` (push-free) finds nothing to rewrite, so `t41` returns its input -/
theorem X28c : F [] 126 PC.d126 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_126 [] _ (by decide) (good 126 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 126 (by decide) (by decide) _)
  have e : C.t27 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28d (ms : List Fn) (G27 : Fn) (h27 : ms[126]? = some G27) (e27 : G27 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d133 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d133]
  simp [PC.b133, ev, evL, NanoMain.val, prim, h27, e27, bind, Except.bind, pure, Except.pure]
theorem X28d : F [] 133 PC.d133 [.b []] = .ok [.b []] := g28d _ _ (cal 126 133 PC.d126 rfl) X28c

theorem g28 (ms : List Fn) (G46 G45 G30 G41 : Fn) (h46 : ms[109]? = some G46) (e46 : G46 [.w 16777216, .b [], .w 0] = .ok [.w 1])
    (h45 : ms[108]? = some G45) (e45 : G45 [.b []] = .ok [.b []]) (h30 : ms[122]? = some G30) (e30 : G30 [.b []] = .ok [.b []])
    (h41 : ms[133]? = some G41) (e41 : G41 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d134 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d134]
  simp [PC.b134, ev, evL, NanoMain.val, prim, h46, e46, h45, e45, h30, e30, h41, e41, bind, Except.bind, pure, Except.pure]
theorem X28 : F [] 134 PC.d134 [.b []] = .ok [.b []] :=
  g28 _ _ _ _ _ (cal 109 134 PC.d109 rfl) X27b (cal 108 134 PC.d108 rfl) X28a (cal 122 134 PC.d122 rfl) X28b
    (cal 133 134 PC.d133 rfl) X28d

/-! the fuel-clause steps on no tokens: `t55` (push-free) finds no step clause first and `t51` (push-free) no `_`, so
`t58` and `t54` return their input, and `t10` = `t54 (t58 (t50 t))` returns the empty Buf -/
theorem X28s : F [] 139 PC.d139 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1] := by
  have h := exact (ok_139 [] _ (by decide) (good 139 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 139 (by decide) (by decide) _)
  have e : C.t55 16777216 [] 0 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem X28w : F [] 135 PC.d135 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_135 [] _ (by decide) (good 135 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 135 (by decide) (by decide) _)
  have e : C.t51 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28s (ms : List Fn) (G55 : Fn) (h55 : ms[139]? = some G55) (e55 : G55 [.w 16777216, .b [], .w 0, .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d142 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d142]
  simp [PC.b142, ev, evL, NanoMain.val, prim, h55, e55, bind, Except.bind, pure, Except.pure]
theorem X28S : F [] 142 PC.d142 [.b []] = .ok [.b []] := g28s _ _ (cal 139 142 PC.d139 rfl) X28s

theorem g28w (ms : List Fn) (G51 : Fn) (h51 : ms[135]? = some G51) (e51 : G51 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d138 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d138]
  simp [PC.b138, ev, evL, NanoMain.val, prim, h51, e51, bind, Except.bind, pure, Except.pure]
theorem X28W : F [] 138 PC.d138 [.b []] = .ok [.b []] := g28w _ _ (cal 135 138 PC.d135 rfl) X28w

/-! no tokens, no `_`: `t80` (push-free) returns its input, so `t10` returns what stages 1-6 return -/
theorem X80 : F [] 143 PC.d143 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []] := by
  have h := exact (ok_143 [] _ (by decide) (good 143 (by decide)) 16777216 [] 0 0 (by decide)) (quiet [] 143 (by decide) (by decide) _)
  have e : C.t80 16777216 [] 0 0 = [] := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28t (ms : List Fn) (G50 G58 G54 G80 : Fn) (h50 : ms[134]? = some G50) (e50 : G50 [.b []] = .ok [.b []])
    (h58 : ms[142]? = some G58) (e58 : G58 [.b []] = .ok [.b []]) (h54 : ms[138]? = some G54) (e54 : G54 [.b []] = .ok [.b []])
    (h80 : ms[143]? = some G80) (e80 : G80 [.w 16777216, .b [], .w 0, .w 0] = .ok [.b []]) :
    defMean [] κC ms PC.d144 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d144]
  simp [PC.b144, ev, evL, NanoMain.val, prim, h50, e50, h58, e58, h54, e54, h80, e80, bind, Except.bind, pure, Except.pure]
theorem X28T : F [] 144 PC.d144 [.b []] = .ok [.b []] :=
  g28t _ _ _ _ _ (cal 134 144 PC.d134 rfl) X28 (cal 142 144 PC.d142 rfl) X28S (cal 138 144 PC.d138 rfl) X28W
    (cal 143 144 PC.d143 rfl) X80

/-! the ascription stage on no tokens: `t101` (push-free) finds no ascribed let, so `t105` returns its input -/
theorem X101 : F [] 146 PC.d146 [.w 16777216, .b [], .w 0] = .ok [.w 1] := by
  have h := exact (ok_146 [] _ (by decide) (good 146 (by decide)) 16777216 [] 0 (by decide)) (quiet [] 146 (by decide) (by decide) _)
  have e : C.t101 16777216 [] 0 = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g105 (ms : List Fn) (G101 : Fn) (h101 : ms[146]? = some G101) (e101 : G101 [.w 16777216, .b [], .w 0] = .ok [.w 1]) :
    defMean [] κC ms PC.d150 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d150]
  simp [PC.b150, ev, evL, NanoMain.val, prim, h101, e101, bind, Except.bind, pure, Except.pure]
theorem X105 : F [] 150 PC.d150 [.b []] = .ok [.b []] := g105 _ _ (cal 146 150 PC.d146 rfl) X101

/-! the def-name check on no tokens: `j10` (push-free) accepts, so `t10` returns what `t105 (t92 t)` returns -/
theorem X27j : F [] 80 PC.d80 [.b []] = .ok [.w 1] := by
  have h := exact (ok_80 [] _ (by decide) (good 80 (by decide)) []) (quiet [] 80 (by decide) (by decide) _)
  have e : C.j10 [] = 1 := by decide
  simpa [enc, Enc.enc, e, F] using h

theorem g28n (ms : List Fn) (G70 G105 G10 : Fn) (h70 : ms[144]? = some G70) (e70 : G70 [.b []] = .ok [.b []])
    (h105 : ms[150]? = some G105) (e105 : G105 [.b []] = .ok [.b []])
    (h10 : ms[80]? = some G10) (e10 : G10 [.b []] = .ok [.w 1]) :
    defMean [] κC ms PC.d151 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d151]
  simp [PC.b151, ev, evL, NanoMain.val, prim, setSlots, h70, e70, h105, e105, h10, e10, bind, Except.bind, pure, Except.pure]
theorem X28N : F [] 151 PC.d151 [.b []] = .ok [.b []] :=
  g28n _ _ _ _ (cal 144 151 PC.d144 rfl) X28T (cal 150 151 PC.d150 rfl) X105 (cal 80 151 PC.d80 rfl) X27j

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

theorem X15 : F [] 152 PC.d152 [.w ly%tok, .b []] = .ok [.b H0] := by
  have h := push_loop (fz := fun e => ev ⟨[], κC, Pre [] 63⟩ PC.z152 e) (fs := fun e => ev ⟨[], κC, Pre [] 63⟩ PC.s152 e)
    (fun w l => by simp [PC.z152, ev]) (fun w l hl => by
      simp [PC.s152, ev, evL, NanoMain.val, prim, push, hl, bind, Except.bind, pure, Except.pure]) ly%tok [] ly%tok (by decide)
  rw [← H0_eq] at h
  exact defMean_loop_ok (z := PC.z152) (s := PC.s152) rfl rfl (by decide) rfl h

theorem g31 (ms : List Fn) (G15 : Fn) (r : List UInt64) (h15 : ms[152]? = some G15)
    (e15 : G15 [.w ly%tok, .b []] = .ok [.b r]) : defMean [] κC ms PC.d168 [.b []] = .ok [.b r] := by
  simp only [defMean, PC.d168]
  simp [PC.b168, ev, evL, NanoMain.val, h15, e15, bind, Except.bind, pure, Except.pure]
theorem X31 : F [] 168 PC.d168 [.b []] = .ok [.b H0] := g31 _ _ _ (cal 152 168 PC.d152 rfl) X15

theorem X38 (h : List UInt64) : F [] 175 PC.d175 [.w 16777216, .b [], .w 0, .b h] = .ok [.b h] := by
  simp only [F, defMean, PC.d175, ev]
  simp [loopRun_big, PC.z175, PC.s175, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X160 : F [] 302 PC.d302 [.b []] = .ok [.b []] := by
  simp only [F, defMean, PC.d302]
  simp [PC.b302, ev, evL, NanoMain.val, prim, setSlots, bind, Except.bind, pure, Except.pure]

theorem X231 (u : UInt64) : F [] 380 PC.d380 [.b [], .w u] = .ok [.b []] := by
  simp only [F, defMean, PC.d380]
  simp [PC.b380, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g232 (ms : List Fn) (G181 G231 : Fn) (u : UInt64) (h181 : ms[323]? = some G181) (h231 : ms[380]? = some G231)
    (e181 : G181 [] = .ok [.w u]) (e231 : G231 [.b [], .w u] = .ok [.b []]) :
    defMean [] κC ms PC.d381 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d381]
  simp [PC.b381, ev, evL, NanoMain.val, h181, h231, e181, e231, bind, Except.bind, pure, Except.pure]
theorem X232 : F [] 381 PC.d381 [.b []] = .ok [.b []] :=
  g232 _ _ _ _ (cal 323 381 PC.d323 rfl) (cal 380 381 PC.d380 rfl) X181 (X231 _)

/-! ### the parser on no tokens -/
theorem X16 : F [] 153 PC.d153 [] = .ok [.w C.d1] :=
  exact (ok_153 [] _ (by decide) (good 153 (by decide))) (quiet [] 153 (by decide) (by decide) _)
theorem X26 : F [] 163 PC.d163 [] = .ok [.w C.d11] :=
  exact (ok_163 [] _ (by decide) (good 163 (by decide))) (quiet [] 163 (by decide) (by decide) _)
theorem X56 (h : List UInt64) (c a b : UInt64) : F [] 193 PC.d193 [.b h, .w c, .w a, .w b] = .ok [.b (C.v1 h c a b)] :=
  exact (ok_193 [] _ (by decide) (good 193 (by decide)) h c a b) (quiet [] 193 (by decide) (by decide) _)
theorem X95 (h : List UInt64) (a b : UInt64) : F [] 234 PC.d234 [.b h, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  exact (ok_234 [] _ (by decide) (good 234 (by decide)) h a b) (quiet [] 234 (by decide) (by decide) _)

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
theorem g117 (ms : List Fn) (G95 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h95 : ms[234]? = some G95)
    (e95 : ∀ h a b, G95 [.b h, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64) (a b : UInt64) :
    defMean [] κC ms PC.d256 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)] := by
  have hc : ev ⟨[], κC, ms⟩ (.loc 1 1) [.b h, .w 60, .w a, .w b] = .ok (.inl [.w 60]) := by simp [ev]
  refine defMean_plain_ok (e := PC.b256) rfl rfl (by decide) rfl ?_
  show ev _ PC.b256 [.b h, .w 60, .w a, .w b] = _
  unfold PC.b256
  repeat rw [ev_ite_ne hc (ev_const _ _ _) (by decide)]
  rw [ev_ite_eq hc (ev_const _ _ _) rfl]
  simp [ev, evL, NanoMain.val, h95, e95, bind, Except.bind, pure, Except.pure]

/-- the task loop: one task (60) is pending; after it the status is not 1, so the loop returns -/
theorem g118 (ms : List Fn) (G16 G117 : Fn) (V : List UInt64 → UInt64 → UInt64 → List UInt64) (h16 : ms[153]? = some G16)
    (h117 : ms[256]? = some G117) (e16 : G16 [] = .ok [.w 64])
    (e117 : ∀ h a b, G117 [.b h, .w 60, .w a, .w b] = .ok [.b (V h a b)]) (h : List UInt64)
    (h0 : h[0]?.getD 0 = 1) (h5 : h[5]?.getD 0 = 1) (h64 : h[64]?.getD 0 = 60) (h65 : h[65]?.getD 0 = 0)
    (h66 : h[66]?.getD 0 = 0) (hR : (V (h.set 5 0) 0 0)[0]?.getD 0 ≠ 1) :
    defMean [] κC ms PC.d257 [.w 16777216, .b h] = .ok [.b (V (h.set 5 0) 0 0)] := by
  refine defMean_loop_ok (z := PC.z257) (s := PC.s257) rfl rfl (by decide) rfl ?_
  show loopRun _ _ 16777216 _ = _
  rw [loopRun_big]
  simp [loopRun_big2, PC.z257, PC.s257, PC.d257, ev, evL, NanoMain.val, prim, binop, setSlots, h16, h117, e16, e117, h0, h5, h64,
    h65, h66, hR, bind, Except.bind, pure, Except.pure]

/-- `v99` on no tokens: whatever task 60 answers, no def was parsed (cell 12 is 0), so the result is empty -/
theorem g120 (ms : List Fn) (G26 G31 G38 G56 G118 : Fn) (V1 : List UInt64 → UInt64 → UInt64 → UInt64 → List UInt64)
    (Z R : List UInt64) (hZ : Z.length = ly%tok)
    (h26 : ms[163]? = some G26) (h31 : ms[168]? = some G31) (h38 : ms[175]? = some G38) (h56 : ms[193]? = some G56)
    (h118 : ms[257]? = some G118) (e26 : G26 [] = .ok [.w ly%tok]) (e31 : G31 [.b []] = .ok [.b Z])
    (e38 : G38 [.w 16777216, .b [], .w 0, .b Z] = .ok [.b Z])
    (e56 : ∀ h c a b, G56 [.b h, .w c, .w a, .w b] = .ok [.b (V1 h c a b)])
    (e118 : G118 [.w 16777216, .b (V1 ((Z.set 7 0).set 0 1 ++ [0, 2]) 60 0 0)] = .ok [.b R])
    (hR12 : R[12]?.getD 0 = 0) : defMean [] κC ms PC.d259 [.b [], .w 1] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b259) rfl rfl (by decide) rfl ?_
  simp [PC.b259, PC.d259, ev, evL, NanoMain.val, prim, binop, push, setSlots, κC, h26, h31, h38, h56, h118, e26, e31, e38, e56,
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
theorem X117 (h : List UInt64) (a b : UInt64) : F [] 256 PC.d256 [.b h, .w 60, .w a, .w b] = .ok [.b (C.v127 h a b)] :=
  g117 _ _ C.v127 (cal 234 256 PC.d234 rfl) X95 h a b

theorem X118 : F [] 257 PC.d257 [.w 16777216, .b (C.v1 HA 60 0 0)] = .ok [.b (C.v127 ((C.v1 HA 60 0 0).set 5 0) 0 0)] :=
  g118 _ _ _ C.v127 (cal 153 257 PC.d153 rfl) (cal 256 257 PC.d256 rfl) (X16.trans (by rw [show C.d1 = 64 from by decide]))
    X117 _ H5_0 H5_5 H5_64 H5_65 H5_66 R_facts.1

theorem X120 : F [] 259 PC.d259 [.b [], .w 1] = .ok [.b []] :=
  g120 _ _ _ _ _ _ C.v1 H0 _ H0_len (cal 163 259 PC.d163 rfl) (cal 168 259 PC.d168 rfl) (cal 175 259 PC.d175 rfl)
    (cal 193 259 PC.d193 rfl) (cal 257 259 PC.d257 rfl) (X26.trans (by rw [show C.d11 = ly%tok from by decide])) X31 (X38 H0)
    X56 X118 R_facts.2

theorem g122 (ms : List Fn) (G120 : Fn) (h120 : ms[259]? = some G120) (e120 : G120 [.b [], .w 1] = .ok [.b []]) :
    defMean [] κC ms PC.d261 [.b []] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b261) rfl rfl (by decide) rfl ?_
  simp [PC.b261, ev, evL, NanoMain.val, h120, e120, bind, Except.bind, pure, Except.pure]
theorem X122 : F [] 261 PC.d261 [.b []] = .ok [.b []] := g122 _ _ (cal 259 261 PC.d259 rfl) X120

/-! ### the numeral check on the empty AST (`u11`: the tag test fails; `u10`: the empty Buf back) -/
theorem X338 : F [] 478 PC.d478 [.b []] = .ok [.w 0] := by
  simp only [F, defMean, PC.d478]
  simp [PC.b478, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]

theorem g339 (ms : List Fn) (G338 : Fn) (h338 : ms[478]? = some G338) (e338 : G338 [.b []] = .ok [.w 0]) :
    defMean [] κC ms PC.d479 [.b []] = .ok [.b []] := by
  simp only [defMean, PC.d479]
  simp [PC.b479, ev, evL, NanoMain.val, prim, h338, e338, bind, Except.bind, pure, Except.pure]
theorem X339 : F [] 479 PC.d479 [.b []] = .ok [.b []] := g339 _ _ (cal 478 479 PC.d478 rfl) X338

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
    (h14 : ms[73]? = some G14) (h28 : ms[151]? = some G28)
    (h122 : ms[261]? = some G122)
    (h160 : ms[302]? = some G160) (h232 : ms[381]? = some G232) (h339 : ms[479]? = some G339)
    (e14 : G14 [] = .ok [.b []]) (e28 : G28 [.b []] = .ok [.b []])
    (e122 : G122 [.b []] = .ok [.b []]) (e160 : G160 [.b []] = .ok [.b []]) (e232 : G232 [.b []] = .ok [.b []])
    (e339 : G339 [.b []] = .ok [.b []]) :
    defMean [] κC ms PC.d480 [] = .ok [.b []] := by
  refine defMean_plain_ok (e := PC.b480) rfl rfl (by decide) rfl ?_
  simp [PC.b480, ev, evL, NanoMain.val, h49, e49, h14, h28, h122, h160, h232, h339, e14, e28, e122, e160, e232, e339, bind,
    Except.bind, pure, Except.pure]
theorem X233 : F [] 480 PC.d480 [] = .ok [.b []] :=
  g233 _ _ _ _ _ _ _ _ (cal 71 480 PC.d71 rfl) X49 (cal 73 480 PC.d73 rfl) (cal 151 480 PC.d151 rfl) (cal 261 480 PC.d261 rfl) (cal 302 480 PC.d302 rfl)
    (cal 381 480 PC.d381 rfl) (cal 479 480 PC.d479 rfl) X14 X28N X122 X160 X232 X339

theorem sem_last {κ : Nat} {p : List DefA} {inp : List UInt8} {f : Fn} {l : List UInt64}
    (h : (means inp κ [] p).getLast? = some f) (hf : f [] = .ok [.b l]) : Sem κ p inp = .ok (l.map UInt64.toUInt8) := by
  unfold Sem; rw [h]; simp only [hf]

theorem pre_all : Pre [] 481 = means [] κC [] PC.all := by
  unfold Pre; rw [List.take_of_length_le (by decide)]

theorem last_all : (means [] κC [] PC.all).getLast? = some (F [] 480 PC.d480) := by
  have h := cal 480 481 PC.d480 rfl
  have hn := pre_length [] 481 (by decide)
  rw [pre_all] at h hn
  rw [List.getLast?_eq_getElem?, hn]; exact h

/-- **C's text on the empty input** returns the empty output (in particular: no buffer reaches its capacity) -/
theorem sem_nil : Sem κC PC.all [] = .ok [] := sem_last last_all X233

end Cert.CapFree
