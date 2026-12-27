/- TRIAL: the second program (enum, `Option`, `do`, nested structure): nano's table computes Lean's own `m`. Hand-written. -/
import Companion
import SumUser
import SumUserTable
open ExprSpec SumUserTable Trial
namespace SumProof

abbrev P : Prog := progOf table

def cc : Color → UInt64 | .red => 0 | .green => 1 | .blue => 2
def eP (p : Pix) : V := .p (.w (cc p.c)) (.p (.w p.w) (.w p.h))
def tg : Option UInt64 → UInt64 | none => 0 | some _ => 1
def eO (o : Option UInt64) : V := .p (.w (tg o)) (.w (o.getD 0))

theorem conv {env : List V} {e : X} {r r' : V} (h : Ev P env e r) (hr : r = r') : Ev P env e r' := hr ▸ h
theorem var {env : List V} {i : Nat} {r : V} (h : env[i]? = some r) : EvL P env [.bv i] [r] := .cons (.bv h) .nil

theorem ev_next {env : List V} {as : List X} {c : Color} (h : EvL P env as [.w (cc c)]) :
    Ev P env (apps (.c "next" []) as) (.w (cc (next c))) :=
  .call h rfl rfl (conv (.lt (.bv rfl) (ev_iteEq (.bv rfl) .litU .litU (ev_iteEq (.bv rfl) .litU .litU .litU))) (by cases c <;> rfl))

theorem ev_turn {env : List V} {as : List X} {p : Pix} (h : EvL P env as [eP p]) :
    Ev P env (apps (.c "turn" []) as) (eP (turn p)) :=
  .call h rfl rfl (.cases (.bv rfl) (.cases (.bv rfl) (.mk (ev_next (c := p.c) (var rfl)) (.mk (.bv rfl) (.bv rfl)))))

theorem ev_half {env : List V} {as : List X} {a : UInt64} (h : EvL P env as [.w a]) :
    Ev P env (apps (.c "half" []) as) (eO (half a)) :=
  .call h rfl rfl (conv (ev_iteLt (.bv rfl) .litU (.mk .litU .litU) (.mk .litU (.bin rfl (.bv rfl) .litU)))
    (by
        show (if a < 10 then _ else _) = eO (if a < 10 then none else some (a / 2))
        by_cases h1 : a < 10
        · rw [ite_eq_left h1, ite_eq_left h1]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]; rfl))

theorem ev_two {env : List V} {as : List X} {a : UInt64} (h : EvL P env as [.w a]) :
    Ev P env (apps (.c "two" []) as) (eO (two a)) :=
  .call h rfl rfl (conv (.cases (ev_half (var rfl)) (ev_iteEq (.bv rfl) .litU (.mk .litU .litU)
      (.cases (ev_half (var rfl)) (ev_iteEq (.bv rfl) .litU (.mk .litU .litU) (.mk .litU (.bin rfl (.bv rfl) (.bv rfl)))))))
    (by unfold two; cases half a with
      | none => rfl
      | some b => simp only [Option.getD_some, bind, Option.bind]; cases half b <;> rfl))

theorem ev_c {env : List V} {as : List X} {p : Pix} (h : EvL P env as [eP p]) :
    Ev P env (apps (.c "Pix_c" []) as) (.w (cc p.c)) := .call h rfl rfl (.cases (.bv rfl) (.cases (.bv rfl) (.bv rfl)))
theorem ev_w {env : List V} {as : List X} {p : Pix} (h : EvL P env as [eP p]) :
    Ev P env (apps (.c "Pix_w" []) as) (.w p.w) := .call h rfl rfl (.cases (.bv rfl) (.cases (.bv rfl) (.bv rfl)))
theorem ev_h {env : List V} {as : List X} {p : Pix} (h : EvL P env as [eP p]) :
    Ev P env (apps (.c "Pix_h" []) as) (.w p.h) := .call h rfl rfl (.cases (.bv rfl) (.cases (.bv rfl) (.bv rfl)))

theorem ev_code {env : List V} {as : List X} {p : Pix} (h : EvL P env as [eP p]) :
    Ev P env (apps (.c "code" []) as) (.w (code p)) :=
  .call h rfl rfl (conv (.lt (ev_c (p := p) (var rfl)) (ev_iteEq (.bv rfl) .litU (ev_w (p := p) (var rfl))
      (ev_iteEq (.bv rfl) .litU (.bin rfl (ev_h (p := p) (var rfl)) .litU) (.bin rfl (ev_h (p := p) (var rfl)) .litU))))
    (by obtain ⟨c, w, h⟩ := p; cases c <;> rfl))

theorem ev_clip {env : List V} {as : List X} {a : UInt64} (h : EvL P env as [.w a]) :
    Ev P env (apps (.c "clip" []) as) (.w (clip a)) :=
  .call h rfl rfl (conv (.lt (.bin rfl (.bv rfl) .litU) (ev_iteLt (.bv rfl) .litU (.lt (.bin rfl (.bv rfl) .litU) (.bv rfl)) (.bv rfl)))
    (by
        show (if a + 1 < 5 then _ else _) = V.w (if a + 1 < 5 then (a + 1) * 2 else a + 1)
        by_cases h1 : a + 1 < 5
        · rw [ite_eq_left h1, ite_eq_left h1]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]; rfl))

/-- **nano's table computes Lean's `m`** -/
theorem ev_m (s : List UInt8) : Ev P [.l s] mainX (.l (_root_.m s)) :=
  have rdE {env : List V} {i : Nat} {k : Nat} {j : X} {l : List Nat} (h : env[i]? = some (.l s)) :
      Ev P env (apps (.c "rd" []) [.bv i, apps (.c "OfNat.ofNat" l) [.c "UInt64" [], .nat k, j]]) (.w (rd s (UInt64.ofNat k))) :=
    .prim (.cons (.bv h) (.cons .litU .nil)) rfl
  .call (var rfl) rfl rfl (conv (.lt (ev_turn (.cons (ev_turn (p := ⟨.red, rd s 0, rd s 1⟩)
        (.cons (.mk .litU (.mk (rdE rfl) (rdE rfl))) .nil)) .nil))
      (.lt (.cases (ev_two (.cons (rdE rfl) .nil)) (ev_iteEq (.bv rfl) .litU .litU (.bv rfl)))
        (.prim (.cons (.prim (.cons (.prim (.cons .nil (.cons (ev_code (p := turn (turn ⟨.red, rd s 0, rd s 1⟩)) (var rfl)) .nil)) rfl)
          (.cons (conv (r' := .w (match two (rd s 0) with | none => 1 | some a => a)) (.bv rfl) (by cases two (rd s 0) <;> rfl)) .nil)) rfl)
          (.cons (ev_clip (.cons (rdE rfl) .nil)) .nil)) rfl))) rfl)

end SumProof
#print axioms SumProof.ev_m
