/- Testing/membound/Mean: what the four texts mean, for every input up to `maxInput`: `srcRun` is the Lean function. -/
import Space

set_option autoImplicit false
namespace MemBound
open Templates CallProbe NanoMain ParSpec

/-- a two-def program without self-calls: main's value is the output -/
theorem sem_two (inp : List UInt8) (d0 d1 : DefA) (h0 : callsLt 0 d0.body = true) (h1 : callsLt 1 d1.body = true)
    (l : List UInt64) (h : defMean inp κC [defMean inp κC [] d0] d1 [] = .ok [.b l]) :
    Sem κC [d0, d1] inp = .ok (l.map UInt64.toUInt8) := by
  have e0 : defMeanX inp κC [] d0 = defMean inp κC [] d0 := defMeanX_noself _ _ _ _ h0
  have e1 : defMeanX inp κC [defMean inp κC [] d0] d1 = defMean inp κC [defMean inp κC [] d0] d1 :=
    defMeanX_noself _ _ _ _ h1
  unfold Sem
  simp only [means, List.nil_append, List.cons_append, List.getLast?_cons_cons, List.getLast?_singleton, e0, e1, h]

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem range_map_getD (l : List UInt8) (h : l.length < 2 ^ 64) :
    (List.range l.length).map (fun k => l.getD (UInt64.ofNat k).toNat 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i % 18446744073709551616 = i := Nat.mod_eq_of_lt (by omega)
    simp [this, h2]

theorem val_inl (v : List W) : NanoMain.val (.ok (.inl v)) = .ok v := rfl

/-! ## `copy` and `upper`: the loop appends `g i` -/

theorem push_sem (inp : List UInt8) (val : Nd) (g : UInt64 → UInt64)
    (hval : ∀ (F i : UInt64) (o : List UInt64), ev ⟨inp, κC, []⟩ val [.w F, .w i, .b o] = .ok (.inl [.w (g i)])) :
    ∀ (n i : Nat) (F : UInt64) (o : List UInt64), o.length + n ≤ κC →
      loopRun (fun e => ev ⟨inp, κC, []⟩ (.loc 2 1) e)
        (fun e => ev ⟨inp, κC, []⟩ (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]])) e)
        n [.w F, .w (UInt64.ofNat i), .b o]
      = .ok [.b (o ++ (List.range' i n).map (fun k => g (UInt64.ofNat k)))]
  | 0, i, F, o, _ => by simp [loopRun, ev, NanoMain.val]
  | n + 1, i, F, o, hn => by
    have e1 : setSlots [W.w F, W.w (UInt64.ofNat i), W.b o] 0 [.w (UInt64.ofNat n)]
        = .ok [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .b o] := rfl
    have badd : binop 1 (UInt64.ofNat i) 1 = .ok (UInt64.ofNat (i + 1)) := by
      rw [UInt64.ofNat_add]; rfl
    have hlt : o.length < κC := by omega
    have st : ev ⟨inp, κC, []⟩ (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]]))
        [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .b o]
        = .ok (.inr [.w (UInt64.ofNat (i + 1)), .b (o ++ [g (UInt64.ofNat i)])]) := by
      have h4 : ev ⟨inp, κC, []⟩ (.prim 4 [.loc 2 1, val]) [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .b o]
          = .ok (.inl [.b (o ++ [g (UInt64.ofNat i)])]) := by
        have hl : ev ⟨inp, κC, []⟩ (.loc 2 1) [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .b o] = .ok (.inl [.b o]) := by
          simp [ev]
        rw [ev]
        simp only [evL, hl, hval, MemBound.val_inl, bind, Except.bind, pure, Except.pure, List.append_nil,
          List.cons_append, List.nil_append, prim, NanoMain.push, hlt, ite_true]
      have h1 : ev ⟨inp, κC, []⟩ (.bin 1 (.loc 1 1) (.const 1)) [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .b o]
          = .ok (.inl [.w (UInt64.ofNat (i + 1))]) := by
        simp [ev, NanoMain.val, bind, Except.bind, pure, Except.pure, badd]
      rw [ev, ev]
      simp only [evL, h1, h4, MemBound.val_inl, bind, Except.bind, pure, Except.pure, List.append_nil,
        List.cons_append, List.nil_append]
    have e2 : setSlots [W.w (UInt64.ofNat n), W.w (UInt64.ofNat i), W.b o] 1
        [.w (UInt64.ofNat (i + 1)), .b (o ++ [g (UInt64.ofNat i)])]
        = .ok [.w (UInt64.ofNat n), .w (UInt64.ofNat (i + 1)), .b (o ++ [g (UInt64.ofNat i)])] := rfl
    simp only [loopRun, e1, bind, Except.bind, st, e2]
    rw [push_sem inp val g hval n (i + 1) _ _ (by simp; omega)]
    simp [List.range'_succ]

theorem push_prog_sem (inp : List UInt8) (hl : inp.length ≤ 2 ^ 20) (v : Nd) (g : UInt64 → UInt64)
    (hv : callsLt 0 v = true)
    (hval : ∀ (F i : UInt64) (o : List UInt64), ev ⟨inp, κC, []⟩ v [.w F, .w i, .b o] = .ok (.inl [.w (g i)])) :
    Sem κC (pushProg v) inp
      = .ok ((List.range inp.length).map (fun k => (g (UInt64.ofNat k)).toUInt8)) := by
  have hn : (UInt64.ofNat inp.length).toNat = inp.length := ofNat_toNat (by omega)
  have h0 : defMean inp κC [] ((pushProg v)[0]'(by simp [pushProg])) [.w (UInt64.ofNat inp.length), .w 0, .b []]
      = .ok [.b ((List.range inp.length).map (fun k => g (UInt64.ofNat k)))] := by
    have := push_sem inp v g hval inp.length 0 (UInt64.ofNat inp.length) [] (by
      show 0 + inp.length ≤ 268435456; omega)
    rw [List.nil_append, ← List.range_eq_range', show UInt64.ofNat 0 = 0 from rfl] at this
    unfold defMean
    rw [ite_eq_left ⟨rfl, Nat.le_refl _⟩]
    have e : ev ⟨inp, κC, []⟩ ((pushProg v)[0]'(by simp [pushProg])).body
        ([.w (UInt64.ofNat inp.length), .w 0, .b []] ++
          List.replicate (((pushProg v)[0]'(by simp [pushProg])).nslots - ((pushProg v)[0]'(by simp [pushProg])).npw) (.w 0))
        = bind (loopRun (fun e => ev ⟨inp, κC, []⟩ (.loc 2 1) e)
            (fun e => ev ⟨inp, κC, []⟩ (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, v]])) e)
            (UInt64.ofNat inp.length).toNat [.w (UInt64.ofNat inp.length), .w 0, .b []])
            (fun r => pure (Sum.inl r)) := by
      show ev ⟨inp, κC, []⟩ (.loop _ _) [.w (UInt64.ofNat inp.length), .w 0, .b []] = _
      rw [ev]
    rw [e, hn, this]
    rfl
  have h1 : defMean inp κC [defMean inp κC [] ((pushProg v)[0]'(by simp [pushProg]))] ((pushProg v)[1]'(by simp [pushProg])) []
      = .ok [.b ((List.range inp.length).map (fun k => g (UInt64.ofNat k)))] := by
    generalize hF : defMean inp κC [] ((pushProg v)[0]'(by simp [pushProg])) = F at h0 ⊢
    unfold defMean
    rw [ite_eq_left ⟨rfl, Nat.le_refl _⟩]
    have hb : ((pushProg v)[1]'(by simp [pushProg])).body = mainList := rfl
    have hs : ((pushProg v)[1]'(by simp [pushProg])).nslots - ((pushProg v)[1]'(by simp [pushProg])).npw = 0 := rfl
    have hr : ((pushProg v)[1]'(by simp [pushProg])).nres = 1 := rfl
    rw [hb, hs, hr, List.replicate_zero, List.append_nil]
    have c29 : (inp.length.toUInt64) = UInt64.ofNat inp.length := rfl
    simp only [mainList, ev, evL, NanoMain.val, prim, c29, bind, Except.bind, pure, Except.pure,
      List.getElem?_cons_zero, List.append_nil, List.cons_append, List.nil_append, h0]
    rfl
  have := sem_two inp ((pushProg v)[0]'(by simp [pushProg])) ((pushProg v)[1]'(by simp [pushProg]))
    (by simp [pushProg, callsLt, callsLtL, hv]) (by simp [pushProg, mainList, callsLt, callsLtL]) _ h1
  rw [List.map_map] at this
  exact this

theorem copy_sem (inp : List UInt8) (hl : inp.length ≤ 2 ^ 20) : Sem κC (pushProg copyVal) inp = .ok inp := by
  rw [push_prog_sem inp hl copyVal (fun i => (inp.getD i.toNat 0).toUInt64) (by simp [copyVal, callsLt, callsLtL])
    (by intro F i o; simp [copyVal, ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure])]
  refine congrArg Except.ok ?_
  refine Eq.trans (List.map_congr_left fun k _ => ?_) (range_map_getD inp (by omega))
  exact UInt8.toUInt8_toUInt64 _

/-- upper case on a byte, on the word as the source text computes it -/
def upW (w : UInt64) : UInt64 := if 96 < w then if w < 123 then w - 32 else w else w
def up (b : UInt8) : UInt8 := (upW b.toUInt64).toUInt8

theorem upper_sem (inp : List UInt8) (hl : inp.length ≤ 2 ^ 20) :
    Sem κC (pushProg upperVal) inp = .ok (inp.map up) := by
  rw [push_prog_sem inp hl upperVal (fun i => upW (inp.getD i.toNat 0).toUInt64)
    (by simp [upperVal, callsLt, callsLtL])
    (by
      intro F i o
      have rd : ev ⟨inp, κC, []⟩ (.prim 2 [.loc 1 1]) [.w F, .w i, .b o]
          = .ok (.inl [.w (inp.getD i.toNat 0).toUInt64]) := by
        simp [ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure]
      have c (v : UInt64) : ev ⟨inp, κC, []⟩ (.const v) [.w F, .w i, .b o] = .ok (.inl [.w v]) := by rw [ev]
      have ok : CmpTab.CmpOk 2 := by decide
      have lt (a b : UInt64) : CmpTab.sem 2 a b = decide (a < b) := rfl
      unfold upperVal upW
      rw [ev_ite_w ok (c 96) rd, lt]
      by_cases h1 : 96 < (inp.getD i.toNat 0).toUInt64
      · simp only [h1, decide_true, ite_true]
        rw [ev_ite_w ok rd (c 123), lt]
        by_cases h2 : (inp.getD i.toNat 0).toUInt64 < 123
        · simp only [h2, decide_true, ite_true]
          rw [ev]; simp only [rd, c, MemBound.val_inl, bind, Except.bind, pure, Except.pure]; rfl
        · simp only [h2, decide_false, Bool.false_eq_true, ite_false, rd]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false, rd])]
  refine congrArg Except.ok ?_
  conv => rhs; rw [← range_map_getD inp (by omega)]
  rw [List.map_map]; rfl

/-! ## `sum` -/

def total (inp : List UInt8) : UInt64 := inp.foldl (fun a b => a + b.toUInt64) 0

theorem sum_loop_sem (inp : List UInt8) :
    ∀ (n i : Nat) (F a : UInt64),
      loopRun (fun e => ev ⟨inp, κC, []⟩ (.loc 2 1) e)
        (fun e => ev ⟨inp, κC, []⟩ (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])])) e)
        n [.w F, .w (UInt64.ofNat i), .w a]
      = .ok [.w (((List.range' i n).map (fun k => inp.getD (UInt64.ofNat k).toNat 0)).foldl
          (fun a b => a + b.toUInt64) a)]
  | 0, i, F, a => by simp [loopRun, ev, NanoMain.val]
  | n + 1, i, F, a => by
    have e1 : setSlots [W.w F, W.w (UInt64.ofNat i), W.w a] 0 [.w (UInt64.ofNat n)]
        = .ok [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .w a] := rfl
    have badd : binop 1 (UInt64.ofNat i) 1 = .ok (UInt64.ofNat (i + 1)) := by rw [UInt64.ofNat_add]; rfl
    have hadd (x y : UInt64) : binop 1 x y = .ok (x + y) := rfl
    let b := inp.getD (UInt64.ofNat i).toNat 0
    have st : ev ⟨inp, κC, []⟩
        (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])]))
        [.w (UInt64.ofNat n), .w (UInt64.ofNat i), .w a]
        = .ok (.inr [.w (UInt64.ofNat (i + 1)), .w (a + b.toUInt64)]) := by
      simp [ev, evL, NanoMain.val, prim, bind, Except.bind, pure, Except.pure, badd, hadd, b]
    have e2 : setSlots [W.w (UInt64.ofNat n), W.w (UInt64.ofNat i), W.w a] 1
        [.w (UInt64.ofNat (i + 1)), .w (a + b.toUInt64)]
        = .ok [.w (UInt64.ofNat n), .w (UInt64.ofNat (i + 1)), .w (a + b.toUInt64)] := rfl
    simp only [loopRun, e1, bind, Except.bind, st, e2]
    rw [sum_loop_sem inp n (i + 1)]
    simp [List.range'_succ, b]

theorem sum_sem (inp : List UInt8) (hl : inp.length ≤ 2 ^ 20) : Sem κC sumProg inp = .ok [(total inp).toUInt8] := by
  have hn : (UInt64.ofNat inp.length).toNat = inp.length := ofNat_toNat (by omega)
  have h0 : defMean inp κC [] (sumProg[0]'(by decide)) [.w (UInt64.ofNat inp.length), .w 0, .w 0]
      = .ok [.w (total inp)] := by
    have := sum_loop_sem inp inp.length 0 (UInt64.ofNat inp.length) 0
    rw [← List.range_eq_range', show UInt64.ofNat 0 = 0 from rfl, range_map_getD inp (by omega)] at this
    unfold defMean
    rw [ite_eq_left ⟨rfl, Nat.le_refl _⟩]
    have e : ev ⟨inp, κC, []⟩ (sumProg[0]'(by decide)).body
        ([.w (UInt64.ofNat inp.length), .w 0, .w 0] ++
          List.replicate ((sumProg[0]'(by decide)).nslots - (sumProg[0]'(by decide)).npw) (.w 0))
        = bind (loopRun (fun e => ev ⟨inp, κC, []⟩ (.loc 2 1) e)
            (fun e => ev ⟨inp, κC, []⟩
              (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])])) e)
            (UInt64.ofNat inp.length).toNat [.w (UInt64.ofNat inp.length), .w 0, .w 0])
            (fun r => pure (Sum.inl r)) := by
      show ev ⟨inp, κC, []⟩ (.loop _ _) [.w (UInt64.ofNat inp.length), .w 0, .w 0] = _
      rw [ev]
    rw [e, hn, this]
    rfl
  have h1 : defMean inp κC [defMean inp κC [] (sumProg[0]'(by decide))] (sumProg[1]'(by decide)) []
      = .ok [.b [total inp]] := by
    generalize hF : defMean inp κC [] (sumProg[0]'(by decide)) = F at h0 ⊢
    unfold defMean
    rw [ite_eq_left ⟨rfl, Nat.le_refl _⟩]
    have hb : (sumProg[1]'(by decide)).body = .prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]] := rfl
    have hs : (sumProg[1]'(by decide)).nslots - (sumProg[1]'(by decide)).npw = 0 := rfl
    have hr : (sumProg[1]'(by decide)).nres = 1 := rfl
    rw [hb, hs, hr, List.replicate_zero, List.append_nil]
    have c29 : (inp.length.toUInt64) = UInt64.ofNat inp.length := rfl
    have hp : NanoMain.push κC [] (total inp) = .ok [.b [total inp]] := rfl
    simp only [ev, evL, NanoMain.val, prim, hp, c29, bind, Except.bind, pure, Except.pure,
      List.getElem?_cons_zero, List.append_nil, List.cons_append, List.nil_append, h0]
    rfl
  exact sem_two inp (sumProg[0]'(by decide)) (sumProg[1]'(by decide))
    (by simp [sumProg, callsLt, callsLtL]) (by simp [sumProg, callsLt, callsLtL]) _ h1

/-! ## the certificates: the parsed text, run -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem copy_mean : ∀ inp, inp.length ≤ Proven.Top.maxInput → srcRun ⟨copyText⟩ inp = some inp := by
  intro inp h
  have h' : inp.length ≤ 2 ^ 20 := h
  have hpo : pOf copyText = some (pushProg copyVal) :=
    pOf_eq (ts := C.s10 copyText) ⟨_, LexSpec.s10_sound copyText (by decide +kernel) (C.s10 copyText) rfl
        (show C.s10 copyText ≠ [] by decide +kernel), show DsSpec.ds (C.s10 copyText) = some (C.s10 copyText) by decide +kernel⟩
      (progEq_eq (show progEq (refParse (C.s10 copyText)) (pushProg copyVal) = true by decide +kernel)) (by decide +kernel)
  simp [srcRun, hpo, copy_sem inp h', Except.toOption]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem upper_mean : ∀ inp, inp.length ≤ Proven.Top.maxInput → srcRun ⟨upperText⟩ inp = some (inp.map up) := by
  intro inp h
  have h' : inp.length ≤ 2 ^ 20 := h
  have hpo : pOf upperText = some (pushProg upperVal) :=
    pOf_eq (ts := C.s10 upperText) ⟨_, LexSpec.s10_sound upperText (by decide +kernel) (C.s10 upperText) rfl
        (show C.s10 upperText ≠ [] by decide +kernel), show DsSpec.ds (C.s10 upperText) = some (C.s10 upperText) by decide +kernel⟩
      (progEq_eq (show progEq (refParse (C.s10 upperText)) (pushProg upperVal) = true by decide +kernel)) (by decide +kernel)
  simp [srcRun, hpo, upper_sem inp h', Except.toOption]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum_mean : ∀ inp, inp.length ≤ Proven.Top.maxInput → srcRun ⟨sumText⟩ inp = some [(total inp).toUInt8] := by
  intro inp h
  have h' : inp.length ≤ 2 ^ 20 := h
  have hpo : pOf sumText = some sumProg :=
    pOf_eq (ts := C.s10 sumText) ⟨_, LexSpec.s10_sound sumText (by decide +kernel) (C.s10 sumText) rfl
        (show C.s10 sumText ≠ [] by decide +kernel), show DsSpec.ds (C.s10 sumText) = some (C.s10 sumText) by decide +kernel⟩
      (progEq_eq (show progEq (refParse (C.s10 sumText)) (sumProg) = true by decide +kernel)) (by decide +kernel)
  simp [srcRun, hpo, sum_sem inp h', Except.toOption]

#print axioms copy_mean
#print axioms upper_mean
#print axioms sum_mean
end MemBound
