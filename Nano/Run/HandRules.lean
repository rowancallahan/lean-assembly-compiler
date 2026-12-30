/- Nano/Run/HandRules: **how to prove the machine code of a routine** (`Placed`): one rule per instruction (`SStarX.ld` ..), to be used from the first instruction to the last, and
`placed_of`, which says what a routine finds when it is called (`Called`) and what it must leave (`Returned`). -/
import Nano.Run.HandCode
import Nano.Run.AllocEV
namespace Templates
open CallProbe SimW

/-- register d := v / word a := v -/
def put (s : St) (d : Nat) (v : UInt64) : St := ⟨CallProbe.upd s.x d v, s.m, s.b, s.ly⟩
def poke (s : St) (a : Nat) (v : UInt64) : St := ⟨s.x, CallProbe.upd s.m a v, s.b, s.ly⟩
section
variable (s : St) (d a : Nat) (v : UInt64)
@[simp] theorem put_x (r : Nat) : (put s d v).x r = if r = d then v else s.x r := rfl
@[simp] theorem put_m : (put s d v).m = s.m := rfl
@[simp] theorem put_b : (put s d v).b = s.b := rfl
@[simp] theorem put_ly : (put s d v).ly = s.ly := rfl
@[simp] theorem poke_x : (poke s a v).x = s.x := rfl
@[simp] theorem poke_m (c : Nat) : (poke s a v).m c = if c = a then v else s.m c := rfl
@[simp] theorem poke_b : (poke s a v).b = s.b := rfl
@[simp] theorem poke_ly : (poke s a v).ly = s.ly := rfl
end

theorem wr_put {s : St} {d : Nat} {v : UInt64} (h : 0 < d) : CallProbe.wr s d v = put s d v := by unfold CallProbe.wr; rw [ite_eq_right (by omega)]; rfl

/-! ## one rule per instruction: from the rest of the run to the run with this instruction in front -/
section
variable {KL : LayW} {C : List J} {pc : Nat} {s : St} {z : Nat × St}

theorem SStarX.ld {d a : Nat} {off : Int} (hC : C[pc]? = some (.ld d a off)) (e : Nat) (he : ((s.x a).toNat : Int) + off = e) (hw : wok KL e)
    (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ -2048 ≤ off ∧ off < 2048)) (hr : SStarX KL C (pc + 1, put s d (s.m e)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) off = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC, he']; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega, hw⟩) ?_ hr
  simp only [step, hC, he', wr_put hk.1]

theorem SStarX.sd {b a : Nat} {off : Int} (hC : C[pc]? = some (.sd b a off)) (e : Nat) (he : ((s.x a).toNat : Int) + off = e) (hw : wok KL e)
    (hk : (b < 32 ∧ a < 32 ∧ -2048 ≤ off ∧ off < 2048)) (hr : SStarX KL C (pc + 1, poke s e (s.x b)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) off = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC, he']; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, by omega, hw⟩) ?_ hr
  simp only [step, hC, he']; rfl

theorem SStarX.addi {d a : Nat} {i : Int} (hC : C[pc]? = some (.addi d a i)) (e : Nat) (he : ((s.x a).toNat : Int) + i = e) (h64 : e < 2 ^ 64)
    (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ -2048 ≤ i ∧ i < 2048)) (hr : SStarX KL C (pc + 1, put s d (UInt64.ofNat e)) z) : SStarX KL C (pc, s) z := by
  have he' : ea (s.x a) i = e := by unfold ea; omega
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega, by omega⟩) ?_ hr
  simp only [step, hC, he', wr_put hk.1]

theorem SStarX.alu {op d a b : Nat} (hC : C[pc]? = some (.alu op d a b)) (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ b < 32 ∧ OpTab.OpOk op))
    (hr : SStarX KL C (pc + 1, put s d (aluf op (s.x a) (s.x b))) z) : SStarX KL C (pc, s) z := by
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, by omega⟩) ?_ hr
  simp only [step, hC, wr_put hk.1]

theorem SStarX.slli {d a sh : Nat} (hC : C[pc]? = some (.slli d a sh)) (hk : (0 < d ∧ d < 32 ∧ a < 32 ∧ sh < 64))
    (hr : SStarX KL C (pc + 1, put s d (s.x a <<< sh.toUInt64)) z) : SStarX KL C (pc, s) z := by
  refine .head (by simp only [SafeX, hC]; exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2⟩) ?_ hr
  simp only [step, hC, wr_put hk.1]

/-- a jump inside the code (or to the stubs) -/
theorem SStarX.jmp {off : Int} (hC : C[pc]? = some (.jal 0 off)) (e : Nat) (he : (pc : Int) + off = e) (hk : e < C.length ∧ C.length < 2 ^ 18) (hr : SStarX KL C (e, s) z) :
    SStarX KL C (pc, s) z := by
  have hp := (List.getElem?_eq_some_iff.1 hC).1
  refine .head (by simp only [SafeX, hC]; omega) ?_ hr
  simp only [step, hC, CallProbe.wr, ite_true]; rw [show ((pc : Int) + off).toNat = e by omega]

/-- `beq a b off`: if a = b, `off` instructions on, else the next one (to compare with 0 write it `beq a 0`: x86-64 has no x0, so the first register of a branch must be another one) -/
theorem SStarX.beq {a b : Nat} {off : Nat} (hC : C[pc]? = some (.beq a b off)) (hk : a < 32 ∧ b < 32 ∧ (off = 2 ∨ off = 7))
    (h1 : s.x a = s.x b → SStarX KL C (pc + off, s) z) (h2 : s.x a ≠ s.x b → SStarX KL C (pc + 1, s) z) : SStarX KL C (pc, s) z := by
  have hs : SafeX KL C (pc, s) := by simp only [SafeX, hC]; omega
  by_cases h : s.x a = s.x b
  · refine .head hs ?_ (h1 h)
    simp only [step, hC, h, ite_true]; congr 2
  · refine .head hs ?_ (h2 h)
    simp only [step, hC, h, ite_false]
/-- `bgeu a b off`: if b ≤ a, `off` instructions on, else the next one -/
theorem SStarX.bgeu {a b : Nat} {off : Nat} (hC : C[pc]? = some (.bgeu a b off)) (hk : a < 32 ∧ b < 32 ∧ (off = 2 ∨ off = 3 ∨ off = 4))
    (h1 : (s.x b).toNat ≤ (s.x a).toNat → SStarX KL C (pc + off, s) z) (h2 : (s.x a).toNat < (s.x b).toNat → SStarX KL C (pc + 1, s) z) : SStarX KL C (pc, s) z := by
  have hs : SafeX KL C (pc, s) := by simp only [SafeX, hC]; omega
  by_cases h : (s.x b).toNat ≤ (s.x a).toNat
  · refine .head hs ?_ (h1 h)
    simp only [step, hC, h, ite_true]; congr 2
  · refine .head hs ?_ (h2 (by omega))
    simp only [step, hC, h, ite_false]

/-- the return -/
theorem SStarX.ret {n : Nat} (hC : C[pc]? = some (.jalr 0 1)) (h1 : s.x 1 = UInt64.ofNat (s.b + s.lo n)) (h64 : s.b + s.lo n < 2 ^ 64) (hb : s.b = KL.base) :
    SStarX KL C (pc, s) (n, s) := by
  have hx : (s.x 1).toNat = s.b + s.lo n := by rw [h1, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h64
  refine .head (by simp only [SafeX, hC]; exact ⟨trivial, by decide, n, by rw [hx, hb]⟩) ?_ (.refl _)
  simp only [step, hC, hx, link_div, CallProbe.wr, ite_true]
end

/-! ## the calling convention -/

/-- **what a routine finds**: p argument words on the stack, the last one at x31; the heap `H` between hb and x30; the stack ends at `E0`; the return address in x1 -/
structure Called (KL : LayW) (IG : St → Prop) (hb E0 p : Nat) (s : St) (args : List UInt64) (H : Hp) (ret : Nat) : Prop where
  inv : IG s
  x0 : s.x 0 = 0
  heap : HRel hb s H
  len : args.length = p
  arg : ∀ i, i < p → s.m ((s.x 31).toNat + 8 * (p - 1 - i)) = args.getD i 0
  room : (s.x 31).toNat + 8 * p ≤ E0
  link : s.x 1 = UInt64.ofNat (s.b + s.lo ret)
  link64 : s.b + s.lo ret < 2 ^ 64
  lo : KL.lo ≤ hb
  hi : E0 ≤ KL.hi
  base : s.b = KL.base
  sp8 : (s.x 31).toNat % 8 = 0
  cells : HAl H

/-- **what it must leave**: the q result words in place of the arguments, the last one in x5 too, the heap `H'`, and everything else as it was: x8, x28, x29, the
memory below the heap and above the arguments -/
structure Returned (hb p q : Nat) (s s' : St) (vs : List UInt64) (H' : Hp) : Prop where
  x0 : s'.x 0 = 0
  x8 : s'.x 8 = s.x 8
  x28 : s'.x 28 = s.x 28
  x29 : s'.x 29 = s.x 29
  sp : (s'.x 31).toNat = (s.x 31).toNat + 8 * p - 8 * q
  len : vs.length = q
  res : ∀ i, i < q → s'.m ((s.x 31).toNat + 8 * p - 8 * (i + 1)) = vs.getD i 0
  heap : HRel hb s' H'
  cells : HAl H'
  top : TopR q s'
  above : ∀ a, (s.x 31).toNat + 8 * p ≤ a → s'.m a = s.m a
  below : ∀ a, a < hb → s'.m a = s.m a

/-- what it must leave when it stops: x8 may be lost -/
structure Stopped (hb p : Nat) (s s' : St) : Prop where
  x0 : s'.x 0 = 0
  x28 : s'.x 28 = s.x 28
  x29 : s'.x 29 = s.x 29
  above : ∀ a, (s.x 31).toNat + 8 * p ≤ a → s'.m a = s.m a
  below : ∀ a, a < hb → s'.m a = s.m a

/-- **the rule for a routine's code**: where `run` gives a result the code goes back with it, and where `run` stops it goes to the stub for this kind of stop -/
theorem placed_of {p q : Nat} {c : RCode} {g : HandRun} (good : ∀ L, GL (c L)) (ne : ∀ L, c L ≠ []) (keeps : ∀ L, (c L).all dstOk = true)
    (h : ∀ KL C IG hb E0 L, Host KL C IG hb E0 → At C L (c L) → ∀ s args H ret, Called KL IG hb E0 p s args H ret →
      (∀ vs H', g.run hb args (s.x 31).toNat H = .ok (vs, H') → ∃ s', SStarX KL C (L, s) (ret, s') ∧ Returned hb p q s s' vs H') ∧
      (∀ fk, fk ≠ .stuck → g.run hb args (s.x 31).toNat H = .error fk → ∃ s', SStarX KL C (L, s) (stubW fk, s') ∧ Stopped hb p s s')) : Placed p q c g := by
  refine ⟨fun KL C IG hb E0 L hH hA => ⟨⟨fun s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩,
    fun fk hk => ⟨fun s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩⟩, good, ne, keeps⟩
  · obtain ⟨s', r, R⟩ := (h KL C IG hb E0 L hH hA s args H ret ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11, a12, a13, a14⟩).1 vs H' (by
      simp only [oD] at a15; revert a15; cases g.run hb args (s.x 31).toNat H with
      | ok r => simp
      | error e => simp)
    have hs := r.star
    exact ⟨s', r, hH.ig s s' a1 R.x28 R.x29 hs.b hs.w fun a ha => by
        rcases Nat.lt_or_ge a hb with q | q
        · exact R.below a q
        · exact R.above a (by omega), R.x0, R.sp, R.len, R.res, R.x8, R.heap, R.cells, R.top, R.above⟩
  · obtain ⟨s', r, R⟩ := (h KL C IG hb E0 L hH hA s args H ret ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11, a12, a13, a14⟩).2 fk hk a15
    have hs := r.star
    exact ⟨s', r, hH.ig s s' a1 R.x28 R.x29 hs.b hs.w fun a ha => by
        rcases Nat.lt_or_ge a hb with q | q
        · exact R.below a q
        · exact R.above a (by omega), R.x0⟩

/-- a word of the heap that `run` reads: the memory has it, and the code may read it -/
theorem Called.word {KL : LayW} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret) {a : Nat} {v : UInt64}
    (hr : hread hb H a = some v) : s.m a = v ∧ wok KL a ∧ a + 8 ≤ (s.x 31).toNat ∧ hb ≤ a := by
  have l := hread_lt hr
  have e : H.m a = some v := by unfold hread at hr; rwa [ite_eq_left l] at hr
  have := h.cells a v e; have := h.heap.top8; have := h.heap.topSp; have := h.room; have := h.lo; have := h.hi
  exact ⟨hread_mem h.heap hr, ⟨by omega, by omega, by omega⟩, by omega, l.1⟩
/-- a word of the arguments -/
theorem Called.slot {KL : LayW} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret) {i : Nat} (hi : i < p) :
    wok KL ((s.x 31).toNat + 8 * i) := by
  have := h.heap.hbTop; have := h.heap.topSp; have := h.room; have := h.lo; have := h.hi; have := h.sp8
  exact ⟨by omega, by omega, by omega⟩

/-! ## the allocator, called from a routine.  `jal ra` writes x1: a routine that calls keeps its return address elsewhere -/

/-- what stays true from the call of a routine to its return, whatever it has done so far: the heap is `H`, the stack pointer in its place -/
structure Mid (KL : LayW) (C : List J) (hb E0 : Nat) (s : St) (H : Hp) : Prop where
  x0 : s.x 0 = 0
  heap : HRel hb s H
  cells : HAl H
  sp8 : (s.x 31).toNat % 8 = 0
  sp : (s.x 31).toNat ≤ E0
  lo : KL.lo ≤ hb
  hi : E0 ≤ KL.hi
  base : s.b = KL.base
  link : LinkOK C s
  len : C.length < 2 ^ 18
  s62 : (s.x 31).toNat + 8 < 2 ^ 62

theorem Called.mid {KL : LayW} {C : List J} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret)
    (hH : Host KL C IG hb E0) (hp : 0 < p) : Mid KL C hb E0 s H :=
  ⟨h.x0, h.heap, h.cells, h.sp8, by have := h.room; omega, h.lo, h.hi, h.base, hH.link s h.inv, hH.len, by have := h.room; have := hH.e62; omega⟩

section
variable {KL : LayW} {C : List J} {hb E0 pc : Nat} {s : St} {H : Hp}

theorem Mid.cell (h : Mid KL C hb E0 s H) {a : Nat} (h1 : hb ≤ a) (h2 : a + 8 ≤ (s.x 31).toNat) (h3 : a % 8 = 0) : wok KL a :=
  ⟨by have := h.lo; omega, by have := h.hi; have := h.sp; omega, h3⟩
/-- registers and stack may change, as long as x0, the heap, its top and the code base stay -/
theorem Mid.keep (h : Mid KL C hb E0 s H) {s' : St} (x0 : s'.x 0 = 0) (x30 : s'.x 30 = s.x 30) (b : s'.b = s.b) (ly : s'.ly = s.ly) (sp8 : (s'.x 31).toNat % 8 = 0)
    (sp : (s'.x 31).toNat ≤ E0) (sp1 : H.top ≤ (s'.x 31).toNat) (s62 : (s'.x 31).toNat + 8 < 2 ^ 62) (hm : ∀ a, hb ≤ a → a < H.top → s'.m a = s.m a) : Mid KL C hb E0 s' H :=
  ⟨x0, HRel_stack h.heap x30 sp1 hm, h.cells, sp8, sp, h.lo, h.hi, by rw [b]; exact h.base, fun n off q => by rw [b, St.w_eq ly]; exact h.link n off q, h.len, s62⟩

/-- a register gets a value -/
theorem Mid.put (h : Mid KL C hb E0 s H) {r : Nat} (hr : r ≠ 0 ∧ r ≠ 30 ∧ r ≠ 31) (w : UInt64) : Mid KL C hb E0 (put s r w) H :=
  h.keep (by simpa [Ne.symm hr.1] using h.x0) (by simp [Ne.symm hr.2.1]) rfl rfl (by simpa [Ne.symm hr.2.2] using h.sp8) (by simpa [Ne.symm hr.2.2] using h.sp)
    (by simpa [Ne.symm hr.2.2] using h.heap.topSp) (by simpa [Ne.symm hr.2.2] using h.s62) fun _ _ _ => rfl
/-- a word of the stack is written -/
theorem Mid.stack (h : Mid KL C hb E0 s H) {a : Nat} (ha : H.top ≤ a) (w : UInt64) : Mid KL C hb E0 (poke s a w) H :=
  h.keep h.x0 rfl rfl rfl h.sp8 h.sp h.heap.topSp h.s62 fun _ _ q => ite_eq_right (by omega)
theorem Mid.word (h : Mid KL C hb E0 s H) {a : Nat} {v : UInt64} (hr : hread hb H a = some v) : s.m a = v ∧ wok KL a := by
  have l := hread_lt hr
  have e : H.m a = some v := by unfold hread at hr; rwa [ite_eq_left l] at hr
  have h8 := h.cells a v e; have := h.heap.top8; have := h.heap.topSp
  exact ⟨hread_mem h.heap hr, h.cell l.1 (by omega) h8⟩
/-- a word of the heap is written -/
theorem Mid.write (h : Mid KL C hb E0 s H) {a : Nat} (v : UInt64) (h1 : hb ≤ a) (h2 : a < H.top) (h3 : a % 8 = 0) :
    wok KL a ∧ Mid KL C hb E0 (poke s a v) ⟨H.top, fun c => if c = a then some v else H.m c⟩ := by
  have t1 := h.heap.top8; have t2 := h.heap.topSp
  refine ⟨h.cell h1 (by omega) h3, h.x0, ⟨h.heap.hb16, h.heap.hbTop, t2, t1, h.heap.t5, fun c u q1 q2 q3 => ?_⟩, fun c u q => ?_, h.sp8, h.sp, h.lo, h.hi, h.base, h.link, h.len, h.s62⟩
  · simp only [poke_m] at q3 ⊢; split at q3
    · rename_i e; rw [ite_eq_left e]; cases q3; rfl
    · rename_i e; rw [ite_eq_right e]; exact h.heap.cells c u q1 q2 q3
  · simp only at q; split at q
    · rename_i e; rw [e]; exact h3
    · exact h.cells c u q

/-- where a taken block lies -/
theorem takeS_at {κ sp : Nat} {a : UInt64} {H' : Hp} (h : takeS hb κ sp H = some (a, H')) (hA : HAl H) (h8 : H.top % 8 = 0) (hs : sp < 2 ^ 64) :
    hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ H.top ≤ H'.top := by
  unfold takeS at h; obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
  have l1 := hread_lt h1
  split at h <;> split at h
  · cases h; simp only [UInt64.toNat_ofNat']; omega
  · cases h
  · obtain ⟨n, h2, h3⟩ := Option.map_eq_some_iff.1 h
    have l2 := hread_lt h2
    have e2 : H.m (H.top - d.toNat) = some n := by unfold hread at h2; rwa [ite_eq_left l2] at h2
    have := hA _ _ e2
    cases h3; simp only [UInt64.toNat_ofNat']; omega
  · cases h

/-- **take a block**: `jal ra` to word 16.  Its address `a` is pushed and is in x5; x1, x6, x7 are lost -/
theorem SStarX.take (h : Mid KL C hb E0 s H) (hR : Routines C 2097152) (hj : C[pc]? = some (.jal 1 ((16 : Nat) - (pc : Int)))) {a : UInt64} {H' : Hp}
    (ht : takeS hb 2097152 (s.x 31).toNat H = some (a, H')) :
    ∃ s', SStarX KL C (pc, s) (pc + 1, s') ∧ Mid KL C hb E0 s' H' ∧ (s'.x 31).toNat = (s.x 31).toNat - 8 ∧ s'.m ((s.x 31).toNat - 8) = a ∧ s'.x 5 = a ∧
      (∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r) ∧ (∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat - 8 → s'.m y = s.m y) ∧
      s'.b = s.b ∧ s'.ly = s.ly := by
  have e62 := h.s62; have hsp := h.sp; have r4 := h.heap.top8
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have lm : (link s pc).m = s.m := link_m s pc
  have h8 : hb + 8 ≤ H.top := by
    have h := ht; unfold takeS at h; obtain ⟨d, h1, -⟩ := Option.bind_eq_some_iff.1 h; have := hread_lt h1; omega
  obtain ⟨t1, t2, t3, t4⟩ := takeS_top ht r4 h.cells (by omega)
  obtain ⟨k, s', r, T⟩ := take_HI (KL := KL) (s := link s pc) hR.take (by rw [lx 0 (by decide)]; exact h.x0)
    ⟨by rw [lx 30 (by decide)]; exact h.heap.t5, fun a v h1 h2 h3 => by rw [lm]; exact h.heap.cells a v h1 h2 h3⟩ ⟨by have := h.heap.hb16; omega, h8⟩
    (by rw [lx 31 (by decide)]; omega) (by rw [lx 31 (by decide)]; exact ht) (by rw [lx 31 (by decide)]; exact fun y h1 h2 h3 => h.cell h1 h2 h3) h.len r4
    (by rw [lx 31 (by decide)]; exact h.sp8) h.cells
  obtain ⟨c1, c2⟩ := call_run (L := 16) hj (h.link _ _ hj) h.base.symm hR.lt h.len r
  have sr := SafeRun.sstar_of_run c1 c2
  obtain ⟨Hi, sp, top, t0, regs, mem⟩ := T
  rw [lx 31 (by decide)] at sp top mem
  rw [lm] at mem
  have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r := fun r q1 q5 q6 q7 q30 q31 => (regs r q5 q6 q7 q30 q31).trans (lx r q1)
  have hl := sr.star
  refine ⟨s', sr, ⟨(rg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0,
    ⟨h.heap.hb16, by have := h.heap.hbTop; omega, by omega, t3, Hi⟩, t4, by have := h.sp8; omega, by omega, h.lo, h.hi, hl.b.trans h.base, fun n off q => by
      rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by omega⟩, sp, top, t0, rg, mem, hl.b, hl.w⟩

/-- .. and when there is no room for it: the run ends at the stub for that, word 1 -/
theorem SStarX.take_room {p : Nat} (h : Mid KL C hb E0 s H) (hR : Routines C 2097152) (hj : C[pc]? = some (.jal 1 ((16 : Nat) - (pc : Int))))
    (ht : takeF hb 2097152 (s.x 31).toNat H = .error .room) : ∃ s', SStarX KL C (pc, s) (stubW .room, s') ∧ Stopped hb p s s' := by
  have e62 := h.s62; have hsp := h.sp
  obtain ⟨s', r, z, -, e28, e29, hm⟩ := room_run (KL := KL) (L := 16) hj hR.take hR.lt (by decide) h.len h.heap h.x0 (fun y h1 h2 h3 => h.cell h1 h2 h3) h.sp8 (by omega) h.cells ht
  exact ⟨s', r, z, e28, e29, fun a ha => hm a (.inr (by omega)), fun a ha => hm a (.inl ha)⟩

/-- **give a block back**: `jal ra` to word 11, with its address in x5; x1 and x6 are lost -/
theorem SStarX.give (h : Mid KL C hb E0 s H) (hR : Routines C 2097152) (hj : C[pc]? = some (.jal 1 ((11 : Nat) - (pc : Int)))) {H' : Hp}
    (h5 : hb ≤ (s.x 5).toNat ∧ (s.x 5).toNat % 8 = 0 ∧ (s.x 5).toNat + 16 ≤ H.top) (hg : giveS hb (s.x 5) H = some H') :
    ∃ s', SStarX KL C (pc, s) (pc + 1, s') ∧ Mid KL C hb E0 s' H' ∧ (∀ r, r ≠ 1 → r ≠ 6 → s'.x r = s.x r) ∧ (∀ y, y < hb ∨ H.top ≤ y → s'.m y = s.m y) ∧
      s'.b = s.b ∧ s'.ly = s.ly := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have lm : (link s pc).m = s.m := link_m s pc
  have hsp := h.heap.topSp; have r4 := h.heap.top8
  obtain ⟨s', r, Hi, regs, mem⟩ := give_HI (K := KL) (s := link s pc) hR.give
    ⟨by rw [lx 30 (by decide)]; exact h.heap.t5, fun a v h1 h2 h3 => by rw [lm]; exact h.heap.cells a v h1 h2 h3⟩ (by omega)
    (fun y h1 h2 h3 => h.cell h1 (by omega) h3) r4 (by rw [lx 5 (by decide)]; exact ⟨h5.1, h5.2.1⟩) (by rw [lx 5 (by decide)]; omega) (by rw [lx 5 (by decide)]; exact hg)
  obtain ⟨c1, c2⟩ := call_run (L := 11) hj (h.link _ _ hj) h.base.symm (by have := hR.lt; omega) h.len r
  have sr := SafeRun.sstar_of_run c1 c2
  rw [lm] at mem
  have rg : ∀ r, r ≠ 1 → r ≠ 6 → s'.x r = s.x r := fun r q1 q6 => (regs r q6).trans (lx r q1)
  have hl := sr.star
  have htp : H'.top = H.top ∧ ∀ a v, H'.m a = some v → a % 8 = 0 := by
    simp only [giveS, Option.map_eq_some_iff] at hg
    obtain ⟨d, -, rfl⟩ := hg
    refine ⟨rfl, fun a v q => ?_⟩
    simp only at q; split at q
    · omega
    · split at q
      · omega
      · exact h.cells a v q
  refine ⟨s', sr, ⟨(rg 0 (by decide) (by decide)).trans h.x0, ⟨h.heap.hb16, by rw [htp.1]; exact h.heap.hbTop, by rw [htp.1, rg 31 (by decide) (by decide)]; exact hsp,
    by rw [htp.1]; exact r4, Hi⟩, htp.2, by rw [rg 31 (by decide) (by decide)]; exact h.sp8, by rw [rg 31 (by decide) (by decide)]; exact h.sp, h.lo, h.hi, hl.b.trans h.base,
    fun n off q => by rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by rw [rg 31 (by decide) (by decide)]; exact h.s62⟩, rg, mem, hl.b, hl.w⟩
end
end Templates
