/- Bridge.GenIte: `ite` on a UInt64 `<` in the general theorem.

The normal form lifts each branch into an aux def (`GenNorm.kbname`, `kb_eq : kb env = N branch`), so the closed
instance `ite T (a < b) (decLt a b) (kb_t env) (kb_e env)` is typed whichever branch runs: the aux heads are in the
program's table (`KbHeads`). Stored equations, per result shape (`ite_lt.<s>`, `cond_t.<s>`, `cond_f.<s>`), are the
monomorphic instances of DENOTES-4's `ite_lt_gen`/`cond_t_gen`/`cond_f_gen` (Testing/denotes_real/TinyG.lean). -/
import Bridge.GenRd

namespace Bridge.GenIte
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-! ## flat values (shared with `GenMain`) -/

theorem hG2 : ∀ t ∈ thmsG2, t ∈ GenRd.thmsG3 := fun t ht => by
  simp only [GenRd.thmsG3, List.mem_cons]; exact Or.inr (Or.inr (Or.inr ht))

def iteTC (T c d t e : Expr) : Expr := Engine.apps (.const (nm "ite") [AddOne.L1]) [T, c, d, t, e]
def condTC (T c t e : Expr) : Expr := Engine.apps (.const (nm "cond") [AddOne.L1]) [T, c, t, e]

def iteLtT (s : Sh) : Thm := ⟨(nm "ite_lt").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (ltC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (decC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0),
  condTC (trS s) (bleC (natModC (.bvar 2) (ofNatNatC (litC big))) (natModC (.bvar 3) (ofNatNatC (litC big)))) (.bvar 0) (.bvar 1)⟩
def condTT (s : Sh) : Thm := ⟨(nm "cond_t").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC true) (.bvar 1) (.bvar 0), .bvar 1⟩
def condFT (s : Sh) : Thm := ⟨(nm "cond_f").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC false) (.bvar 1) (.bvar 0), .bvar 0⟩

/-- Nat `<` and its instance -/
def ltNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "LT" "lt") [.zero]) [natC, .const (nm "instLTNat") [], a, b]
def decNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "decLt") []) [a, b]

def iteLtNT (s : Sh) : Thm := ⟨(nm "ite_ltN").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (ltNC (.bvar 3) (.bvar 2)) (decNC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0),
  condTC (trS s) (bleC (.bvar 2) (.bvar 3)) (.bvar 0) (.bvar 1)⟩

/-- `Prod.mk.{u,v} : {α : Type u} → {β : Type v} → α → β → α × β` -/
def prodMkHead : Head := ⟨[nm "u", nm "v"], [.sort (.succ (.param (nm "u"))), .sort (.succ (.param (nm "v"))), .bvar 1, .bvar 1],
  Engine.apps (.const (nm "Prod") [.param (nm "u"), .param (nm "v")]) [.bvar 3, .bvar 2]⟩

/-! ### `==` -/
def lu1 : Name := nm "u_1"
def eqBC (x : Expr) : Expr := Engine.apps (.const (nm "Eq") [AddOne.L1]) [boolTy, x, boolC true]
def instBC (T : Expr) (dn : String) : Expr :=
  Engine.apps (.const (nm "instBEqOfDecidableEq") [.zero]) [T, .const (nm dn) []]
def beqUC (a b : Expr) : Expr := Engine.apps (.const (nm2 "BEq" "beq") [.zero]) [u64C, instBC u64C "instDecidableEqUInt64", a, b]
def beqNatC (a b : Expr) : Expr := Engine.apps (.const (nm2 "BEq" "beq") [.zero]) [natC, instBC natC "instDecidableEqNat", a, b]
def deqUC (a b : Expr) : Expr := Engine.apps (.const (nm2 "deq" "u64") []) [a, b]
def deqNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "deq" "nat") []) [a, b]
def natBeqC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "beq") []) [a, b]

def headsEq : List (Name × Head) :=
  [(nm "Eq", ⟨[lu1], [.sort (.param lu1), .bvar 0, .bvar 1], .sort .zero⟩),
   (nm "DecidableEq", ⟨[lu], [.sort pu], .sort (.max (.succ .zero) pu)⟩),
   (nm2 "BEq" "beq", ⟨[lu], [.sort (.succ pu), .app (.const (nm "BEq") [pu]) (.bvar 0), .bvar 1, .bvar 2], boolTy⟩),
   (nm "instBEqOfDecidableEq", ⟨[lu1], [.sort (.succ (.param lu1)), .app (.const (nm "DecidableEq") [.succ (.param lu1)]) (.bvar 0)],
      .app (.const (nm "BEq") [.param lu1]) (.bvar 1)⟩),
   (nm "instDecidableEqUInt64", ⟨[], [], .app (.const (nm "DecidableEq") [AddOne.L1]) u64C⟩),
   (nm "instDecidableEqNat", ⟨[], [], .app (.const (nm "DecidableEq") [AddOne.L1]) natC⟩),
   (nm2 "Nat" "beq", ⟨[], [natC, natC], boolTy⟩),
   (nm2 "deq" "u64", ⟨[], [u64C, u64C], .app (.const (nm "Decidable") []) (eqBC (beqUC (.bvar 1) (.bvar 0)))⟩),
   (nm2 "deq" "nat", ⟨[], [natC, natC], .app (.const (nm "Decidable") []) (eqBC (beqNatC (.bvar 1) (.bvar 0)))⟩)]

def iteBeqT (s : Sh) : Thm := ⟨(nm "ite_beq").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (eqBC (beqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2)))) (deqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0),
  condTC (trS s) (natBeqC (natModC (.bvar 3) (ofNatNatC (litC big))) (natModC (.bvar 2) (ofNatNatC (litC big)))) (.bvar 1) (.bvar 0)⟩
def iteBeqNT (s : Sh) : Thm := ⟨(nm "ite_beqN").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (eqBC (beqNatC (.bvar 3) (.bvar 2))) (deqNC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0),
  condTC (trS s) (natBeqC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)⟩
def beqZZ : Thm := ⟨nm "beq_zz", [], AddOne.L1, boolTy, natBeqC zeroC zeroC, boolC true⟩
def beqZS : Thm := ⟨nm "beq_zs", [natC], AddOne.L1, boolTy, natBeqC zeroC (.app Tiny.succC (.bvar 0)), boolC false⟩
def beqSZ : Thm := ⟨nm "beq_sz", [natC], AddOne.L1, boolTy, natBeqC (.app Tiny.succC (.bvar 0)) zeroC, boolC false⟩
def beqSS : Thm := ⟨nm "beq_ss", [natC, natC], AddOne.L1, boolTy, natBeqC (.app Tiny.succC (.bvar 1)) (.app Tiny.succC (.bvar 0)),
  natBeqC (.bvar 1) (.bvar 0)⟩

/-- `Prod.{u,v} : Type u → Type v → Sort (max (u+1) (v+1))` (the exported form) -/
def prodHead : Head := ⟨[nm "u", nm "v"], [.sort (.succ (.param (nm "u"))), .sort (.succ (.param (nm "v")))],
  .sort (.max (.succ (.param (nm "u"))) (.succ (.param (nm "v"))))⟩

/-- the type equation `Sort (max 1 1) ↦ Sort 1` (con-leche denotes a sort by its level's value) -/
def levEq : Expr × Expr := (.sort (.max (.succ .zero) (.succ .zero)), .sort AddOne.L1)

/-- `levEq` is sound in every model: both sorts evaluate to the same level (no stored theorem needed) -/
theorem levEq_ok {env : Env} (M : Model V env) : sc 0 levEq.1 = true ∧ sc 0 levEq.2 = true ∧
    ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
      Denotes M.cval env φ ρ levEq.1 X → Denotes M.cval env φ ρ levEq.2 X := by
  refine ⟨rfl, rfl, fun φ ρ X h => ?_⟩
  cases h
  have e : Level.eval φ (.max (.succ .zero) (.succ .zero)) = Level.eval φ AddOne.L1 := by
    simp [Level.eval, AddOne.L1]
  rw [e]; exact .sort

/-- the heads `ite` and pairs need beyond the prelude's -/
def headsI : List (Name × Head) :=
  headsEq ++ [(nm2 "Prod" "mk", prodMkHead),
   (nm "Prod", prodHead),
   (nm2 "Prod" "fst", ⟨[nm "u", nm "v"], [.sort (.succ (.param (nm "u"))), .sort (.succ (.param (nm "v"))),
      Engine.apps (.const (nm "Prod") [.param (nm "u"), .param (nm "v")]) [.bvar 1, .bvar 0]], .bvar 2⟩),
   (nm2 "Prod" "snd", ⟨[nm "u", nm "v"], [.sort (.succ (.param (nm "u"))), .sort (.succ (.param (nm "v"))),
      Engine.apps (.const (nm "Prod") [.param (nm "u"), .param (nm "v")]) [.bvar 1, .bvar 0]], .bvar 1⟩),
   (nm "instLTNat", ⟨[], [], .app (.const (nm "LT") [.zero]) natC⟩), (nm "Buf", ⟨[], [], .sort AddOne.L1⟩),
   (nm2 "Nat" "decLt", ⟨[], [natC, natC], .app (.const (nm "Decidable") []) (ltNC (.bvar 1) (.bvar 0))⟩)]

def baseL : List Sh := [.uw, .nt, .ls, .bf]

/-- the stored equations `ite` and pairs need (on top of `GenRd.thmsG3`) -/
def thmsIte : List Thm := baseL.flatMap (fun s => [iteLtT s, condTT s, condFT s, iteLtNT s, iteBeqT s, iteBeqNT s]) ++
  [beqZZ, beqZS, beqSZ, beqSS]
def thmsI : List Thm := thmsIte ++ GenRd.thmsG3

theorem N_shTy {Γ : List Sh} : ∀ {s : Sh}, flatSh s = true → N Γ (shTy s) = trS s
  | .uw, _ | .nt, _ | .bf, _ => rfl
  | .ls, _ => by
    rw [show shTy .ls = .app (.c "List" [0]) (.c "UInt8" []) from rfl, N_app (n := "List") (ls := [0]) ⟨by decide, by decide⟩ rfl]; rfl
  | .p a b, h => by
    have hab : flatSh a = true ∧ flatSh b = true := by simpa [flatSh] using h
    rw [show shTy (.p a b) = ExprSpec.apps (.c "Prod" [0, 0]) [shTy a, shTy b] from rfl,
      N_spine (n := "Prod") ⟨by decide, by decide⟩ _ (.c "Prod" [0, 0]) rfl]
    show Engine.apps (N Γ (.c "Prod" [0, 0])) [N Γ (shTy a), N Γ (shTy b)] = _
    rw [N_shTy hab.1, N_shTy hab.2]; rfl

theorem trS_p (a b : Sh) : trS (.p a b) = Engine.apps (.const (trName "Prod") [.zero, .zero]) [trS a, trS b] := rfl

theorem sc_trS : ∀ s : Sh, sc 0 (trS s) = true
  | .uw | .nt | .ls | .bf => rfl
  | .p a b => by rw [trS_p]; simp [Engine.apps, sc, sc_trS a, sc_trS b]

theorem trS_sub : ∀ (s : Sh) (done : List Expr), substB done (trS s) = trS s
  | .uw, _ | .nt, _ | .ls, _ | .bf, _ => rfl
  | .p a b, done => by rw [trS_p]; simp [Engine.apps, substB, trS_sub a, trS_sub b]

theorem trS_fix (s : Sh) (done : List Expr) : substB done (inst [] [] (trS s)) = trS s := by
  rw [inst_nil (k := 0) (sc_trS s), trS_sub]

theorem flat_cases {s : Sh} (h : baseSh s = true) : s = .uw ∨ s = .nt ∨ s = .ls ∨ s = .bf := by
  cases s <;> simp_all [baseSh]

theorem iteT_mem {s : Sh} (h : baseSh s = true) :
    iteLtT s ∈ thmsI ∧ condTT s ∈ thmsI ∧ condFT s ∈ thmsI ∧ iteLtNT s ∈ thmsI := by
  rcases flat_cases h with rfl | rfl | rfl | rfl <;> simp [thmsI, thmsIte, baseL]

theorem beq_mem {s : Sh} (h : baseSh s = true) : iteBeqT s ∈ thmsI ∧ iteBeqNT s ∈ thmsI := by
  rcases flat_cases h with rfl | rfl | rfl | rfl <;> simp [thmsI, thmsIte, baseL]

/-! ## typing (any table extending the prelude's) -/
section ty
variable {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) {eqs : List (Expr × Expr)}
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩)
include htabE heqsE hBuf

theorem hty_trS {s : Sh} (h : baseSh s = true) : HasTy tab eqs [] (trS s) (.sort AddOne.L1) := by
  rcases flat_cases h with rfl | rfl | rfl | rfl
  · exact TabMono.hasTy_mono2 htabE heqsE hty_u64C
  · exact TabMono.hasTy_mono2 htabE heqsE hty_natC
  · exact TabMono.hasTy_mono2 htabE heqsE (ty0 (by decide +kernel))
  · exact HasTy.head (n := nm "Buf") (us := []) (as := []) hBuf rfl .nil


theorem hty_iteT {s : Sh} (hs : baseSh s = true) {c d t e : Expr} (hc : HasTy tab eqs [] c (.sort .zero))
    (hd : HasTy tab eqs [] d (.app (.const (nm "Decidable") []) c))
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    HasTy tab eqs [] (iteTC (trS s) c d t e) (trS s) := by
  rcases flat_cases hs with rfl | rfl | rfl | rfl <;>
  exact HasTy.head (n := nm "ite") (us := [AddOne.L1])
    (h := ⟨[lu], [.sort pu, .sort .zero, .app (.const (nm "Decidable") []) (.bvar 0), .bvar 2, .bvar 3], .bvar 4⟩)
    (as := [_, c, d, t, e]) (htabE _ _ (by decide +kernel)) rfl
    (.cons (hty_trS htabE heqsE hBuf (by rfl)) (.cons hc (.cons hd (.cons ht (.cons he .nil)))))

theorem hty_condT {s : Sh} (hs : baseSh s = true) {c t e : Expr} (hc : HasTy tab eqs [] c boolTy)
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    HasTy tab eqs [] (condTC (trS s) c t e) (trS s) := by
  rcases flat_cases hs with rfl | rfl | rfl | rfl <;>
  exact HasTy.head (n := nm "cond") (us := [AddOne.L1]) (h := ⟨[lu], [.sort pu, boolTy, .bvar 1, .bvar 2], .bvar 3⟩)
    (as := [_, c, t, e]) (htabE _ _ (by decide +kernel)) rfl
    (.cons (hty_trS htabE heqsE hBuf (by rfl)) (.cons hc (.cons ht (.cons he .nil))))
end ty

/-- a flat shape's type is a `Type` (pair types through the level equation) -/
theorem hty_trSF {tab : Tab} {eqs : List (Expr × Expr)} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd)
    (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩)
    (htabI : ∀ n hd, headsI.lookup n = some hd → tab n = some hd) (hlev : levEq ∈ eqs) :
    ∀ {s : Sh}, flatSh s = true → HasTy tab eqs [] (trS s) (.sort AddOne.L1)
  | .uw, h | .nt, h | .ls, h | .bf, h => hty_trS htabE heqsE hBuf h
  | .p a b, h => by
    have hab : flatSh a = true ∧ flatSh b = true := by simpa [flatSh] using h
    have := HasTy.head (n := nm "Prod") (us := [.zero, .zero]) (h := prodHead) (as := [trS a, trS b])
      (htabI _ _ (by decide +kernel)) rfl
      (.cons (hty_trSF htabE heqsE hBuf htabI hlev hab.1) (.cons (hty_trSF htabE heqsE hBuf htabI hlev hab.2) .nil))
    have hi : inst prodHead.ps [.zero, .zero] prodHead.B = .sort (.max (.succ .zero) (.succ .zero)) := by decide +kernel
    have hn : trName "Prod" = nm "Prod" := by decide +kernel
    rw [hi] at this
    exact .conv (by simpa [trS_p, Engine.apps, substB, hn] using this) hlev

/-- the flat values' encodings are typed by the prelude (hence by any table extending it) -/
theorem hty_flat {tab : Tab} {eqs : List (Expr × Expr)} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd)
    (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (htabI : ∀ n hd, headsI.lookup n = some hd → tab n = some hd)
    {encB : List UInt64 → Expr} (henc : ∀ ws, HasTy tab eqs [] (encB ws) (trS .bf)) (hlev : levEq ∈ eqs) :
    ∀ v, flatSh (valSh v) = true → HasTy tab eqs [] (encV encB v) (trS (valSh v))
  | .w _, _ => TabMono.hasTy_mono2 htabE heqsE (NanoLDen.hty_u64of .lit)
  | .n _, _ => TabMono.hasTy_mono2 htabE heqsE .lit
  | .l bs, _ => TabMono.hasTy_mono2 htabE heqsE (NanoLDen.hty_encL bs)
  | .b ws, _ => henc ws
  | .p x y, h => by
    have hb : flatSh (valSh x) = true ∧ flatSh (valSh y) = true := by simpa [valSh, flatSh] using h
    have hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩ := htabI _ _ (by decide +kernel)
    have hx := hty_flat htabE heqsE htabI henc hlev x hb.1
    have hy := hty_flat htabE heqsE htabI henc hlev y hb.2
    have := HasTy.head (n := nm2 "Prod" "mk") (us := [.zero, .zero]) (h := prodMkHead) (as := [trS (valSh x), trS (valSh y), encV encB x, encV encB y])
      (htabI _ _ (by decide +kernel)) rfl
      (.cons (hty_trSF htabE heqsE hBuf htabI hlev hb.1) (.cons (hty_trSF htabE heqsE hBuf htabI hlev hb.2)
        (.cons (by rw [show substB _ (inst _ _ (.bvar 1)) = trS (valSh x) from rfl]; exact hx)
          (.cons (by rw [show substB _ (inst _ _ (.bvar 1)) = trS (valSh y) from rfl]; exact hy) .nil))))
    have hi : inst prodMkHead.ps [.zero, .zero] prodMkHead.B =
        Engine.apps (.const (nm "Prod") [.zero, .zero]) [.bvar 3, .bvar 2] := by decide +kernel
    have hn : trName "Prod" = nm "Prod" := by decide +kernel
    rw [hi] at this
    simpa [encV, valSh, trS_p, Engine.apps, substB, hn] using this

/-! ## the closed conversion -/

section conv
variable {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) {eqs : List (Expr × Expr)}
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩) {thms : List Thm}
  (hG : ∀ t ∈ thmsI, t ∈ thms)
include htabE heqsE hBuf hG

theorem libC {a b T : Expr} (c : C a b T) : Conv tab eqs thms [] a b T :=
  TabMono.conv_mono2 htabE heqsE (Conv.mono (fun t ht => hG t (by
    simp only [thmsI, List.mem_append]; exact .inr (hG2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))) c)

/-- `ite (x < y) (decLt x y) t e` on encoded operands is `t` if `x < y`, else `e` -/
theorem conv_iteLt {s : Sh} (hs : baseSh s = true) (x y : Nat) (hx : x < big) (hy : y < big) {t e : Expr}
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    Conv tab eqs thms [] (iteTC (trS s) (ltC (u64ofC (litC x)) (u64ofC (litC y))) (decC (u64ofC (litC x)) (u64ofC (litC y))) t e)
      (if x < y then t else e) (trS s) := by
  have hm := iteT_mem hs
  have c1 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := iteLtT s) (as := [litC x, litC y, t, e]) (hG _ hm.1)
    (.cons .lit (.cons .lit (.cons ht (.cons he .nil))))
  simp only [iteLtT, iteTC, condTC, ltC, decC, bleC, natModC, ofNatNatC, u64ofC, litC, substB_apps, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, substB, List.getD_cons_succ,
    List.getD_cons_zero, trS_sub, NanoDen.u64C, Tiny.natC, substB_const, ofNatC] at c1
  have hy' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC y) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have hx' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC x) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have cb : C (bleC (natModC (litC y) (ofNatNatC (litC big))) (natModC (litC x) (ofNatNatC (litC big)))) (boolC (decide (y ≤ x))) boolTy :=
    .trans (cong_ble hy' hx' (conv_mod y big hy) (conv_mod x big hx)) (conv_ble y x)
  have hT := hty_trS htabE heqsE hBuf hs
  have c2 : Conv tab eqs thms [] (condTC (trS s) (bleC (natModC (litC y) (ofNatNatC (litC big))) (natModC (litC x) (ofNatNatC (litC big)))) e t)
      (condTC (trS s) (boolC (decide (y ≤ x))) e t) (trS s) :=
    .cong (h := .const (nm "cond") [AddOne.L1]) (Ts := [.sort AddOne.L1, boolTy, trS s, trS s])
      (hty_condT htabE heqsE hBuf hs (TabMono.hasTy_mono2 htabE heqsE (hty_ble hy' hx')) he ht)
      (.cons (.refl hT) (.cons (libC htabE heqsE hBuf hG cb) (.cons (.refl he) (.cons (.refl ht) .nil))))
  refine .trans ?_ (.trans c2 ?_)
  · simpa [iteTC, condTC, ltC, decC, bleC, natModC, ofNatNatC, u64ofC, litC, NanoDen.u64C, Tiny.natC, ofNatC] using c1
  by_cases h : x < y
  · rw [if_pos h, show decide (y ≤ x) = false by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condFT s) (as := [e, t]) (hG _ hm.2.2.1)
      (.cons he (.cons ht .nil))
    simpa [condFT, condTC, substB_apps, substB, trS_sub, boolC] using c3
  · rw [if_neg h, show decide (y ≤ x) = true by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condTT s) (as := [e, t]) (hG _ hm.2.1)
      (.cons he (.cons ht .nil))
    simpa [condTT, condTC, substB_apps, substB, trS_sub, boolC] using c3

/-- the projections of an encoded pair -/
theorem conv_fstMk {l r : Sh} (hm : fstMkT l r ∈ thms) {a b : Expr}
    (ha : HasTy tab eqs [] a (trS l)) (hb : HasTy tab eqs [] b (trS r)) :
    Conv tab eqs thms [] (GenNorm.fstC (trS l) (trS r) (pmkC l r a b)) a (trS l) := by
  have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := fstMkT l r) (as := [a, b])
    hm (.cons ha (.cons hb .nil))
  simpa [fstMkT, GenNorm.fstC, pmkC, substB_apps, substB, trS_sub] using c

theorem conv_sndMk {l r : Sh} (hm : sndMkT l r ∈ thms) {a b : Expr}
    (ha : HasTy tab eqs [] a (trS l)) (hb : HasTy tab eqs [] b (trS r)) :
    Conv tab eqs thms [] (GenNorm.sndC (trS l) (trS r) (pmkC l r a b)) b (trS r) := by
  have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := sndMkT l r) (as := [a, b])
    hm (.cons ha (.cons hb .nil))
  simpa [sndMkT, GenNorm.sndC, pmkC, substB_apps, substB, trS_sub] using c

section natLt
variable (htabI : ∀ n hd, headsI.lookup n = some hd → tab n = some hd)
include htabI

theorem hty_ltN {a b : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC) :
    HasTy tab eqs [] (ltNC a b) (.sort .zero) := by
  have hinst : HasTy tab eqs [] (.const (nm "instLTNat") []) (.app (.const (nm "LT") [.zero]) natC) :=
    HasTy.head (n := nm "instLTNat") (us := []) (as := []) (h := ⟨[], [], .app (.const (nm "LT") [.zero]) natC⟩)
      (htabI _ _ (by decide +kernel)) rfl .nil
  exact HasTy.head (n := nm2 "LT" "lt") (us := [.zero])
    (h := ⟨[lu], [.sort (.succ pu), .app (.const (nm "LT") [pu]) (.bvar 0), .bvar 1, .bvar 2], .sort .zero⟩)
    (as := [natC, .const (nm "instLTNat") [], a, b]) (htabE _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE hty_natC) (.cons hinst (.cons ha (.cons hb .nil))))

theorem hty_decN {a b : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC) :
    HasTy tab eqs [] (decNC a b) (.app (.const (nm "Decidable") []) (ltNC a b)) :=
  HasTy.head (n := nm2 "Nat" "decLt") (us := [])
    (h := ⟨[], [natC, natC], .app (.const (nm "Decidable") []) (ltNC (.bvar 1) (.bvar 0))⟩)
    (as := [a, b]) (htabI _ _ (by decide +kernel)) rfl (.cons ha (.cons hb .nil))

/-- `ite (x < y) (Nat.decLt x y) t e` on literals is `t` if `x < y`, else `e` -/
theorem conv_iteLtN {s : Sh} (hs : baseSh s = true) (x y : Nat) {t e : Expr}
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    Conv tab eqs thms [] (iteTC (trS s) (ltNC (litC x) (litC y)) (decNC (litC x) (litC y)) t e)
      (if x < y then t else e) (trS s) := by
  have hm := iteT_mem hs
  have c1 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := iteLtNT s) (as := [litC x, litC y, t, e])
    (hG _ hm.2.2.2) (.cons .lit (.cons .lit (.cons ht (.cons he .nil))))
  simp only [iteLtNT, iteTC, condTC, ltNC, decNC, bleC, litC, substB_apps, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, substB, List.getD_cons_succ,
    List.getD_cons_zero, trS_sub, Tiny.natC] at c1
  have hT := hty_trS htabE heqsE hBuf hs
  have c2 : Conv tab eqs thms [] (condTC (trS s) (bleC (litC y) (litC x)) e t)
      (condTC (trS s) (boolC (decide (y ≤ x))) e t) (trS s) :=
    .cong (h := .const (nm "cond") [AddOne.L1]) (Ts := [.sort AddOne.L1, boolTy, trS s, trS s])
      (hty_condT htabE heqsE hBuf hs (TabMono.hasTy_mono2 htabE heqsE (hty_ble .lit .lit)) he ht)
      (.cons (.refl hT) (.cons (libC htabE heqsE hBuf hG (conv_ble y x)) (.cons (.refl he) (.cons (.refl ht) .nil))))
  refine .trans ?_ (.trans c2 ?_)
  · simpa [iteTC, condTC, ltNC, decNC, bleC, litC, Tiny.natC] using c1
  by_cases h : x < y
  · rw [if_pos h, show decide (y ≤ x) = false by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condFT s) (as := [e, t]) (hG _ hm.2.2.1)
      (.cons he (.cons ht .nil))
    simpa [condFT, condTC, substB_apps, substB, trS_sub, boolC] using c3
  · rw [if_neg h, show decide (y ≤ x) = true by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condTT s) (as := [e, t]) (hG _ hm.2.1)
      (.cons he (.cons ht .nil))
    simpa [condTT, condTC, substB_apps, substB, trS_sub, boolC] using c3

/-! ### `==`: typing and the literal conversions -/
theorem hty_instB_u : HasTy tab eqs [] (instBC u64C "instDecidableEqUInt64") (.app (.const (nm "BEq") [.zero]) u64C) :=
  HasTy.head (n := nm "instBEqOfDecidableEq") (us := [.zero]) (as := [u64C, .const (nm "instDecidableEqUInt64") []])
    (h := ⟨[lu1], [.sort (.succ (.param lu1)), .app (.const (nm "DecidableEq") [.succ (.param lu1)]) (.bvar 0)],
      .app (.const (nm "BEq") [.param lu1]) (.bvar 1)⟩) (htabI _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE hty_u64C)
      (.cons (HasTy.head (n := nm "instDecidableEqUInt64") (us := []) (as := [])
        (h := ⟨[], [], .app (.const (nm "DecidableEq") [AddOne.L1]) u64C⟩) (htabI _ _ (by decide +kernel)) rfl .nil) .nil))

theorem hty_instB_n : HasTy tab eqs [] (instBC natC "instDecidableEqNat") (.app (.const (nm "BEq") [.zero]) natC) :=
  HasTy.head (n := nm "instBEqOfDecidableEq") (us := [.zero]) (as := [natC, .const (nm "instDecidableEqNat") []])
    (h := ⟨[lu1], [.sort (.succ (.param lu1)), .app (.const (nm "DecidableEq") [.succ (.param lu1)]) (.bvar 0)],
      .app (.const (nm "BEq") [.param lu1]) (.bvar 1)⟩) (htabI _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE hty_natC)
      (.cons (HasTy.head (n := nm "instDecidableEqNat") (us := []) (as := [])
        (h := ⟨[], [], .app (.const (nm "DecidableEq") [AddOne.L1]) natC⟩) (htabI _ _ (by decide +kernel)) rfl .nil) .nil))

theorem hty_beqU {a b : Expr} (ha : HasTy tab eqs [] a u64C) (hb : HasTy tab eqs [] b u64C) :
    HasTy tab eqs [] (beqUC a b) boolTy :=
  HasTy.head (n := nm2 "BEq" "beq") (us := [.zero]) (as := [u64C, _, a, b])
    (h := ⟨[lu], [.sort (.succ pu), .app (.const (nm "BEq") [pu]) (.bvar 0), .bvar 1, .bvar 2], boolTy⟩)
    (htabI _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE hty_u64C) (.cons (hty_instB_u htabE heqsE hBuf hG htabI) (.cons ha (.cons hb .nil))))

theorem hty_beqN {a b : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC) :
    HasTy tab eqs [] (beqNatC a b) boolTy :=
  HasTy.head (n := nm2 "BEq" "beq") (us := [.zero]) (as := [natC, _, a, b])
    (h := ⟨[lu], [.sort (.succ pu), .app (.const (nm "BEq") [pu]) (.bvar 0), .bvar 1, .bvar 2], boolTy⟩)
    (htabI _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE hty_natC) (.cons (hty_instB_n htabE heqsE hBuf hG htabI) (.cons ha (.cons hb .nil))))

theorem hty_eqB {x : Expr} (hx : HasTy tab eqs [] x boolTy) : HasTy tab eqs [] (eqBC x) (.sort .zero) :=
  HasTy.head (n := nm "Eq") (us := [AddOne.L1]) (as := [boolTy, x, boolC true])
    (h := ⟨[lu1], [.sort (.param lu1), .bvar 0, .bvar 1], .sort .zero⟩) (htabI _ _ (by decide +kernel)) rfl
    (.cons (TabMono.hasTy_mono2 htabE heqsE (ty0 (by decide +kernel))) (.cons hx
      (.cons (TabMono.hasTy_mono2 htabE heqsE (ty0 (e := boolC true) (T := boolTy) (by decide +kernel))) .nil)))

theorem hty_deqU {a b : Expr} (ha : HasTy tab eqs [] a u64C) (hb : HasTy tab eqs [] b u64C) :
    HasTy tab eqs [] (deqUC a b) (.app (.const (nm "Decidable") []) (eqBC (beqUC a b))) :=
  HasTy.head (n := nm2 "deq" "u64") (us := []) (as := [a, b])
    (h := ⟨[], [u64C, u64C], .app (.const (nm "Decidable") []) (eqBC (beqUC (.bvar 1) (.bvar 0)))⟩)
    (htabI _ _ (by decide +kernel)) rfl (.cons ha (.cons hb .nil))

theorem hty_deqN {a b : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC) :
    HasTy tab eqs [] (deqNC a b) (.app (.const (nm "Decidable") []) (eqBC (beqNatC a b))) :=
  HasTy.head (n := nm2 "deq" "nat") (us := []) (as := [a, b])
    (h := ⟨[], [natC, natC], .app (.const (nm "Decidable") []) (eqBC (beqNatC (.bvar 1) (.bvar 0)))⟩)
    (htabI _ _ (by decide +kernel)) rfl (.cons ha (.cons hb .nil))

theorem hty_natBeq {a b : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC) :
    HasTy tab eqs [] (natBeqC a b) boolTy :=
  HasTy.head (n := nm2 "Nat" "beq") (us := []) (as := [a, b]) (h := ⟨[], [natC, natC], boolTy⟩)
    (htabI _ _ (by decide +kernel)) rfl (.cons ha (.cons hb .nil))

theorem cong_natBeq {a b a' b' : Expr} (ha : HasTy tab eqs [] a natC) (hb : HasTy tab eqs [] b natC)
    (c1 : Conv tab eqs thms [] a a' natC) (c2 : Conv tab eqs thms [] b b' natC) :
    Conv tab eqs thms [] (natBeqC a b) (natBeqC a' b') boolTy :=
  .cong (h := .const (nm2 "Nat" "beq") []) (Ts := [natC, natC]) (hty_natBeq htabE heqsE hBuf hG htabI ha hb)
    (.cons c1 (.cons c2 .nil))

theorem conv_natBeq : ∀ a b : Nat, Conv tab eqs thms [] (natBeqC (litC a) (litC b)) (boolC (a == b)) boolTy
  | 0, 0 => by
    have c1 := cong_natBeq htabE heqsE hBuf hG htabI .lit .lit .lit0 .lit0
    have c2 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := beqZZ) (as := []) (hG _ (by simp [thmsI, thmsIte])) .nil
    have := Conv.trans c1 c2
    simp only [beqZZ, boolC, substB, natBeqC, if_true] at this ⊢
    exact this
  | 0, b + 1 => by
    have c1 := cong_natBeq htabE heqsE hBuf hG htabI .lit .lit .lit0 (.litS (k := b))
    have c2 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := beqZS) (as := [litC b]) (hG _ (by simp [thmsI, thmsIte]))
      (.cons .lit .nil)
    have := Conv.trans c1 c2
    simp only [beqZS, boolC, substB, natBeqC, substB_apps, Tiny.succC, List.map_cons, List.map_nil, litC] at this ⊢
    simpa using this
  | a + 1, 0 => by
    have c1 := cong_natBeq htabE heqsE hBuf hG htabI .lit .lit (.litS (k := a)) .lit0
    have c2 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := beqSZ) (as := [litC a]) (hG _ (by simp [thmsI, thmsIte]))
      (.cons .lit .nil)
    have := Conv.trans c1 c2
    simp only [beqSZ, boolC, substB, natBeqC, substB_apps, Tiny.succC, List.map_cons, List.map_nil, litC] at this ⊢
    simpa using this
  | a + 1, b + 1 => by
    have c1 := cong_natBeq htabE heqsE hBuf hG htabI .lit .lit (.litS (k := a)) (.litS (k := b))
    have c2 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := beqSS) (as := [litC a, litC b])
      (hG _ (by simp [thmsI, thmsIte])) (.cons .lit (.cons .lit .nil))
    simp only [beqSS, natBeqC, substB_apps, substB, Tiny.succC, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at c2
    have c3 := conv_natBeq a b
    have := Conv.trans c1 (Conv.trans (by simpa [natBeqC, Tiny.succC, litC] using c2) c3)
    simpa [litC] using this
/-- the closing step of an `ite` on a Boolean literal -/
theorem conv_condB {s : Sh} (hs : baseSh s = true) (bb : Bool) {t e : Expr}
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    Conv tab eqs thms [] (condTC (trS s) (boolC bb) t e) (if bb then t else e) (trS s) := by
  have hm := iteT_mem hs
  cases bb with
  | true =>
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condTT s) (as := [t, e]) (hG _ hm.2.1)
      (.cons ht (.cons he .nil))
    simpa [condTT, condTC, substB_apps, substB, trS_sub, boolC] using c3
  | false =>
    have c3 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := condFT s) (as := [t, e]) (hG _ hm.2.2.1)
      (.cons ht (.cons he .nil))
    simpa [condFT, condTC, substB_apps, substB, trS_sub, boolC] using c3

/-- `ite (x == y = true) (deq.u64 x y) t e` on encoded operands -/
theorem conv_iteBeq {s : Sh} (hs : baseSh s = true) (x y : Nat) (hx : x < big) (hy : y < big) {t e : Expr}
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    Conv tab eqs thms [] (iteTC (trS s) (eqBC (beqUC (u64ofC (litC x)) (u64ofC (litC y))))
      (deqUC (u64ofC (litC x)) (u64ofC (litC y))) t e) (if (x == y) then t else e) (trS s) := by
  have c1 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := iteBeqT s) (as := [litC x, litC y, t, e])
    (hG _ (beq_mem hs).1) (.cons .lit (.cons .lit (.cons ht (.cons he .nil))))
  simp only [iteBeqT, iteTC, condTC, eqBC, beqUC, instBC, deqUC, natBeqC, natModC, ofNatNatC, u64ofC, litC, substB_apps,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, substB,
    List.getD_cons_succ, List.getD_cons_zero, trS_sub, NanoDen.u64C, Tiny.natC, substB_const, ofNatC, boolC, boolTy, if_true] at c1
  have hx' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC x) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have hy' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC y) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have cb : Conv tab eqs thms [] (natBeqC (natModC (litC x) (ofNatNatC (litC big))) (natModC (litC y) (ofNatNatC (litC big))))
      (boolC (x == y)) boolTy :=
    .trans (cong_natBeq htabE heqsE hBuf hG htabI (TabMono.hasTy_mono2 htabE heqsE hx') (TabMono.hasTy_mono2 htabE heqsE hy')
      (libC htabE heqsE hBuf hG (conv_mod x big hx)) (libC htabE heqsE hBuf hG (conv_mod y big hy)))
      (conv_natBeq htabE heqsE hBuf hG htabI x y)
  have hT := hty_trS htabE heqsE hBuf hs
  have c2 : Conv tab eqs thms [] (condTC (trS s) (natBeqC (natModC (litC x) (ofNatNatC (litC big))) (natModC (litC y) (ofNatNatC (litC big)))) t e)
      (condTC (trS s) (boolC (x == y)) t e) (trS s) :=
    .cong (h := .const (nm "cond") [AddOne.L1]) (Ts := [.sort AddOne.L1, boolTy, trS s, trS s])
      (hty_condT htabE heqsE hBuf hs (hty_natBeq htabE heqsE hBuf hG htabI (TabMono.hasTy_mono2 htabE heqsE hx')
        (TabMono.hasTy_mono2 htabE heqsE hy')) ht he)
      (.cons (.refl hT) (.cons cb (.cons (.refl ht) (.cons (.refl he) .nil))))
  refine .trans ?_ (.trans c2 (conv_condB htabE heqsE hBuf hG htabI hs _ ht he))
  simpa [iteTC, condTC, eqBC, beqUC, instBC, deqUC, natBeqC, natModC, ofNatNatC, u64ofC, litC, NanoDen.u64C, Tiny.natC,
    ofNatC, boolC, boolTy] using c1

/-- `ite (x == y = true) (deq.nat x y) t e` on literals -/
theorem conv_iteBeqN {s : Sh} (hs : baseSh s = true) (x y : Nat) {t e : Expr}
    (ht : HasTy tab eqs [] t (trS s)) (he : HasTy tab eqs [] e (trS s)) :
    Conv tab eqs thms [] (iteTC (trS s) (eqBC (beqNatC (litC x) (litC y))) (deqNC (litC x) (litC y)) t e)
      (if (x == y) then t else e) (trS s) := by
  have c1 := Conv.inst (tab := tab) (eqs := eqs) (Γ := []) (t := iteBeqNT s) (as := [litC x, litC y, t, e])
    (hG _ (beq_mem hs).2) (.cons .lit (.cons .lit (.cons ht (.cons he .nil))))
  simp only [iteBeqNT, iteTC, condTC, eqBC, beqNatC, instBC, deqNC, natBeqC, litC, substB_apps,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, substB,
    List.getD_cons_succ, List.getD_cons_zero, trS_sub, Tiny.natC, substB_const, boolC, boolTy, if_true] at c1
  have hT := hty_trS htabE heqsE hBuf hs
  have c2 : Conv tab eqs thms [] (condTC (trS s) (natBeqC (litC x) (litC y)) t e) (condTC (trS s) (boolC (x == y)) t e) (trS s) :=
    .cong (h := .const (nm "cond") [AddOne.L1]) (Ts := [.sort AddOne.L1, boolTy, trS s, trS s])
      (hty_condT htabE heqsE hBuf hs (hty_natBeq htabE heqsE hBuf hG htabI .lit .lit) ht he)
      (.cons (.refl hT) (.cons (conv_natBeq htabE heqsE hBuf hG htabI x y) (.cons (.refl ht) (.cons (.refl he) .nil))))
  refine .trans ?_ (.trans c2 (conv_condB htabE heqsE hBuf hG htabI hs _ ht he))
  simpa [iteTC, condTC, eqBC, beqNatC, instBC, deqNC, natBeqC, litC, Tiny.natC, boolC, boolTy] using c1
end natLt
end conv


/-! ## the branch aux heads -/

def isKb : Name → Bool
  | .str (.str .anonymous "kb") _ => true
  | _ => false

/-- every stored branch equation's aux def is a head of the table, at the equation's telescope (a Bool check) -/
def KbHeads (tab : Tab) (thms : List Thm) : Prop :=
  ∀ t ∈ thms, ∀ n, t.n = n.str "eq" → isKb n = true → tab n = some ⟨[], t.Ts, t.S⟩

section heads
variable {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) {eqs : List (Expr × Expr)}
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩) {encB : List UInt64 → Expr}
  (henc : ∀ ws, HasTy tab eqs [] (encB ws) (trS .bf)) (htabI : ∀ n hd, headsI.lookup n = some hd → tab n = some hd)
  (hlev : levEq ∈ eqs)
include htabE heqsE hBuf henc htabI hlev

theorem argsTy_flat : ∀ (ws : List ExprSpec.V) (done : List Expr), (∀ w ∈ ws, flatSh (valSh w) = true) →
    ArgsTy tab eqs [] [] [] (ws.map (fun v => trS (valSh v))) (ws.map (encV encB)) done
  | [], _, _ => .nil
  | w :: ws, done, hf => by
    have hw := hf w List.mem_cons_self
    refine .cons ?_ (argsTy_flat ws _ (fun v hv => hf v (List.mem_cons_of_mem _ hv)))
    rw [trS_fix]; exact hty_flat htabE heqsE htabI henc hlev w hw

theorem hty_kb {n : Name} {ws : List ExprSpec.V} {s : Sh} (hs : baseSh s = true)
    (hk : tab n = some ⟨[], ws.map (fun v => trS (valSh v)), trS s⟩) (hw : ∀ w ∈ ws, flatSh (valSh w) = true) :
    HasTy tab eqs [] (Engine.apps (.const n []) (ws.map (encV encB))) (trS s) := by
  have := HasTy.head (us := []) (as := ws.map (encV encB)) hk rfl (argsTy_flat htabE heqsE hBuf henc htabI hlev ws [] hw)
  rwa [trS_fix] at this
end heads

/-- replacing the operands of the condition and of its instance by terms with the same denotations -/
theorem den_ite_swap {env : Env} {M : Model V env} {φ ρ} {H T0 Lh Dh P Q a1 a2 b1 b2 K1 K2 : Expr} {X Xa Xb : V}
    (hd : Denotes M.cval env φ ρ (Engine.apps H [T0, Engine.apps Lh [P, Q, a1, b1], Engine.apps Dh [a1, b1], K1, K2]) X)
    (ha1 : Denotes M.cval env φ ρ a1 Xa) (ha2 : Denotes M.cval env φ ρ a2 Xa)
    (hb1 : Denotes M.cval env φ ρ b1 Xb) (hb2 : Denotes M.cval env φ ρ b2 Xb) :
    Denotes M.cval env φ ρ (Engine.apps H [T0, Engine.apps Lh [P, Q, a2, b2], Engine.apps Dh [a2, b2], K1, K2]) X := by
  obtain ⟨F, zs, dF, dz, rfl⟩ := apps_inv hd
  cases dz with
  | cons d0 dz => cases dz with
    | cons dc dz => cases dz with
      | cons dd dz =>
        have dc' := den_apps_last2 (L := [P, Q]) (f1 := a2) (f2 := b2) (by simpa [Engine.apps] using dc) ha1 ha2 hb1 hb2
        have dd' := den_apps_last2 (L := []) (f1 := a2) (f2 := b2) (by simpa [Engine.apps] using dd) ha1 ha2 hb1 hb2
        exact den_apps dF (.cons d0 (.cons (by simpa [Engine.apps] using dc') (.cons (by simpa [Engine.apps] using dd') dz)))

/-- the same for an `==` condition `Eq Bo (beq P Q a b) tt` and its instance `deq a b` -/
theorem den_ite_swapEq {env : Env} {M : Model V env} {φ ρ} {H T0 Eh Bo Bh P Q tt Dh a1 a2 b1 b2 K1 K2 : Expr} {X Xa Xb : V}
    (hd : Denotes M.cval env φ ρ (Engine.apps H [T0, Engine.apps Eh [Bo, Engine.apps Bh [P, Q, a1, b1], tt],
      Engine.apps Dh [a1, b1], K1, K2]) X)
    (ha1 : Denotes M.cval env φ ρ a1 Xa) (ha2 : Denotes M.cval env φ ρ a2 Xa)
    (hb1 : Denotes M.cval env φ ρ b1 Xb) (hb2 : Denotes M.cval env φ ρ b2 Xb) :
    Denotes M.cval env φ ρ (Engine.apps H [T0, Engine.apps Eh [Bo, Engine.apps Bh [P, Q, a2, b2], tt],
      Engine.apps Dh [a2, b2], K1, K2]) X := by
  obtain ⟨F, zs, dF, dz, rfl⟩ := apps_inv hd
  cases dz with
  | cons d0 dz => cases dz with
    | cons dc dz => cases dz with
      | cons dd dz =>
        obtain ⟨G, ws, dG, dw, rfl⟩ := apps_inv dc
        cases dw with
        | cons w0 dw => cases dw with
          | cons wq dw =>
            have wq' := den_apps_last2 (L := [P, Q]) (f1 := a2) (f2 := b2) (by simpa [Engine.apps] using wq) ha1 ha2 hb1 hb2
            have dc' : Denotes M.cval env φ ρ (Engine.apps Eh [Bo, Engine.apps Bh [P, Q, a2, b2], tt]) _ :=
              den_apps dG (.cons w0 (.cons (by simpa [Engine.apps] using wq') dw))
            have dd' := den_apps_last2 (L := []) (f1 := a2) (f2 := b2) (by simpa [Engine.apps] using dd) ha1 ha2 hb1 hb2
            exact den_apps dF (.cons d0 (.cons dc' (.cons (by simpa [Engine.apps] using dd') dz)))

theorem apps_spine : ∀ e : X, ExprSpec.apps (ExprSpec.spine e).1 (ExprSpec.spine e).2 = e
  | .app f a => by
    have := apps_spine f
    simp only [ExprSpec.spine]
    rw [show ExprSpec.apps (ExprSpec.spine f).1 ((ExprSpec.spine f).2 ++ [a]) =
      .app (ExprSpec.apps (ExprSpec.spine f).1 (ExprSpec.spine f).2) a by simp [ExprSpec.apps, List.foldl_append], this]
  | .bv _ | .c _ _ | .nat _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ => rfl

theorem trName_ite : trName "ite" = nm "ite" := by decide +kernel
theorem trName_pmk : trName "Prod.mk" = nm2 "Prod" "mk" := by decide +kernel
theorem trName_lt : trName "LT.lt" = nm2 "LT" "lt" := by decide +kernel
theorem trName_iltu : trName "instLTUInt64" = nm "instLTUInt64" := by decide +kernel
theorem trName_declt : trName "UInt64.decLt" = nm2 "UInt64" "decLt" := by decide +kernel
theorem natName_eq : natName = nm "Nat" := rfl
theorem trName_eqq : trName "Eq" = nm "Eq" := by decide +kernel
theorem trName_beq : trName "BEq.beq" = nm2 "BEq" "beq" := by decide +kernel
theorem trName_ibeq : trName "instBEqOfDecidableEq" = nm "instBEqOfDecidableEq" := by decide +kernel
theorem trName_ideqU : trName "instDecidableEqUInt64" = nm "instDecidableEqUInt64" := by decide +kernel
theorem trName_ideqn : trName "instDecidableEqNat" = nm "instDecidableEqNat" := by decide +kernel
theorem trName_ideqb : trName "instDecidableEqBool" = nm "instDecidableEqBool" := by decide +kernel
theorem trName_bool : trName "Bool" = nm "Bool" := by decide +kernel
theorem trName_btrue : trName "Bool.true" = nm2 "Bool" "true" := by decide +kernel
theorem trName_iltn : trName "instLTNat" = nm "instLTNat" := by decide +kernel
theorem trName_decltn : trName "Nat.decLt" = nm2 "Nat" "decLt" := by decide +kernel

theorem decHead_eq {d : X} {n : String} (h : decHead d = n) (hn : n ≠ "") :
    ∃ a b, d = ExprSpec.apps (.c n []) [a, b] := by
  unfold decHead at h
  split at h
  · rename_i n' a b hsp
    subst h
    exact ⟨a, b, by rw [← apps_spine d, hsp]⟩
  · exact absurd h.symm hn

theorem N_c {Γ : List Sh} {n : String} {ls : List Nat} : N Γ (.c n ls) = .const (trName n) (ls.map trLevel) := rfl

theorem decOf_eqU {n m : Name} {us vs : List Level} {T Bo I na nb tt nd : Expr} (hT : T = .const (trName "UInt64") []) :
    decOf (Engine.apps (.const n us) [Bo, Engine.apps (.const m vs) [T, I, na, nb], tt]) nd =
      Engine.apps (.const (nm2 "deq" "u64") []) [na, nb] := by
  subst hT
  have h1 : trName "UInt64" = nm "UInt64" := by decide +kernel
  have h2 : (nm "UInt64" = nm "Nat") = False := by simp [nm]
  simp [decOf, Engine.apps, h1, h2]

theorem decOf_eqN {n m : Name} {us vs : List Level} {T Bo I na nb tt nd : Expr} (hT : T = .const (trName "Nat") []) :
    decOf (Engine.apps (.const n us) [Bo, Engine.apps (.const m vs) [T, I, na, nb], tt]) nd =
      Engine.apps (.const (nm2 "deq" "nat") []) [na, nb] := by
  subst hT
  have : trName "Nat" = nm "Nat" := by decide +kernel
  simp [decOf, Engine.apps, this]

theorem decOf_apps {n : Name} {us : List Level} {T I na nb h x y : Expr} :
    decOf (Engine.apps (.const n us) [T, I, na, nb]) (Engine.apps h [x, y]) = Engine.apps h [na, nb] := rfl

/-- what the shape check knows about a checked `ite` -/
theorem ite_shape {sig : String → Option (List Sh × Sh)} {k : Nat} {Γ : List Sh} {ls : List Nat} {T c d t e : X}
    {sh : Sh} (hx : xsh sig (k + 1) Γ (ExprSpec.apps (.c "ite" ls) [T, c, d, t, e]) = some sh) :
    ∃ A B A' B', ((c = ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B] ∧
      d = ExprSpec.apps (.c "UInt64.decLt" []) [A', B'] ∧ xsh sig k Γ A = some .uw ∧ xsh sig k Γ B = some .uw) ∨
      (c = ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B] ∧
      d = ExprSpec.apps (.c "Nat.decLt" []) [A', B'] ∧ xsh sig k Γ A = some .nt ∧ xsh sig k Γ B = some .nt) ∨
      (c = ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0])
          [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []] ∧
      d = ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'] ∧ xsh sig k Γ A = some .uw ∧ xsh sig k Γ B = some .uw) ∨
      (c = ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0])
          [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B],
          .c "Bool.true" []] ∧
      d = ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'] ∧ xsh sig k Γ A = some .nt ∧ xsh sig k Γ B = some .nt)) ∧
      xsh sig k Γ t = some sh ∧ xsh sig k Γ e = some sh ∧ baseSh sh = true ∧ ls = [1] ∧ T = shTy sh := by
  rw [xsh_apps] at hx
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c] at hx
  split at hx
  · rename_i a b ha hb
    split at hx
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hfa, hic⟩ := hc
      cases hx
      unfold iteCond at hic
      split at hic
      · rename_i ls' T' I A B hsp
        simp only [decide_eq_true_eq] at hic
        rcases hic with ⟨rfl, rfl, rfl, hd, hA, hB⟩ | ⟨rfl, rfl, rfl, hd, hA, hB⟩
        · obtain ⟨A', B', rfl⟩ := decHead_eq hd (by decide)
          exact ⟨A, B, A', B', .inl ⟨by rw [← apps_spine c, hsp], rfl, hA, hB⟩, ha, hb, hfa, rfl, rfl⟩
        · obtain ⟨A', B', rfl⟩ := decHead_eq hd (by decide)
          exact ⟨A, B, A', B', .inr (.inl ⟨by rw [← apps_spine c, hsp], rfl, hA, hB⟩), ha, hb, hfa, rfl, rfl⟩
      · rename_i ls' Bo q tt hsp
        split at hic
        · rename_i ls2 T2 I A B hsq
          simp only [decide_eq_true_eq] at hic
          obtain ⟨rfl, rfl, rfl, rfl, hd, hc⟩ := hic
          obtain ⟨A', B', rfl⟩ := decHead_eq hd (by decide)
          have hq : q = ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B] := by rw [← apps_spine q, hsq]
          subst hq
          rcases hc with ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩
          · exact ⟨A, B, A', B', .inr (.inr (.inl ⟨by rw [← apps_spine c, hsp], rfl, hA, hB⟩)), ha, hb, hfa, rfl, rfl⟩
          · exact ⟨A, B, A', B', .inr (.inr (.inr ⟨by rw [← apps_spine c, hsp], rfl, hA, hB⟩)), ha, hb, hfa, rfl, rfl⟩
        · cases hic
      · cases hic
    · cases hx
  · cases hx

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
  (hG : ∀ t ∈ thmsI, t ∈ thms)
  (hK : KbHeads tab thms) (htabI : ∀ n hd, headsI.lookup n = some hd → tab n = some hd)
  (henc : ∀ ws, HasTy tab eqs [] (encB ws) (trS .bf)) (hlev : levEq ∈ eqs)
include acc hP hnat htab heqs hthms hps htabE heqsE hG hK htabI henc hlev

/-- **`ite` on a UInt64 `<`**, either branch -/
theorem case_ite (bb : Bool) {vs : List ExprSpec.V} {ls : List Nat} {T c d t e : X} {r : ExprSpec.V}
    (hrb : GenR.RB M φ encB o kf thms vs c bb) (hbr : GenR.R M φ encB o kf thms vs (if bb then t else e) r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "ite" ls) [T, c, d, t, e]) r := by
  have hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩ := htabI _ _ (by decide +kernel)
  refine R_spine_intro (by decide) (fun hfl sh hnc hx haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
  obtain ⟨A, B, A', B', hform, ht, he, hfa, rfl, rfl⟩ := ite_shape hx
  rcases hform with ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩
  rotate_left 2
  ·   -- the operands' facts
      obtain ⟨x, y, hRa, hRb, hbb⟩ : ∃ x y, GenR.R M φ encB o (k + 1) thms vs A (.w x) ∧
          GenR.R M φ encB o (k + 1) thms vs B (.w y) ∧ bb = (x == y) := by
        rcases hrb with ⟨ls0, T0, I0, a0, b0, x, y, hc0, -⟩ | ⟨ls0, T0, I0, a0, b0, x, y, hc0, -⟩ |
            ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, e1, -, h1, h2, hb⟩ | ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, e1, -, h1, h2, hb⟩
        rotate_left 2
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, hq, -⟩ := h
          obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hq
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          exact ⟨x, y, h1, h2, hb⟩
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, hq, -⟩ := h
          obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hq
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          have := ev_sh hps e1 k .uw hA; simp [valSh] at this
        all_goals (have := (Bridge.Real.NanoTiny.apps_c_inj hc0).1; simp at this)
      have hE : ExprSpec.apps (.c "ite" [1]) [shTy sh, ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []],
          ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'], t, e] =
          .app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []]))
            (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e := rfl
      have hargs := noNC_args hnc
      rw [Bridge.Real.NanoTiny.spine_c] at hargs
      have hnc_c := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnt := hargs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hne := hargs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hcargs := noNC_args hnc_c
      rw [Bridge.Real.NanoTiny.spine_c] at hcargs
      have hnq := hcargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hqargs := noNC_args hnq
      rw [Bridge.Real.NanoTiny.spine_c] at hqargs
      have hnA := hqargs A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnB := hqargs B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [hE] at haux ⊢
      rw [auxEqs] at haux
      simp only [xsh_mono ht] at haux
      -- the aux facts
      have hLt := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "Eq") (by decide)
        [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []] (.c "Eq" [1]) rfl
      have hLq := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "BEq.beq") (by decide)
        [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B] (.c "BEq.beq" [0]) rfl
      have hauxA : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) A, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [hLq, h'])))
      have hauxB : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) B, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [hLq, h'])))
      have hkT : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) true) (vs.map valSh) sh (N (vs.map valSh) t) ∈ thms := haux _ (by simp)
      have hkE : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) false) (vs.map valSh) sh (N (vs.map valSh) e) ∈ thms := haux _ (by simp)
      have hauxt : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) t, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      have hauxe : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) e, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      -- the operands and the branch
      obtain ⟨Xa, dA, eA⟩ := R_main hnA hRa hfl .uw (xsh_mono hA) hauxA ρ
      obtain ⟨Xb, dB, eB⟩ := R_main hnB hRb hfl .uw (xsh_mono hB) hauxB ρ
      have hbr' := R_main (e := if bb then t else e) (by cases bb <;> simpa) hbr hfl sh
        (by cases bb <;> simpa using xsh_mono (by assumption)) (by cases bb <;> simpa using (by assumption)) ρ
      -- the branch heads and equations at the env's encodings
      have hflr : ∀ v ∈ vs.reverse, flatSh (valSh v) = true := fun v hv => hfl v (List.mem_reverse.1 hv)
      have hTs : ∀ (b : Bool) (rhs : Expr), (auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs).Ts =
          vs.reverse.map (fun v => trS (valSh v)) := by intro b rhs; simp [auxThm, List.map_reverse]
      have hkb : ∀ (b : Bool) (rhs : Expr), auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs ∈ thms →
          HasTy tab eqs [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB))) (trS sh) ∧
          Conv tab eqs thms [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB)))
            (substB (vs.map (encV encB)) rhs) (trS sh) := by
        intro b rhs hm
        have hk := hK _ hm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) rfl (by cases b <;> rfl)
        rw [hTs] at hk
        refine ⟨hty_kb htabE heqsE hBuf henc htabI hlev hfa hk hflr, ?_⟩
        have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
          (as := vs.reverse.map (encV encB)) hm (hTs b rhs ▸ argsC_enc (hty_flat htabE heqsE htabI henc hlev) _ hflr)
        have e1 : (vs.reverse.map (encV encB)).reverse = vs.map (encV encB) := by simp [List.map_reverse]
        simp only [auxThm, e1, substB_apps] at c
        rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst] at c
        simpa [List.map_reverse] using c
      obtain ⟨htT, cT⟩ := hkb true _ hkT
      obtain ⟨htE, cE⟩ := hkb false _ hkE
      -- the closed `ite`, then the stored branch equation
      have hx' := x.toNat_lt; have hy' := y.toNat_lt
      have ci := conv_iteBeq htabE heqsE hBuf (fun t' h' => hG t' h') htabI hfa x.toNat y.toNat hx' hy' htT htE
      have hlt : (x.toNat == y.toNat) = (x == y) := by rw [Bool.eq_iff_iff]; simp [beq_iff_eq, UInt64.toNat_inj]
      obtain ⟨X, d1, d2⟩ : ∃ X, Denotes M.cval env φ ρ (iteTC (trS sh) (eqBC (beqUC (u64ofC (litC x.toNat)) (u64ofC (litC y.toNat))))
          (deqUC (u64ofC (litC x.toNat)) (u64ofC (litC y.toNat)))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) true) []) (vs.reverse.map (encV encB)))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [U, ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) false) []) (vs.reverse.map (encV encB)))) X ∧
          Denotes M.cval env φ ρ (substB (vs.map (encV encB)) (N (vs.map valSh) (if bb then t else e))) X := by
        have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
        cases bb with
        | true =>
          have hxy : (x.toNat == y.toNat) = true := by rw [hlt]; exact hbb.symm
          rw [if_pos hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cT)
          exact ⟨X, d1, by simpa using d2⟩
        | false =>
          have hxy : ¬ (x.toNat == y.toNat) = true := by rw [hlt, ← hbb]; simp
          rw [if_neg hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cE)
          exact ⟨X, d1, by simpa using d2⟩
      obtain ⟨Y, dY1, dY2⟩ := hbr'
      obtain rfl := Denotes_functional d2 dY1
      refine ⟨X, ?_, dY2⟩
      -- the normal form of the `ite` at the env is the closed one with the operands in place of their values
      rw [N]
      simp only [substB_apps, List.map_cons, List.map_nil]
      rw [N_spine (n := "Eq") ⟨by decide, by decide⟩ _ (.c "Eq" [1]) rfl,
        N_spine (n := "instDecidableEqBool") ⟨by decide, by decide⟩ _ (.c "instDecidableEqBool" []) rfl]
      simp only [List.map_cons, List.map_nil, N_c]
      rw [N_spine (n := "BEq.beq") ⟨by decide, by decide⟩ _ (.c "BEq.beq" [0]) rfl]
      simp only [List.map_cons, List.map_nil, N_c, U]
      rw [N_spine (n := "instBEqOfDecidableEq") ⟨by decide, by decide⟩ _ (.c "instBEqOfDecidableEq" [0]) rfl]
      simp only [List.map_cons, List.map_nil, N_c]
      rw [decOf_eqU rfl]
      rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
      have hT : substB (vs.map (encV encB)) (tr (shTy sh)) = trS sh := trS_sub _ _
      rw [hT]
      simp only [substB_apps, List.map_cons, List.map_nil, List.map_reverse]
      refine den_ite_swapEq (a1 := u64ofC (litC x.toNat)) (b1 := u64ofC (litC y.toNat)) ?_ eA dA eB dB
      simpa [iteTC, eqBC, beqUC, instBC, deqUC, N, U, trName_ite, trName_eqq, trName_beq, trName_ibeq, trName_ideqU,
        trName_ideqb, trName_bool, trName_btrue, trName_u64, trLevel, substB, NanoDen.u64C, Engine.apps,
        List.map_reverse, AddOne.L1, boolTy, boolC] using d1
  ·   -- the operands' facts
      obtain ⟨x, y, hRa, hRb, hbb⟩ : ∃ x y, GenR.R M φ encB o (k + 1) thms vs A (.n x) ∧
          GenR.R M φ encB o (k + 1) thms vs B (.n y) ∧ bb = (x == y) := by
        rcases hrb with ⟨ls0, T0, I0, a0, b0, x, y, hc0, -⟩ | ⟨ls0, T0, I0, a0, b0, x, y, hc0, -⟩ |
            ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, e1, -, h1, h2, hb⟩ | ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, e1, -, h1, h2, hb⟩
        rotate_left 2
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, hq, -⟩ := h
          obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hq
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          have := ev_sh hps e1 k .nt hA; simp [valSh] at this
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, hq, -⟩ := h
          obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hq
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          exact ⟨x, y, h1, h2, hb⟩
        all_goals (have := (Bridge.Real.NanoTiny.apps_c_inj hc0).1; simp at this)
      have hE : ExprSpec.apps (.c "ite" [1]) [shTy sh, ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []],
          ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'], t, e] =
          .app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []]))
            (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e := rfl
      have hargs := noNC_args hnc
      rw [Bridge.Real.NanoTiny.spine_c] at hargs
      have hnc_c := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnt := hargs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hne := hargs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hcargs := noNC_args hnc_c
      rw [Bridge.Real.NanoTiny.spine_c] at hcargs
      have hnq := hcargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hqargs := noNC_args hnq
      rw [Bridge.Real.NanoTiny.spine_c] at hqargs
      have hnA := hqargs A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnB := hqargs B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [hE] at haux ⊢
      rw [auxEqs] at haux
      simp only [xsh_mono ht] at haux
      -- the aux facts
      have hLt := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "Eq") (by decide)
        [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []] (.c "Eq" [1]) rfl
      have hLq := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "BEq.beq") (by decide)
        [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B] (.c "BEq.beq" [0]) rfl
      have hauxA : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) A, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [hLq, h'])))
      have hauxB : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) B, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [hLq, h'])))
      have hkT : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) true) (vs.map valSh) sh (N (vs.map valSh) t) ∈ thms := haux _ (by simp)
      have hkE : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) false) (vs.map valSh) sh (N (vs.map valSh) e) ∈ thms := haux _ (by simp)
      have hauxt : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) t, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      have hauxe : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) e, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      -- the operands and the branch
      obtain ⟨Xa, dA, eA⟩ := R_main hnA hRa hfl .nt (xsh_mono hA) hauxA ρ
      obtain ⟨Xb, dB, eB⟩ := R_main hnB hRb hfl .nt (xsh_mono hB) hauxB ρ
      have hbr' := R_main (e := if bb then t else e) (by cases bb <;> simpa) hbr hfl sh
        (by cases bb <;> simpa using xsh_mono (by assumption)) (by cases bb <;> simpa using (by assumption)) ρ
      -- the branch heads and equations at the env's encodings
      have hflr : ∀ v ∈ vs.reverse, flatSh (valSh v) = true := fun v hv => hfl v (List.mem_reverse.1 hv)
      have hTs : ∀ (b : Bool) (rhs : Expr), (auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs).Ts =
          vs.reverse.map (fun v => trS (valSh v)) := by intro b rhs; simp [auxThm, List.map_reverse]
      have hkb : ∀ (b : Bool) (rhs : Expr), auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs ∈ thms →
          HasTy tab eqs [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB))) (trS sh) ∧
          Conv tab eqs thms [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB)))
            (substB (vs.map (encV encB)) rhs) (trS sh) := by
        intro b rhs hm
        have hk := hK _ hm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) b) rfl (by cases b <;> rfl)
        rw [hTs] at hk
        refine ⟨hty_kb htabE heqsE hBuf henc htabI hlev hfa hk hflr, ?_⟩
        have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
          (as := vs.reverse.map (encV encB)) hm (hTs b rhs ▸ argsC_enc (hty_flat htabE heqsE htabI henc hlev) _ hflr)
        have e1 : (vs.reverse.map (encV encB)).reverse = vs.map (encV encB) := by simp [List.map_reverse]
        simp only [auxThm, e1, substB_apps] at c
        rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst] at c
        simpa [List.map_reverse] using c
      obtain ⟨htT, cT⟩ := hkb true _ hkT
      obtain ⟨htE, cE⟩ := hkb false _ hkE
      -- the closed `ite`, then the stored branch equation
      have ci := conv_iteBeqN htabE heqsE hBuf (fun t' h' => hG t' h') htabI hfa x y htT htE
      obtain ⟨X, d1, d2⟩ : ∃ X, Denotes M.cval env φ ρ (iteTC (trS sh) (eqBC (beqNatC (litC x) (litC y)))
          (deqNC (litC x) (litC y))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) true) []) (vs.reverse.map (encV encB)))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [.c "Nat" [], ExprSpec.apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []], A, B], .c "Bool.true" []])) (ExprSpec.apps (.c "instDecidableEqBool" []) [A', B'])) t) e) false) []) (vs.reverse.map (encV encB)))) X ∧
          Denotes M.cval env φ ρ (substB (vs.map (encV encB)) (N (vs.map valSh) (if bb then t else e))) X := by
        have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
        cases bb with
        | true =>
          have hxy : (x == y) = true := hbb.symm
          rw [if_pos hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cT)
          exact ⟨X, d1, by simpa using d2⟩
        | false =>
          have hxy : ¬ (x == y) = true := by rw [← hbb]; simp
          rw [if_neg hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cE)
          exact ⟨X, d1, by simpa using d2⟩
      obtain ⟨Y, dY1, dY2⟩ := hbr'
      obtain rfl := Denotes_functional d2 dY1
      refine ⟨X, ?_, dY2⟩
      -- the normal form of the `ite` at the env is the closed one with the operands in place of their values
      rw [N]
      simp only [substB_apps, List.map_cons, List.map_nil]
      rw [N_spine (n := "Eq") ⟨by decide, by decide⟩ _ (.c "Eq" [1]) rfl,
        N_spine (n := "instDecidableEqBool") ⟨by decide, by decide⟩ _ (.c "instDecidableEqBool" []) rfl]
      simp only [List.map_cons, List.map_nil, N_c]
      rw [N_spine (n := "BEq.beq") ⟨by decide, by decide⟩ _ (.c "BEq.beq" [0]) rfl]
      simp only [List.map_cons, List.map_nil, N_c, U]
      rw [N_spine (n := "instBEqOfDecidableEq") ⟨by decide, by decide⟩ _ (.c "instBEqOfDecidableEq" [0]) rfl]
      simp only [List.map_cons, List.map_nil, N_c]
      rw [decOf_eqN rfl]
      rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
      have hT : substB (vs.map (encV encB)) (tr (shTy sh)) = trS sh := trS_sub _ _
      rw [hT]
      simp only [substB_apps, List.map_cons, List.map_nil, List.map_reverse]
      refine den_ite_swapEq (a1 := litC x) (b1 := litC y) ?_ eA dA eB dB
      simpa [iteTC, eqBC, beqNatC, instBC, deqNC, N, U, trName_ite, trName_eqq, trName_beq, trName_ibeq, trName_ideqn,
        trName_ideqb, trName_bool, trName_btrue, trName_nat, natName_eq, trLevel, substB, Tiny.natC, Engine.apps,
        List.map_reverse, AddOne.L1, boolTy, boolC] using d1
  rotate_left
  ·   -- the operands' facts
      obtain ⟨x, y, hRa, hRb, hbb⟩ : ∃ x y, GenR.R M φ encB o (k + 1) thms vs A (.n x) ∧
          GenR.R M φ encB o (k + 1) thms vs B (.n y) ∧ bb = decide (x < y) := by
        rcases hrb with ⟨ls0, T0, I0, a0, b0, x, y, hc0, e1, -, -, -, -⟩ | ⟨ls0, T0, I0, a0, b0, x, y, hc0, -, -, h1, h2, hb⟩ |
            ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, -⟩ | ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, -⟩
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          have := ev_sh hps e1 k .nt hA
          simp [valSh] at this
        · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
          simp only [List.cons.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          exact ⟨x, y, h1, h2, hb⟩
        all_goals (have := (Bridge.Real.NanoTiny.apps_c_inj hc0).1; simp at this)
      have hE : ExprSpec.apps (.c "ite" [1]) [shTy sh, ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B],
          ExprSpec.apps (.c "Nat.decLt" []) [A', B'], t, e] =
          .app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B]))
            (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e := rfl
      have hargs := noNC_args hnc
      rw [Bridge.Real.NanoTiny.spine_c] at hargs
      have hnc_c := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnt := hargs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hne := hargs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hcargs := noNC_args hnc_c
      rw [Bridge.Real.NanoTiny.spine_c] at hcargs
      have hnA := hcargs A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnB := hcargs B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [hE] at haux ⊢
      rw [auxEqs] at haux
      simp only [xsh_mono ht] at haux
      -- the aux facts
      have hLt := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "LT.lt") (by decide)
        [.c "Nat" [], .c "instLTNat" [], A, B] (.c "LT.lt" [0]) rfl
      have hauxA : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) A, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [h'])))
      have hauxB : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) B, t' ∈ thms := fun t' h' =>
        haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [h'])))
      have hkT : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) true) (vs.map valSh) sh (N (vs.map valSh) t) ∈ thms := haux _ (by simp)
      have hkE : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) false) (vs.map valSh) sh (N (vs.map valSh) e) ∈ thms := haux _ (by simp)
      have hauxt : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) t, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      have hauxe : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) e, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
      -- the operands and the branch
      obtain ⟨Xa, dA, eA⟩ := R_main hnA hRa hfl .nt (xsh_mono hA) hauxA ρ
      obtain ⟨Xb, dB, eB⟩ := R_main hnB hRb hfl .nt (xsh_mono hB) hauxB ρ
      have hbr' := R_main (e := if bb then t else e) (by cases bb <;> simpa) hbr hfl sh
        (by cases bb <;> simpa using xsh_mono (by assumption)) (by cases bb <;> simpa using (by assumption)) ρ
      -- the branch heads and equations at the env's encodings
      have hflr : ∀ v ∈ vs.reverse, flatSh (valSh v) = true := fun v hv => hfl v (List.mem_reverse.1 hv)
      have hTs : ∀ (b : Bool) (rhs : Expr), (auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs).Ts =
          vs.reverse.map (fun v => trS (valSh v)) := by intro b rhs; simp [auxThm, List.map_reverse]
      have hkb : ∀ (b : Bool) (rhs : Expr), auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs ∈ thms →
          HasTy tab eqs [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB))) (trS sh) ∧
          Conv tab eqs thms [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB)))
            (substB (vs.map (encV encB)) rhs) (trS sh) := by
        intro b rhs hm
        have hk := hK _ hm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) b) rfl (by cases b <;> rfl)
        rw [hTs] at hk
        refine ⟨hty_kb htabE heqsE hBuf henc htabI hlev hfa hk hflr, ?_⟩
        have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
          (as := vs.reverse.map (encV encB)) hm (hTs b rhs ▸ argsC_enc (hty_flat htabE heqsE htabI henc hlev) _ hflr)
        have e1 : (vs.reverse.map (encV encB)).reverse = vs.map (encV encB) := by simp [List.map_reverse]
        simp only [auxThm, e1, substB_apps] at c
        rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst] at c
        simpa [List.map_reverse] using c
      obtain ⟨htT, cT⟩ := hkb true _ hkT
      obtain ⟨htE, cE⟩ := hkb false _ hkE
      -- the closed `ite`, then the stored branch equation
      have ci := conv_iteLtN htabE heqsE hBuf (fun t' h' => hG t' h') htabI hfa x y htT htE
      have hlt : x < y ↔ x < y := Iff.rfl
      obtain ⟨X, d1, d2⟩ : ∃ X, Denotes M.cval env φ ρ (iteTC (trS sh) (ltNC (litC x) (litC y))
          (decNC (litC x) (litC y))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) true) []) (vs.reverse.map (encV encB)))
          (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B])) (ExprSpec.apps (.c "Nat.decLt" []) [A', B'])) t) e) false) []) (vs.reverse.map (encV encB)))) X ∧
          Denotes M.cval env φ ρ (substB (vs.map (encV encB)) (N (vs.map valSh) (if bb then t else e))) X := by
        have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
        cases bb with
        | true =>
          have hxy : x < y := hlt.1 (by simpa using hbb.symm)
          rw [if_pos hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cT)
          exact ⟨X, d1, by simpa using d2⟩
        | false =>
          have hxy : ¬ x < y := fun h => by simp [hlt.2 h] at hbb
          rw [if_neg hxy] at ci
          obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cE)
          exact ⟨X, d1, by simpa using d2⟩
      obtain ⟨Y, dY1, dY2⟩ := hbr'
      obtain rfl := Denotes_functional d2 dY1
      refine ⟨X, ?_, dY2⟩
      -- the normal form of the `ite` at the env is the closed one with the operands in place of their values
      rw [N]
      simp only [substB_apps, List.map_cons, List.map_nil]
      rw [N_spine (n := "LT.lt") ⟨by decide, by decide⟩ _ (.c "LT.lt" [0]) rfl,
        N_spine (n := "Nat.decLt") ⟨by decide, by decide⟩ _ (.c "Nat.decLt" []) rfl]
      simp only [List.map_cons, List.map_nil, N_c]
      rw [decOf_apps]
      rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
      have hT : substB (vs.map (encV encB)) (tr (shTy sh)) = trS sh := trS_sub _ _
      rw [hT]
      simp only [substB_apps, List.map_cons, List.map_nil, List.map_reverse]
      refine den_ite_swap (a1 := litC x) (b1 := litC y) ?_ eA dA eB dB
      simpa [iteTC, ltNC, decNC, N, U, trName_ite, trName_lt, trName_iltn, trName_decltn, trName_nat, trLevel, substB,
        Tiny.natC, natName_eq, Engine.apps, List.map_reverse, AddOne.L1] using d1
  -- the operands' facts
  obtain ⟨x, y, hRa, hRb, hbb⟩ : ∃ x y, GenR.R M φ encB o (k + 1) thms vs A (.w x) ∧
      GenR.R M φ encB o (k + 1) thms vs B (.w y) ∧ bb = decide (x < y) := by
    rcases hrb with ⟨ls0, T0, I0, a0, b0, x, y, hc0, -, -, h1, h2, hb⟩ | ⟨ls0, T0, I0, a0, b0, x, y, hc0, e1, -, -, -, -⟩ |
        ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, -⟩ | ⟨ls0, ls1, B0, T0, I0, a0, b0, tr0, x, y, hc0, -⟩
    · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
      simp only [List.cons.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h
      exact ⟨x, y, h1, h2, hb⟩
    · obtain ⟨-, -, h⟩ := Bridge.Real.NanoTiny.apps_c_inj hc0
      simp only [List.cons.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h
      have := ev_sh hps e1 k .uw hA
      simp [valSh] at this
    all_goals (have := (Bridge.Real.NanoTiny.apps_c_inj hc0).1; simp at this)
  have hE : ExprSpec.apps (.c "ite" [1]) [shTy sh, ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B],
      ExprSpec.apps (.c "UInt64.decLt" []) [A', B'], t, e] =
      .app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B]))
        (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e := rfl
  have hargs := noNC_args hnc
  rw [Bridge.Real.NanoTiny.spine_c] at hargs
  have hnc_c := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnt := hargs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hne := hargs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hcargs := noNC_args hnc_c
  rw [Bridge.Real.NanoTiny.spine_c] at hcargs
  have hnA := hcargs A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hnB := hcargs B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [hE] at haux ⊢
  rw [auxEqs] at haux
  simp only [xsh_mono ht] at haux
  -- the aux facts
  have hLt := auxEqs_spine_eq (sig := sigOf o) (k := k + 1) (Γ := vs.map valSh) (n := "LT.lt") (by decide)
    [U, .c "instLTUInt64" [], A, B] (.c "LT.lt" [0]) rfl
  have hauxA : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) A, t' ∈ thms := fun t' h' =>
    haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [h'])))
  have hauxB : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) B, t' ∈ thms := fun t' h' =>
    haux t' (List.mem_append_left _ (List.mem_append_left _ (by rw [hLt]; simp [h'])))
  have hkT : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) true) (vs.map valSh) sh (N (vs.map valSh) t) ∈ thms := haux _ (by simp)
  have hkE : auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) false) (vs.map valSh) sh (N (vs.map valSh) e) ∈ thms := haux _ (by simp)
  have hauxt : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) t, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
  have hauxe : ∀ t' ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) e, t' ∈ thms := fun t' h' => haux t' (by simp [h'])
  -- the operands and the branch
  obtain ⟨Xa, dA, eA⟩ := R_main hnA hRa hfl .uw (xsh_mono hA) hauxA ρ
  obtain ⟨Xb, dB, eB⟩ := R_main hnB hRb hfl .uw (xsh_mono hB) hauxB ρ
  have hbr' := R_main (e := if bb then t else e) (by cases bb <;> simpa) hbr hfl sh
    (by cases bb <;> simpa using xsh_mono (by assumption)) (by cases bb <;> simpa using (by assumption)) ρ
  -- the branch heads and equations at the env's encodings
  have hflr : ∀ v ∈ vs.reverse, flatSh (valSh v) = true := fun v hv => hfl v (List.mem_reverse.1 hv)
  have hTs : ∀ (b : Bool) (rhs : Expr), (auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs).Ts =
      vs.reverse.map (fun v => trS (valSh v)) := by intro b rhs; simp [auxThm, List.map_reverse]
  have hkb : ∀ (b : Bool) (rhs : Expr), auxThm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) b) (vs.map valSh) sh rhs ∈ thms →
      HasTy tab eqs [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB))) (trS sh) ∧
      Conv tab eqs thms [] (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) b) []) (vs.reverse.map (encV encB)))
        (substB (vs.map (encV encB)) rhs) (trS sh) := by
    intro b rhs hm
    have hk := hK _ hm (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) b) rfl (by cases b <;> rfl)
    rw [hTs] at hk
    refine ⟨hty_kb htabE heqsE hBuf henc htabI hlev hfa hk hflr, ?_⟩
    have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
      (as := vs.reverse.map (encV encB)) hm (hTs b rhs ▸ argsC_enc (hty_flat htabE heqsE htabI henc hlev) _ hflr)
    have e1 : (vs.reverse.map (encV encB)).reverse = vs.map (encV encB) := by simp [List.map_reverse]
    simp only [auxThm, e1, substB_apps] at c
    rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst] at c
    simpa [List.map_reverse] using c
  obtain ⟨htT, cT⟩ := hkb true _ hkT
  obtain ⟨htE, cE⟩ := hkb false _ hkE
  -- the closed `ite`, then the stored branch equation
  have hx' := x.toNat_lt; have hy' := y.toNat_lt
  have ci := conv_iteLt htabE heqsE hBuf (fun t' h' => hG t' h') hfa x.toNat y.toNat hx' hy' htT htE
  have hlt : x < y ↔ x.toNat < y.toNat := UInt64.lt_iff_toNat_lt
  obtain ⟨X, d1, d2⟩ : ∃ X, Denotes M.cval env φ ρ (iteTC (trS sh) (ltC (u64ofC (litC x.toNat)) (u64ofC (litC y.toNat)))
      (decC (u64ofC (litC x.toNat)) (u64ofC (litC y.toNat)))
      (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) true) []) (vs.reverse.map (encV encB)))
      (Engine.apps (.const (kbname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "ite" [1]) (shTy sh)) (ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B])) (ExprSpec.apps (.c "UInt64.decLt" []) [A', B'])) t) e) false) []) (vs.reverse.map (encV encB)))) X ∧
      Denotes M.cval env φ ρ (substB (vs.map (encV encB)) (N (vs.map valSh) (if bb then t else e))) X := by
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    cases bb with
    | true =>
      have hxy : x.toNat < y.toNat := hlt.1 (by simpa using hbb.symm)
      rw [if_pos hxy] at ci
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cT)
      exact ⟨X, d1, by simpa using d2⟩
    | false =>
      have hxy : ¬ x.toNat < y.toNat := fun h => by simp [hlt.2 h] at hbb
      rw [if_neg hxy] at ci
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 (.trans ci cE)
      exact ⟨X, d1, by simpa using d2⟩
  obtain ⟨Y, dY1, dY2⟩ := hbr'
  obtain rfl := Denotes_functional d2 dY1
  refine ⟨X, ?_, dY2⟩
  -- the normal form of the `ite` at the env is the closed one with the operands in place of their values
  rw [N]
  simp only [substB_apps, List.map_cons, List.map_nil]
  rw [N_spine (n := "LT.lt") ⟨by decide, by decide⟩ _ (.c "LT.lt" [0]) rfl,
    N_spine (n := "UInt64.decLt") ⟨by decide, by decide⟩ _ (.c "UInt64.decLt" []) rfl]
  simp only [List.map_cons, List.map_nil, N_c]
  rw [decOf_apps]
  rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
  have hT : substB (vs.map (encV encB)) (tr (shTy sh)) = trS sh := trS_sub _ _
  rw [hT]
  simp only [substB_apps, List.map_cons, List.map_nil, List.map_reverse]
  refine den_ite_swap (a1 := u64ofC (litC x.toNat)) (b1 := u64ofC (litC y.toNat)) ?_ eA dA eB dB
  simpa [iteTC, ltC, decC, N, U, trName_ite, trName_lt, trName_iltu, trName_declt, trName_u64, trLevel, substB,
    NanoDen.u64C, Engine.apps, List.map_reverse, AddOne.L1] using d1
/-- **a pair** -/
theorem case_pmk {vs : List ExprSpec.V} {ls : List Nat} {A B a b : X} {x y : ExprSpec.V}
    (hea : Ev (progOf o) vs a x) (heb : Ev (progOf o) vs b y)
    (hRa : GenR.R M φ encB o kf thms vs a x) (hRb : GenR.R M φ encB o kf thms vs b y) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Prod.mk" ls) [A, B, a, b]) (.p x y) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
  rw [xsh_apps] at hx
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c] at hx
  split at hx
  · rename_i sa sb ha hb
    split at hx
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hba, hbb⟩ := hc
      cases hx
      have hvx := ev_sh hps hea k sa ha
      have hvy := ev_sh hps heb k sb hb
      rw [noNC_apps] at hnc
      simp [noNC, outside] at hnc
      obtain ⟨-, -, hna, hnb⟩ := hnc
      have hA : ∀ e ∈ [shTy sa, shTy sb, a, b], ∀ t ∈ auxEqs (sigOf o) (k + 1) (vs.map valSh) e, t ∈ thms := by
        intro e he t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "Prod.mk") (by decide) _ _ rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ht⟩)
      obtain ⟨Xa, da, ea⟩ := R_main hna hRa hfl sa (xsh_mono ha) (hA a (by simp)) ρ
      obtain ⟨Xb, db, eb⟩ := R_main hnb hRb hfl sb (xsh_mono hb) (hA b (by simp)) ρ
      have hflp : flatSh (valSh (.p x y)) = true := by simp [valSh, flatSh, hvx, hvy, hba, hbb]
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, dX, -, -⟩ := sound hP hnat htab heqs h0 (hty_flat htabE heqsE htabI henc hlev _ hflp)
      refine ⟨X, ?_, dX⟩
      rw [N_spine (n := "Prod.mk") (by decide) _ _ rfl]
      simp only [List.map_cons, List.map_nil, substB_apps]
      have hT1 : substB (vs.map (encV encB)) (N (vs.map valSh) (shTy sa)) = trS sa := by
        rw [show N (vs.map valSh) (shTy sa) = trS sa from N_shTy hba]; exact trS_sub _ _
      have hT2 : substB (vs.map (encV encB)) (N (vs.map valSh) (shTy sb)) = trS sb := by
        rw [show N (vs.map valSh) (shTy sb) = trS sb from N_shTy hbb]; exact trS_sub _ _
      rw [hT1, hT2]
      have dX' : Denotes M.cval env φ ρ (Engine.apps (.const (nm2 "Prod" "mk") [.zero, .zero]) ([trS sa, trS sb] ++
          [encV encB x, encV encB y])) X := by simpa [encV, hvx, hvy, Engine.apps] using dX
      have := den_apps_last2 dX' ea da eb db
      simp only [GenNorm.N, trLevel, List.map_cons, List.map_nil, substB]
      rw [trName_pmk]
      simpa [Engine.apps] using this
    · cases hx
  · cases hx

/-- **`Prod.casesOn`**: the aux equation at the env's and the components' encodings, the projections of the pair -/
theorem case_cases (hsf : SigFlat (sigOf o)) {vs : List ExprSpec.V} {ls : List Nat} {A B Mo v T1 T2 body : X} {x y r : ExprSpec.V}
    (hev : Ev (progOf o) vs v (.p x y)) (hRv : GenR.R M φ encB o kf thms vs v (.p x y))
    (hRb : GenR.R M φ encB o kf thms (y :: x :: vs) body r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Prod.casesOn" ls) [A, B, Mo, v, .lam T1 (.lam T2 body)]) r := by
  have hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩ := htabI _ _ (by decide +kernel)
  refine R_spine_intro (by decide) (fun hfl sh hnc hx haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
  rw [xsh_apps] at hx
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c] at hx
  split at hx
  · rename_i l r' hvs
    split at hx
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      have hE : ExprSpec.apps (.c "Prod.casesOn" ls) [shTy l, shTy r', Mo, v, .lam (shTy l) (.lam (shTy r') body)] = (ExprSpec.X.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) (shTy l)) (shTy r')) Mo) v) (.lam (shTy l) (.lam (shTy r') body))) := rfl
      rw [hE] at hnc haux ⊢
      simp only [noNC, Bool.and_eq_true] at hnc
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, hnv⟩, -, -, hnb⟩ := hnc
      have hvxy := ev_sh hps hev k _ hvs
      simp only [valSh, Sh.p.injEq] at hvxy
      obtain ⟨hvx, hvy⟩ := hvxy
      have hflp := xsh_flat hsf (flat_map hfl) hnv hvs
      have hbl : flatSh l = true ∧ flatSh r' = true := by simpa [flatSh] using hflp
      have hfl' : ∀ w ∈ y :: x :: vs, flatSh (valSh w) = true :=
        List.forall_mem_cons.2 ⟨by rw [hvy]; exact hbl.2,
          List.forall_mem_cons.2 ⟨by rw [hvx]; exact hbl.1, hfl⟩⟩
      have hvs' := xsh_mono hvs
      have hx' := xsh_mono hx
      rw [auxEqs] at haux
      simp only [hvs', hx'] at haux
      -- the pair and the body
      obtain ⟨Xp, dV, eP⟩ := R_main hnv hRv hfl _ hvs' (fun t ht => haux t (List.mem_append_left _ ht)) ρ
      have hbm := R_main hnb hRb hfl' sh (by simp only [List.map_cons, hvx, hvy]; exact hx')
        (by simp only [List.map_cons, hvx, hvy]; intro t ht; exact haux t (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))))
      simp only [List.map_cons, hvx, hvy] at hbm
      obtain ⟨Y, dY1, dY2⟩ := hbm ρ
      -- the aux equation's instance
      have hmem := haux _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hTs : (auxThm (kname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) (shTy l)) (shTy r')) Mo) v) (.lam (shTy l) (.lam (shTy r') body)))) (r' :: l :: vs.map valSh) sh (N (r' :: l :: vs.map valSh) body)).Ts =
          ((y :: x :: vs).reverse).map (fun w => trS (valSh w)) := by
        simp [auxThm, hvx, hvy, List.map_reverse]
      have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
        (as := ((y :: x :: vs).reverse).map (encV encB)) hmem
        (hTs ▸ argsC_enc (hty_flat htabE heqsE htabI henc hlev) _ (fun w hw => hfl' w (List.mem_reverse.1 hw)))
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
      have hrev : (((y :: x :: vs).reverse).map (encV encB)).reverse = encV encB y :: encV encB x :: vs.map (encV encB) := by
        simp [List.map_reverse]
      rw [hrev] at d1 d2
      obtain rfl := Denotes_functional d2 dY1
      refine ⟨X, ?_, dY2⟩
      -- the aux call with the components' encodings
      have e1 : substB (encV encB y :: encV encB x :: vs.map (encV encB))
          (Engine.apps (.const (kname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) (shTy l)) (shTy r')) Mo) v) (.lam (shTy l) (.lam (shTy r') body)))) []) (bvarsE (r' :: l :: vs.map valSh).length)) =
          Engine.apps (.const (kname (vs.map valSh) (ExprSpec.X.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) (shTy l)) (shTy r')) Mo) v) (.lam (shTy l) (.lam (shTy r') body)))) []) ((vs.map (encV encB)).reverse ++ [encV encB x, encV encB y]) := by
        rw [substB_apps, show (r' :: l :: vs.map valSh).length = (encV encB y :: encV encB x :: vs.map (encV encB)).length by simp,
          bvarsE_subst]
        simp [substB]
      simp only [auxThm] at d1
      rw [e1] at d1
      -- the projections
      have hpv : encV encB (.p x y) = pmkC l r' (encV encB x) (encV encB y) := by simp [encV, pmkC, hvx, hvy]
      have hxT := hty_flat htabE heqsE htabI henc hlev x (by rw [hvx]; exact hbl.1)
      have hyT := hty_flat htabE heqsE htabI henc hlev y (by rw [hvy]; exact hbl.2)
      rw [hvx] at hxT; rw [hvy] at hyT
      obtain ⟨Zx, -, f1, f2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (conv_fstMk htabE heqsE hBuf hG (haux _ (List.mem_append_right _ List.mem_cons_self)) hxT hyT)
      obtain ⟨Zy, -, g1, g2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (conv_sndMk htabE heqsE hBuf hG (haux _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) hxT hyT)
      rw [← hpv] at f1 g1
      have f1' := den_apps_last (L := [trS l, trS r']) (by simpa [GenNorm.fstC, Engine.apps] using f1) eP dV
      have g1' := den_apps_last (L := [trS l, trS r']) (by simpa [GenNorm.sndC, Engine.apps] using g1) eP dV
      rw [N]
      simp only [substB_apps, List.map_append, List.map_cons, List.map_nil]
      rw [show (vs.map valSh).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
      have hT1 : substB (vs.map (encV encB)) (tr (shTy l)) = trS l := trS_sub _ _
      have hT2 : substB (vs.map (encV encB)) (tr (shTy r')) = trS r' := trS_sub _ _
      simp only [GenNorm.fstC, GenNorm.sndC, substB_apps, List.map_cons, List.map_nil, substB, hT1, hT2] 
      exact den_apps_last2 d1 f2 (by simpa [GenNorm.fstC, Engine.apps] using f1') g2 (by simpa [GenNorm.sndC, Engine.apps] using g1')
    · cases hx
  · cases hx

end sem
end Bridge.GenIte
