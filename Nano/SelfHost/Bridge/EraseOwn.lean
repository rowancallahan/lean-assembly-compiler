/- Nano/SelfHost/Bridge/EraseOwn: what the ownership rules (OwnSpec) give the eraser: the new slots lie in the def's range, and a named value has as many words as its
name says (`Rg`). -/
import Nano.SelfHost.Bridge.EraseTree
import Nano.Ownership.OwnSpec
namespace NanoMain
open ParSpec OwnSpec

/-- the result kinds that the ownership check works with have the numbers of `D` -/
structure CxD (c : OwnSpec.Cx) (D : List Sig) : Prop where
  rs : ∀ (i : Nat) P R, c.ps[i]? = some P → c.rs[i]? = some R → ∃ sg, D[i]? = some sg ∧ sg.2.length = R.length
  sf : ∀ R, c.selfR = some R → ∃ sg, D[c.ps.length]? = some sg ∧ sg.2.length = R.length
  id : ∀ (i : Nat) P R, c.ids.getD i false = true → c.ps[i]? = some P → c.rs[i]? = some R → P.length = R.length
  me : c.ids.getD c.ps.length false = false

theorem fin_num {P F es r} (h : fin (some P) F es = some r) : es.length = P.length :=
  Decidable.byContradiction fun hc => by
    have : (es.length == P.length) = false := by simpa using hc
    simp [fin, this] at h
theorem finE_len {ds F es r} (h : fin ds F es = some r) : r.2.length = es.length := by
  have go : ((finC ds F 0 es).bind fun F2 => if finB ds F2 0 es then some (F2, strip es) else none) = some r → r.2.length = es.length := fun h => by
    obtain ⟨F2, -, h⟩ := Option.bind_eq_some_iff.1 h
    by_cases hb : finB ds F2 0 es = true
    · rw [ite_eq_left hb] at h; cases h; simp [strip]
    · rw [ite_eq_right hb] at h; cases h
  cases ds with
  | none => exact go (by simpa [fin] using h)
  | some P => have := fin_num h; exact go (by simpa [fin, this] using h)
theorem trK_len {k : Nat} : ∀ {es F r}, trK k F es = some r → r.2.length = es.length
  | [], F, r, h => by simp only [trK, Option.some.injEq] at h; subst h; rfl
  | e :: es, F, r, h => by
    simp only [trK] at h
    have go : ∀ {F' a}, (trK k F' es).map (fun x => (x.1, a :: x.2)) = some r → r.2.length = (e :: es).length := fun h => by
      obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trK_len h1]
    split at h
    · split at h
      · exact go h
      · cases h
    · split at h
      · exact go h
      · split at h
        · obtain ⟨F1, -, h⟩ := Option.bind_eq_some_iff.1 h; exact go h
        · split at h
          · exact go h
          · cases h
theorem joinE_len {a b r : List Nat} (h : join a b = some r) : r.length = max a.length b.length := by
  unfold join at h; split at h
  · rename_i e; cases h; simp [e]
  · split at h
    · rename_i e; cases h; simp [e]
    · split at h
      · rename_i e; cases h; simp [e]
      · cases h

mutual
/-- **a node that the ownership check accepts has its slots in range and its names as wide as their values**; it returns one entry for each word -/
theorem chk_rg {c : OwnSpec.Cx} {D : List Sig} (hc : CxD c D) (b : Nat) : ∀ (N : Nd) {F r}, chk c N F = some r → Rg D c.ids b c.K.length N ∧ r.2.length = ar D c.ids N
  | .const _, F, r, h => by simp only [chk, Option.some.injEq] at h; subst h; exact ⟨trivial, rfl⟩
  | .loc s w, F, r, h => by
    simp only [chk] at h; split at h
    · cases h; exact ⟨trivial, by simp [locE, ar]⟩
    · cases h
  | .bin _ x y, F, r, h => by
    simp only [chk] at h
    obtain ⟨a0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b0, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y0, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨⟨(chk_rg hc b x h1).1, (chk_rg hc b y h2).1⟩, rfl⟩
  | .ite _ x y t e, F, r, h => by
    simp only [chk] at h
    obtain ⟨a0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b0, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y0, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t0, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t1, h4, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e0, h5, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, h6, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, h7, rfl⟩ := Option.map_eq_some_iff.1 h
    have a := chk_rg hc b t h3; have d := chk_rg hc b e h5
    exact ⟨⟨(chk_rg hc b x h1).1, (chk_rg hc b y h2).1, a.1, d.1⟩, by simp only [ar, joinE_len h7, trK_len h4, trK_len h6, a.2, d.2]⟩
  | .letE s w v bd, F, r, h => by
    rw [chk_let] at h
    obtain ⟨v0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v1, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hr
      obtain ⟨b0, h3, h4⟩ := Option.bind_eq_some_iff.1 h
      have a : Rg D c.ids b c.K.length v ∧ v0.2.length = ar D c.ids v := by
        by_cases hp : ∃ cs, v = .pair cs
        · obtain ⟨cs, rfl⟩ := hp
          simp only [chkV] at h1
          have := lstA_rg hc b cs h1; exact ⟨this.1, by simpa [ar] using this.2⟩
        · rw [chkV_np (fun cs e => hp ⟨cs, e⟩)] at h1; exact chk_rg hc b v h1
      have d := chk_rg hc b bd h3
      have lw : v1.2.length = w := by rw [hr.2.2.1]; simp; omega
      refine ⟨⟨fun _ => ⟨hr.2.1, ?_⟩, a.1, d.1⟩, by simp only [ar, trK_len h4, d.2]⟩
      split
      · intro q hq
        subst hq
        rw [chkV_np (by simp)] at h1
        simp only [chk, lstA] at h1
        obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 h1
        obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx
        split at hy
        · assumption
        · cases hy
      · rw [← a.2, ← trK_len h2, lw]
    · cases h
  | .pair cs, F, r, h => by
    simp only [chk] at h
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have := lstA_rg hc b cs h1
    exact ⟨this.1, by rw [finE_len h2]; simpa [ar] using this.2⟩
  | .call i as, F, r, h => by
    simp only [chk] at h
    split at h
    · rename_i P R hP hR
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have a := lstA_rg hc b as h1
      refine ⟨a.1, ?_⟩
      simp only [ar]; split
      · rename_i hi; simp only [Bool.and_eq_true] at hi
        rw [← hc.id i P R hi.2 hP hR, ← fin_num h3, a.2]; simp
      · obtain ⟨sg, e1, e2⟩ := hc.rs i P R hP hR
        rw [e1]; exact e2.symm
    · split at h
      · rename_i R h0 hR
        obtain rfl : i = c.ps.length := by simpa using h0
        obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
        refine ⟨(lstA_rg hc b as h1).1, ?_⟩
        obtain ⟨sg, e1, e2⟩ := hc.sf R hR
        simp only [ar]; rw [hc.me, Bool.and_false, ite_eq_right (by decide), e1]; exact e2.symm
      · cases h
  | .prim p as, F, r, h => by
    simp only [chk] at h
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨(lstA_rg hc b as h1).1, rfl⟩
  | .loop _ _, F, r, h => by simp [chk] at h
  | .cont e, F, r, h => by
    have z : ∀ {y : Option (List Bool × List Nat)}, y.map (fun y => (y.1, ([] : List Nat))) = some r → r.2.length = 0 := fun h => by
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    have gen : (chk c e F).bind (fun x => if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none) = some r →
        Rg D c.ids b c.K.length (.cont e) ∧ r.2.length = ar D c.ids (.cont e) := fun h => by
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · exact ⟨(chk_rg hc b e h1).1, z h2⟩
      · cases h2
    cases e with
    | pair cs =>
      simp only [chk] at h
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨(lstA_rg hc b cs h1).1, z h2⟩
    | call i as =>
      rw [chk] at h
      split at h
      · obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨(lstA_rg hc b as h1).1, z h2⟩
      · exact gen h
    | _ => rw [chk] at h <;> first | exact gen h | simp
theorem lstA_rg {c : OwnSpec.Cx} {D : List Sig} (hc : CxD c D) (b : Nat) : ∀ (l : List Nd) {ds F es r}, lstA c l ds F es = some r →
    RgL D c.ids b c.K.length l ∧ r.2.length = es.length + arL D c.ids l
  | [], ds, F, es, r, h => by simp only [lstA, Option.some.injEq] at h; subst h; exact ⟨trivial, rfl⟩
  | n :: l, ds, F, es, r, h => by
    have gen : (chk c n F).bind (fun x => if okAll ds x.1 es.length x.2 then lstA c l ds x.1 (es ++ x.2) else none) = some r →
        RgL D c.ids b c.K.length (n :: l) ∧ r.2.length = es.length + arL D c.ids (n :: l) := fun h => by
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · have a := chk_rg hc b n h1; have d := lstA_rg hc b l h2
        exact ⟨⟨a.1, d.1⟩, by rw [d.2, List.length_append, a.2]; simp only [arL]; omega⟩
      · cases h2
    cases n with
    | pair cs =>
      rw [lstA_pair] at h
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have a := lstA_rg hc b cs h1; have d := lstA_rg hc b l h2
      exact ⟨⟨a.1, d.1⟩, by rw [d.2, a.2]; simp only [arL, ar]; omega⟩
    | call i as =>
      cases hi : idc c.ids (.call i as) with
      | true =>
        rw [lstA_id c hi] at h
        obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        have a := lstA_rg hc b as h1; have d := lstA_rg hc b l h2
        have hi' : (as.length == 1 && c.ids.getD i false) = true := hi
        exact ⟨⟨a.1, d.1⟩, by rw [d.2, a.2]; simp only [arL, ar, hi', ite_true]; omega⟩
      | false => rw [lstA_cons c (by simp) hi] at h; exact gen h
    | _ => rw [lstA_cons c (by intro cs h; cases h) rfl] at h; exact gen h
end

/-! ## the assumptions can be met -/
/-- one def, two list slots, no earlier defs -/
def exCx : OwnSpec.Cx := { ps := [], rs := [], K := [1, 1, 0], npw := 0 }
/-- `let t := bnew; let r := bpush bnew (bsize t); r` -/
def exNm : Nd := .letE 0 1 (.prim 5 []) (.letE 1 1 (.prim 9 [.prim 5 [], .prim 6 [.loc 0 1]]) (.loc 1 1))
theorem ex_cxD : CxD exCx [] := ⟨fun i P R h => by simp [exCx] at h, fun R h => by simp [exCx] at h, fun i P R _ h => by simp [exCx] at h, rfl⟩
theorem ex_chk : (chk exCx exNm [false, false, false]).isSome = true := by decide
theorem ex_rg : Rg [] [] 0 3 exNm := by
  obtain ⟨r, h⟩ := Option.isSome_iff_exists.1 ex_chk
  exact (chk_rg ex_cxD 0 exNm h).1
/-- the program that frees (EraseSem.exNew) passes, and gets its ranges and widths -/
theorem ex_chk_free : (chk exCx exNew.body [false, false, false]).isSome = true := by decide
theorem ex_rg_free : Rg [] [] 0 3 exNew.body := by
  obtain ⟨r, h⟩ := Option.isSome_iff_exists.1 ex_chk_free
  exact (chk_rg ex_cxD 0 exNew.body h).1
/-- used after its `free` -/
example : chk exCx (.letE 0 1 (.prim 5 []) (.letE 2 1 (.prim 10 [.loc 0 1]) (.loc 0 1))) [false, false, false] = none := by decide
/-- freed twice -/
example : chk { exCx with K := [1, 0, 0] } (.letE 0 1 (.prim 5 []) (.letE 1 1 (.prim 10 [.loc 0 1]) (.letE 2 1 (.prim 10 [.loc 0 1]) (.prim 5 [])))) [false, false, false] = none := by decide
/-- a list that is only lent (a read-only parameter, slot 0) -/
example : chk { exCx with K := [2, 0, 0], npw := 1 } (.letE 1 1 (.prim 10 [.loc 0 1]) (.prim 5 [])) [false, false, false] = none := by decide
end NanoMain
