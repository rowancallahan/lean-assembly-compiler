/- Nano/Run/HandCode: **the code of a program some of whose defs are routines written by hand**.  The layout is Gen's: stubs, the defs one after the other, the start code.
The first word of a def that has a routine becomes a jump to the routine's code, which lies behind the program.  `hand_code`: from every start state this program runs
main, with the routines' meaning in place of the defs'.  What it asks of a routine is `Placed`. -/
import Nano.Run.NdCx
import Nano.Run.GenMainN
namespace Templates
open CallProbe C GenRef ParSpec

/-! ## the program -/

/-- def k of `ds` as the templates read it, `T` = the words where the defs begin -/
def cxOf (ds : List DefA) (T : Nat → Nat) (k : Nat) : SC :=
  ⟨(dA ds k).npw, (dA ds k).nslots, 268435456, 0, 0, fun _ => 0, fun _ => dflt, fun n => (dA ds n).npw, fun n => (dA ds n).nres, T, k + 1, (dA ds k).nres⟩
def codeOf (ds : List DefA) (T : Nat → Nat) (k : Nat) : List J := defT (cxOf ds T k) (dA ds k).body (T k) (dA ds k).nres
/-- the words of the defs k .. k + n - 1, the first one at a (the length of a def's code does not depend on `T`) -/
def wordsFrom (ds : List DefA) : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | a, k, n + 1 => a :: wordsFrom ds (a + (codeOf ds (fun _ => 0) k).length) (k + 1) n
def tabOf (ds : List DefA) : Buf := (wordsFrom ds stubN 0 (ds.length + 1)).map Nat.toUInt64
def wordAt (ds : List DefA) (k : Nat) : Nat := (bget (tabOf ds) k.toUInt64).toNat

/-- a routine's code: what stands at a word when the routine is put there -/
abbrev RCode := Nat → List J
/-- the routines one after the other, the first one at `L` -/
def tailAt : Nat → List (Nat × RCode) → List J
  | _, [] => []
  | L, (_, c) :: E => c L ++ tailAt (L + (c L).length) E
/-- the word of the routine for def k -/
def addrOf : Nat → List (Nat × RCode) → Nat → Option Nat
  | _, [], _ => none
  | L, (j, c) :: E, k => if j = k then some L else addrOf (L + (c L).length) E k

/-- def k's place: its code, or the jump to its routine and the rest of the code, which nothing runs -/
def placeOf (ds : List DefA) (T : Nat → Nat) (a : Nat → Option Nat) (k : Nat) : List J :=
  match a k with
  | some L => .jal 0 ((L : Int) - (T k : Int)) :: (codeOf ds T k).drop 1
  | none => codeOf ds T k
def placesOf (ds : List DefA) (T : Nat → Nat) (a : Nat → Option Nat) : Nat → Nat → List J
  | _, 0 => []
  | k, n + 1 => placeOf ds T a k ++ placesOf ds T a (k + 1) n

/-- **the program**: `E` = the routines with the numbers of their defs -/
def handJ (ds : List DefA) (E : List (Nat × RCode)) : List J :=
  let S := wordAt ds ds.length
  stubJ S ++ placesOf ds (wordAt ds) (addrOf (S + 43) E) 0 ds.length ++ startJ S (wordAt ds (ds.length - 1)) ++ tailAt (S + 43) E

/-! ## where everything lies -/
theorem scAt_cx (P : PC) (hκ : P.κ = 268435456) (ds : List DefA) (k : Nat) :
    scAt P ds k = { ({ cxOf ds P.T k with hb := P.hb, c29 := P.c29, inp := P.inp } : SC) with fs := (scAt P ds k).fs } := by
  simp only [scAt, scW, cxOf, hκ]

theorem code_eq (P : PC) (hκ : P.κ = 268435456) (ds : List DefA) (k : Nat) :
    defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres = codeOf ds P.T k := by
  rw [scAt_cx P hκ, defT_fs]
  simp only [codeOf, defT, tm_hb]

theorem code_len (ds : List DefA) (T T' : Nat → Nat) (k : Nat) : (codeOf ds T k).length = (codeOf ds T' k).length := by
  have := lnV_cx (cxOf ds T' k) T 0 0 (fun _ => 0) (dA ds k).body
  simp only [codeOf, defT, List.length_append, tm_len]
  have e : lnV (cxOf ds T k) (dA ds k).body = lnV (cxOf ds T' k) (dA ds k).body := this
  rw [e]; rfl

theorem place_len (ds : List DefA) (T : Nat → Nat) (a : Nat → Option Nat) (k : Nat) : (placeOf ds T a k).length = (codeOf ds T k).length := by
  unfold placeOf
  have : 0 < (codeOf ds T k).length := List.length_pos_iff.2 (defT_ne _ _ _ _)
  cases a k <;> simp; omega

theorem words_get (ds : List DefA) (P : PC) (hκ : P.κ = 268435456) : ∀ n a k j, j < n → (wordsFrom ds a k n)[j]? = some (a + (defsJ P ds k j).length)
  | 0, _, _, j, h => absurd h (by omega)
  | n + 1, a, k, 0, _ => by simp [wordsFrom, defsJ]
  | n + 1, a, k, j + 1, h => by
    simp only [wordsFrom, List.getElem?_cons_succ]
    rw [words_get ds P hκ n _ (k + 1) j (by omega)]
    simp only [defsJ, List.length_append]
    rw [code_eq P hκ, code_len ds (fun _ => 0) P.T k]; congr 1; omega

theorem places_len (ds : List DefA) (P : PC) (hκ : P.κ = 268435456) (T : Nat → Nat) (a : Nat → Option Nat) : ∀ n k, (placesOf ds T a k n).length = (defsJ P ds k n).length
  | 0, _ => rfl
  | n + 1, k => by
    simp only [placesOf, defsJ, List.length_append, place_len]
    rw [places_len ds P hκ T a n (k + 1), code_eq P hκ, code_len ds T P.T k]

theorem places_at {C : List J} (ds : List DefA) (P : PC) (hκ : P.κ = 268435456) (T : Nat → Nat) (a : Nat → Option Nat) : ∀ n k h, At C h (placesOf ds T a k n) →
    ∀ j, j < n → At C (h + (defsJ P ds k j).length) (placeOf ds T a (k + j))
  | 0, _, _, _, j, hj => absurd hj (by omega)
  | n + 1, k, h, hC, 0, _ => by simpa [defsJ] using hC.left
  | n + 1, k, h, hC, j + 1, hj => by
    have := places_at ds P hκ T a n (k + 1) _ hC.right j (by omega)
    rw [show k + 1 + j = k + (j + 1) by omega] at this
    refine At.cast this ?_
    simp only [defsJ, List.length_append, place_len]; rw [code_eq P hκ, code_len ds T P.T k]; omega

theorem addr_at {C : List J} : ∀ (E : List (Nat × RCode)) (L k a : Nat), At C L (tailAt L E) → addrOf L E k = some a → ∃ c, E.lookup k = some c ∧ At C a (c a)
  | [], _, _, _, _, h => by simp [addrOf] at h
  | (j, c) :: E, L, k, a, hC, h => by
    simp only [addrOf] at h
    split at h
    · rename_i e; cases h; subst e; exact ⟨c, by simp [List.lookup], hC.left⟩
    · rename_i e
      obtain ⟨c', h1, h2⟩ := addr_at E _ k a hC.right h
      exact ⟨c', by simp only [List.lookup]; rw [show (k == j) = false by simp; omega]; exact h1, h2⟩
theorem addr_none : ∀ (E : List (Nat × RCode)) (L k : Nat), addrOf L E k = none ↔ E.lookup k = none
  | [], _, _ => by simp [addrOf]
  | (j, c) :: E, L, k => by
    simp only [addrOf, List.lookup]
    by_cases e : j = k
    · subst e; simp
    · rw [ite_eq_right e, show (k == j) = false by simp; omega]; exact addr_none E _ k

theorem tail_all {p : J → Prop} : ∀ (E : List (Nat × RCode)) (L : Nat), (∀ x ∈ E, ∀ L, ∀ j ∈ x.2 L, p j) → ∀ j ∈ tailAt L E, p j
  | [], _, _, _, h => by simp [tailAt] at h
  | (_, c) :: E, L, hE, j, h => by
    rcases List.mem_append.1 h with h | h
    · exact hE _ List.mem_cons_self L j h
    · exact tail_all E _ (fun x hx => hE x (by simp [hx])) j h
theorem places_all {p : J → Prop} (ds : List DefA) (T : Nat → Nat) (a : Nat → Option Nat) (hj : ∀ o, p (.jal 0 o)) : ∀ n k,
    (∀ j, j < n → ∀ x ∈ codeOf ds T (k + j), p x) → ∀ x ∈ placesOf ds T a k n, p x
  | 0, _, _, _, h => by simp [placesOf] at h
  | n + 1, k, hc, x, h => by
    rcases List.mem_append.1 h with h | h
    · have h0 := hc 0 (by omega); rw [Nat.add_zero] at h0
      unfold placeOf at h; split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hj _
        · exact h0 x (List.mem_of_mem_drop h)
      · exact h0 x h
    · exact places_all ds T a hj n (k + 1) (fun j hj' => by have := hc (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this) x h

/-! ## what a routine must do -/

/-- a jump to code that does what `D` says does the same -/
theorem defO_jump {KL : SimW.LayW} {C : List J} {f L p q : Nat} {IG : St → Prop} {hb E0 : Nat} {Sd : SemD} {SdX : SemDX}
    (hj : C[f]? = some (.jal 0 ((L : Int) - (f : Int)))) (h18 : C.length < 2 ^ 18) (hL : L < C.length) (h : DefO KL C L p q IG hb E0 Sd SdX) : DefO KL C f p q IG hb E0 Sd SdX := by
  have hf := (List.getElem?_eq_some_iff.1 hj).1
  have st : ∀ s, step C (f, s) = some (L, s) := fun s => by rw [s_jal hj]; congr 2; omega
  have go : ∀ s d, SimW.SStarX KL C (L, s) d → SimW.SStarX KL C (f, s) d := fun s d hs =>
    .head (by simp only [SimW.SafeX, hj]; omega) (st s) hs
  refine ⟨⟨fun s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩, fun fk hk => ⟨fun s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩⟩
  · obtain ⟨s', r, rest⟩ := h.ok.run s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    exact ⟨s', go _ _ r, rest⟩
  · obtain ⟨s', r, rest⟩ := (h.fail fk hk).cap s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    exact ⟨s', go _ _ r, rest⟩

/-- **the code `c` does what `g` says**, wherever it is put in a program that has the allocator's routines in their places (`Host`): with p words of arguments and q words of
results, in the calling convention of nano's own defs (`DefO`: `DefXS` for a run that ends, `CapD` for one that lacks room or capacity) -/
structure Placed (p q : Nat) (c : RCode) (g : HandRun) : Prop where
  runs : ∀ KL C IG hb E0 L, Host KL C IG hb E0 → At C L (c L) → DefO KL C L p q IG hb E0 (oD (g.run hb)) (g.run hb)
  /-- instructions that every target has (their numbers are in range) -/
  good : ∀ L, GL (c L)
  ne : ∀ L, c L ≠ []
  /-- the registers that belong to the caller are not written -/
  keeps : ∀ L, (c L).all dstOk = true

/-! ## the run -/
section
open NanoMain
variable {ds : List DefA} {E : List (Nat × RCode)}

theorem wordAt_get (P : PC) (hκ : P.κ = 268435456) (h18 : stubN + (defsJ P ds 0 ds.length).length < 2 ^ 18) {k : Nat} (hk : k ≤ ds.length) :
    wordAt ds k = stubN + (defsJ P ds 0 k).length := by
  have hle : ∀ m j, (defsJ P ds j m).length ≥ m := fun m j => defsJ_ge P ds j m
  have hmono : ∀ m j i, i ≤ m → (defsJ P ds j i).length ≤ (defsJ P ds j m).length := fun m => by
    induction m with
    | zero => intro j i h; rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ m ih =>
      intro j i h
      cases i with
      | zero => simp [defsJ]
      | succ i => simp only [defsJ, List.length_append]; have := ih (j + 1) i (by omega); omega
  have h1 := hle ds.length 0
  have h2 := hmono ds.length 0 k hk
  unfold wordAt tabOf bget
  rw [show k.toUInt64.toNat = k by simp [Nat.toUInt64]; omega, List.getD_eq_getElem?_getD, List.getElem?_map, words_get ds P hκ _ _ _ _ (by omega)]
  simp [Nat.toUInt64]; omega

/-- **the program with routines runs main**, with the routines' meaning (`ov`) in place of the defs' -/
theorem hand_code {c : List UInt8} (hP : GenP ds) (hXl : (serialize ds).length < 2 ^ 31) (h : g41 c (serialize ds) ≠ []) (hdb : ∀ d ∈ ds, DB d)
    {ov : Nat → Option HandRun} (hv : ∃ sigs Ks, (∃ G, TyGProg ds sigs G) ∧ OwnSpec.progOk [] [] Ks ds = true ∧ (∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) ∧ ∀ x, OvR ov κC x sigs Ks ds)
    (hE : ∀ k, (ov k = none → E.lookup k = none) ∧ ∀ g, ov k = some g → ∃ c, E.lookup k = some c ∧ Placed (dA ds k).npw (dA ds k).nres c g)
    (hg : ∀ x ∈ E, ∀ L, ∀ j ∈ x.2 L, GoodX j ∧ dstOk j = true) (h18 : (handJ ds E).length < 2 ^ 18) :
    HasCode ov ds fun Cj => Cj.map encG = (handJ ds E).map encG := by
  intro s0 x hx11 hxl hxm
  have hx11' : (s0.x 11).toNat = x.length := by rw [hx11]; exact toNat_ofNat_lt hxl
  obtain ⟨hs, T0, o, hD, hne, -, np, nr, hcl, hopv, hbd, -, hpk⟩ := gen_C c ds hXl h hdb ((s0.x 12).toNat + 16) (s0.x 11) (inpW x)
  rw [hs_len c ds hXl h hdb hD] at *
  have hn : 0 < ds.length := by rw [← hs_len c ds hXl h hdb hD]; exact List.length_pos_iff.2 hne
  generalize hPd : pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) (tabOf ds) ov = P
  have hκ : P.κ = 268435456 := by rw [← hPd]; rfl
  have hT : P.T = wordAt ds := by rw [← hPd]; rfl
  have hl0 : (defsJ (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) T0) ds 0 ds.length).length = (defsJ P ds 0 ds.length).length := by
    rw [← places_len ds _ rfl (fun _ => 0) (fun _ => none), places_len ds P hκ]
  rw [hl0] at hcl
  have hw : ∀ k, k ≤ ds.length → wordAt ds k = stubN + (defsJ P ds 0 k).length := fun k hk => wordAt_get P hκ (by omega) hk
  generalize hS : wordAt ds ds.length = S at *
  have hSl : S = stubN + (defsJ P ds 0 ds.length).length := by rw [← hS]; exact hw _ (Nat.le_refl _)
  have hpl := places_len ds P hκ (wordAt ds) (addrOf (S + 43) E) ds.length 0
  have hCd : handJ ds E = stubJ S ++ placesOf ds (wordAt ds) (addrOf (S + 43) E) 0 ds.length ++ startJ S (wordAt ds (ds.length - 1)) ++ tailAt (S + 43) E := by
    simp only [handJ, hS]
  generalize handJ ds E = C at *
  have AC : At C 0 C := fun i _ => by simp
  have A1 : At C 0 (stubJ S ++ placesOf ds (wordAt ds) (addrOf (S + 43) E) 0 ds.length ++ startJ S (wordAt ds (ds.length - 1))) := by rw [hCd] at AC ⊢; exact AC.left
  have A0 := A1.left.left
  have AD : At C stubN (placesOf ds (wordAt ds) (addrOf (S + 43) E) 0 ds.length) := At.cast A1.left.right (by rw [stubJ_len]; omega)
  have AS : At C S (startJ S (wordAt ds (ds.length - 1))) := At.cast A1.right (by simp only [List.length_append, stubJ_len, hpl]; omega)
  have AT : At C (S + 43) (tailAt (S + 43) E) := by
    have : At C 0 ((stubJ S ++ placesOf ds (wordAt ds) (addrOf (S + 43) E) 0 ds.length ++ startJ S (wordAt ds (ds.length - 1))) ++ tailAt (S + 43) E) := by rw [← hCd]; exact AC
    exact At.cast this.right (by simp only [List.length_append, stubJ_len, hpl, startJ_len]; omega)
  have lC : S + 43 ≤ C.length := by have := At.len AS (by simp [startJ]); rwa [startJ_len] at this
  have hAp : ∀ k, k < ds.length → At C (wordAt ds k) (placeOf ds (wordAt ds) (addrOf (S + 43) E) k) := fun k hk => by
    have := places_at ds P hκ _ _ _ _ _ AD k hk; rw [Nat.zero_add] at this; rw [hw k (by omega)]; exact this
  have hpne : ∀ k, placeOf ds (wordAt ds) (addrOf (S + 43) E) k ≠ [] := fun k => by
    have := place_len ds (wordAt ds) (addrOf (S + 43) E) k
    have h0 : 0 < (codeOf ds (wordAt ds) k).length := List.length_pos_iff.2 (defT_ne _ _ _ _)
    intro e; rw [e] at this; simp at this; omega
  have hpar : ∀ k, k < ds.length → ScV (scAt P ds k) (dA ds k).body ∧ ∀ j, rd (dA ds k).body j → j < (dA ds k).npw := fun k hk => par_sc hP P k hk
  have hpk' : ∀ k, k < ds.length → ScV (scAt P ds k) (dA ds k).body → OkV (scAt P ds k) (dA ds k).body ∧ wd (scAt P ds k) (dA ds k).body = (dA ds k).nres ∧ Dp (scAt P ds k) (dA ds k).body ≤ 250 := by
    intro k hk _
    have := hpk k hk (par_sc hP _ k hk).1
    rw [scAt_cx _ rfl, OkV_fs, wd_fs, Dp_fs] at this
    rw [scAt_cx _ hκ, OkV_fs, wd_fs, Dp_fs]
    have e1 := OkV_cx (cxOf ds P.T k) (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) T0).T ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) (dA ds k).body
    have e2 := wd_cx (cxOf ds P.T k) (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) T0).T ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) (dA ds k).body
    have e3 := OkV_cx (cxOf ds P.T k) P.T P.hb P.c29 P.inp (dA ds k).body
    have e4 := wd_cx (cxOf ds P.T k) P.T P.hb P.c29 P.inp (dA ds k).body
    have e5 := Dp_cx (cxOf ds P.T k) (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) T0).T ((s0.x 12).toNat + 16) (s0.x 11) (inpW x) (dA ds k).body
    have e6 := Dp_cx (cxOf ds P.T k) P.T P.hb P.c29 P.inp (dA ds k).body
    exact ⟨e3 ▸ e1 ▸ this.1, (e4.trans e2.symm).trans this.2.1, Nat.le_trans (Nat.le_of_eq (e6.trans e5.symm)) this.2.2⟩
  have hgood : ∀ j ∈ C, GoodX j ∧ dstOk j = true := by
    intro j hj
    rw [hCd] at hj
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · rcases List.mem_append.1 hj with hj | hj
        · exact ⟨stubJ_good _ j hj, List.all_eq_true.1 (stubJ_ok _) j hj⟩
        · refine places_all (p := fun j => GoodX j ∧ dstOk j = true) ds _ _ (fun o => ⟨by simp [GoodX, GoodW], rfl⟩) ds.length 0 (fun k hk x hx => ?_) j hj
          rw [Nat.zero_add, ← hT, ← code_eq P hκ] at hx
          obtain ⟨c1, c2, c3, c4⟩ := hbd k hk
          have := defsJ_ok P ds k 1
          simp only [defsJ, List.append_nil] at this
          exact ⟨defT_good _ _ _ _ c2 c4 c3 (hpar k hk).1 (hopv k hk) x hx, List.all_eq_true.1 this x hx⟩
      · exact ⟨startJ_good _ _ j hj, List.all_eq_true.1 (startJ_ok _ _) j hj⟩
    · exact tail_all E _ hg j hj
  obtain ⟨sigs, Ks, ⟨G, hTy⟩, hO, hK2, hvR⟩ := hv
  have hrun := prog_runS hPd (fun i hi => by rw [hx11'] at hi; exact hxm i hi) hn h18 A0 (by rw [hT]; exact AS) lC (by omega)
    (List.all_eq_true.2 fun j hj => (hgood j hj).2) np nr
    (fun k hk => by
      have := At.len (hAp k hk) (hpne k); have := List.length_pos_iff.2 (hpne k); rw [hT]; omega)
    (fun k hk ho => by
      have := hAp k hk
      rw [placeOf, (addr_none E _ k).2 ((hE k).1 ho)] at this
      rw [code_eq P hκ, hT]; exact this)
    (fun k g KL IG E0 hk ho hH => by
      obtain ⟨c, hc, hp⟩ := (hE k).2 g ho
      have hA := hAp k hk
      cases ha : addrOf (S + 43) E k with
      | none => rw [(addr_none E _ k).1 ha] at hc; cases hc
      | some a =>
        obtain ⟨c', h1, h2⟩ := addr_at E _ k a AT ha
        rw [hc] at h1; cases h1
        rw [placeOf, ha] at hA
        have := At.len h2 (hp.ne a); have := List.length_pos_iff.2 (hp.ne a)
        exact defO_jump (by rw [hT]; exact hA.head) h18 (by omega) (hp.runs KL C IG P.hb E0 a hH h2))
    hopv hbd hpk'
  subst hPd
  have hm := mainRuns_of (S := S) hTy hO hK2 (hvR x) hx11 hxl fun KL => hrun KL hpar
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := norm_code h18 A0 ⟨_, AS⟩ lC (At.dt AS 38 5 (by rw [startJ_len]; omega)) (fun j hj => (hgood j hj).1) hm
  exact ⟨C.map SimW.norm, _, S, _, n1, n2, n3, n4, n5, n6, n7, n8⟩
end

end Templates
