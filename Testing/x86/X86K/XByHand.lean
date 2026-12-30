/- X86K/XByHand: **the compiler with routines written by hand (Nano/Main/ByHand.lean) on x86-64**: the translator `C.e125` (X86K/JX86.lean), which turns nano's RISC-V bytes into
x86-64 code, as the last step of `compileWith`, and the compiler's two theorems on Kraken's model.  With the empty table it gives the bytes of the headline's x86-64 compiler
for every text that this one accepts (`none_x86`). -/
import X86K.XRelease
import Nano.Main.ByHand
import Nano.Run.JArmBits
import Nano.Main.ParCapBnd
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc JT CallProbe NanoMain
variable {M : Machine} {X W : M.State → Nat → Prop}

/-- the translator on the bytes of the words w is the one on the words -/
theorem e125_words (c : List UInt8) (w : Buf) (hl : w.length < 2 ^ 18) (hw : ∀ u ∈ w, u.toNat < 2 ^ 32) :
    C.e125 (C.g40 16777216 c w 0 []) = C.e131 1073741824 (C.g40 16777216 c w 0 []) (C.e124 w) 0 [] := by
  have h : C.g40 16777216 c w 0 [] = w.flatMap JBits.le4 := by simpa using g40_le4 c w (by omega) 16777216 0 [] (by omega) (by omega)
  have hn := le4_len w
  have hr : C.e68 (len' (w.flatMap JBits.le4)) (w.flatMap JBits.le4) 0 bnew = w := by
    simpa [bnew] using e68_le4 w (by omega) hw (len' (w.flatMap JBits.le4)) 0 bnew (by unfold len'; omega) (Nat.zero_le _)
  have h4 : (len (w.flatMap JBits.le4) &&& C.e_5 == 0) = true := by
    have : len (w.flatMap JBits.le4) &&& C.e_5 = 0 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_and, show (C.e_5).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, len, U64.toU_toNat _ (by omega), hn]
      simp
    rw [this]; rfl
  rw [h]; simp only [C.e125]; rw [ite_eq_left h4, hr]

theorem encOKG_x86 : EncOKG (x86Target M X W) C.e125 := by
  refine ⟨by decide +kernel, fun c Cj hl hj hne => ?_⟩
  have hw : ∀ u ∈ Cj.map encG, u.toNat < 2 ^ 32 := fun u hu => by
    obtain ⟨j, hj', rfl⟩ := List.mem_map.1 hu; exact jViewBits.l2_lt j (hj j hj')
  have e := e125_words c (Cj.map encG) (by rw [List.length_map]; exact hl) hw
  have h124 : C.e124 (Cj.map encG) ≠ [] := fun q => hne (by rw [e, q]; rfl)
  obtain ⟨hW, hI⟩ := e124_img Cj hj (by omega) h124
  have hs : (C.e124 (Cj.map encG)).length < 2 ^ 30 := by rw [hI, xcode_len]; exact hW.size
  refine ⟨ximg Cj, ?_, rfl, hW⟩
  rw [e]
  have := e131_gen (C.g40 16777216 c (Cj.map encG) 0 []) (C.e124 (Cj.map encG)) (by omega) 1073741824 0 [] (by omega) (by omega)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at this
  rw [this, hI]; simp; rfl

/-- **the compiler with routines is correct on x86-64** (Kraken) -/
theorem with_correct_x86K (B : List ByHand) : CompileCorrectLoaded x86K X86Executable X86Writable (compileWith C.e125 B) := by
  intro α β program compiled f eI eO a s call h1 h2 h3 hl h4 h5
  obtain ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc⟩ := with_correct_g (xLaws x86Sem) C.e125 encOKG_x86 (by decide) B program compiled f eI eO a s call h1 h2 h3 hl h4 h5
  exact ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc, halted_of x86K_halts h3 h4 hpc hfr hc⟩
/-- **it runs correctly on x86-64 with any work block** -/
theorem with_runs_x86K (B : List ByHand) : CompileRunsLoaded x86K X86Executable X86Writable (compileWith C.e125 B) := by
  intro α β program compiled f eI eO a s call h1 h2 h3 hl h4
  obtain ⟨fs, hr, hpc, hfr, hoom, hk, hc⟩ := with_runs_g (xLaws x86Sem) C.e125 encOKG_x86 (by decide) B program compiled f eI eO a s call h1 h2 h3 hl h4
  exact ⟨fs, hr, hpc, hfr, hoom, hk, hc, halted_of x86K_halts h3 h4 hpc hfr hc⟩
/-- **the empty table**: what the headline's x86-64 compiler makes of a text that it accepts -/
theorem none_x86 (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : genNanoX86 x ≠ []) : codeWith C.e125 [] x = .ok (genNanoX86 x) := by
  have hlay : (C.l10 x == 1) = true := by
    by_cases e : (C.l10 x == 1) = true
    · exact e
    · exact absurd (show genNanoX86 x = [] by unfold genNanoX86; rw [ite_eq_right e]) h
  have hm := (genOKG_x86 (M := x86K) (X := X86Executable) (W := X86Writable) x h).1
  obtain ⟨ts, p, p', -, -, -, -, hS, -, ho, -⟩ := compiler_correctG (fun _ _ => Templates.parsed_bnd) x hx hm
  have ha : (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))).length < 2 ^ 31 := by rw [ho]; exact hS.len
  have hgn : genNanoX86 x = C.e126 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) := by unfold genNanoX86; rw [ite_eq_left hlay]
  have gb : mC x = C.g40 16777216 x (C.e70 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999) 0 [] := by
    rw [← g42_e70]; unfold mC; rw [ite_eq_left hlay]; unfold C.g41; rfl
  have gl := e70_len (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 ha (by decide +kernel)
  have he : genNanoX86 x = if (C.e72 16777216 (C.e70 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999) 0 == 0) = true then []
      else C.e131 1073741824 x (C.e124 (C.e70 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999)) 0 [] := by rw [hgn]; simp only [C.e126]
  generalize C.e70 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 = g at gb gl he
  by_cases c1 : (C.e72 16777216 g 0 == 0) = true
  · rw [ite_eq_left c1] at he; exact absurd he h
  rw [ite_eq_right c1] at he
  have h72 : C.e72 16777216 g (0 : Nat).toUInt64 ≠ 0 := fun e => c1 (by
    have e' : C.e72 16777216 g 0 = 0 := e
    rw [e']; rfl)
  have hw : ∀ w ∈ g, w.toNat < 2 ^ 32 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hw
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp] using e72_all 16777216 g 0 (by omega) h72 p (Nat.zero_le _) hp
  have key : ∀ (c d : List UInt8) (w : Buf) (k : Nat) (i : UInt64) (o : List UInt8), C.e131 k c w i o = C.e131 k d w i o := by
    intro c d w k
    induction k with
    | zero => intro i o; rfl
    | succ k ih => intro i o; simp only [C.e131, ih]
  have e : C.e125 (mC x) = genNanoX86 x := by rw [gb, e125_words x g gl hw, he]; exact key _ _ _ _ _ _
  unfold codeWith; rw [ite_eq_right (by omega)]; simp only; rw [e, ite_eq_right h]
end X86K
