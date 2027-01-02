/- **The nano native x86-64 compiler** (`compileNanoX86`: C's front end and Gen, then the J → x86-64 translator `C.e124`
of X86K/JX86.lean, all in nano; `genNanoX86 x = C.e126 x (AST of x)`, exactly what the bootstrap program runs) and its
correctness on any machine with the abstract x86-64 block facts `X86Sem` (`C_correct_nanoX86` / `C_runs_nanoX86`), from
the generic `C_correct_g` / `C_runs_g` (Nano/Main/TopOn.lean), `xLaws` (X86K/XLaws.lean) and the translator proof
`e124_img` (X86K/XTrans.lean).  Mirrors `NanoMain.genOKG_nano` (Nano/Main/NativeNano.lean). -/
import X86K.XLaws
import X86K.XTrans
import X86K.JX86Top
import Nano.Main.TopOn
import Nano.Run.GenWords
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc JT CallProbe NanoMain

/-- the native x86-64 code generator in nano, from source text (after the layout check, as `mC`) -/
def genNanoX86 (x : List UInt8) : List UInt8 :=
  if C.l10 x == 1 then C.e126 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []

/-- **the native x86-64 compiler** -/
noncomputable def compileNanoX86 : SrcC → Option CompiledA := compileGen genNanoX86

/-- `e131` writes the buffer's bytes -/
theorem e131_gen (c : List UInt8) (w : Buf) (hl : w.length < 2 ^ 64) :
    ∀ (k i : Nat) (o : List UInt8), w.length ≤ i + k → i ≤ w.length →
      C.e131 k c w i.toUInt64 o = o ++ bs (w.drop i)
  | 0, i, o, h1, h2 => by
    have : i = w.length := by omega
    subst this; simp [C.e131, bs]
  | k + 1, i, o, h1, h2 => by
    simp only [C.e131]
    by_cases hi : i < w.length
    · rw [ite_eq_left (by rw [bsize]; exact (U64.toU_lt _ _ (by omega) hl).2 hi), U64.toU_succ _ (by omega),
        e131_gen c w hl k (i + 1) _ (by omega) (by omega)]
      simp [put, bs, bget, U64.toU_toNat _ (show i < 2 ^ 64 by omega), List.getD_eq_getElem?_getD, hi]
      rw [eq_comm, List.drop_eq_getElem_cons (l := List.map UInt64.toUInt8 w) (by simpa using hi)]
      simp
    · rw [ite_eq_right (fun q => hi (by rw [bsize] at q; exact (U64.toU_lt _ _ (by omega) hl).1 q))]
      have : i = w.length := by omega
      subst this; simp [bs]

variable {M : Machine} {X W : M.State → Nat → Prop}

/-- **the nano native x86-64 generator meets the general generator interface** -/
theorem genOKG_x86 : GenOKG (x86Target M X W) genNanoX86 := fun x hx => by
  obtain ⟨Bx, hBx⟩ : ∃ Bx, Bx = genNanoX86 x := ⟨_, rfl⟩
  rw [← hBx]
  have hlay : (C.l10 x == 1) = true := by
    by_cases e : (C.l10 x == 1) = true
    · exact e
    · exact absurd (show genNanoX86 x = [] by unfold genNanoX86; rw [ite_eq_right e]) hx
  have hgn : genNanoX86 x = C.e126 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) := by unfold genNanoX86; rw [ite_eq_left hlay]
  have hx' : C.e126 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) ≠ [] := by rw [← hgn]; exact hx
  obtain ⟨g, hg⟩ : ∃ g, g = C.e70 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 := ⟨_, rfl⟩
  have gb : mC x = C.g40 16777216 x g 0 [] := by
    have e0 : mC x = C.g42 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 := by
      unfold mC; rw [ite_eq_left hlay]; unfold C.g41; rfl
    rw [e0, hg, g42_e70]
  have he : C.e126 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) =
      if (C.e72 16777216 g 0 == 0) = true then [] else C.e131 1073741824 x (C.e124 g) 0 [] := by
    rw [hg]; simp only [C.e126]
  rw [he] at hx'
  by_cases c1 : (C.e72 16777216 g 0 == 0) = true
  · rw [ite_eq_left c1] at hx'; exact absurd rfl hx'
  rw [ite_eq_right c1] at hx' he
  have h72 : C.e72 16777216 g (0 : Nat).toUInt64 ≠ 0 := fun e => c1 (by
    have e' : C.e72 16777216 g 0 = 0 := e
    rw [e']; rfl)
  -- the translator's own tests: a non-empty buffer of at most 2^18 words
  have h124 : C.e124 g ≠ [] := fun e => hx' (by rw [e]; rfl)
  have d1 : ¬ (bsize g == 0) = true := fun q => h124 (by unfold C.e124; simp only; rw [ite_eq_left q]; rfl)
  have hmne : mC x ≠ [] := by
    rw [gb]
    exact g40_first x g 16777215 (fun e => d1 (by rw [e]; rfl))
  refine ⟨hmne, fun ha => ?_⟩
  have gl : g.length < 2 ^ 64 := by
    have := e70_len (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 ha (by decide +kernel)
    rw [hg]; omega
  have hgl18 : g.length < 2 ^ 18 := by
    have := e70_len (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) C.g_999 ha (by decide +kernel)
    rw [hg]; exact this
  have hw32 : ∀ w ∈ g, w.toNat < 2 ^ 32 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hw
    have := e72_all 16777216 g 0 gl h72 p (Nat.zero_le _) hp
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp] using this
  have hm : mC x = g.flatMap JBits.le4 := by
    rw [gb]
    have := g40_le4 x g gl 16777216 0 [] (by omega) (by omega)
    simpa using this
  by_cases hex : ∃ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 ∧ (∀ j ∈ Cj, SimW.JOK j) ∧
      mC x = C.g40 16777216 c (Cj.map CallProbe.encG) 0 []
  · obtain ⟨c, Cj, hl, hj, e⟩ := hex
    have e2 : C.g40 16777216 c (Cj.map encG) 0 [] = (Cj.map encG).flatMap JBits.le4 := by
      have := g40_le4 c (Cj.map encG) (by rw [List.length_map]; omega) 16777216 0 []
        (by rw [List.length_map]; omega) (by omega)
      simpa using this
    have hg' : g = Cj.map encG := CjU.flat_inj g _ hw32
      (fun w hw => by
        obtain ⟨j, hj', rfl⟩ := List.mem_map.1 hw
        exact jViewBits.l2_lt j (hj j hj'))
      (hm.symm.trans (e.trans e2))
    rw [hg'] at h124 he
    obtain ⟨hW, hE⟩ := e124_img Cj hj (by omega) h124
    have hcode : genNanoX86 x = bs (C.e124 (Cj.map encG)) := by
      rw [hgn, he]
      have hl124 : (C.e124 (Cj.map encG)).length < 2 ^ 30 := by rw [hE, xcode_len]; exact hW.size
      have := e131_gen x (C.e124 (Cj.map encG)) (by omega) 1073741824 0 [] (by omega) (by omega)
      simpa using this
    refine ⟨ximg Cj, by rw [hBx, hcode, hE]; rfl, fun c' Cj' h1 h2 h3 => ?_⟩
    have : Cj' = Cj := cjUnique c' c Cj' Cj h1 hl h2 hj (h3.symm.trans e)
    rw [this]; exact ⟨rfl, hW⟩
  · exact ⟨⟨Bx, CallProbe.LinkLay.lin 0, fun _ => True, fun _ _ => False⟩, rfl,
      fun c Cj h1 h2 h3 => absurd ⟨c, Cj, h1, h2, h3⟩ hex⟩

/-- **the nano native x86-64 compiler is correct** (any machine with the x86-64 block facts) -/
theorem C_correct_nanoX86 (S : X86Sem M X W) (hwin : 2 ^ 31 ≤ M.ramStart) :
    CompileCorrectP M (PermLoader X W) compileNanoX86 :=
  C_correct_g (xLaws S) genNanoX86 genOKG_x86 hwin

/-- **the nano native x86-64 compiler runs correctly, with any work block** -/
theorem C_runs_nanoX86 (S : X86Sem M X W) (hwin : 2 ^ 31 ≤ M.ramStart) :
    CompileRunsP M (PermLoader X W) compileNanoX86 :=
  C_runs_g (xLaws S) genNanoX86 genOKG_x86 hwin

end X86K
