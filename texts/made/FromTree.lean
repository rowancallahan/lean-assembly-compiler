-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import X86K.XRelease
/-! # nano's x86-64 compiler, from the program tree on
`compileNanoX86` starts at a text: lexer, parser, checks, then generator (`C.e70`) and translator (`C.e124`). Here it starts at the tree `p` that nano's reference reader gives for the text (`pOf src = some p`): the code is the translator on `serialize p`, and that the slots of `p` have kinds (`LinearK p`, what the ownership stage checks) is asked for directly. `C_outcome_tree` is `C_outcome_release_x86K` for such code.

The five proofs are those of nano (`genOKG_x86`: Testing/x86/X86K/XTop.lean; `run_ok`, `run_room`: Nano/Main/TopOn.lean; `run_cap`, `C_outcome_g`: Nano/Main/CleanStop.lean), with the tree's words in the place of the front end of the text. Nothing of nano is changed. -/
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc JT CallProbe NanoMain ParSpec Templates

variable {M : Machine} {X W : M.State → Nat → Prop}

/-- the code for the words `a` of a tree: what `genNanoX86` does after the front end -/
def treeCode (a : List UInt64) : List UInt8 := C.e126 [] a

/-- `genOKG_x86` for the words of a tree: nano's RISC-V words exist, and the x86-64 code is an image of their program -/
theorem genOKG_tree (a : List UInt64) (hx : treeCode a ≠ []) : C.g41 [] a ≠ [] ∧ (a.length < 2 ^ 31 → ∃ I : Img, I.code = treeCode a ∧
    ∀ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 → (∀ j ∈ Cj, SimW.JOK j) →
      C.g41 [] a = C.g40 16777216 c (Cj.map CallProbe.encG) 0 [] → (x86Target M X W).valid Cj I) := by
  obtain ⟨Bx, hBx⟩ : ∃ Bx, Bx = treeCode a := ⟨_, rfl⟩
  rw [← hBx]
  unfold treeCode at hx hBx
  obtain ⟨g, hg⟩ : ∃ g, g = C.e70 a C.g_999 := ⟨_, rfl⟩
  have gb : C.g41 [] a = C.g40 16777216 [] g 0 [] := by
    have e0 : C.g41 [] a = C.g42 [] a C.g_999 := by unfold C.g41; rfl
    rw [e0, hg, g42_e70]
  have he : C.e126 [] a = if (C.e72 16777216 g 0 == 0) = true then [] else C.e131 1073741824 [] (C.e124 g) 0 [] := by
    rw [hg]; simp only [C.e126]
  rw [he] at hx
  by_cases c1 : (C.e72 16777216 g 0 == 0) = true
  · rw [ite_eq_left c1] at hx; exact absurd rfl hx
  rw [ite_eq_right c1] at hx he
  have h72 : C.e72 16777216 g (0 : Nat).toUInt64 ≠ 0 := fun e => c1 (by
    have e' : C.e72 16777216 g 0 = 0 := e
    rw [e']; rfl)
  have h124 : C.e124 g ≠ [] := fun e => hx (by rw [e]; rfl)
  have d1 : ¬ (bsize g == 0) = true := fun q => h124 (by unfold C.e124; simp only; rw [ite_eq_left q]; rfl)
  have hmne : C.g41 [] a ≠ [] := by
    rw [gb]
    exact g40_first [] g 16777215 (fun e => d1 (by rw [e]; rfl))
  refine ⟨hmne, fun ha => ?_⟩
  have gl : g.length < 2 ^ 64 := by
    have := e70_len a C.g_999 ha
    rw [hg]; omega
  have hgl18 : g.length < 2 ^ 18 := by
    have := e70_len a C.g_999 ha
    rw [hg]; exact this
  have hw32 : ∀ w ∈ g, w.toNat < 2 ^ 32 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hw
    have := e72_all 16777216 g 0 gl h72 p (Nat.zero_le _) hp
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp] using this
  have hm : C.g41 [] a = g.flatMap JBits.le4 := by
    rw [gb]
    have := g40_le4 [] g gl 16777216 0 [] (by omega) (by omega)
    simpa using this
  by_cases hex : ∃ (c : List UInt8) (Cj : List CallProbe.J), Cj.length < 2 ^ 18 ∧ (∀ j ∈ Cj, SimW.JOK j) ∧
      C.g41 [] a = C.g40 16777216 c (Cj.map CallProbe.encG) 0 []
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
    have hcode : C.e126 [] a = bs (C.e124 (Cj.map encG)) := by
      rw [he]
      have hl124 : (C.e124 (Cj.map encG)).length < 2 ^ 30 := by rw [hE, xcode_len]; exact hW.size
      have := e131_gen [] (C.e124 (Cj.map encG)) (by omega) 1073741824 0 [] (by omega) (by omega)
      simpa using this
    refine ⟨ximg Cj, by rw [hBx, hcode, hE]; rfl, fun c' Cj' h1 h2 h3 => ?_⟩
    have : Cj' = Cj := cjUnique c' c Cj' Cj h1 hl h2 hj (h3.symm.trans e)
    rw [this]; exact ⟨rfl, hW⟩
  · exact ⟨⟨Bx, CallProbe.LinkLay.lin 0, fun _ => True, fun _ _ => False⟩, rfl,
      fun c Cj h1 h2 h3 => absurd ⟨c, Cj, h1, h2, h3⟩ hex⟩

variable {T : GTarget}

/-- what the three runs need of a tree and of the code for it: its facts, and the image -/
structure Tree (T : GTarget) (p : List DefA) (code : List UInt8) (ts : List UInt64) (Ks : List (List Nat)) (I : Img) : Prop where
  parses : ParsesProgram ts p
  short : ts.length < 2 ^ 24
  kinds : OwnSpec.progOk [] [] Ks p = true
  small : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2
  words : C.g41 [] (serialize p) ≠ []
  image : I.code = code
  valid : ∀ Cj : List CallProbe.J, Cj.length < 2 ^ 18 → C.g41 [] (serialize p) = C.g40 16777216 [] (Cj.map CallProbe.encG) 0 [] →
    (∀ j ∈ Cj, SimW.JOK j) → T.valid Cj I

variable {p : List DefA} {code : List UInt8} {ts : List UInt64} {Ks : List (List Nat)} {I : Img}

/-- `run_ok` -/
theorem ok_tree (L : T.Laws) (hwin : 2 ^ 31 ≤ T.M.ramStart) (F : Tree T p code ts Ks I) {s : T.M.State} {call : Call}
    {x y : List UInt8} (sc : StartCorrect T.M s call code x) (hld : T.loader s call code x) (hSem : Sem κC p x = .ok y)
    (hy : y.length ≤ call.outputLength) (hmem : max 16 (Msp p x) ≤ call.workLength) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = (if y = [] then 1 else 0) ∧
      readMemory (T.M.observe s') call.outputAddress y.length = some y ∧
      (T.M.observe s').register T.M.mapping.outputLength = y.length.toUInt64 ∧
      (∀ a, Outside a (call.outputAddress, y.length) → Outside a (call.workAddress, call.workLength) →
        (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨hP, hts, hO, hK2, h, hI, hV⟩ := F
  rw [← hI] at sc hld
  have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
  have r32 := L.ram.2
  have wa := sc.workAligned
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  rcases gen_HDM hP ⟨Ks, hO, hK2⟩ x sc.inputSmall call.workAddress.toNat call.workLength wa (by omega) (by omega)
    (by omega) with ⟨y', hS', hS⟩ | ⟨hS', -⟩ | ⟨-, hlt⟩
  · rw [hSem] at hS'; cases hS'
    obtain ⟨s', r, pc, st, ol, rd, fr, kp, cf⟩ := host_ok L [] hP Ks hO hK2 (ParSerLen.ser_lt hP hts) h
      (dbStage capStage [] ts p hP hts ⟨Ks, hO, hK2⟩ h) I hV sc hld y hSem hy (by omega) hS
    exact ⟨s', r, pc, st, rd, ol, fr, kp, cf⟩
  · rw [hSem] at hS'; cases hS'
  · omega

/-- `run_cap` -/
theorem cap_tree (L : T.Laws) (hwin : 2 ^ 31 ≤ T.M.ramStart) (F : Tree T p code ts Ks I) {s : T.M.State} {call : Call}
    {x : List UInt8} (sc : StartCorrect T.M s call code x) (hld : T.loader s call code x) (hSem : Sem κC p x = .error .cap)
    (hmem : max 16 (Msp p x) ≤ call.workLength) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = capStatus ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨hP, hts, hO, hK2, h, hI, hV⟩ := F
  rw [← hI] at sc hld
  have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
  have r32 := L.ram.2
  have wa := sc.workAligned
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  rcases gen_HDM hP ⟨Ks, hO, hK2⟩ x sc.inputSmall call.workAddress.toNat call.workLength wa (by omega) (by omega)
    (by omega) with ⟨y', hS', -⟩ | ⟨-, hS⟩ | ⟨-, hlt⟩
  · rw [hSem] at hS'; cases hS'
  · obtain ⟨s', r, pc, st, rest⟩ := host_stop L [] hP Ks hO hK2 (ParSerLen.ser_lt hP hts) h
      (dbStage capStage [] ts p hP hts ⟨Ks, hO, hK2⟩ h) I hV sc hld (by omega) (fk := .cap) (by decide) hS
    exact ⟨s', r, pc, st.trans (by decide), rest⟩
  · omega

/-- `run_room` -/
theorem room_tree (L : T.Laws) (hwin : 2 ^ 31 ≤ T.M.ramStart) (F : Tree T p code ts Ks I) {s : T.M.State} {call : Call}
    {x : List UInt8} (sc : StartCorrect T.M s call code x) (hld : T.loader s call code x)
    (hlt : call.workLength < max 16 (Msp p x)) :
    ∃ s', Runs T.M s s' ∧ (T.M.observe s').programCounter = call.returnAddress ∧
      (T.M.observe s').register T.M.mapping.status = oomFlag ∧
      (T.M.observe s').register T.M.mapping.outputLength = 0 ∧
      (∀ a, Outside a (call.workAddress, call.workLength) → (T.M.observe s').memory a = (T.M.observe s).memory a) ∧
      KeptRegisters T.M s s' ∧ T.M.configured s' := by
  obtain ⟨hP, hts, hO, hK2, h, hI, hV⟩ := F
  rw [← hI] at sc hld
  have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi
  have r32 := L.ram.2
  have wa := sc.workAligned
  by_cases hsm : (call.workAddress.toNat + call.workLength) / 8 * 8 < call.workAddress.toNat + 16
  · exact host_tiny L [] hP Ks hO hK2 (ParSerLen.ser_lt hP hts) h
      (dbStage capStage [] ts p hP hts ⟨Ks, hO, hK2⟩ h) I hV sc hld hsm
  · have hl16 : 16 ≤ Msp p x := Msp_ge p _
    have hxl := sc.inputSmall
    obtain ⟨s', r, pc, st, rest⟩ := host_stop L [] hP Ks hO hK2 (ParSerLen.ser_lt hP hts) h
      (dbStage capStage [] ts p hP hts ⟨Ks, hO, hK2⟩ h) I hV sc hld (by omega) (fk := .room) (by decide) (fun Tb => by
        have e : (call.workAddress.toNat + call.workLength) / 8 * 8 =
            call.workAddress.toNat + 16 + (call.workLength / 8 * 8 - 16) := by omega
        have := lt_room shiftInv hP hts ⟨Ks, hO, hK2⟩ hxl (T := Tb) (hb := call.workAddress.toNat + 16)
          (u := call.workLength / 8 * 8 - 16) (by omega) (by omega) (by omega) (by unfold Msp at hlt; omega)
        unfold RS at this; rw [e]; exact this)
    exact ⟨s', r, pc, st.trans oomFlag_eq, rest⟩

/-- **what `Programs.made` can say for the text `src`**: its tree has slot kinds, and the program is the translator on the tree's words -/
def MadeTree (src : List UInt8) (comp : CompiledA) : Prop :=
  ∃ p, pOf src = some p ∧ LinearK p ∧ treeCode (serialize p) ≠ [] ∧
    comp = ⟨treeCode (serialize p), 1, fun inp => [.alloc (spaceC src inp)]⟩

/-- **every run of such code on Kraken**: `C_outcome_release_x86K` with `MadeTree` in the place of `compileNanoX86` -/
theorem C_outcome_tree (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : x86K.State) (call : Call)
    (h : MadeTree src compiled ∧ StartCorrect x86K startState call compiled.code input ∧
      LoaderMaps X86Executable X86Writable startState call compiled.code) :
    ((call.workLength < memoryNeeded compiled input) → ∃ finishState, StopsWith x86K oomFlag startState call finishState) ∧
    ((memoryNeeded compiled input ≤ call.workLength) → ∀ p, (pOf src = some p) →
      ((Sem κC p input = .error .cap) → ∃ finishState, StopsWith x86K capStatus startState call finishState) ∧
      (∀ out, (Sem κC p input = .ok out) → (out.length ≤ 2 ^ 21) ∧
        ((out.length ≤ call.outputLength) → ∃ finishState, EndsWith x86K startState call out finishState))) := by
  obtain ⟨⟨p, hpo, hL, hne, rfl⟩, sc, hld⟩ := h
  have hq : ∃ q, ∃ ts, DsSpec.LexesD src ts ∧ ParsesProgram ts q ∧ NumSpec.numOkP q := by
    unfold pOf at hpo; split at hpo
    · assumption
    · cases hpo
  have hp : ∃ ts, DsSpec.LexesD src ts ∧ ParsesProgram ts p ∧ NumSpec.numOkP p := by
    have e : p = Classical.choose hq := by unfold pOf at hpo; rw [dite_eq_left hq] at hpo; exact (Option.some.inj hpo).symm
    rw [e]; exact Classical.choose_spec hq
  obtain ⟨ts, ⟨t0, hlex, hds⟩, hP, -⟩ := hp
  have hts : ts.length < 2 ^ 24 := (DsSpec.ds_tokWF (lexesN_tokWF hlex) hds).2
  obtain ⟨hw, hI⟩ := genOKG_tree (M := x86K) (X := X86Executable) (W := X86Writable) (serialize p) hne
  obtain ⟨I, hI, hV⟩ := hI (ParSerLen.ser_lt hP hts)
  obtain ⟨Ks, hO, hK2⟩ := hL
  have F : Tree (x86Target x86K X86Executable X86Writable) p (treeCode (serialize p)) ts Ks I :=
    ⟨hP, hts, hO, hK2, hw, hI, fun Cj hc hg hj => hV [] Cj hc hj hg⟩
  have Lw := xLaws x86Sem
  have hwin : 2 ^ 31 ≤ x86K.ramStart := by decide
  have hMN : memoryNeeded ⟨treeCode (serialize p), 1, fun inp => [.alloc (spaceC src inp)]⟩ input = max 16 (Msp p input) := by
    have hsp : spaceC src = fun inp => max 16 (Msp p inp) := by unfold spaceC; rw [hpo]
    simp [memoryNeeded, peak, inUse, hsp]
  rw [hMN]
  refine ⟨fun hlt => ?_, fun hmem p' hp' => ?_⟩
  · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := room_tree Lw hwin F sc hld hlt
    exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of x86K_halts sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
  · obtain rfl : p = p' := Option.some.inj (hpo.symm.trans hp')
    refine ⟨fun hS => ?_, fun out hS => ⟨?_, fun hfit => ?_⟩⟩
    · obtain ⟨f, r, pc, st, ol, fr, kp, cf⟩ := cap_tree Lw hwin F sc hld hS hmem
      exact ⟨f, r, pc, st, ol, fr, kp, cf, halted_of x86K_halts sc (Nat.zero_le _) pc (fun a _ hw => fr a hw) cf⟩
    · have c1 := (blocks_of Lw sc).workLo; have c2 := (blocks_of Lw sc).workHi
      have r32 := Lw.ram.2
      have hw' : 2 ^ 31 ≤ (x86Target x86K X86Executable X86Writable).M.ramStart := hwin
      exact out_le hP ⟨Ks, hO, hK2⟩ sc.inputSmall hS sc.workAligned (by omega) (by omega) hmem
    · obtain ⟨f, r, pc, st, rd, ol, fr, kp, cf⟩ := ok_tree Lw hwin F sc hld hS hfit hmem
      exact ⟨f, r, pc, st, rd, ol, fr, kp, cf, halted_of x86K_halts sc hfit pc fr cf⟩

#print axioms C_outcome_tree
end X86K
