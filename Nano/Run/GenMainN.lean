/- `gen_main` for Gen's program with its jal offsets normalised (`SimW.norm`): the same words, the same safe runs, and
every instruction `JOK` (what a byte translator such as rv2arm needs). -/
import Nano.Run.GenMain
import Nano.Run.JNorm
namespace Templates
open CallProbe C GenRef ParSpec

/-- the start code's first words (its size check), the same for every main address -/
def startPre : List J :=
  [.addi 30 12 240, .srli 31 2 3, .slli 31 31 3, .addi 31 31 (-8), .bgeu 31 30 4, .addi 10 0 (-12), .addi 11 0 0, .jalr 0 1]

theorem at_pre {C : List J} {S w : Nat} (h : At C S (startJ S w)) : At C S startPre := by
  intro i hi
  have := h i (by simp [startJ]; simp [startPre] at hi; omega)
  rw [this]; simp [startPre] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem stubT_norm : stubT.map SimW.norm = stubT := rfl

/-- `C` runs main from every start state: as `Norm`, with a property `Q` of the program itself in place of Gen's words -/
def HasCode (ov : Nat → Option HandRun) (p : List DefA) (Q : List J → Prop) : Prop :=
  ∀ (s0 : St) (x : List UInt8), s0.x 11 = UInt64.ofNat x.length → x.length < 2 ^ 64 →
    (∀ i, i < x.length → lbm s0.m ((s0.x 10).toNat + i) = (x.getD i 0).toUInt64) →
    ∃ (C : List J) (pr S : Nat) (T : Buf), Q C ∧ C.length < 2 ^ 18 ∧ At C 0 (stubJ S) ∧
      At C S startPre ∧ S + 43 ≤ C.length ∧ At C (pr + 1) (exitT (-34)) ∧ (∀ j ∈ C, SimW.JOK j) ∧ MainRuns ov C pr T p s0 x

theorem HasCode.mono {ov : Nat → Option HandRun} {p : List DefA} {Q Q' : List J → Prop} (h : HasCode ov p Q)
    (hq : ∀ C, C.length < 2 ^ 18 → (∀ j ∈ C, SimW.JOK j) → Q C → Q' C) : HasCode ov p Q' := fun s0 x a b c => by
  obtain ⟨C, pr, S, T, h1, h2, h3, h4, h5, he, h6, h7⟩ := h s0 x a b c
  exact ⟨C, pr, S, T, hq C h2 h6 h1, h2, h3, h4, h5, he, h6, h7⟩

/-- a program with normal jal offsets: the same words, the same safe runs -/
theorem norm_code {ov : Nat → Option HandRun} {p : List DefA} {C : List J} {pr S : Nat} {T : Buf} {s0 : St} {x : List UInt8} (hc18 : C.length < 2 ^ 18) (hst : At C 0 (stubJ S))
    (hss : ∃ w, At C S (startJ S w)) (h32 : S + 43 ≤ C.length) (hex : At C (pr + 1) (exitT (-34))) (hgl : GL C) (hrun : MainRuns ov C pr T p s0 x) :
    ((C.map SimW.norm).map encG = C.map encG) ∧ (C.map SimW.norm).length < 2 ^ 18 ∧ At (C.map SimW.norm) 0 (stubJ S) ∧
      At (C.map SimW.norm) S startPre ∧ S + 43 ≤ (C.map SimW.norm).length ∧ At (C.map SimW.norm) (pr + 1) (exitT (-34)) ∧ (∀ j ∈ C.map SimW.norm, SimW.JOK j) ∧ MainRuns ov (C.map SimW.norm) pr T p s0 x := by
  have hmap : (C.map SimW.norm).map encG = C.map encG := by
    rw [List.map_map]; apply List.map_congr_left; intro j _; exact SimW.encG_norm j
  have hlen : (C.map SimW.norm).length = C.length := List.length_map _
  refine ⟨hmap, by rw [hlen]; exact hc18, ?_, ?_, by rw [hlen]; exact h32, SimW.at_norm hex (fun j hj => ?_), ?_, ?_⟩
  · refine SimW.at_norm hst (fun j hj => ?_)
    rcases List.mem_cons.1 hj with rfl | hj
    · exact SimW.norm_id (fun rd o e => by cases e; omega)
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
      have e := congrArg (·[n]?) stubT_norm
      simpa [hn] using e
  · obtain ⟨w, hw⟩ := hss
    refine SimW.at_norm (at_pre hw) (fun j hj => ?_)
    simp only [startPre, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [exitT, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
    exact SimW.jok_norm j0 (hgl j0 hj0)
  · unfold MainRuns at hrun ⊢
    intro KL E0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    replace a7 : LinkOK C s0 := fun n off h => a7 n _ (by rw [List.getElem?_map, h]; rfl)
    obtain ⟨r1, r2⟩ := hrun KL E0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    refine ⟨fun vs H' hS => ?_, fun fk hk hS => ?_⟩
    · obtain ⟨y, hy, hY, hL⟩ := r1 vs H' hS
      refine ⟨y, hy, fun b0 b1 b2 b3 => ?_, fun q => ?_⟩
      rotate_left
      · obtain ⟨s2, h2, rest⟩ := hL q
        exact ⟨s2, SimW.sstarX_norm h2, rest⟩
      obtain ⟨s3, h3, h4, rest⟩ := hY b0 b1 b2 b3
      exact ⟨s3, SimW.sstarX_norm h3, by rw [List.getElem?_map, h4]; rfl, rest⟩
    · obtain ⟨s2, h2, rest⟩ := r2 fk hk hS
      exact ⟨s2, SimW.sstarX_norm h2, rest⟩

theorem gen_mainN (c : List UInt8) {p : List DefA} (hP : NanoMain.GenP p)
    (Ks : List (List Nat)) (hO : OwnSpec.progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hXl : (serialize p).length < 2 ^ 31) (h : g41 c (serialize p) ≠ []) (hdb : ∀ d ∈ p, DB d)
    (s0 : St) (x : List UInt8) (hx11 : s0.x 11 = UInt64.ofNat x.length) (hxl : x.length < 2 ^ 64)
    (hxm : ∀ i, i < x.length → lbm s0.m ((s0.x 10).toNat + i) = (x.getD i 0).toUInt64) :
    ∃ (C : List J) (pr S : Nat) (T : Buf),
      g41 c (serialize p) = g40 16777216 c (C.map encG) 0 [] ∧ C.length < 2 ^ 18 ∧ At C 0 (stubJ S) ∧
      At C S startPre ∧ S + 43 ≤ C.length ∧ At C (pr + 1) (exitT (-34)) ∧ (∀ j ∈ C, SimW.JOK j) ∧
      MainRuns (fun _ => none) C pr T p s0 x := by
  obtain ⟨C, pr, S, T, hg, hc18, hst, hss, h32, hgl, hex, hrun⟩ := gen_main c hP Ks hO hK2 hXl h hdb s0 x hx11 hxl hxm
  obtain ⟨hmap, r⟩ := norm_code hc18 hst hss h32 hex hgl hrun
  exact ⟨C.map SimW.norm, pr, S, T, by rw [hmap]; exact hg, r⟩

end Templates
