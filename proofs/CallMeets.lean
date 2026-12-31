-- SPDX-License-Identifier: GPL-2.0-only
import CallPipe
/-! # nano/next/call.lean meets its specification -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the state with which it begins, with `left` work -/
def zero (left : Nat) : C := { ph := 0, lf := UInt64.ofNat left, a := 0, ni := 0, ne := 0, ng := 0, g0 := 0, cu := 0, mi := 0, th := 0, co := 0, st := 0, e := [], o := [], b := [] }
theorem begin_eq {x : List UInt8} {b0 : UInt8} {left : Nat} {T : Text} (hx : x = eventB 5 b0 left ++ T) (hl : left < 2 ^ 32) (hT : T.length ≤ 60000) : m x = (Ask.mk [] [] (stateB (zero left) T) .next).bytes := by
  subst hx
  have L : (eventB 5 b0 left ++ T).length < 2 ^ 32 := by simp [eventB, le4]; omega
  have a0 : Seg (eventB 5 b0 left ++ T) 0 (len (eventB 5 b0 left ++ T)) (5 :: b0 :: 0 :: 0 :: (le4 left ++ T)) := (Seg.all _ L).of_eq (by simp [eventB])
  generalize eventB 5 b0 left ++ T = x at *
  obtain ⟨-, r0, a1, -⟩ := Seg.cons a0; obtain ⟨-, -, a2, -⟩ := Seg.cons a1; obtain ⟨-, -, a3, -⟩ := Seg.cons a2; obtain ⟨-, -, a4, -⟩ := Seg.cons a3
  obtain ⟨n1, b1⟩ := Script.b4_eq (show Seg x 4 _ _ from a4) hl
  have b1 : Seg x 8 (len x) T := b1
  have e1 : l4 x 4 = UInt64.ofNat left := UInt64.toNat_inj.1 (by show (Script.b4 x 4).toNat = _; rw [n1, UInt64.toNat_ofNat']; omega)
  have sz := b1.size
  have st : cut (len' x) x 8 (len x) (Brain.w4 0 (Brain.w4 (len x - 8) (Brain.nulls 40 40 (Brain.w4 (l4 x 4) (Brain.w4 0 []))))) = stateB (zero left) T := by
    rw [cut_at b1, w4_low 0 (m := 0) rfl, w4_low _ sz, Script.w4_eq (l4 x 4), w4_low 0 (m := 0) rfl, e1]
    have nu : ∀ o : Text, Brain.nulls 40 40 o = o ++ List.replicate 40 0 := by intro o; simp [Brain.nulls, put_eq]
    rw [nu]; simp [stateB, numsB, zero, le4]
  unfold m; dsimp only
  rw [show rd x 0 = 5 from r0, if_pos (by decide), st]; rfl
theorem next_some (T : Text) (left : Nat) (hl : left < 2 ^ 32) (hT : T.length ≤ 60000) : (Ask.mk [] [] (stateB (zero left) T) .next).Good :=
  ⟨Nat.zero_le _, by simp, by rw [stateB_len]; show 56 + _ + 0 ≤ _; omega, Nat.zero_le _, fun _ _ h => by simp at h⟩
/-- **what comes of a pipeline**: the end that the specification says; or, if a disk was taken out, its message alone, or that it was too much work -/
def Right' (D : Disk) (l : List (List Text × Option Text)) (left : Nat) (g : Bool) (E : End) : Prop :=
  let r := Shell.pipe (Prompt.world D helpText) none l
  if g then E = .much ∨ ∃ n left', E = .done 2 left' [] (n ++ Shell.takenOut ++ [10]) else if r.work ≤ left then E = .done r.status (left - r.work) r.output r.said else E = .much
/-- **`call`, from the pipeline that `shell` gives it to the end**, for tools of which `ToolOk` is proved -/
theorem call_ok {D : Disk} {P : Nat → Text → Option Text} (short : ∀ p, 254 < p.length → D p = none) {l : List (List Text × Option Text)} (hl : l ≠ []) (ok : ∀ t ∈ l, OkT t) (tools : ∀ t ∈ l, ∀ n, t.1.head? = some n → ToolOk D P n) (hT : (code l).length ≤ 60000) {left : Nat} (lf : left ≤ Shell.mostWork) (b0 : UInt8) (M : Mem) :
    Goes D P (code l) (Right' D l left) false (eventB 5 b0 left ++ code l) M := by
  have mw : Shell.mostWork = 2 ^ 26 := rfl
  have G : Gone (Right' D l left) := ⟨fun n left' => .inr ⟨n, left', rfl⟩, .inl rfl⟩
  have W := pipe_work (Prompt.world D helpText) none hl
  have lk : Shell.look = 65536 := rfl
  have Mt : ∀ k, k + Shell.look = left → Meets (Right' D l left) (Shell.pipe (Prompt.world D helpText) none l) (k + (Shell.look + 0)) [] := fun k hk =>
    ⟨fun h => by unfold Right'; dsimp only; rw [if_neg (by decide), if_pos (by omega)]; congr 1; omega, fun h => by unfold Right'; dsimp only; rw [if_neg (by decide), if_neg (by omega)]⟩
  have Z : ∀ ph lf' : UInt64, ph.toNat < 2 ^ 32 → lf'.toNat < 2 ^ 32 → Fits { zero left with ph := ph, lf := lf' } (code l) := fun ph lf' a b =>
    have z : (0 : UInt64).toNat < 2 ^ 32 := by decide
    ⟨⟨a, b, z, z, z, z, z, z, z, z, z, z⟩, hT, by show 0 ≤ _; omega⟩
  have ln : (UInt64.ofNat left).toNat = left := by rw [UInt64.toNat_ofNat']; omega
  refine .step _ (begin_eq rfl (by omega) hT) (by simp) (next_some _ _ (by omega) hT) (fun p n q => by simp at q) (hears_some _ _ _ _ (by simp) (by simp)) ?_
  intro ev see M' g' he
  obtain ⟨k, b, n', rfl, h5, hn, hz⟩ := hears_event he
  obtain ⟨rfl, rfl, K⟩ := next_only he
  obtain ⟨e', c1, c2, c3, -⟩ := load_eq (s := zero left) (T := code l) (z := see) (Z 0 (UInt64.ofNat left) (by decide) (by rw [ln]; omega)).small h5 (b := b) hn (by
    have := stateB_len (zero left) (code l); simp only [List.length_append, eventB, le4, List.length_cons, List.length_nil]; rw [this]; show _ + (56 + _ + 0 + _) < _; omega)
  have co : cost (zero left).ph (4 : UInt8).toUInt64 (UInt64.ofNat n') (zero left).ni = look := rfl
  rw [co] at c1
  show Goes D P (code l) _ (false || false) (eventB 4 b n' ++ (stateB (zero left) (code l) ++ see)) M'
  by_cases q : (zero left).lf < look
  · rw [pay_much (by exact q)] at c1
    refine too_much c2 (s := { (zero left).bare with ph := 9 }) (Z 9 (UInt64.ofNat left) (by decide) (by rw [ln]; omega)) (Made.none M' _ rfl rfl) (by decide) (fun a => absurd rfl a) c1 rfl ?_
    rw [UInt64.lt_iff_toNat_lt] at q; have q : (UInt64.ofNat left).toNat < 65536 := q
    unfold Right'; dsimp only; rw [if_neg (by decide), if_neg (by omega)]
  · rw [pay_ok (by exact q)] at c1
    rw [UInt64.lt_iff_toNat_lt] at q; have q : ¬ (UInt64.ofNat left).toNat < 65536 := q
    have l3 : (UInt64.ofNat left - look).toNat = left - 65536 := by rw [sub_nat (by show 65536 ≤ _; omega), ln]; rfl
    refine pipe_ok G short (code l) l [] none [] (s := { (zero left).bare with lf := (zero left).lf - look }) hl ok tools rfl c2 c1 (Z 0 (UInt64.ofNat left - look) (by decide) (by rw [l3]; omega)) rfl rfl rfl rfl (fun i h => by simp at h) ⟨rfl, rfl⟩ ?_ ?_
    · refine ⟨?_, by decide⟩; show 65536 * (0 + 80) + 80 * (UInt64.ofNat left - look).toNat ≤ 65536 * 0 + 80 * 2 ^ 26; rw [l3]; omega
    · show Meets _ _ ((UInt64.ofNat left - look).toNat + (Shell.look + 0)) _; rw [l3]; exact Mt _ (by omega)
/-- the 13 tools need no more work than what is counted for each tool -/
theorem only_free {D : Disk} {n : Text} (h : n ∈ Prompt.toolNames []) (hl : letter n = 87 ∨ letter n = 73) {t : Tool} (ht : toolFor n = some t) (args : List Text) (inp : Option Text) : (Prompt.tool D helpText (n :: args) inp).work = 0 := by
  obtain ⟨l1, l2, -⟩ := letters_no n h hl
  have L : ∀ g : Gave, g.work = 0 → (lim n g).work = 0 := fun g q => by unfold lim; split; exact q; exact q
  have G : ∀ r, (Operands.gets args r).work = 0 := fun r => by unfold Operands.gets; split <;> rfl
  rw [tool_eq l1 ht l2]; refine L _ ?_
  split
  · rfl
  · split
    · cases inp with | none => rfl | some i => exact G _
    · exact G _
theorem only_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) : ∀ n ∈ onlyWords ++ Prompt.onlyInput, ToolOk D P n := by
  intro n hn R J x e M s k q _ hx S hm _ K
  obtain ⟨t, O⟩ := only_tools n hn; subst q
  have hl := (only_are _ k.known).2 hn
  have w := only_free (D := D) k.known hl O.tool J.args J.inp
  exact only_ok hP k hx S O hl hm (by have := K (by omega); rwa [w, Nat.sub_zero] at this)
/-- **`call` meets its specification**, for every pipeline of the 13 tools that take no files, with any words, each also with `< FILE`; for any disk, and whatever comes -/
theorem call_meets {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {l : List (List Text × Option Text)} (hl : l ≠ []) (ok : ∀ t ∈ l, OkT t) (only : ∀ t ∈ l, ∃ n ∈ onlyWords ++ Prompt.onlyInput, t.1.head? = some n) (hT : (code l).length ≤ 60000) {left : Nat} (lf : left ≤ Shell.mostWork) (b0 : UInt8) (M : Mem) :
    Goes D P (code l) (Right' D l left) false (eventB 5 b0 left ++ code l) M :=
  call_ok short hl ok (fun t h n q => by obtain ⟨n', h1, h2⟩ := only t h; rw [h2] at q; cases q; exact only_tool hP _ h1) hT lf b0 M
end Call
