-- SPDX-License-Identifier: GPL-2.0-only
import ShowEnds
import ShellSane
import CallAll
/-! # What `step` assumes of a script (`Told`) is so, for every disk whose names are clean -/
namespace Call
open Script (le4 eventB)
open Base (Mem slice write)
open Shell (Gave)
open Brain (pTH rAW)
/-- if no disk is taken out, something comes, too -/
theorem hears_there (D : Disk) {P : Nat → Text → Option Text} (w : What) (M : Mem) (hw : w ≠ .much) : ∃ ev see M', Hears D P w M ev see M' false := by
  have k0 : ∀ t n, Kept t n M M := fun t n i _ _ _ => rfl
  cases w with
  | next => exact ⟨_, _, _, .next 0 0 (k0 _ _) (by decide)⟩
  | much => exact absurd rfl hw
  | file n t =>
    by_cases h : n.toNat ≤ 254
    · cases hf : D (slice M pTH.toNat n.toNat) with
      | none => exact ⟨_, _, _, .nofile 0 0 h hf (k0 _ _) (by decide)⟩
      | some f =>
        by_cases q : f.length ≤ 900000
        · exact ⟨_, _, _, .file (M' := write M t.toNat f) hf h q (fun i _ _ z => Base.write_off _ _ _ _ (by omega)) (Base.slice_write _ _ _)⟩
        · exact ⟨_, _, _, .bigfile 0 0 hf h (by omega) (k0 _ _) (by decide)⟩
    · exact ⟨_, _, _, .longname 0 0 (by omega) (k0 _ _) (by decide)⟩
  | run p n =>
    by_cases h : ∃ o, P p.toNat (slice M 0 n.toNat) = some o ∧ o.length ≤ 900001
    · obtain ⟨o, h1, h2⟩ := h
      exact ⟨_, _, _, .ran (M' := write M rAW.toNat o) h1 h2 (fun i h _ _ => Base.write_off _ _ _ _ (by show ¬(0x200000 ≤ i ∧ i < 0x200000 + _); omega)) (Base.slice_write _ _ _)⟩
    · exact ⟨_, _, _, .failed 0 0 (fun o q => Nat.lt_of_not_le fun z => h ⟨o, q, z⟩) (k0 _ _) (by decide)⟩
/-- an end that may come if no disk is taken out; its output and its messages have their room -/
theorem goes_end {D P T R g x M} (h : Goes D P T R g x M) : ∃ E, R g E ∧ ∀ st lf out said, E = .done st lf out said → out.length ≤ 900000 ∧ said.length ≤ 900000 := by
  induction h with
  | much a _ _ _ r => exact ⟨_, r, fun _ _ _ _ q => by cases q⟩
  | over st lf out said _ _ h1 h2 _ _ r => exact ⟨_, r, fun _ _ _ _ q => by cases q; exact ⟨h1, h2⟩⟩
  | step a _ hw _ _ _ _ ih => obtain ⟨ev, see, M', h⟩ := hears_there D a.w (a.mem _) hw; have := ih ev see M' false h; rwa [Bool.or_false] at this
/-- **what a pipeline gives has its room**: at most 900000 bytes of output, and of messages. That is said of the specification, and it is known because the program `call` meets it and has no more room -/
theorem pipe_room {D : Disk} (short : ∀ p, 254 < p.length → D p = none) {l : List (List Text × Option Text)} (hl : l ≠ []) (ok : ∀ t ∈ l, OkT t) (hT : (code l).length ≤ 60000) (hw : (Shell.pipe (Prompt.world D helpText) none l).work ≤ Shell.mostWork) :
    (Shell.pipe (Prompt.world D helpText) none l).output.length ≤ 900000 ∧ (Shell.pipe (Prompt.world D helpText) none l).said.length ≤ 900000 := by
  obtain ⟨E, h1, h2⟩ := goes_end (call_all (P := fun p x => some (prog p x)) (fun _ _ _ => rfl) short hl ok hT (Nat.le_refl _) 0 (fun _ => 0))
  unfold Right' at h1; simp only [Bool.false_eq_true, if_false] at h1; rw [if_pos hw] at h1
  exact h2 _ _ _ _ h1
theorem size_code (l : List (List Text × Option Text)) : (code l).length = Shell.sizeAll l := by
  induction l with
  | nil => rfl
  | cons t l ih => obtain ⟨ws, f⟩ := t; rw [code_cons, List.length_cons, List.length_append, List.length_append, ih, codeW_len]; cases f <;> simp [Shell.sizeAll, fileCode] <;> omega
end Call
namespace Show
open Script (OkV eventB)
open Step (Typed)
/-- **what is assumed of the disk**: a path that is there has at most 254 bytes, and the list of a directory has no control byte -/
structure Plain (D : Disk) : Prop where
  short : ∀ p, 254 < p.length → D p = none
  big : ∀ p t, D p = some t → p.getLast? = some 47 → ∀ b ∈ t, Script.big b
theorem names_ours : ∀ n, n ∈ Script.ourTools ↔ n ∈ Prompt.toolNames helpText := by
  have a : (∀ n ∈ Script.ourTools, n ∈ Prompt.toolNames helpText) ∧ ∀ n ∈ Prompt.toolNames helpText, n ∈ Script.ourTools := by decide +kernel
  exact fun n => ⟨a.1 n, a.2 n⟩
theorem names_clean {D : Disk} (h : Plain D) : Script.Clean (Prompt.world D helpText) := by
  intro d l k hd q n hn b hb
  have q : Prompt.names D d = some (l, k) := q
  unfold Prompt.names at q
  have last : (if d = [] then [47] else d).getLast? = some 47 := by rcases hd with rfl | hd; rfl; split; rfl; exact hd
  split at q
  · cases q; cases hn
  · rename_i t ht; split at q
    · cases q; exact h.big _ _ ht last b (Script.names_from hn b hb).1
    · cases q
/-- what stays true of a session besides its picture -/
structure Sound (a : Prompt.Session) : Prop where
  vars : OkV a.shell.vars
  begun : Parse.Typed a.begun
theorem sound0 : Sound {} := ⟨by constructor <;> simp, fun b hb => by cases hb⟩
theorem told_ok {D : Disk} (h : Plain D) {a : Prompt.Session} (so : Sound a) (hl : Typed a.line) {sh : Shell.State} (e : meant D helpText a = some sh) : Told sh ∧ OkV sh.vars := by
  have ty : Parse.Typed (a.begun ++ a.line ++ [10]) := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact so.begun b hb
      · exact .inl (hl b hb).1
    · exact .inr (List.mem_singleton.1 hb)
  unfold meant at e
  obtain ⟨v, S, w⟩ := Script.step_sane (names_clean h) (s := { a.shell with ran := [] }) so.vars (fun r hr => by cases hr) ty e
  have sl : (a.begun ++ a.line ++ [10]).length < 2 ^ 28 ∨ sh.ran = [] := by
    by_cases q : Shell.room < (a.begun ++ a.line ++ [10]).length
    · right; unfold Shell.step at e; dsimp only at e; rw [if_pos q] at e; cases e; rfl
    · left; have : Shell.room = 60000 := rfl; omega
  refine ⟨⟨fun r hr => ?_, fun u q => ⟨(w u q).1, Nat.le_trans (w u q).2 (by decide)⟩⟩, v⟩
  have ll := sl.resolve_right fun z => by rw [z] at hr; cases hr
  rw [← Script.step_tools names_ours] at e
  obtain ⟨ran, e1, e2⟩ := Shell.file_never_runs _ _ _ _ _ (by unfold Parse.ToolOk; decide +kernel) ty ll e
  have e1 : sh.ran = ran := by simpa using e1
  obtain ⟨s1, s2, s3, k, g1, g2, g3, g4⟩ := S r hr
  have ok : ∀ t ∈ r.tools, Call.OkT t := fun t ht => by
    obtain ⟨n, n1, n2, -⟩ := e2 r (e1 ▸ hr) t ht
    obtain ⟨s4, s5⟩ := s2 t ht
    obtain ⟨args, n3⟩ : ∃ args, t.1 = n :: args := by cases q : t.1 with | nil => rw [q] at n1; cases n1 | cons m args => rw [q] at n1; cases n1; exact ⟨_, rfl⟩
    exact ⟨⟨n, args, n3, (names_ours n).1 n2, fun w hw => s4 w (by rw [n3]; simp [hw])⟩, s5⟩
  have sz : (Call.code r.tools).length ≤ 60000 := by rw [Call.size_code]; exact s3
  have R : Shell.result (Prompt.world D helpText) k r.tools = Shell.pipe (Prompt.world D helpText) none r.tools := rfl
  rw [R] at g2 g3 g4
  obtain ⟨o1, o2⟩ := Call.pipe_room h.short s1 ok sz g4
  exact ⟨by rw [g2]; exact o1, by rw [g3]; exact o2, sz, fun t ht => ⟨by obtain ⟨⟨n, args, e, -⟩, -⟩ := ok t ht; rw [e]; simp, (s2 t ht).1, (s2 t ht).2⟩⟩
/-- **After each key and each answer the rows are the picture of the specification**, for every disk that is `Plain`; and so on for the next key -/
theorem step_sound {s : Screen} {D : Disk} (h : Plain D) {a : Prompt.Session} {t : St} (H : Holds s a t) (so : Sound a) (k b : UInt8) :
    Turn s D helpText a (Prompt.press s D helpText a k) k (m (eventB 3 b k.toNat ++ t.bytes)) ∧ Sound (Prompt.press s D helpText a k) := by
  have tl : Typed a.line := by rw [← H.line]; exact H.fit.line.1
  refine ⟨step_all H k b fun _ sh e => (told_ok h so tl e).1, ?_⟩
  have ty : Parse.Typed (a.begun ++ a.line ++ [10]) := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact so.begun b hb
      · exact .inl (tl b hb).1
    · exact .inr (List.mem_singleton.1 hb)
  have no : Parse.Typed [] := fun b hb => by cases hb
  unfold Prompt.press; split
  · dsimp only; have T := fun sh => told_ok h so tl (sh := sh); unfold meant at T
    cases e : Shell.step (Prompt.world D helpText) (Prompt.toolNames helpText) { a.shell with ran := [] } (a.begun ++ a.line ++ [10]) with
    | none => exact ⟨so.vars, ty⟩
    | some sh => exact ⟨(T sh e).2, no⟩
  split; · exact ⟨so.vars, no⟩
  split; · dsimp only; split <;> split <;> first | exact so | exact ⟨so.vars, so.begun⟩
  · exact ⟨so.vars, so.begun⟩
/-- the assumptions can be so: the disk of the bites of `call`, and the first session -/
theorem plain2 : Plain Call.D2 := ⟨Call.short2, fun p t h _ => by
  unfold Call.D2 at h; split at h; · cases h; unfold Script.big; decide +kernel
  split at h; · cases h; unfold Script.big; decide +kernel
  split at h; · cases h; unfold Script.big; decide +kernel
  cases h⟩
end Show
