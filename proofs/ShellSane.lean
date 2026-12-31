-- SPDX-License-Identifier: GPL-2.0-only
import ShellLine
import Never
/-! # spec/Shell.lean: what a script leaves is always of a kind that can be shown
Every pipeline that ran had words without control bytes, at most 60000 bytes of them, and was within the work that is allowed; and a script that stops says why. -/
namespace Script
open Shell (Word Piece State World Cmd Simple End Ran)
open Parse (OkW FineC FineS)
/-- a pipeline that `Shell.run` can have run -/
structure Sane (W : World) (r : Ran) : Prop where
  any : r.tools ≠ []
  words : ∀ t ∈ r.tools, (∀ w ∈ t.1, ∀ b ∈ w, big b) ∧ ∀ f, t.2 = some f → ∀ b ∈ f, big b
  size : Shell.sizeAll r.tools ≤ Shell.room
  gives : ∃ k, r.status = (Shell.result W k r.tools).status ∧ r.output = (Shell.result W k r.tools).output ∧ r.said = (Shell.result W k r.tools).said ∧ (Shell.result W k r.tools).work ≤ Shell.mostWork
def Keeps (W : World) (s : State) : Prop := OkV s.vars ∧ (∀ r ∈ s.ran, Sane W r) ∧ s.stopped = none
/-- what comes out keeps `Q`, whether it went through or stopped; and then it says why -/
def Out' (Q : State → Prop) (f : A → State) : Except (Text × State) A → Prop | .ok a => Q (f a) | .error (w, s) => Says w ∧ Q s
theorem out_bind {Q : State → Prop} {f : A → State} {g : B → State} {r : Except (Text × State) A} {k : A → Except (Text × State) B} (h : Out' Q f r) (H : ∀ a, r = .ok a → Q (f a) → Out' Q g (k a)) : Out' Q g (r >>= k) := by
  cases r with
  | ok a => exact H a rfl h
  | error e => exact h
theorem out_mono {Q Q' : State → Prop} {f : A → State} {r : Except (Text × State) A} (h : Out' Q f r) (H : ∀ s, Q s → Q' s) : Out' Q' f r := by
  cases r with | ok a => exact H _ h | error e => exact ⟨h.1, H _ h.2⟩
def Alike (s s' : State) : Prop := s'.vars = s.vars ∧ s'.ran = s.ran ∧ s'.stopped = s.stopped
theorem Alike.keeps {W} {s s' : State} (h : Alike s s') (k : Keeps W s) : Keeps W s' := by unfold Keeps; rw [h.1, h.2.1, h.2.2]; exact k
theorem pay_out (s : State) (n : Nat) : Out' (Alike s) id (Shell.pay s n) := by
  unfold Shell.pay; split
  · exact ⟨by unfold Says; decide +kernel, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem pay_work {s s' : State} {n : Nat} (h : Shell.pay s n = .ok s') : s.work + n ≤ Shell.mostWork := by unfold Shell.pay at h; split at h; cases h; omega
/-- no name in a directory has a control byte -/
def Clean (W : World) : Prop := ∀ d l k, (d = [] ∨ d.getLast? = some 47) → W.names d = some (l, k) → ∀ n ∈ l, ∀ b ∈ n, big b
theorem expand_out {W : World} (cl : Clean W) (s : State) (n : Nat) {w : Word} (hv : OkV s.vars) (hw' : OkW w ∧ Cmd.starOk.ok w = true) : Out' (Alike s) Prod.snd (Shell.expand W s n w) ∧ ∀ a, Shell.expand W s n w = .ok a → (∀ t ∈ a.1, ∀ b ∈ t, big b) ∧ n + Shell.size a.1 ≤ Shell.room := by
  have hw := hw'.1
  have one : ∀ t ∈ [Shell.flat s w], ∀ b ∈ t, big b := fun t ht => by rw [List.mem_singleton.1 ht]; exact flat_big hv hw
  have s1 : Shell.size [Shell.flat s w] = (Shell.flat s w).length + 1 := by simp [Shell.size]
  unfold Shell.expand; dsimp only
  split; · exact ⟨⟨by unfold Says; decide +kernel, rfl, rfl, rfl⟩, fun a h => by cases h⟩
  rename_i q
  split; · exact ⟨⟨rfl, rfl, rfl⟩, fun a h => by cases h; exact ⟨one, by rw [s1]; omega⟩⟩
  split; · exact ⟨⟨by unfold Says; decide +kernel, rfl, rfl, rfl⟩, fun a h => by cases h⟩
  rename_i names k hn
  have sl : (Shell.cut s w).1 = [] ∨ (Shell.cut s w).1.getLast? = some 47 := by
    obtain ⟨d, p, -, e2, -, e4, -⟩ := parts hv hw'; rw [e2]; rcases e4 with rfl | ⟨d', rfl⟩; exact .inl rfl; exact .inr (by simp)
  have dir : ∀ b ∈ (Shell.cut s w).1, big b := fun b hb => flat_big hv hw b (List.mem_of_mem_take hb)
  have fb : ∀ s1 : State, s1.vars = s.vars → s1.status = s.status → ∀ t ∈ Shell.found W s1 w names, ∀ b ∈ t, big b := fun s1 e1 e2 t ht b hb => by
    have ec : Shell.cut s1 w = Shell.cut s w := by unfold Shell.cut Shell.value; rw [e1, e2]
    unfold Shell.found at ht; rw [ec] at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
    have hm := (List.mem_filter.1 ((List.mergeSort_perm _ _).mem_iff.1 hm)).1
    rcases List.mem_append.1 hb with hb | hb
    · exact dir b hb
    · exact cl _ _ _ sl hn m hm b hb
  constructor
  · refine out_bind (pay_out s k) fun s1 _ e => ?_
    split; · exact e
    split; · exact ⟨by unfold Says; decide +kernel, e⟩
    split; · exact ⟨by unfold Says; decide +kernel, e⟩
    · exact e
  · intro a h
    obtain ⟨s1, h1, h⟩ := Shell.bind_eq h
    have e : s1.vars = s.vars ∧ s1.status = s.status := by unfold Shell.pay at h1; split at h1; cases h1; cases h1; exact ⟨rfl, rfl⟩
    try dsimp only at h
    split at h; · cases h; exact ⟨one, by simp [Shell.size] at *; omega⟩
    split at h; · cases h
    split at h; · cases h
    · rename_i q2; cases h; exact ⟨fb s1 e.1 e.2, Nat.le_of_not_lt q2⟩
theorem words_out {W : World} (cl : Clean W) (l : List Word) : ∀ (s : State) (n : Nat), OkV s.vars → (∀ w ∈ l, OkW w ∧ Cmd.starOk.ok w = true) → n ≤ Shell.room → Out' (Alike s) Prod.snd (Shell.words W s n l) ∧ ∀ a, Shell.words W s n l = .ok a → (∀ t ∈ a.1, ∀ b ∈ t, big b) ∧ n + Shell.size a.1 ≤ Shell.room := by
  induction l with
  | nil => intro s n _ _ hn; exact ⟨⟨rfl, rfl, rfl⟩, fun a h => by cases h; exact ⟨by simp, by simpa [Shell.size] using hn⟩⟩
  | cons w l ih =>
    intro s n hv hw hn; rw [Shell.words]
    obtain ⟨A, B⟩ := expand_out cl s n hv (hw w (by simp))
    constructor
    · refine out_bind A fun a h1 e => ?_
      have r := ih a.2 (n + Shell.size a.1) (by rw [e.1]; exact hv) (fun w h => hw w (by simp [h])) (B a h1).2
      exact out_bind (out_mono r.1 fun s' q => ⟨q.1.trans e.1, q.2.1.trans e.2.1, q.2.2.trans e.2.2⟩) fun b _ e2 => e2
    · intro c h
      obtain ⟨a, h1, h⟩ := Shell.bind_eq h
      have e : Alike s a.2 := by rw [h1] at A; exact A
      obtain ⟨b, h2, h⟩ := Shell.bind_eq h
      obtain ⟨b1, b2⟩ := (ih a.2 (n + Shell.size a.1) (by rw [e.1]; exact hv) (fun w h => hw w (by simp [h])) (B a h1).2).2 b h2
      cases h
      exact ⟨fun t ht => (List.mem_append.1 ht).elim ((B a h1).1 t) (b1 t), by simp only [Shell.size, List.map_append, List.sum_append] at b2 ⊢; omega⟩
theorem all_out {W : World} (cl : Clean W) (l : List Simple) : ∀ (s : State) (n : Nat), OkV s.vars → (∀ c ∈ l, FineS c ∧ ∀ w ∈ c.words, Cmd.starOk.ok w = true) → n ≤ Shell.room → Out' (Alike s) Prod.snd (Shell.allWords W s n l) ∧ ∀ a, Shell.allWords W s n l = .ok a → (∀ t ∈ a.1, (∀ w ∈ t.1, ∀ b ∈ w, big b) ∧ ∀ f, t.2 = some f → ∀ b ∈ f, big b) ∧ n + Shell.sizeAll a.1 ≤ Shell.room := by
  induction l with
  | nil => intro s n _ _ hn; exact ⟨⟨rfl, rfl, rfl⟩, fun a h => by cases h; exact ⟨by simp, by simpa [Shell.sizeAll] using hn⟩⟩
  | cons c l ih =>
    intro s n hv hc hn; rw [Shell.allWords]
    split; · exact ⟨⟨by unfold Says; decide +kernel, rfl, rfl, rfl⟩, fun a h => by cases h⟩
    rename_i q
    obtain ⟨⟨c0, -, c3⟩, c2⟩ := hc c (by simp)
    have c1 : ∀ w ∈ c.words, OkW w ∧ Cmd.starOk.ok w = true := fun w h => ⟨c0 w h, c2 w h⟩
    obtain ⟨A, B⟩ := words_out cl c.words s (n + 1) hv c1 (Nat.le_of_not_lt q)
    constructor
    · refine out_bind A fun a h1 e => ?_
      dsimp only; split; · exact ⟨by unfold Says; decide +kernel, e⟩
      rename_i q2
      have sz : n + 1 + Shell.size a.1 + (Option.map (fun x => x.length + 2) (Option.map (Shell.flat a.2) c.file)).getD 0 ≤ Shell.room := by
        have := (B a h1).2; cases hf : c.file with | none => simpa using this | some f => rw [hf] at q2; simp at q2 ⊢; omega
      exact out_bind (out_mono (ih a.2 _ (by rw [e.1]; exact hv) (fun c h => hc c (by simp [h])) sz).1 fun s' q => ⟨q.1.trans e.1, q.2.1.trans e.2.1, q.2.2.trans e.2.2⟩) fun b _ e2 => e2
    · intro d h
      obtain ⟨a, h1, h⟩ := Shell.bind_eq h
      have e : Alike s a.2 := by rw [h1] at A; exact A
      dsimp only at h; split at h; · cases h
      rename_i q2
      have sz : n + 1 + Shell.size a.1 + (Option.map (fun x => x.length + 2) (Option.map (Shell.flat a.2) c.file)).getD 0 ≤ Shell.room := by
        have := (B a h1).2; cases hf : c.file with | none => simpa using this | some f => rw [hf] at q2; simp at q2 ⊢; omega
      obtain ⟨b, h2, h⟩ := Shell.bind_eq h
      obtain ⟨b1, b2⟩ := (ih a.2 _ (by rw [e.1]; exact hv) (fun c h => hc c (by simp [h])) sz).2 b h2
      cases h
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · refine ⟨(B a h1).1, fun f hf => ?_⟩
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hf
          exact flat_big (by rw [e.1]; exact hv) (c3 w hw).1
        · exact b1 t ht
      · simp only [Shell.sizeAll, List.map_cons, List.sum_cons] at b2 ⊢; omega
theorem set_out (W : World) (s : State) {x w : Text} (n : Nat) (k : Keeps W s) (hx : Shell.isName x = true) (hw : ∀ b ∈ w, big b) : Out' (Keeps W) id (Shell.set s x w n) := by
  unfold Shell.set; dsimp only; split; · exact ⟨by unfold Says; decide +kernel, k⟩
  exact out_bind (out_mono (pay_out s _) fun s' e => e.keeps k) fun s1 h e => ⟨okV_new k.1 hx hw, e.2⟩
/-- **whatever a command does**, all that ran is sane, and if it stops, it says why -/
theorem run_out {W : World} (cl : Clean W) (c : Cmd) : Fit c → ∀ s, Keeps W s → Out' (Keeps W) id (Shell.run W c s) := by
  induction c with
  | pipe l =>
    intro fc s k; rw [Shell.run]; split; · exact ⟨by unfold Says; decide +kernel, k⟩
    obtain ⟨A, B⟩ := all_out cl l s 0 k.1 fc.2 (Nat.zero_le _)
    refine out_bind (out_mono A fun s' e => e.keeps k) fun a h1 e => ?_
    refine out_bind (f := id) (out_mono (pay_out a.2 _) fun s' e' => e'.keeps e) fun s1 h2 e1 => ?_
    refine out_bind (f := id) (out_mono (pay_out s1 _) fun s' e' => e'.keeps e1) fun s2 h3 e2 => ?_
    refine ⟨e2.1, fun r hr => ?_, e2.2.2⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact e2.2.1 r hr
    · rw [List.mem_singleton.1 hr]
      obtain ⟨b1, b2⟩ := B a h1
      refine ⟨fun z => ?_, b1, by simpa using b2, _, rfl, rfl, rfl, Nat.le_trans (Nat.le_add_left _ _) (pay_work h3)⟩
      have := allWords_length W l s 0 a.1 a.2 h1; rw [show a.1 = [] from z] at this; exact fc.1 (List.length_eq_zero_iff.1 this.symm)
  | set x w => intro f s k; rw [Shell.run]; exact out_bind (set_out W s 0 k f.1 (flat_big k.1 f.2)) fun s1 _ e => e
  | then' a b ha hb => intro f s k; rw [Shell.run]; exact out_bind (ha f.1 s k) fun s1 _ e => hb f.2 s1 e
  | and a b ha hb => intro f s k; rw [Shell.run]; refine out_bind (ha f.1 s k) fun s1 _ e => ?_; split; exact hb f.2 s1 e; exact e
  | or a b ha hb => intro f s k; rw [Shell.run]; refine out_bind (ha f.1 s k) fun s1 _ e => ?_; split; exact e; exact hb f.2 s1 e
  | cond c a b hc ha hb => intro f s k; rw [Shell.run]; refine out_bind (hc f.1 s k) fun s1 _ e => ?_; split; exact ha f.2.1 s1 e; exact hb f.2.2 s1 e
  | each x l a ha =>
    intro f s k; rw [Shell.run]
    obtain ⟨A, B⟩ := words_out cl l s 0 k.1 f.2.1 (Nat.zero_le _)
    refine out_bind (out_mono A fun s' e => e.keeps k) fun r h1 e => ?_
    refine out_bind (f := id) (out_mono (pay_out r.2 _) fun s' e' => e'.keeps e) fun s1 h2 e1 => ?_
    split; · exact e1
    dsimp only; split; · exact ⟨by unfold Says; decide +kernel, e1⟩
    refine out_bind (f := id) ?_ fun s2 _ e => e
    have wb := (B r h1).1
    have e2 : Keeps W { s1 with held := s1.held + Shell.size r.1 + 9 } := e1
    generalize ({ s1 with held := s1.held + Shell.size r.1 + 9 } : State) = s2 at e2 ⊢; clear e1 h2 h1 B
    generalize r.1 = ws at wb ⊢; induction ws generalizing s2 with
    | nil => exact e2
    | cons w ws ih => rw [List.foldlM_cons]; exact out_bind (f := id) (out_bind (f := id) (set_out W s2 _ e2 f.1 (wb w (by simp))) fun s3 _ e => ha f.2.2 s3 e) fun s3 _ e => ih s3 e fun t ht => wb t (by simp [ht])
  | nothing => intro _ s k; exact k
  | blank => intro _ s k; exact k
/-- **a line is typed**: whatever `Shell.step` says of it, the variables stay names and values, all pipelines that ran are sane, and a script that did not go to its end says why -/
theorem step_sane {W : World} (cl : Clean W) {tools : List Text} {s σ : State} {l : Text} (kv : OkV s.vars) (kr : ∀ r ∈ s.ran, Sane W r) (hl : Parse.Typed l) (h : Shell.step W tools s l = some σ) : OkV σ.vars ∧ (∀ r ∈ σ.ran, Sane W r) ∧ ∀ w, σ.stopped = some w → Says w := by
  unfold Shell.step at h; dsimp only at h
  split at h; · cases h; exact ⟨kv, kr, fun w q => by cases q; unfold Says; decide +kernel⟩
  rename_i q
  have ll : l.length < 2 ^ 28 := by have : Shell.room = 60000 := rfl; omega
  cases hr : Shell.read tools (s.vars.map (·.1)) l with
  | more => rw [hr] at h; cases h
  | no why => rw [hr] at h; cases h; exact ⟨kv, kr, fun w q => by cases q; exact read_no hl ll hr⟩
  | ok c =>
    rw [hr] at h; dsimp only at h
    have R := run_out cl c (read_fit hl ll hr).1 { s with tools := 0, work := 0, held := 0, long := l.length, stopped := none } ⟨kv, kr, rfl⟩
    split at h <;> rename_i e <;> rw [e] at R <;> cases h
    · exact ⟨R.1, R.2.1, fun w q => by have z : σ.stopped = none := R.2.2; rw [z] at q; cases q⟩
    · exact ⟨R.2.1, R.2.2.1, fun w q => by cases q; exact R.1⟩
/-- which tools there are is all that counts, not how the list of them is ordered -/
theorem step_tools {a b : List Text} (h : ∀ n, n ∈ a ↔ n ∈ b) (W : World) (s : State) (l : Text) : Shell.step W a s l = Shell.step W b s l := by
  have any : ∀ f : Text → Bool, a.any f = b.any f := fun f => by rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]; exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (h x).1 h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (h x).2 h1, h2⟩⟩
  have : ∀ old l, Shell.read a old l = Shell.read b old l := fun old l => by unfold Shell.read; simp only [any]
  unfold Shell.step; simp only [this]
/-- **Ctrl-C**: `shell` forgets the lines that wait for more, and keeps the variables and the status; it gives no reason -/
theorem forget_eq {vars : Vars} {status : UInt8} {old st : Text} (id : Idle vars status old st) (vm : (codeV vars).length ≤ 60000) (b : UInt8) (n : Nat) (hn : n < 2 ^ 32) (hl : old.length < 2 ^ 20) :
    ∃ st', m (eventB 4 b n ++ st) = (Ask.over st' []).bytes ∧ Idle vars status [] st' := by
  have sl := id.len
  obtain ⟨s, h1, h2, h3, h4, h5, h6, rfl⟩ := id
  have xl : (eventB 4 b n ++ (stateB 0 0 0 s old ++ [])).length < 2 ^ 28 := by simp [eventB, le4]; omega
  obtain ⟨t', e', g1, -⟩ := load_eq (k := 4) (b := b) (z := []) h6 hn (by omega)
  rw [List.append_nil] at g1 xl
  obtain ⟨st', e1, e2, -⟩ := ends_eq (x := eventB 4 b n ++ stateB 0 0 0 s old) (by omega) (k := 1) (by simp) (s := { s with p := t' + (s.p - 0), c := t' + (s.c - 0), ex := 0 }) h1 vm (status := status) (fun _ => h2)
  refine ⟨st', ?_, by simpa using e2⟩
  rw [g1, show act _ (4 : UInt8).toUInt64 _ 0 0 t' e' _ = ends _ 1 _ from by unfold act; rw [if_pos (by decide), if_neg (by decide)], e1]; simp
end Script
