-- SPDX-License-Identifier: GPL-2.0-only
import Turn
/-! # The tree of a sound disk is what `look` finds from its root; and what a changed directory makes of it. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
theorem those_listed {a : Name} (ha : a ∉ dots) (es : List (List UInt8)) : (es.filter fun e => decide (Dir.listed e ∧ e.take 11 = a)) = those a (es.filter counts) := by
  unfold those; rw [List.filter_filter]; congr 1; funext e; unfold counts
  by_cases h : e.take 11 = a
  · subst h; simp [ha]
  · simp [h]
theorem find_those {D V} (ht : V.top ≤ 0x0FFFFFF7) {a : Name} (ha : a ∉ dots) {c es} (h : Dir.all D V 4096 c = some es) : Fat.find D V a 4096 c = (those a (es.filter counts)).head? := by
  rw [find_all D V ht a _ _ _ h, ← those_listed ha, List.head?_filter]; congr 1
/-- each name of the path stands once, seen from the directory `c` -/
def onceAt (D : Disk) (V : Vol) (p : Path) (c : Nat) : Bool := (List.range p.length).all fun i =>
  (((Dir.into D V (p.take i) c).bind fun c => Dir.all D V 4096 c).map fun es => (es.filter fun e => Dir.listed e ∧ e.take 11 = p.getD i []).length) = some 1
def fileAt (D : Disk) (V : Vol) (p : Path) (c : Nat) : Option (List UInt8) := (Fat.walk D V p c).bind fun e =>
  let k := (le e 28 4 + V.per * 512 - 1) / (V.per * 512)
  if le e 28 4 = 0 then some [] else if k ≤ 65536 then (chain D V k (cluster e)).map fun l => (l.flatMap (Fat.bytes D V)).take (le e 28 4) else none
theorem onceAt_cons {D V a t c es} (ha : a ∉ dots) (h : Dir.all D V 4096 c = some es) (e : Option (List UInt8)) (he : Fat.find D V a 4096 c = e) : onceAt D V (a :: t) c =
    (decide ((those a (es.filter counts)).length = 1) && (List.range t.length).all fun i =>
      (((e.bind fun e => if isDir e then Dir.into D V (t.take i) (cluster e) else none).bind fun c => Dir.all D V 4096 c).map fun es => (es.filter fun e => Dir.listed e ∧ e.take 11 = t.getD i []).length) = some 1) := by
  unfold onceAt; rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]; congr 1
  · simp only [List.take_zero, Dir.into, Option.bind_some, h, Option.map_some, List.getD_cons_zero, those_listed ha, Option.some.injEq]
  · congr 1; funext i; simp only [Function.comp, List.take_succ_cons, List.getD_cons_succ, into_cons D V a _ c e he]
theorem file_body {D V e f} (d : ¬ isDir e) (h : own D V e = some f) (z : f.length ≤ 65536) : (let k := (le e 28 4 + V.per * 512 - 1) / (V.per * 512)
    if le e 28 4 = 0 then some [] else if k ≤ 65536 then (chain D V k (cluster e)).map fun l => (l.flatMap (Fat.bytes D V)).take (le e 28 4) else none) = some (body D V e) := by
  dsimp only; unfold body; rw [h]; unfold own at h; rw [if_neg d] at h; split at h
  · rename_i s; rw [if_pos s, s]; simp
  · rename_i s; rw [if_neg s, if_pos (by rw [← chain_len _ _ _ h]; exact z), h]; rfl
theorem look_at {D V} (ht : V.top ≤ 65536) : ∀ (p : Path) {c k l}, (∀ a ∈ p, a ∉ dots) → Kin D V [c] k l → l.Nodup →
    (if onceAt D V p c = false then none else if ((Dir.into D V p c).bind fun c => Dir.all D V 4096 c).isSome then some .dir else (fileAt D V p c).map .file) = look D V p c
  | [], c, _, _, _, K, _ => by
    cases K with
    | cons _ h2 _ _ _ => simp [onceAt, Dir.into, h2, look]
  | a :: t, c, _, _, hp, K, s => by
    cases K with
    | @cons _ _ _ es _ _ _ _ _ h1 h2 h3 h4 h5 =>
      cases h5
      have ha := hp a (by simp)
      have hf := find_those (by omega) ha h2
      rw [look_cons h2, onceAt_cons ha h2 _ hf, into_cons D V a t c _ hf]; unfold fileAt; rw [walk_cons D V a t c _ hf]
      by_cases one : ∃ e, those a (List.filter counts es) = [e]
      · obtain ⟨e, he⟩ := one
        rw [he]; simp only [List.head?_cons, Option.bind_some, List.length_singleton, decide_true, Bool.true_and]
        have me := (List.mem_filter.1 (show e ∈ those a _ by rw [he]; simp)).1
        by_cases d : isDir e
        · simp only [if_pos d]
          obtain ⟨k', l', g, _, g3⟩ : ∃ k' l', Kin D V [cluster e] k' l' ∧ True ∧ l'.Nodup := by
            have m : cluster e ∈ subs _ := List.mem_map.2 ⟨e, List.mem_filter.2 ⟨me, by simpa using d⟩, rfl⟩
            obtain ⟨A, B, ab⟩ := List.append_of_mem m
            rw [ab, show A ++ cluster e :: B = A ++ ([cluster e] ++ B) by simp] at h4
            obtain ⟨_, _, _, _, _, z2, rfl, rfl⟩ := Kin.split _ h4
            obtain ⟨_, _, _, _, u1, _, rfl, rfl⟩ := Kin.split _ z2
            exact ⟨_, _, u1, trivial, List.nodup_iff_count.2 fun a => by have := List.nodup_iff_count.1 s a; simp only [List.count_append] at this; omega⟩
          have I := look_at ht t (fun a m => hp a (by simp [m])) g g3
          rw [← I]; unfold onceAt fileAt
          by_cases z : t = []
          · subst z; simp [Fat.walk]
          · simp only [if_neg z]
        · simp only [if_neg d]
          by_cases z : t = []
          · subst z; simp only [List.length_nil, List.range_zero, List.all_nil, Bool.true_eq_false, if_false, Option.bind_none, Option.isSome_none, Bool.false_eq_true, if_true, Option.bind_some]
            obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ h3 e me
            obtain ⟨X, Y, xy⟩ := List.append_of_mem f1
            have fl : f.length ≤ 65536 := by
              have sf : f.Nodup := List.nodup_iff_count.2 fun a => by have := List.nodup_iff_count.1 s a; rw [xy] at this; simp only [List.count_append, List.flatten_append, List.flatten_cons] at this; omega
              exact Nat.le_trans (single_length _ _ sf fun a m => (own_ok f2 a m).2) ht
            have := file_body d f2 fl; dsimp only at this; rw [this]; rfl
          · simp only [if_neg z]
            obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil z
            rw [List.length_cons, List.range_succ_eq_map, List.all_cons]; simp
      · have : (those a (List.filter counts es)).length ≠ 1 := fun l => one (List.length_eq_one_iff.1 l)
        rw [decide_eq_false this, Bool.false_and, if_pos rfl]; split
        · rename_i e he; exact absurd ⟨e, he⟩ one
        · rfl
section
variable {D D' : Disk} {V : Vol}
/-- **The tree is what `look` finds.** -/
theorem tree_look (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) {k l} (K : Kin D V [V.root] k l) (s : l.Nodup) (p : Path) : tree D p = if ∃ a ∈ p, a ∈ dots then none else look D V p V.root := by
  unfold tree; by_cases h : ∃ a ∈ p, a ∈ dots
  · rw [if_pos (.inl h), if_pos h]
  · rw [if_neg h, ← look_at ht p (fun a m n => h ⟨a, m, n⟩) K s]
    have i : ∀ p, Dir.inside D p = (Dir.into D V p V.root).bind fun c => Dir.all D V 4096 c := fun p => by unfold Dir.inside; rw [hV]; rfl
    have o : Volumes.once D p = onceAt D V p V.root := by unfold Volumes.once onceAt; simp only [i]
    have f : Fat.file D p = fileAt D V p V.root := by unfold Fat.file fileAt; rw [hV]; rfl
    rw [o, i, f]; simp only [h, false_or]
theorem single_true (top : Nat) (l : List Nat) (h : ∀ c ∈ l, c < top) : single top l = true ↔ l.Nodup := by
  have key : ∀ (l : List Nat) (a : Array Bool), a.size = top → (∀ c ∈ l, c < top) →
      ((l.foldl (fun (a : Option (Array Bool)) c => a.bind fun a => if a.getD c true then none else some (a.setIfInBounds c true)) (some a)).isSome = true ↔ l.Nodup ∧ ∀ c ∈ l, a.getD c true = false) := by
    intro l; induction l with
    | nil => intro a _ _; simp
    | cons c l ih =>
      intro a z h; rw [List.foldl_cons, Option.bind_some]
      by_cases q : a.getD c true = true
      · rw [if_pos q]; have q' : ¬ a.getD c true = false := by rw [q]; simp
        have : ∀ l : List Nat, l.foldl (fun (a : Option (Array Bool)) c => a.bind fun a => if a.getD c true then none else some (a.setIfInBounds c true)) none = none := by intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
        rw [this]; exact iff_of_false (by simp) fun m => q' (m.2 c (by simp))
      · rw [if_neg q, ih _ (by simp [z]) fun c m => h c (by simp [m])]
        have hc := h c (by simp)
        have g : ∀ d, d < top → ((a.setIfInBounds c true).getD d true = false ↔ d ≠ c ∧ a.getD d true = false) := fun d hd => by
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]; by_cases e : c = d
          · subst e; simp [z, hc]
          · simp [e, Ne.symm e]
        constructor
        · rintro ⟨a1, a2⟩
          refine ⟨List.nodup_cons.2 ⟨fun m => ((g c hc).1 (a2 c m)).1 rfl, a1⟩, fun d m => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · simpa using q
          · exact ((g d (h d (by simp [m]))).1 (a2 d m)).2
        · rintro ⟨a1, a2⟩; have a1 := List.nodup_cons.1 a1
          exact ⟨a1.2, fun d m => (g d (h d (by simp [m]))).2 ⟨fun e => a1.1 (e ▸ m), a2 d (by simp [m])⟩⟩
  unfold single; rw [key l _ (by simp) h]; refine and_iff_left_of_imp fun _ c m => ?_
  simp [Array.getD_eq_getD_getElem?, h c m]
/-- what `sound` says by the structure -/
theorem sound_kin {n : Nat} (h : sound n D V = true) : ∃ k l, Kin D V [V.root] k l ∧ l.Nodup := by
  unfold sound at h; simp only [Bool.and_eq_true] at h
  obtain ⟨u, u1, u2⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨k, l, K, p, _⟩ := uses_kin _ _ _ u1
  exact ⟨k, l, K, p.nodup_iff.1 ((single_true _ _ fun c m => (uses_busy _ _ _ u1 c m).1.2).1 u2)⟩
theorem kin_sound {n : Nat} (h : sound n D V = true) (z : D' 0 = D 0) {k l} (K : Kin D' V [V.root] k l) (s : l.Nodup) : sound n D' V = true := by
  obtain ⟨u, u1, u2⟩ := kin_uses _ _ _ _ K (K.few s)
  unfold sound at h ⊢; simp only [Bool.and_eq_true] at h ⊢; unfold total at h ⊢; rw [z]
  refine ⟨h.1, (Option.any_eq_true _ _).2 ⟨u, u1, (single_true _ _ fun c m => (uses_busy _ _ _ u1 c m).1.2).2 (u2.nodup_iff.2 s)⟩⟩
/-- `sound`, computed, is `Sound` -/
theorem sound_iff {n : Nat} : Sound n D ↔ ∃ V, vol (D 0) = some V ∧ sound n D V = true := by
  constructor
  · rintro ⟨V, l, a, b, c, d, e, f, g⟩
    refine ⟨V, a, ?_⟩; unfold sound; simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨by simpa using b, by simpa using c⟩, by simpa using d⟩, by simpa using e⟩, (Option.any_eq_true _ _).2 ⟨l, f, (single_true _ _ fun c m => (uses_busy _ _ _ f c m).1.2).2 g⟩⟩
  · rintro ⟨V, a, h⟩; unfold sound at h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨b, c⟩, d⟩, e⟩, f⟩ := h; obtain ⟨u, u1, u2⟩ := (Option.any_eq_true _ _).1 f
    exact ⟨V, u, a, by simpa using b, by simpa using c, by simpa using d, by simpa using e, u1, (single_true _ _ fun c m => (uses_busy _ _ _ u1 c m).1.2).1 u2⟩
/-! ## A name in the directory that changed -/
theorem those_append (a : Name) (x y : List (List UInt8)) : those a (x ++ y) = those a x ++ those a y := by simp [those]
theorem those_none {a : Name} {x : List (List UInt8)} (h : ∀ e ∈ x, e.take 11 ≠ a) : those a x = [] := by simpa [those] using h
/-- another name: what is there, and below, stays -/
theorem Turn.look_other {t P old new Q mine mine' fO fN kO lO kN lN} (T : Turn D D' V t P old new Q mine mine' fO fN kO lO kN lN) {k l} (K : Kin D V [t] k l) (s : l.Nodup)
    (q : ∀ a ∈ l, a ∉ mine ++ fO.flatten ++ lO → Keep D D' V a) {a : Name} (h1 : ∀ e ∈ old, e.take 11 ≠ a) (h2 : ∀ e ∈ new, e.take 11 ≠ a) (r : Path) : look D' V (a :: r) t = look D V (a :: r) t := by
  obtain ⟨es, a1, a2⟩ := T.all; obtain ⟨es', b1, b2⟩ := T.all'
  rw [look_cons a1, look_cons b1, a2, b2]; simp only [those_append, those_none h1, those_none h2, List.append_nil]
  split
  · rename_i e he
    have me : e ∈ P ∨ e ∈ Q := by rcases List.mem_append.1 (show e ∈ those a P ++ those a Q by rw [he]; simp) with m | m
                                  · exact .inl (List.mem_filter.1 m).1
                                  · exact .inr (List.mem_filter.1 m).1
    cases K with
    | cons h1 h2 h3 h4 h5 =>
      cases h5
      have := h1.symm.trans T.run; injection this with e; subst e
      have := a1.symm.trans h2; injection this with e; subst e
      rw [a2] at h3 h4; rw [subs_append, subs_append] at h4
      obtain ⟨x, fQ, x1, x2, rfl⟩ := (mapM_append _ _ _ _).1 h3
      obtain ⟨fP, y, y1, y2, rfl⟩ := (mapM_append _ _ _ _).1 x1
      have := y2.symm.trans T.files; injection this with e; subst e
      obtain ⟨_, _, kQ, lQ, z1, z2, rfl, rfl⟩ := Kin.split _ h4
      obtain ⟨kP, lP, _, _, u1, u2, rfl, rfl⟩ := Kin.split _ z1
      obtain ⟨rfl, rfl⟩ := u2.det T.kin
      have cnt := List.nodup_iff_count.1 s
      simp only [List.flatten_append, List.append_nil] at q cnt
      have key : ∀ a, a ∈ fP.flatten ++ fQ.flatten ++ lP ++ lQ → Keep D D' V a := fun a m => q a (by simp only [List.mem_append] at m ⊢; grind) fun n => by
        have := cnt a; simp only [List.count_append] at this
        have m := List.count_pos_iff.2 m; have n := List.count_pos_iff.2 n; simp only [List.count_append] at m n; omega
      by_cases dx : isDir e
      · rw [if_pos dx, if_pos dx]
        rcases me with mx | mx
        · obtain ⟨_, l2, g, g'⟩ := u1.sub (c := cluster e) (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨mx, by simpa using dx⟩, rfl⟩)
          exact look_same r g fun a m => key a (by simp [g' m])
        · obtain ⟨_, l2, g, g'⟩ := z2.sub (c := cluster e) (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨mx, by simpa using dx⟩, rfl⟩)
          exact look_same r g fun a m => key a (by simp [g' m])
      · rw [if_neg dx, if_neg dx]
        rcases me with mx | mx
        · obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ y1 e mx
          rw [body_same f2 fun a m => key a (by have := List.mem_flatten.2 ⟨f, f1, m⟩; simp only [List.mem_append]; grind)]
        · obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ x2 e mx
          rw [body_same f2 fun a m => key a (by have := List.mem_flatten.2 ⟨f, f1, m⟩; simp only [List.mem_append]; grind)]
  · rfl
end
end Files
