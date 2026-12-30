-- SPDX-License-Identifier: GPL-2.0-only
import Becomes
/-! # (4) A refusal has a true reason. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
section
variable {n : Nat} {D : Disk} {V : Vol}
/-! ## The way to the directory -/
/-- the directory at a way from `c`, by the reader's own function -/
theorem Way.into (ht : V.top ≤ 65536) : ∀ (d : Path) {c t}, Way D V d c t → (∀ a ∈ d, a ∉ dots) → Dir.into D V d c = some t
  | [], _, _, h, _ => by subst h; rfl
  | a :: d, c, t, ⟨es, e, w1, w2, w3, w4⟩, k => by
    have f := find_those (D := D) (V := V) (by omega) (k a (by simp)) w1; rw [w2] at f
    rw [into_cons D V a d c _ f]; simp only [List.head?_cons, Option.bind_some, if_pos w3]
    exact Way.into ht d w4 fun a m => k a (by simp [m])
theorem Way.snoc : ∀ (d : Path) {c t a e es}, Way D V d c t → Dir.all D V 4096 t = some es → those a (es.filter counts) = [e] → isDir e → Way D V (d ++ [a]) c (cluster e)
  | [], _, _, _, e, es, h, h1, h2, h3 => by subst h; exact ⟨es, e, h1, h2, h3, rfl⟩
  | b :: d, _, _, _, _, _, ⟨es', e', w1, w2, w3, w4⟩, h1, h2, h3 => ⟨es', e', w1, w2, w3, Way.snoc d w4 h1 h2 h3⟩
/-- a sound disk with the directory at `d` in view -/
def Sees (n : Nat) (D : Disk) (V : Vol) (d : Path) (t : Nat) : Prop := ∃ mine l, Here n D V d t mine l
theorem Here.inside (H : Here n D V d t mine l) : Dir.inside D d = some (ends D V mine) := by
  unfold Dir.inside; rw [H.vol]; simp only [Option.bind_some]; rw [H.way.into H.top d H.clean]; exact all_rows _ _ _ H.run
/-- one step down -/
theorem Here.down (H : Here n D V d t mine l) {a : Name} (ha : a ∉ dots) {e} (h : those a ((ends D V mine).filter counts) = [e]) (dd : isDir e) : ∃ mine', Here n D V (d ++ [a]) (cluster e) mine' l := by
  have W := Way.snoc d H.way (all_rows _ _ _ H.run) h dd
  obtain ⟨k, K⟩ := H.kin; obtain ⟨_, _, g, _⟩ := Way.mem _ W K
  cases g with
  | @cons _ _ m _ _ _ _ _ _ h1 _ _ _ _ => exact ⟨m, H.full, H.vol, H.sound, H.top, ⟨k, K⟩, H.single, W, h1, fun b m => (List.mem_append.1 m).elim (H.clean b) fun m => by simp at m; subst m; exact ha⟩
theorem go_reason : ∀ (r : Path) {d t mine l x}, Here n D V d t mine l → (∀ a ∈ r, a ∉ dots) → go D V r t = .error x →
    (x = .illegal ∧ tree D (d ++ r) ≠ some .dir) ∨ (x = .twice ∧ ∃ p es a, Dir.inside D p = some es ∧ 2 ≤ (es.filter fun e => Dir.listed e ∧ e.take 11 = a).length)
  | [], _, _, _, _, _, _, _, h => by simp [go] at h
  | a :: r, d, t, mine, l, x, H, k, h => by
    have ha := k a (by simp)
    rw [go, all_rows _ _ _ H.run] at h; dsimp only at h
    have e := those_listed ha (ends D V mine); simp only [e] at h
    split at h
    · rename_i z; injection h with h; exact .inl ⟨h.symm, by rw [H.tree_name ha z]; simp⟩
    · rename_i e z; split at h
      · rename_i dd; obtain ⟨m', H'⟩ := H.down ha z dd
        have := go_reason r H' (fun b m => k b (by simp [m])) h; rw [List.append_assoc] at this; exact this
      · rename_i nd; injection h with h; exact .inl ⟨h.symm, by rw [H.tree_name ha z]; simp only [if_neg nd]; split <;> (try split) <;> simp⟩
    · rename_i z0 z1; injection h with h; refine .inr ⟨h.symm, d, _, a, H.inside, ?_⟩
      rw [e]; generalize those a ((ends D V mine).filter counts) = x at *
      match x with
      | [] => exact absurd rfl z0
      | [e] => exact absurd rfl (z1 e)
      | _ :: _ :: _ => simp
theorem root_here (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) : ∃ mine l, Here n D V [] V.root mine l := by
  obtain ⟨k, l, K, s⟩ := sound_kin hs; have K' := K
  cases K' with
  | @cons _ _ m _ _ _ _ _ _ h1 _ _ _ _ => exact ⟨m, _, full, hV, hs, ht, ⟨_, K⟩, s, rfl, h1, by simp⟩
theorem legal_place {t : Tree} {op : Op} (h : op.legal t) : place t op.path := by cases op <;> first | exact h.1 | exact h.elim
theorem named_length {dir : List Nat} {a : Name} : (named D V dir a).length = ((ends D V dir).filter fun e => Dir.listed e ∧ e.take 11 = a).length := by rw [← named_those, List.length_map]
theorem seek_reason (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {op : Op} {x : Reason} (h : seek D V op.path = .error x) {most wide : Nat} : Because most wide n D op x := by
  unfold seek at h; split at h
  · rename_i q; injection h with h; subst h; refine .inl fun g => ?_
    have g := legal_place g; rcases q with q | q
    · exact g.1 q
    · have : op.path.all fineB = true := List.all_eq_true.2 fun a m => fine_iff.1 (g.2.2 a m)
      rw [this] at q; cases q
  · rename_i q; simp only [not_or, Bool.not_eq_false, List.all_eq_true] at q; obtain ⟨ne, fp⟩ := q
    have fd : ∀ a ∈ op.path.dropLast, a ∉ dots := fun a m => fine_dots (fp a ((List.dropLast_sublist _).subset m))
    obtain ⟨m0, l, H0⟩ := root_here full hV ht hs
    split at h
    · rename_i r hr; injection h with h; subst h
      rcases go_reason _ H0 fd hr with ⟨rfl, g⟩ | ⟨rfl, g⟩
      · exact .inl fun q => g (legal_place q).2.1
      · exact g
    · rename_i c hc; have W := go_way _ fd hc
      obtain ⟨k, K⟩ := H0.kin; obtain ⟨_, _, g, _⟩ := Way.mem _ W K
      cases g with
      | cons h1 _ _ _ _ =>
        rw [h1] at h; dsimp only at h
        have H : Here n D V op.path.dropLast c _ l := ⟨full, hV, hs, ht, ⟨k, K⟩, H0.single, W, h1, fd⟩
        split at h
        · cases h
        · cases h
        · rename_i z0 z1; injection h with h; subst h
          refine ⟨_, _, op.path.getLastD [], H.inside, ?_⟩; rw [← named_length]
          generalize named D V _ (op.path.getLastD []) = x at *
          match x with
          | [] => exact absurd rfl z0
          | [e] => exact absurd rfl (z1 e)
          | _ :: _ :: _ => simp
/-! ## No space -/
theorem free_spare {k : Nat} (h : (spare D V k).length < k) : free D V < k := by
  have e : free D V = ((List.range' 2 (V.top - 2)).filter fun c => Fat.after D V c = 0).length := by
    unfold free
    by_cases t : 2 ≤ V.top
    · rw [List.range_eq_range', show V.top = 2 + (V.top - 2) by omega, ← List.range'_append_1, List.filter_append, List.length_append]
      have : (List.range' 0 2).filter (fun c => decide (2 ≤ c ∧ Fat.after D V c = 0)) = [] := by simp [List.range']
      rw [this, List.length_nil, Nat.zero_add, Nat.zero_add]; congr 1
      rw [show 2 + (V.top - 2) - 2 = V.top - 2 by omega]
      refine List.filter_congr fun c m => ?_
      have := (List.mem_range'_1.1 m).1; simp [this]
    · rw [show V.top - 2 = 0 by omega]; simp only [List.range'_zero, List.filter_nil, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq]; omega
  unfold spare at h; rw [List.length_take] at h; omega
/-- a full directory that cannot get longer has 65536 entries -/
theorem crowded_rows (H : Here n D V d t mine l) {a : Name} (rm : room a (slots D V mine) = none) (h : 65536 < (slots D V mine).length + 16 * V.per) : 65535 ≤ (ends D V mine).length := by
  have al : ((places V mine).map (row D)).all live = true := by
    have := room_none rm; rw [slots_places] at this
    simp only [List.all_map, List.all_eq_true, Function.comp]; exact fun q m => this ⟨q.1, q.2, row D q⟩ (List.mem_map.2 ⟨q, m, rfl⟩)
  unfold ends; rw [while_all _ al, List.length_map, places_len]
  rw [slots_places, List.length_map, places_len] at h
  have pp : V.per ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by
    have hV := H.vol; unfold vol at hV; dsimp only at hV; split at hV
    · rename_i q; injection hV with hV; subst hV; exact q.2.2.2.2.1
    · cases hV
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pp
  rcases pp with p | p | p | p | p | p | p | p <;> rw [p] at h ⊢ <;> omega
theorem make_reason (H : Here n D V d t mine l) {a : Name} {mark : UInt8} {size k : Nat} {data : Nat → List UInt8} {x : Reason} {op : Op} (nd : k + 1 ≤ op.need D V) {most wide : Nat} (h : make D V mine a mark size k data = .error x) : Because most wide n D op x := by
  have en : ∀ {e new data}, 0 < new.length → ((room a (slots D V mine)).isNone = true) → enter D V mine a e new data = .error x → Because most wide n D op x := fun {e new data} ln rm h => by
    have rm : room a (slots D V mine) = none := by simpa using rm
    unfold enter at h; dsimp only at h; rw [rm] at h; dsimp only at h; split at h
    · rename_i q; injection h with h; subst h; exact ⟨d, _, H.inside, crowded_rows H rm q⟩
    · split at h
      · cases h
      · rename_i z; exfalso
        obtain ⟨g, r, rfl⟩ := List.exists_cons_of_length_pos ln
        obtain ⟨r', rfl⟩ := run_head H.run
        exact z g r _ rfl (List.getLast?_eq_some_getLast (by simp))
  unfold make at h; dsimp only at h
  cases rm : room a (slots D V mine) with
  | some y =>
    simp only [rm, Option.isNone_some, Bool.false_eq_true, if_false] at h; split at h
    · rename_i q; injection h with h; subst h; exact ⟨V, H.vol, by have := free_spare q; omega⟩
    · exfalso; unfold enter at h; dsimp only at h; rw [rm] at h; dsimp only at h
      split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
  | none =>
    simp only [rm, Option.isNone_none, if_true] at h; split at h
    · rename_i q; injection h with h; subst h; exact ⟨V, H.vol, by have := free_spare q; omega⟩
    · rename_i q; exact en (by omega) (by rw [rm]; rfl) h
theorem swap_reason {s : Slot} {old : List Nat} {data : List UInt8} {x : Reason} {op : Op} (hV : vol (D 0) = some V) (nd : clusters V data.length ≤ op.need D V) {most wide : Nat} (h : swap D V s old data = .error x) : Because most wide n D op x := by
  unfold swap at h; dsimp only at h; split at h
  · rename_i q; injection h with h; subst h; exact ⟨V, hV, by have := free_spare q; omega⟩
  · cases h
theorem writes_reason (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {op : Op} (ea : early op = none) (ty : op.typed = true) {w : Spot} (hw : seek D V op.path = .ok w) {x : Reason} (h : writes D V op w = .error x) :
    Because most wide n D op x := by
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here full hV ht hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · have T : tree D op.path = none := by rw [pe, H.tree_name da (named_free da em)]; simp
    unfold writes at h; rw [fn] at h
    cases op with
    | read p => cases ea
    | write p data => exact make_reason H (Nat.le_refl _) h
    | mkdir p => exact make_reason H (Nat.le_refl _) h
    | append p m =>
      cases m with
      | nil =>
        have p1 := H.fits.per; have p2 : 0 < V.per * 512 := by omega
        have z : clusters V ([] : List UInt8).length = 0 := by unfold clusters; exact Nat.div_eq_of_lt (by simp only [List.length_nil]; omega)
        have nd : clusters V ([] : List UInt8).length + 1 ≤ (Op.append p []).need D V := by rw [z]; unfold Op.need; dsimp only; generalize (match tree D p with | some (.file old) => clusters V (old.length + ([] : List UInt8).length) | _ => 0) = k; omega
        dsimp only at h; rw [if_pos rfl] at h; exact make_reason H nd h
      | cons => injection h with h; subst h; exact .inl fun g => by rcases g.2 with ⟨_, g⟩ | ⟨g, _⟩; cases T.symm.trans g; cases g
    | delete p => injection h with h; subst h; exact .inl fun g => by obtain ⟨_, _, g⟩ := g; cases T.symm.trans g
    | rename p q => injection h with h; subst h; exact .inl fun g => g.2.2.2.1 T
    | rmdir p => injection h with h; subst h; exact .inl fun g => by cases T.symm.trans g.2.1
  · have U := named_alone (D := D) (V := V) da em
    have T : tree D op.path = if isDir s.e then some .dir else some (.file (body D V s.e)) := by rw [pe, H.tree_name da U]; simp [look]
    have me := (List.mem_filter.1 (show s.e ∈ those w.a _ by rw [U]; simp)).1
    -- on a sound disk the clusters of the entry are there
    have hown : own D V s.e ≠ none := by
      obtain ⟨_, _, _, _, _, _, _, g1, _⟩ := H.at; obtain ⟨_, _, g⟩ := mapM_mem _ _ _ g1 s.e me; rw [g]; simp
    unfold writes at h; rw [fs] at h
    cases op with
    | read p => cases ea
    | write p data =>
      dsimp only at h; split at h
      · rename_i dd; injection h with h; subst h; exact .inl fun g => g.2 (by change tree D p = _ at T; rw [T, if_pos dd])
      · split at h
        · rename_i o; exact absurd o hown
        · exact swap_reason hV (Nat.le_succ _) h
    | append p m =>
      dsimp only at h; split at h
      · rename_i dd; injection h with h; subst h; exact .inl fun g => by change tree D p = _ at T; rw [if_pos dd] at T; rcases g.2 with ⟨_, g⟩ | ⟨_, g⟩ <;> cases T.symm.trans g
      · rename_i nd; change tree D p = _ at T; rw [if_neg nd] at T
        split at h
        · rename_i o; exact absurd o hown
        · rename_i old ho
          have sz : (body D V s.e).length = le s.e 28 4 := by
            have F := H.fits; unfold own at ho; rw [if_neg nd] at ho; split at ho
            · rename_i z; unfold body; rw [z]; simp
            · rename_i z; have L := chain_len _ _ _ ho
              have : own D V s.e = some old := by unfold own; rw [if_neg nd, if_neg z]; exact ho
              rw [body_of this, bytes_flat, List.length_take, flat_len full, flat_range, L]; exact Nat.min_eq_left (clusters_enough F.per _)
          unfold longer at h; dsimp only at h; split at h
          · rename_i q; injection h with h; subst h
            exact .inr ⟨p, body D V s.e ++ m, .inr ⟨_, m, rfl, T, rfl⟩, by rw [List.length_append, sz]; exact q⟩
          · split at h
            · refine swap_reason hV ?_ h
              unfold Op.need; dsimp only; rw [T]; dsimp only
              rw [← body_of ho, List.length_append]; exact Nat.le_succ _
            · cases h
    | delete p =>
      dsimp only at h; split at h
      · rename_i dd; injection h with h; subst h; exact .inl fun g => by obtain ⟨_, _, g⟩ := g; change tree D p = _ at T; rw [T, if_pos dd] at g; cases g
      · split at h
        · rename_i o; exact absurd o hown
        · cases h
    | mkdir p => injection h with h; subst h; exact .inl fun g => by have g := T.symm.trans g.2; split at g <;> cases g
    | rename p q =>
      dsimp only at h; unfold early at ea; dsimp only at ea; split at ea
      · cases ea
      · rename_i k; simp only [not_or, Decidable.not_not] at k; obtain ⟨k1, _, k3⟩ := k
        have lq : q.getLastD [] ∈ q := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast k3]; exact List.getLast_mem k3
        have eq : q = p.dropLast ++ [q.getLastD []] := by
          rw [k1, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast k3]; exact (List.dropLast_concat_getLast k3).symm
        unfold renamed at h; split at h
        · rename_i fb; injection h with h; subst h; exact .inl fun g => by rw [fine_iff.1 (g.2.1.2.2 _ lq)] at fb; cases fb
        · rename_i fb; have fb : fineB (q.getLastD []) = true := by simpa using fb
          split at h
          · rename_i n2; injection h with h; subst h; exact ⟨_, _, q.getLastD [], H.inside, by rw [← named_length]; exact n2⟩
          · split at h
            · rename_i n1; injection h with h; subst h
              refine .inl fun g => ?_
              obtain ⟨⟨s', i'⟩, z⟩ := List.length_eq_one_iff.1 n1
              have := H.tree_name (fine_dots fb) (named_alone (fine_dots fb) z) []
              change tree D (p.dropLast ++ [q.getLastD []]) = _ at this; rw [← eq, g.2.2.2.2] at this
              simp [look] at this; split at this <;> cases this
            · cases h
    | rmdir p =>
      dsimp only at h; split at h
      · rename_i dd; obtain ⟨m', H'⟩ := H.down da U dd
        unfold emptied at h; rw [all_rows _ _ _ H'.run, H'.run] at h; dsimp only at h; split at h
        · rename_i ev; injection h with h; subst h
          obtain ⟨e, e1, e2⟩ := List.any_eq_true.1 ev; simp only [decide_eq_true_eq] at e2
          have ins := H'.inside; change Dir.inside D ((Op.rmdir p).path.dropLast ++ [w.a]) = _ at ins; rw [← pe] at ins
          exact .inr ⟨p, _, e, rfl, ins, e1, e2.1, e2.2⟩
        · cases h
      · rename_i nd; injection h with h; subst h; exact .inl fun g => by have g := T.symm.trans g.2.1; rw [if_neg nd] at g; cases g
end
/-- **(4) A refusal has a true reason.** -/
theorem reasons (n : Nat) (D : Disk) (op : Op) (r : Reason) (hD : ∀ i, (D i).length = 512) (h : change n D op = .error r) : Because most wide n D op r := by
  unfold change at h; split at h
  · rename_i x ea; injection h with h; subst h
    cases op with
    | read p => cases ea; exact .inl fun g => g.elim
    | write p data => unfold early at ea; dsimp only at ea; split at ea <;> simp at ea; subst ea; rename_i q; exact .inr ⟨p, data, .inl rfl, q⟩
    | rename p q =>
      unfold early at ea; dsimp only at ea; split at ea <;> simp at ea; subst ea; rename_i k
      exact .inl fun g => k.elim (fun k => k g.2.2.1) fun k => k.elim (fun k => g.1.1 k) fun k => g.2.1.1 k
    | append p m => cases ea
    | delete p => cases ea
    | mkdir p => cases ea
    | rmdir p => cases ea
  · rename_i ea; split at h
    · rename_i hV; injection h with h; subst h; exact fun ⟨V, _, a, _⟩ => by rw [hV] at a; cases a
    · rename_i V hV; split at h
      · rename_i wd; injection h with h; subst h; exact .inl ⟨V, hV, wd⟩
      · rename_i wd; have ht : V.top ≤ 65536 := by unfold wide at wd; omega
        split at h
        · rename_i sn; injection h with h; subst h
          exact fun g => by obtain ⟨V', a, b⟩ := sound_iff.1 g; have := hV.symm.trans a; injection this with this; subst this; exact sn b
        · rename_i sn; have hs : sound n D V = true := by simpa using sn
          split at h
          · rename_i ty; injection h with h; subst h
            cases op with
            | read p => exact absurd rfl ty
            | rename p q => exact .inl fun g => ty (List.all_eq_true.2 fun a m => fine_iff.1 (g.2.1.2.2 a m))
            | write p data => exact absurd rfl ty
            | append p m => exact absurd rfl ty
            | delete p => exact absurd rfl ty
            | mkdir p => exact absurd rfl ty
            | rmdir p => exact absurd rfl ty
          · rename_i ty; split at h
            · rename_i x hx; injection h with h; subst h; exact seek_reason hD hV ht hs hx
            · rename_i w hw; split at h
              · rename_i x hx; injection h with h; subst h; exact writes_reason hD hV ht hs ea (by simpa using ty) hw hx
              · cases h
end Files
