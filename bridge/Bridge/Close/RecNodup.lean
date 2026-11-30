/- Bridge.Close.RecNodup (PROGCK-ALT-B): the records' names are distinct (`ProgCk`'s `Nodup (recNames R)`), for a
program whose def names are renamed (`m`, or `nanoProg.<a>`) and distinct. By `recNames_dedup_nodup` it suffices that
each group's names are distinct and that two records sharing a name have the same group. Names carry their origin:
aux names are `d.k.<j>` / `d.kbt.<j>` / `d.kbe.<j>` (`IsAt`, position-injective, `GenNames.auxNames_spec`), their
equations `….eq`, a def `d`, `d.eq`, `d.zero`, `d.succ`, and the `ite` records `ite_lt.<shN s>`, … (`shN_inj`). -/
import Bridge.Close.Prefix
import Bridge.Close.ShNInj
import Bridge.GenNames
import Bridge.Gen.ProgAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## name shapes -/

theorem repr_ne {j : Nat} {s : String} (hs : ∃ c ∈ s.toList, c.isDigit = false) : toString j ≠ s := by
  intro e
  obtain ⟨c, hc, hd⟩ := hs
  have h : c ∈ (toString j).toList := e ▸ hc
  simp only [toString, Nat.repr] at h
  simp at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  rw [hd] at this; cases this

/-- a renamed def name -/
def DefNm (n : Name) : Prop := n = .str .anonymous "m" ∨ ∃ a, n = .str (.str .anonymous "nanoProg") a

theorem isAt_form {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) :
    ∃ X, k = .str (.str d X) (toString j) ∧ (X = "k" ∨ X = "kbt" ∨ X = "kbe") := by
  rcases h with rfl | rfl | rfl
  · exact ⟨"k", rfl, .inl rfl⟩
  · exact ⟨"kbt", rfl, .inr (.inl rfl)⟩
  · exact ⟨"kbe", rfl, .inr (.inr rfl)⟩

theorem isAt_ne_str {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) {s : String} (hs : ∃ c ∈ s.toList, c.isDigit = false) (m : Name) :
    k ≠ .str m s := by
  obtain ⟨X, rfl, -⟩ := isAt_form h
  intro e; injection e with _ e2; exact repr_ne hs e2

theorem defNm_ne_isAt {n : Name} (hn : DefNm n) {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) : n ≠ k := by
  obtain ⟨X, rfl, hX⟩ := isAt_form h
  rcases hn with rfl | ⟨a, rfl⟩
  · intro e; injection e with e1; cases e1
  · intro e; injection e with e1 _; injection e1 with e3 e4
    cases e3; subst e4; simp at hX

/-- the roots of the `ite` records -/
def iteRootL : List String := ["ite_lt", "cond_t", "cond_f", "ite_ltN", "ite_beq", "ite_beqN"]

theorem iteThms_names (s : Sh) : ∀ t ∈ iteThms s, ∃ r ∈ iteRootL, t.n = .str (.str .anonymous r) (shN s) := by
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by simp [iteRootL], rfl⟩

theorem iteN_ne_isAt {r : String} (hr : r ∈ iteRootL) {x : String} {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) :
    Name.str (.str .anonymous r) x ≠ k := by
  obtain ⟨X, rfl, hX⟩ := isAt_form h
  intro e; injection e with e1 _; injection e1 with _ e4
  subst e4; simp [iteRootL] at hr; rcases hX with rfl | rfl | rfl <;> simp at hr

theorem iteN_ne_defNm {r : String} (hr : r ∈ iteRootL) {x : String} {n : Name} (hn : DefNm n) :
    Name.str (.str .anonymous r) x ≠ n := by
  rcases hn with rfl | ⟨a, rfl⟩
  · intro e; injection e with e1; cases e1
  · intro e; injection e with e1 e2; injection e1 with e3 e4
    subst e4; simp [iteRootL] at hr

theorem iteN_ne_defStr {r : String} (hr : r ∈ iteRootL) {x s : String} {n : Name} (hn : DefNm n) :
    Name.str (.str .anonymous r) x ≠ n.str s := by
  intro e; injection e with e1 _
  rcases hn with rfl | ⟨a, rfl⟩
  · injection e1 with _ e4; subst e4; simp [iteRootL] at hr
  · injection e1 with e3; cases e3

theorem defNm_isAux {n : Name} (hn : DefNm n) : isAuxName n = false := by
  rcases hn with rfl | ⟨a, rfl⟩ <;> simp [isAuxName]

theorem isAt_isAux {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) : isAuxName k = true := by
  obtain ⟨X, rfl, hX⟩ := isAt_form h
  rcases hX with rfl | rfl | rfl <;> simp [isAuxName]

theorem auxNameOf_eq {n k : Name} (h : auxNameOf? n = some k) : n = k.str "eq" ∧ isAuxName k = true := by
  unfold auxNameOf? at h
  split at h
  · rename_i m
    split at h
    · cases h; rename_i hm; exact ⟨rfl, hm⟩
    · cases h
  · cases h

/-! ## the records of one def -/

/-- the def's own group: `.pd` or `.lp` (whose `sAux` comes from `A1`) -/
def IsMain (d : Name) (A1 : List Thm) (r : RK) : Prop :=
  (∃ ps res b h, r = .pd ps res b d (d.str "eq") h) ∨
  (∃ nS rest res z s iz isu h, trName nS = d ∧ r = .lp nS rest res z s iz isu (A1.reverse.filterMap thmRK) h)

/-- **the records of def `e`**: `ite` groups and aux records from its aux equations `A0 ++ A1` (distinct aux names,
all at `trName e.1`), aux records from `A0` only, and one main group -/
def DefCls (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) : Prop :=
  ∃ A0 A1 : List Thm, (AN (A0 ++ A1)).Nodup ∧ (∀ k ∈ AN (A0 ++ A1), ∃ j, IsAt (trName e.1) j k) ∧
    (∀ r ∈ defRecs sig kf e, (∃ t ∈ A0 ++ A1, itRK t = some r) ∨ (∃ t ∈ A0, thmRK t = some r) ∨
      IsMain (trName e.1) A1 r) ∧
    (∀ r ∈ defRecs sig kf e, ∀ r' ∈ defRecs sig kf e, IsMain (trName e.1) A1 r → IsMain (trName e.1) A1 r' → r = r')

theorem itRK_it {t : Thm} {r : RK} (h : itRK t = some r) : ∃ s, r = .it s := by
  unfold itRK at h
  repeat' split at h
  all_goals first | (simp only [Option.some.injEq] at h; exact ⟨_, h.symm⟩) | cases h

theorem thmRK_names {t : Thm} {r : RK} (h : thmRK t = some r) :
    ∃ k, Gen.auxName? t.n = some k ∧ gNames r.toG = [k, t.n] := by
  unfold thmRK at h
  split at h
  · cases h
  · rename_i k hk
    split at h <;> (simp only [Option.some.injEq] at h; subst h; exact ⟨k, hk, by simp [RK.toG, gNames, Ent.name]⟩)

theorem isMain_not_it {d : Name} {A1 : List Thm} {r : RK} {t : Thm} (h : IsMain d A1 r) (ht : itRK t = some r) : False := by
  obtain ⟨s, rfl⟩ := itRK_it ht
  rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;> cases h

theorem isMain_not_thm {d : Name} {A1 : List Thm} {r : RK} {t : Thm} (h : IsMain d A1 r) (ht : thmRK t = some r) :
    False := by
  unfold thmRK at ht
  split at ht
  · cases ht
  · split at ht
    all_goals
      simp only [Option.some.injEq] at ht
      subst ht
      rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;> cases h

theorem defCls (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) : DefCls sig kf e := by
  obtain ⟨n, ty, val⟩ := e
  unfold DefCls
  have emp : ∀ L : List RK, L = [] → ∃ A0 A1 : List Thm, (AN (A0 ++ A1)).Nodup ∧
      (∀ k ∈ AN (A0 ++ A1), ∃ j, IsAt (trName n) j k) ∧
      (∀ r ∈ L, (∃ t ∈ A0 ++ A1, itRK t = some r) ∨ (∃ t ∈ A0, thmRK t = some r) ∨ IsMain (trName n) A1 r) ∧
      (∀ r ∈ L, ∀ r' ∈ L, IsMain (trName n) A1 r → IsMain (trName n) A1 r' → r = r') := fun L hL => by
    subst hL; exact ⟨[], [], by simp [AN], fun k hk => by simp [AN] at hk, fun r hr => by simp at hr, fun r hr => by simp at hr⟩
  unfold defRecs
  dsimp only
  cases hsig : sigTy ty with
  | none => exact emp _ rfl
  | some q =>
    obtain ⟨ps, res⟩ := q
    dsimp only
    cases hst : strip ps.length val with
    | none => exact emp _ rfl
    | some b =>
      dsimp only
      split
      · rename_i ls Mo fi z T0 s
        split
        · rename_i hc
          refine ⟨auxEqs sig kf (trName n) (loopZPos ls Mo fi) ps.reverse z,
            auxEqs sig kf (trName n) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s, ?_, ?_, ?_, ?_⟩
          · rw [AN_append]
            have := Spec.app (auxNames_spec sig kf (trName n) (loopZPos ls Mo fi) ps.reverse z)
              (auxNames_spec sig kf (trName n) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s)
              (lo := 0) (hi := loopSPos ls Mo fi z T0 + size s) (.inl (by simp [loopZPos, loopSPos, size]; omega))
              ⟨by omega, by omega⟩ ⟨by simp [loopZPos, loopSPos, size]; omega, by omega⟩
            exact this.1
          · intro k hk
            rw [AN_append] at hk
            rcases List.mem_append.mp hk with hk | hk
            · obtain ⟨j, -, -, h⟩ := (auxNames_spec sig kf (trName n) _ _ z).2 k hk; exact ⟨j, h⟩
            · obtain ⟨j, -, -, h⟩ := (auxNames_spec sig kf (trName n) _ _ s).2 k hk; exact ⟨j, h⟩
          · intro r hr
            simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton] at hr
            rcases hr with (⟨t, ht, h⟩ | ⟨t, ht, h⟩) | rfl
            · exact .inl ⟨t, List.mem_append.mpr ht, h⟩
            · exact .inr (.inl ⟨t, ht, h⟩)
            · exact .inr (.inr (.inr ⟨n, _, _, _, _, _, _, _, rfl, rfl⟩))
          · intro r hr r' hr' hm hm'
            simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton] at hr hr'
            rcases hr with (⟨t, _, h⟩ | ⟨t, _, h⟩) | rfl
            · exact (isMain_not_it hm h).elim
            · exact (isMain_not_thm hm h).elim
            rcases hr' with (⟨t, _, h⟩ | ⟨t, _, h⟩) | rfl
            · exact (isMain_not_it hm' h).elim
            · exact (isMain_not_thm hm' h).elim
            rfl
        · exact emp _ rfl
      · refine ⟨auxEqs sig kf (trName n) 0 ps.reverse b, [], ?_, ?_, ?_, ?_⟩
        · rw [List.append_nil]; exact (auxNames_spec sig kf (trName n) 0 ps.reverse b).1
        · intro k hk
          rw [List.append_nil] at hk
          obtain ⟨j, -, -, h⟩ := (auxNames_spec sig kf (trName n) 0 ps.reverse b).2 k hk; exact ⟨j, h⟩
        · intro r hr
          simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton, List.append_nil] at hr ⊢
          rcases hr with (⟨t, ht, h⟩ | ⟨t, ht, h⟩) | rfl
          · exact .inl ⟨t, ht, h⟩
          · exact .inr (.inl ⟨t, ht, h⟩)
          · exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
        · intro r hr r' hr' hm hm'
          simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton] at hr hr'
          rcases hr with (⟨t, _, h⟩ | ⟨t, _, h⟩) | rfl
          · exact (isMain_not_it hm h).elim
          · exact (isMain_not_thm hm h).elim
          rcases hr' with (⟨t, _, h⟩ | ⟨t, _, h⟩) | rfl
          · exact (isMain_not_it hm' h).elim
          · exact (isMain_not_thm hm' h).elim
          rfl

section
variable (sig : String → Option (List Sh × Sh)) (kf : Nat)

/-- a fixed choice of the def's aux-equation lists -/
noncomputable def cA0 (e : String × X × X) : List Thm := Classical.choose (defCls sig kf e)
noncomputable def cA1 (e : String × X × X) : List Thm := Classical.choose (Classical.choose_spec (defCls sig kf e))

theorem cls_spec (e : String × X × X) :
    (AN (cA0 sig kf e ++ cA1 sig kf e)).Nodup ∧ (∀ k ∈ AN (cA0 sig kf e ++ cA1 sig kf e), ∃ j, IsAt (trName e.1) j k) ∧
    (∀ r ∈ defRecs sig kf e, (∃ t ∈ cA0 sig kf e ++ cA1 sig kf e, itRK t = some r) ∨
      (∃ t ∈ cA0 sig kf e, thmRK t = some r) ∨ IsMain (trName e.1) (cA1 sig kf e) r) ∧
    (∀ r ∈ defRecs sig kf e, ∀ r' ∈ defRecs sig kf e, IsMain (trName e.1) (cA1 sig kf e) r →
      IsMain (trName e.1) (cA1 sig kf e) r' → r = r') :=
  Classical.choose_spec (Classical.choose_spec (defCls sig kf e))
end

theorem it_names {s : Sh} {n : Name} (h : n ∈ gNames (RK.it s).toG) : ∃ t ∈ iteThms s, t.n = n := by
  simp only [RK.toG, iteRecs, gNames, List.map_map, List.mem_map, Function.comp_def, Ent.name] at h
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht, e⟩

/-- **where a record's name comes from** -/
theorem rec_names {sig : String → Option (List Sh × Sh)} {kf : Nat} {e : String × X × X} {r : RK}
    (hr : r ∈ defRecs sig kf e) {n : Name} (hn : n ∈ gNames r.toG) :
    (∃ s, r = .it s ∧ ∃ t ∈ iteThms s, t.n = n) ∨
    (∃ t ∈ cA0 sig kf e ++ cA1 sig kf e, ∃ k, Gen.auxName? t.n = some k ∧ (n = k ∨ n = t.n) ∧
      ((t ∈ cA0 sig kf e ∧ thmRK t = some r) ∨ (t ∈ cA1 sig kf e ∧ IsMain (trName e.1) (cA1 sig kf e) r))) ∨
    (IsMain (trName e.1) (cA1 sig kf e) r ∧
      (n = trName e.1 ∨ n = (trName e.1).str "eq" ∨ n = (trName e.1).str "zero" ∨ n = (trName e.1).str "succ")) := by
  rcases (cls_spec sig kf e).2.2.1 r hr with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | hm
  · obtain ⟨s, rfl⟩ := itRK_it h
    exact .inl ⟨s, rfl, it_names hn⟩
  · obtain ⟨k, hk, hg⟩ := thmRK_names h
    rw [hg] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact .inr (.inl ⟨t, List.mem_append_left _ ht, k, hk, hn, .inl ⟨ht, h⟩⟩)
  · rcases hm with ⟨ps, res, b, h, rfl⟩ | ⟨nS, rest, res, z, s, iz, isu, h, hd, rfl⟩
    · simp only [RK.toG, gNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Ent.name] at hn
      refine .inr (.inr ⟨.inl ⟨ps, res, b, h, rfl⟩, ?_⟩)
      rcases hn with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · simp only [RK.toG, gNames, List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, Ent.name] at hn
      have hm : IsMain (trName e.1) (cA1 sig kf e) (.lp nS rest res z s iz isu ((cA1 sig kf e).reverse.filterMap thmRK) h) :=
        .inr ⟨nS, rest, res, z, s, iz, isu, h, hd, rfl⟩
      rcases hn with rfl | hn | rfl | rfl
      · exact .inr (.inr ⟨hm, .inl hd⟩)
      · simp only [List.map_flatten, List.mem_flatten, List.mem_map, List.map_map] at hn
        obtain ⟨l, ⟨x, hx, rfl⟩, hnx⟩ := hn
        obtain ⟨t, ht, hxt⟩ := List.mem_filterMap.mp hx
        obtain ⟨k, hk, hg⟩ := thmRK_names hxt
        have : n ∈ gNames x.toG := by simpa [gNames, Function.comp_def] using hnx
        rw [hg] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        exact .inr (.inl ⟨t, List.mem_append_right _ (List.mem_reverse.mp ht), k, hk, this, .inr ⟨List.mem_reverse.mp ht, hm⟩⟩)
      · exact .inr (.inr ⟨hm, .inr (.inr (.inl (by rw [hd])))⟩)
      · exact .inr (.inr ⟨hm, .inr (.inr (.inr (by rw [hd])))⟩)

/-! ## a shared name means the same record -/

theorem fm_nodup_eq {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.filterMap f).Nodup →
    ∀ {a b : α} {k : β}, a ∈ l → b ∈ l → f a = some k → f b = some k → a = b
  | [], _, _, _, _, ha, _, _, _ => by cases ha
  | x :: l, hn, a, b, k, ha, hb, hfa, hfb => by
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'
      simp only [List.filterMap_cons, hfa] at hn
      exact absurd (show k ∈ l.filterMap f from List.mem_filterMap.mpr ⟨b, hb', hfb⟩) (List.nodup_cons.mp hn).1
    · subst hb'
      simp only [List.filterMap_cons, hfb] at hn
      exact absurd (show k ∈ l.filterMap f from List.mem_filterMap.mpr ⟨a, ha', hfa⟩) (List.nodup_cons.mp hn).1
    · cases hx : f x with
      | none => simp only [List.filterMap_cons, hx] at hn; exact fm_nodup_eq hn ha' hb' hfa hfb
      | some y => simp only [List.filterMap_cons, hx] at hn; exact fm_nodup_eq (List.nodup_cons.mp hn).2 ha' hb' hfa hfb

theorem fm_nodup_app {α β : Type} {f : α → Option β} {A B : List α} (hn : ((A ++ B).filterMap f).Nodup) {a : α} {k : β}
    (ha : a ∈ A) (hb : a ∈ B) (hf : f a = some k) : False := by
  rw [List.filterMap_append] at hn
  exact (List.nodup_append.mp hn).2.2 k (List.mem_filterMap.mpr ⟨a, ha, hf⟩) k (List.mem_filterMap.mpr ⟨a, hb, hf⟩) rfl

theorem toNat_eq : ∃ c ∈ ("eq" : String).toList, c.isDigit = false := ⟨'e', by decide, by decide⟩
theorem toNat_zero : ∃ c ∈ ("zero" : String).toList, c.isDigit = false := ⟨'z', by decide, by decide⟩
theorem toNat_succ : ∃ c ∈ ("succ" : String).toList, c.isDigit = false := ⟨'s', by decide, by decide⟩

/-- two aux names sharing a name (an aux def or its `.eq`) are the same aux def -/
theorem aux_aux {d d' : Name} {j j' : Nat} {k k' n : Name} (hk : IsAt d j k) (hk' : IsAt d' j' k')
    (h : n = k ∨ n = k.str "eq") (h' : n = k' ∨ n = k'.str "eq") : k = k' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact h'
  · exact absurd h' (isAt_ne_str hk toNat_eq k')
  · exact absurd h'.symm (isAt_ne_str hk' toNat_eq k)
  · injection h' with h''

/-- an aux name is never a def's name -/
theorem aux_main {d : Name} {j : Nat} {k n d' : Name} (hk : IsAt d j k) (hd : DefNm d')
    (h : n = k ∨ n = k.str "eq")
    (h' : n = d' ∨ n = d'.str "eq" ∨ n = d'.str "zero" ∨ n = d'.str "succ") : False := by
  rcases h with rfl | rfl
  · rcases h' with h' | h' | h' | h'
    · exact defNm_ne_isAt hd hk h'.symm
    · exact isAt_ne_str hk toNat_eq d' h'
    · exact isAt_ne_str hk toNat_zero d' h'
    · exact isAt_ne_str hk toNat_succ d' h'
  · obtain ⟨X, rfl, -⟩ := isAt_form hk
    rcases h' with h' | h' | h' | h'
    · rcases hd with rfl | ⟨a, rfl⟩
      · injection h' with h1 h2; exact absurd h2 (by decide)
      · injection h' with h1; injection h1 with h3; cases h3
    · injection h' with h1
      exact defNm_ne_isAt hd hk h1.symm
    · injection h' with _ h2; exact absurd h2 (by decide)
    · injection h' with _ h2; exact absurd h2 (by decide)

theorem defNm_str_ne {d d' : Name} (hd : DefNm d) (hd' : DefNm d') (s : String) : d ≠ d'.str s := by
  rcases hd with rfl | ⟨a, rfl⟩ <;> rcases hd' with rfl | ⟨b, rfl⟩ <;> intro h <;> simp_all

/-- two def-name variants are of the same def -/
theorem main_main {d d' n : Name} (hd : DefNm d) (hd' : DefNm d')
    (h : n = d ∨ n = d.str "eq" ∨ n = d.str "zero" ∨ n = d.str "succ")
    (h' : n = d' ∨ n = d'.str "eq" ∨ n = d'.str "zero" ∨ n = d'.str "succ") : d = d' := by
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with h' | h' | h' | h'
  all_goals first
    | exact h'
    | exact absurd h' (defNm_str_ne hd hd' _)
    | exact absurd h'.symm (defNm_str_ne hd' hd _)
    | (simp only [Name.str.injEq] at h'; first | exact h'.1 | exact absurd h'.2 (by decide))

/-- an `ite` record's name is not an aux name -/
theorem it_aux {s : Sh} {t : Thm} (ht : t ∈ iteThms s) {d : Name} {j : Nat} {k : Name} (hk : IsAt d j k)
    (h : t.n = k ∨ t.n = k.str "eq") : False := by
  obtain ⟨r, hr, e⟩ := iteThms_names s t ht
  rw [e] at h
  rcases h with h | h
  · exact iteN_ne_isAt hr hk h
  · injection h with _ h2; exact shN_ne_eq s h2

theorem it_main {s : Sh} {t : Thm} (ht : t ∈ iteThms s) {d : Name} (hd : DefNm d)
    (h : t.n = d ∨ t.n = d.str "eq" ∨ t.n = d.str "zero" ∨ t.n = d.str "succ") : False := by
  obtain ⟨r, hr, e⟩ := iteThms_names s t ht
  rw [e] at h
  rcases h with h | h | h | h
  · exact iteN_ne_defNm hr hd h
  all_goals exact iteN_ne_defStr hr hd h

theorem it_it {s s' : Sh} {t t' : Thm} (ht : t ∈ iteThms s) (ht' : t' ∈ iteThms s') (h : t.n = t'.n) : s = s' := by
  obtain ⟨r, -, e⟩ := iteThms_names s t ht
  obtain ⟨r', -, e'⟩ := iteThms_names s' t' ht'
  rw [e, e'] at h
  injection h with _ h2
  exact shN_inj h2

section
variable {sig : String → Option (List Sh × Sh)} {kf : Nat}

theorem aux_at {e : String × X × X} {t : Thm} (ht : t ∈ cA0 sig kf e ++ cA1 sig kf e) {k : Name}
    (hk : Gen.auxName? t.n = some k) : (∃ j, IsAt (trName e.1) j k) ∧ t.n = k.str "eq" :=
  ⟨(cls_spec sig kf e).2.1 k (List.mem_filterMap.mpr ⟨t, ht, hk⟩), (auxNameOf_eq hk).1⟩

theorem aux_same {e : String × X × X} {t t' : Thm} (ht : t ∈ cA0 sig kf e ++ cA1 sig kf e)
    (ht' : t' ∈ cA0 sig kf e ++ cA1 sig kf e) {k : Name} (hk : Gen.auxName? t.n = some k)
    (hk' : Gen.auxName? t'.n = some k) : t = t' :=
  fm_nodup_eq (f := fun t : Thm => auxNameOf? t.n) (cls_spec sig kf e).1 ht ht' hk hk'

/-- **a shared name means the same group**, for renamed, `trName`-distinct defs -/
theorem same_of_name {o : List (String × X × X)} (hD : ∀ e ∈ o, DefNm (trName e.1))
    (hinj : ∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a = b) :
    ∀ r1 ∈ o.flatMap (defRecs sig kf), ∀ r2 ∈ o.flatMap (defRecs sig kf), ∀ n ∈ gNames r1.toG,
      n ∈ gNames r2.toG → r1.toG = r2.toG := by
  intro r1 h1 r2 h2 n hn1 hn2
  obtain ⟨e1, he1, hr1⟩ := List.mem_flatMap.mp h1
  obtain ⟨e2, he2, hr2⟩ := List.mem_flatMap.mp h2
  have hd1 := hD e1 he1
  have hd2 := hD e2 he2
  rcases rec_names hr1 hn1 with ⟨s, rfl, t, ht, htn⟩ | ⟨t, ht, k, hk, hnk, hw⟩ | ⟨hm, hnm⟩ <;>
  rcases rec_names hr2 hn2 with ⟨s', rfl, t', ht', htn'⟩ | ⟨t', ht', k', hk', hnk', hw'⟩ | ⟨hm', hnm'⟩
  -- it / it
  · rw [it_it ht ht' (htn.trans htn'.symm)]
  -- it / aux
  · obtain ⟨⟨j, hj⟩, he⟩ := aux_at ht' hk'
    exact (it_aux ht hj (by rw [htn, ← he]; exact hnk')).elim
  -- it / main
  · exact (it_main ht hd2 (by rw [htn]; exact hnm')).elim
  -- aux / it
  · obtain ⟨⟨j, hj⟩, he⟩ := aux_at ht hk
    exact (it_aux ht' hj (by rw [htn', ← he]; exact hnk)).elim
  -- aux / aux
  · obtain ⟨⟨j, hj⟩, he⟩ := aux_at ht hk
    obtain ⟨⟨j', hj'⟩, he'⟩ := aux_at ht' hk'
    rw [he] at hnk; rw [he'] at hnk'
    have ekk := aux_aux hj hj' hnk hnk'
    subst ekk
    have ee := hinj e1 he1 e2 he2 (isAt_def hj hj')
    subst ee
    have et := aux_same ht ht' hk hk'
    subst et
    rcases hw with ⟨h0, hth⟩ | ⟨h1', hm⟩ <;> rcases hw' with ⟨h0', hth'⟩ | ⟨h1'', hm'⟩
    · rw [hth] at hth'; cases hth'; rfl
    · exact (fm_nodup_app (f := fun t : Thm => auxNameOf? t.n) (cls_spec sig kf e1).1 h0 h1'' hk).elim
    · exact (fm_nodup_app (f := fun t : Thm => auxNameOf? t.n) (cls_spec sig kf e1).1 h0' h1' hk).elim
    · rw [(cls_spec sig kf e1).2.2.2 r1 hr1 r2 hr2 hm hm']
  -- aux / main
  · obtain ⟨⟨j, hj⟩, he⟩ := aux_at ht hk
    rw [he] at hnk
    exact (aux_main hj hd2 hnk hnm').elim
  -- main / it
  · exact (it_main ht' hd1 (by rw [htn']; exact hnm)).elim
  -- main / aux
  · obtain ⟨⟨j, hj⟩, he⟩ := aux_at ht' hk'
    rw [he] at hnk'
    exact (aux_main hj hd1 hnk' hnm).elim
  -- main / main
  · have ee := hinj e1 he1 e2 he2 (main_main hd1 hd2 hnm hnm')
    subst ee
    rw [(cls_spec sig kf e1).2.2.2 r1 hr1 r2 hr2 hm hm']
end

/-! ## each group's names are distinct -/

theorem str_ne_self : ∀ (k : Name) (s : String), Name.str k s ≠ k
  | .anonymous, _, h => by cases h
  | .str k' s', s, h => by injection h with h1 _; exact str_ne_self k' s' h1
  | .num k' i, s, h => by cases h

theorem filterMap_thmRK_names : ∀ (l : List Thm),
    (l.filterMap thmRK).flatMap (fun x => gNames x.toG) = (AN l).flatMap (fun k => [k, k.str "eq"])
  | [] => rfl
  | t :: l => by
    simp only [List.filterMap_cons, AN] at *
    cases h : thmRK t with
    | none =>
      have : auxNameOf? t.n = none := by
        unfold thmRK at h; split at h
        · rename_i hk; exact hk
        · split at h <;> cases h
      simp only [this]; exact filterMap_thmRK_names l
    | some x =>
      obtain ⟨k, hk, hg⟩ := thmRK_names h
      have hk' : auxNameOf? t.n = some k := hk
      simp only [hk', List.flatMap_cons, hg]
      rw [(auxNameOf_eq hk).1, filterMap_thmRK_names l]; rfl

theorem kk_nodup {d : Name} : ∀ {L : List Name}, L.Nodup → (∀ k ∈ L, ∃ j, IsAt d j k) →
    (L.flatMap fun k => [k, k.str "eq"]).Nodup
  | [], _, _ => List.nodup_nil
  | k :: L, hn, hL => by
    obtain ⟨hk, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨j, hj⟩ := hL k List.mem_cons_self
    have hout : ∀ m, (m = k ∨ m = k.str "eq") → m ∉ L.flatMap fun k => [k, k.str "eq"] := by
      intro m hm hm'
      obtain ⟨k', hk', hmk⟩ := List.mem_flatMap.mp hm'
      obtain ⟨j', hj'⟩ := hL k' (List.mem_cons_of_mem _ hk')
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmk
      exact hk (aux_aux hj hj' hm hmk ▸ hk')
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, kk_nodup hn' (fun k' h => hL k' (List.mem_cons_of_mem _ h)), ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact fun h => str_ne_self k "eq" h.symm
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      exact hout a ha hb

theorem flat_names : ∀ l : List RK, (l.map RK.toG).flatten.map Ent.name = l.flatMap fun x => gNames x.toG
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons, flat_names l]; rfl

section
variable {sig : String → Option (List Sh × Sh)} {kf : Nat}

theorem it_nodup (s : Sh) : (gNames (RK.it s).toG).Nodup := by
  simp only [RK.toG, iteRecs, iteThms, gNames, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    Ent.name, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT]
  simp [nm, List.nodup_cons]

theorem group_nodup {o : List (String × X × X)} (hD : ∀ e ∈ o, DefNm (trName e.1)) :
    ∀ r ∈ o.flatMap (defRecs sig kf), (gNames r.toG).Nodup := by
  intro r hr
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
  have hd := hD e he
  rcases (cls_spec sig kf e).2.2.1 r hre with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | hm
  · obtain ⟨s, rfl⟩ := itRK_it h; exact it_nodup s
  · obtain ⟨k, hk, hg⟩ := thmRK_names h
    rw [hg, (auxNameOf_eq hk).1]
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun h => str_ne_self k "eq" h.symm
  · rcases hm with ⟨ps, res, b, h, rfl⟩ | ⟨nS, rest, res, z, s, iz, isu, h, hdn, rfl⟩
    · simp only [RK.toG, gNames, List.map_cons, List.map_nil, Ent.name, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact fun h => str_ne_self _ "eq" h.symm
    · -- the loop group: its def, its succ body's aux records, `n.zero`, `n.succ`
      have hA1 : (AN (cA1 sig kf e).reverse).Nodup := by
        have := (cls_spec sig kf e).1
        rw [AN_append] at this
        simp only [AN, List.filterMap_reverse] at this ⊢
        exact List.pairwise_reverse.mpr ((List.nodup_append.mp this).2.1.imp Ne.symm)
      have hA1r : ∀ k ∈ AN (cA1 sig kf e).reverse, ∃ j, IsAt (trName e.1) j k := fun k hk =>
        (cls_spec sig kf e).2.1 k (by
          rw [AN_append]; simp only [AN, List.filterMap_reverse, List.mem_reverse] at hk ⊢
          exact List.mem_append_right _ hk)
      have hS : ((((cA1 sig kf e).reverse.filterMap thmRK).map RK.toG).flatten.map Ent.name).Nodup := by
        have := filterMap_thmRK_names (cA1 sig kf e).reverse
        rw [flat_names, this]
        exact kk_nodup hA1 hA1r
      have hSn : ∀ m ∈ (((cA1 sig kf e).reverse.filterMap thmRK).map RK.toG).flatten.map Ent.name,
          m = trName e.1 ∨ m = (trName e.1).str "eq" ∨ m = (trName e.1).str "zero" ∨ m = (trName e.1).str "succ" →
          False := by
        intro m hm hmd
        rw [flat_names, filterMap_thmRK_names] at hm
        obtain ⟨k, hk, hmk⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj⟩ := hA1r k hk
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmk
        exact aux_main hj hd hmk hmd
      rw [← hdn] at hSn
      simp only [RK.toG, gNames, List.map_cons, List.map_append, List.map_nil, Ent.name]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hS, ?_, ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun h => hSn _ h (.inl rfl), fun h => str_ne_self _ _ h.symm, fun h => str_ne_self _ _ h.symm⟩
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        intro h; injection h with _ h2; exact absurd h2 (by decide)
      · intro a ha b hb hab
        subst hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hSn _ ha (.inr (.inr (.inl rfl)))
        · exact hSn _ ha (.inr (.inr (.inr rfl)))
end

/-- **`ProgCk`'s `Nodup (recNames R)`**, for renamed, `trName`-distinct defs -/
theorem recNames_nodup {kf : Nat} {o : List (String × X × X)} (hD : ∀ e ∈ o, DefNm (trName e.1))
    (hinj : ∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a = b) : (recNames (groupsOf kf o)).Nodup :=
  recNames_dedup_nodup (group_nodup hD) (same_of_name hD hinj)

/-! ## `ProgCk`'s `(recNames R).all closeName` -/

theorem itRK_pair {t : Thm} {r : RK} (h : itRK t = some r) : ∃ a b, r = .it (.p a b) := by
  unfold itRK at h
  repeat' split at h
  all_goals first | (simp only [Option.some.injEq] at h; exact ⟨_, _, h.symm⟩) | cases h

theorem dd_sub : ∀ (rest acc : List RK) (L : List RK), (∀ r ∈ rest, r ∈ L) → (∀ r ∈ acc, r ∈ L) →
    ∀ r ∈ rest.foldl ddStep acc, r ∈ L
  | [], _, _, _, ha => ha
  | x :: rest, acc, L, hr, ha => by
    simp only [List.foldl_cons]
    refine dd_sub rest _ L (fun r h => hr r (List.mem_cons_of_mem _ h)) (fun r h => ?_)
    unfold ddStep at h
    split at h
    · exact ha r h
    · rcases List.mem_append.mp h with h | h
      · exact ha r h
      · simp only [List.mem_singleton] at h; subst h; exact hr _ List.mem_cons_self

theorem mem_dedupRK {L : List RK} {r : RK} (h : r ∈ dedupRK L) : r ∈ L :=
  dd_sub L [] L (fun _ h => h) (fun _ h => by cases h) r (by rw [← dedupRK_eq]; exact h)

theorem nameRoot_str (n : Name) (s : String) (h : n ≠ .anonymous) : nameRoot (n.str s) = nameRoot n := by
  cases n with
  | anonymous => exact absurd rfl h
  | str p s' => rfl
  | num p i => rfl

theorem defNm_root {d : Name} (hd : DefNm d) : nameRoot d = some "m" ∨ nameRoot d = some "nanoProg" := by
  rcases hd with rfl | ⟨a, rfl⟩
  · exact .inl rfl
  · exact .inr rfl

theorem closeName_def {d : Name} (hd : DefNm d) : closeName d = true := by
  unfold closeName; rcases defNm_root hd with h | h <;> rw [h] <;> simp

theorem defNm_ne_anon {d : Name} (hd : DefNm d) : d ≠ .anonymous := by
  rcases hd with rfl | ⟨a, rfl⟩ <;> intro h <;> cases h

theorem closeName_str {d : Name} (hd : DefNm d) (s : String) : closeName (d.str s) = true := by
  unfold closeName; rw [nameRoot_str _ _ (defNm_ne_anon hd)]
  rcases defNm_root hd with h | h <;> rw [h] <;> simp

theorem closeName_isAtR {d : Name} (hd : DefNm d) {j : Nat} {k : Name} (hk : IsAt d j k) : closeName k = true := by
  obtain ⟨X, rfl, -⟩ := isAt_form hk
  unfold closeName
  rw [nameRoot_str _ _ (by intro h; cases h), nameRoot_str _ _ (defNm_ne_anon hd)]
  rcases defNm_root hd with h | h <;> rw [h] <;> simp

theorem closeName_isAtEq {d : Name} (hd : DefNm d) {j : Nat} {k : Name} (hk : IsAt d j k) :
    closeName (k.str "eq") = true := by
  obtain ⟨X, rfl, -⟩ := isAt_form hk
  unfold closeName
  rw [nameRoot_str _ _ (by intro h; cases h), nameRoot_str _ _ (by intro h; cases h),
    nameRoot_str _ _ (defNm_ne_anon hd)]
  rcases defNm_root hd with h | h <;> rw [h] <;> simp

theorem closeName_it {a b : Sh} {t : Thm} (ht : t ∈ iteThms (.p a b)) : closeName t.n = true := by
  obtain ⟨r, hr, e⟩ := iteThms_names _ t ht
  rw [e]
  unfold closeName
  simp only [nameRoot]
  have : r ∈ iteRoots := by
    simp only [iteRootL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [this, shN]

/-- **`ProgCk`'s `(recNames R).all closeName`**, for renamed defs -/
theorem recNames_close {kf : Nat} {o : List (String × X × X)} (hD : ∀ e ∈ o, DefNm (trName e.1)) :
    (recNames (groupsOf kf o)).all closeName = true := by
  refine List.all_eq_true.mpr fun n hn => ?_
  simp only [groupsOf, recNames, List.flatMap_map, List.mem_flatMap] at hn
  obtain ⟨r, hr, hn⟩ := hn
  have hr' := mem_dedupRK hr
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr'
  have hd := hD e he
  rcases rec_names hre hn with ⟨s, rfl, t, ht, rfl⟩ | ⟨t, ht, k, hk, hnk, -⟩ | ⟨-, hnm⟩
  · rcases (cls_spec (sigOf o) kf e).2.2.1 _ hre with ⟨t', -, h⟩ | ⟨t', -, h⟩ | hm
    · obtain ⟨a, b, e'⟩ := itRK_pair h
      cases e'
      exact closeName_it ht
    · obtain ⟨k, -, hg⟩ := thmRK_names h
      unfold thmRK at h; split at h
      · cases h
      · split at h <;> cases h
    · exact (isMain_not_it hm (t := ⟨(nm "x"), [], .zero, .bvar 0, .bvar 0, .bvar 0⟩) (by
        rcases hm with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;> cases h)).elim
  · obtain ⟨⟨j, hj⟩, he'⟩ := aux_at ht hk
    rcases hnk with rfl | rfl
    · exact closeName_isAtR hd hj
    · rw [he']; exact closeName_isAtEq hd hj
  · rcases hnm with rfl | rfl | rfl | rfl
    · exact closeName_def hd
    all_goals exact closeName_str hd _

/-! ## for the renamed program of an accepted source -/

theorem eq_of_fst {α β : Type} : ∀ {o : List (α × β)}, (o.map (·.1)).Nodup → ∀ {e e' : α × β}, e ∈ o → e' ∈ o →
    e.1 = e'.1 → e = e'
  | [], _, _, _, h, _, _ => by cases h
  | x :: o, hn, e, e', he, he', h => by
    rw [List.map_cons] at hn
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp he with h1 | h1 <;> rcases List.mem_cons.mp he' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (h ▸ List.mem_map_of_mem h2) hx
    · subst h2; exact absurd (h.symm ▸ List.mem_map_of_mem h1) hx
    · exact eq_of_fst hn' h1 h2 h

theorem renN_trName {o : List (String × X × X)} {a : String} (ha : a ∈ o.map (·.1)) (hdot : '.' ∉ a.toList) :
    trName (renN (renDom o) a) = (if a = "m" then .str .anonymous "m" else .str (.str .anonymous "nanoProg") a) := by
  unfold renN renDom
  by_cases hm : a = "m"
  · subst hm; simp [trName_nodot hdot]
  · have : (List.filter (fun x => x != "m") (List.map (fun x => x.1) o)).contains a = true := by
      simp only [List.contains_iff_mem, List.mem_filter]; exact ⟨ha, by simp [hm]⟩
    rw [if_pos this, if_neg hm]; exact Gen.trName_ren hdot

theorem defNm_ren {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, DefNm (trName e.1) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  rw [renN_trName (List.mem_map_of_mem he0) (hdot e0 he0)]
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem inj_ren {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ a ∈ renameProg o, ∀ b ∈ renameProg o, trName a.1 = trName b.1 → a = b := by
  intro a ha b hb h
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  rw [renN_trName (List.mem_map_of_mem ha0) (hdot a0 ha0), renN_trName (List.mem_map_of_mem hb0) (hdot b0 hb0)] at h
  have e : a0.1 = b0.1 := by
    by_cases h1 : a0.1 = "m" <;> by_cases h2 : b0.1 = "m" <;> simp only [h1, h2, ite_true, ite_false] at h
    · rw [h1, h2]
    · injection h with h3; cases h3
    · injection h with h3; cases h3
    · injection h
  rw [eq_of_fst hnd ha0 hb0 e]

/-- **`ProgCk`'s first two conjuncts for every accepted program**: on the renamed program, every record name is a
`closeName` and the record names are distinct -/
theorem recNames_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) (kf : Nat) :
    (recNames (groupsOf kf (renameProg o))).all closeName = true ∧ (recNames (groupsOf kf (renameProg o))).Nodup := by
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  exact ⟨recNames_close (defNm_ren hdot), recNames_nodup (defNm_ren hdot) (inj_ren hnd hdot)⟩

end Bridge.Close
