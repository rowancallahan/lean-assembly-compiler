/- Bridge.Close.RecNodup (PROGCK-ALT-B): the records' names are distinct (`ProgCk`'s `Nodup (recNames R)`), for a
program whose def names are renamed (`m`, or `nanoProg.<a>`) and distinct. By `recNames_dedup_nodup` it suffices that
each group's names are distinct and that two records sharing a name have the same group. Names carry their origin:
aux names are `d.k.<j>` / `d.kbt.<j>` / `d.kbe.<j>` (`IsAt`, position-injective, `GenNames.auxNames_spec`), their
equations `….eq`, a def `d`, `d.eq`, `d.zero`, `d.succ`, and the `ite` records `ite_lt.<shN s>`, … (`shN_inj`). -/
import Bridge.Close.Prefix
import Bridge.Close.ShNInj
import Bridge.GenNames

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## name shapes -/

theorem repr_ne {j : Nat} {s : String} (h : s.toNat? = none) : toString j ≠ s := by
  intro e
  have := Nat.toNat?_repr j
  rw [show Nat.repr j = toString j from rfl, e, h] at this
  cases this

/-- a renamed def name -/
def DefNm (n : Name) : Prop := n = .str .anonymous "m" ∨ ∃ a, n = .str (.str .anonymous "nanoProg") a

theorem isAt_form {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) :
    ∃ X, k = .str (.str d X) (toString j) ∧ (X = "k" ∨ X = "kbt" ∨ X = "kbe") := by
  rcases h with rfl | rfl | rfl
  · exact ⟨"k", rfl, .inl rfl⟩
  · exact ⟨"kbt", rfl, .inr (.inl rfl)⟩
  · exact ⟨"kbe", rfl, .inr (.inr rfl)⟩

theorem isAt_ne_str {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) {s : String} (hs : s.toNat? = none) (m : Name) :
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

end Bridge.Close
