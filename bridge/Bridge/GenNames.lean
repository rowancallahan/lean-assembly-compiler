/- Bridge.GenNames: position names are distinct by construction. Every aux name `auxEqs sig k d i Γ x` makes is
`kname d j` / `kbname d j tag` for a node index `j ∈ [i, i + size x)`, and the list of those names has no duplicates
(siblings occupy disjoint index ranges, a node's own index precedes its children's). -/
import Bridge.GenNorm
import Std.Data.String.ToNat

namespace Bridge.GenNorm
open ConLeche Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType

/-- an aux def's name (`d.k.<j>`, `d.kbt.<j>`, `d.kbe.<j>`) -/
def isAuxName : Name → Bool
  | .str (.str _ k) _ => k == "k" || k == "kbt" || k == "kbe"
  | _ => false

/-- an aux equation's def name (`<aux>.eq` ↦ `<aux>`) -/
def auxNameOf? : Name → Option Name
  | .str n "eq" => if isAuxName n then some n else none
  | _ => none

/-- `n` names the aux def(s) of node `j` of def `d` -/
def IsAt (d : Name) (j : Nat) (n : Name) : Prop := n = kname d j ∨ n = kbname d j true ∨ n = kbname d j false

theorem isAt_inj {d : Name} {j j' : Nat} {n : Name} (h : IsAt d j n) (h' : IsAt d j' n) : j = j' := by
  have key : toString j = toString j' → j = j' := fun e => Nat.repr_injective e
  unfold IsAt kname kbname at h h'
  rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;> simp at h' <;> first | exact h' | exact key h' | skip

/-- the aux names of a list of equations -/
def AN (l : List Thm) : List Name := l.filterMap fun t => auxNameOf? t.n

theorem AN_append (l1 l2 : List Thm) : AN (l1 ++ l2) = AN l1 ++ AN l2 := List.filterMap_append

theorem auxName_kname (d : Name) (i : Nat) : auxNameOf? ((kname d i).str "eq") = some (kname d i) := by
  simp [auxNameOf?, isAuxName, kname]
theorem auxName_kbname (d : Name) (i : Nat) (b : Bool) : auxNameOf? ((kbname d i b).str "eq") = some (kbname d i b) := by
  cases b <;> simp [auxNameOf?, isAuxName, kbname]

theorem AN_auxThm (n : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) (l : List Thm) :
    AN (auxThm n Ts S rhs :: l) = ((auxNameOf? (n.str "eq")).toList) ++ AN l := by
  simp only [AN, List.filterMap_cons, auxThm]; cases auxNameOf? (n.str "eq") <;> rfl
theorem AN_casesThm (n : Name) (Γ : List Sh) (a b S : Sh) (rhs : Expr) (l : List Thm) :
    AN (casesThm n Γ a b S rhs :: l) = ((auxNameOf? (n.str "eq")).toList) ++ AN l := by
  simp only [AN, List.filterMap_cons, casesThm]; cases auxNameOf? (n.str "eq") <;> rfl
theorem shN_ne_eq : ∀ s : Sh, shN s ≠ "eq"
  | .uw | .nt | .ls | .bf => by decide
  | .p a b => by
    intro h
    have := congrArg String.toList h
    simp [shN] at this

theorem auxName_str {n : Name} {s : String} (h : s ≠ "eq") : auxNameOf? (.str n s) = none := by
  unfold auxNameOf?; split
  · rename_i heq; cases heq; exact absurd rfl h
  · rfl

theorem AN_iteThms (s : Sh) : AN (iteThms s) = [] := by
  simp [AN, iteThms, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, auxName_str (shN_ne_eq s)]

/-- the names in a list lie at nodes of `[a, b)` -/
def InRange (d : Name) (a b : Nat) (L : List Name) : Prop := ∀ n ∈ L, ∃ j, a ≤ j ∧ j < b ∧ IsAt d j n

theorem InRange.mono {d a b a' b' L} (h : InRange d a b L) (ha : a' ≤ a) (hb : b ≤ b') : InRange d a' b' L :=
  fun n hn => let ⟨j, h1, h2, h3⟩ := h n hn; ⟨j, by omega, by omega, h3⟩

theorem nodup_app {d a b a' b' L L'} (h : L.Nodup ∧ InRange d a b L) (h' : L'.Nodup ∧ InRange d a' b' L')
    (hab : b ≤ a') : (L ++ L').Nodup := by
  refine List.nodup_append.2 ⟨h.1, h'.1, fun x hx y hy hxy => ?_⟩
  subst hxy
  obtain ⟨j, -, hj, h1⟩ := h.2 x hx
  obtain ⟨j', hj', -, h2⟩ := h'.2 x hy
  have := isAt_inj h1 h2; omega

theorem inRange_app {d a b a' b' L L'} (h : InRange d a b L) (h' : InRange d a' b' L') {lo hi : Nat}
    (h1 : lo ≤ a) (h2 : b ≤ hi) (h3 : lo ≤ a') (h4 : b' ≤ hi) : InRange d lo hi (L ++ L') := by
  intro n hn
  rcases List.mem_append.1 hn with hn | hn
  · exact (h.mono h1 h2) n hn
  · exact (h'.mono h3 h4) n hn

theorem isAt_kname (d : Name) (j : Nat) : IsAt d j (kname d j) := .inl rfl
theorem isAt_kbname (d : Name) (j : Nat) (b : Bool) : IsAt d j (kbname d j b) := by
  cases b
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

/-- `L` has no duplicates and lies at nodes of `[a, b)` -/
def Spec (d : Name) (a b : Nat) (L : List Name) : Prop := L.Nodup ∧ InRange d a b L

theorem Spec.mono {d a b a' b' L} (h : Spec d a b L) (ha : a' ≤ a) (hb : b ≤ b') : Spec d a' b' L :=
  ⟨h.1, h.2.mono ha hb⟩

theorem Spec.nil (d : Name) (a b : Nat) : Spec d a b [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Spec.one {d : Name} {j : Nat} {n : Name} (h : IsAt d j n) : Spec d j (j + 1) [n] :=
  ⟨by simp, fun m hm => by simp at hm; subst hm; exact ⟨j, by omega, by omega, h⟩⟩

theorem Spec.perm {d a b L L'} (h : Spec d a b L) (hp : L.Perm L') : Spec d a b L' :=
  ⟨hp.nodup_iff.1 h.1, fun n hn => h.2 n (hp.mem_iff.2 hn)⟩

theorem Spec.app {d a1 b1 a2 b2 L1 L2} (h1 : Spec d a1 b1 L1) (h2 : Spec d a2 b2 L2) (hd : b1 ≤ a2 ∨ b2 ≤ a1)
    {lo hi : Nat} (hlo : lo ≤ a1 ∧ lo ≤ a2) (hhi : b1 ≤ hi ∧ b2 ≤ hi) : Spec d lo hi (L1 ++ L2) := by
  refine ⟨List.nodup_append.2 ⟨h1.1, h2.1, fun x hx y hy hxy => ?_⟩, inRange_app h1.2 h2.2 hlo.1 hhi.1 hlo.2 hhi.2⟩
  subst hxy
  obtain ⟨j, hj1, hj2, e1⟩ := h1.2 x hx
  obtain ⟨j', hj1', hj2', e2⟩ := h2.2 x hy
  have := isAt_inj e1 e2; omega

/-- **distinct by construction**: the aux names of `auxEqs … d i Γ x` have no duplicates and lie at nodes of
`[i, i + size x)` -/
theorem auxNames_spec (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), (AN (auxEqs sig k d i Γ x)).Nodup ∧
      InRange d i (i + size x) (AN (auxEqs sig k d i Γ x)) := by
  intro i Γ x
  show Spec d i (i + size x) _
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    simp only [auxEqs]
    split
    · rename_i sv hv
      split
      · rename_i sb hb
        rw [AN_append, AN_auxThm, auxName_kname]
        have h1 := Spec.app ihv (ihb sv) (by omega) (lo := i + 1 + size t) (hi := i + size (.lt nd t v b))
          (by omega) (by simp [size] <;> omega)
        have h2 := Spec.app (Spec.one (isAt_kname d i)) h1 (by omega) (lo := i) (hi := i + size (.lt nd t v b))
          (by omega) (by simp [size] <;> omega)
        exact h2.perm (by simp only [Option.toList_some, List.singleton_append]; exact List.perm_middle.symm)
      · simp only [AN_append, AN, List.filterMap_nil, List.append_nil]
        exact ihv.mono (by omega) (by simp [size] <;> omega)
    · simp only [AN_append, AN, List.filterMap_nil, List.append_nil]
      exact ihv.mono (by omega) (by simp [size] <;> omega)
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    simp only [auxEqs]
    split
    · rename_i l r hv
      split
      · rename_i sb hb
        rw [AN_append, AN_casesThm, auxName_kname]
        have h1 := Spec.app ihv (ihb l r) (by simp [casesBodyPos, size] <;> omega)
          (lo := i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo))
          (hi := i + size (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body))))
          (by simp [casesBodyPos, size] <;> omega) (by simp [casesBodyPos, size] <;> omega)
        have h2 := Spec.app (Spec.one (isAt_kname d i)) h1 (by simp [size] <;> omega) (lo := i)
          (hi := i + size (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body))))
          (by omega) (by simp [size] <;> omega)
        exact h2.perm (by simp only [Option.toList_some, List.singleton_append]; exact List.perm_middle.symm)
      · simp only [AN, List.filterMap_nil, List.append_nil]
        exact ihv.mono (by omega) (by simp [size] <;> omega)
    · simp only [AN, List.filterMap_nil, List.append_nil]
      exact ihv.mono (by omega) (by simp [size] <;> omega)
  | case3 i Γ ls T c dd t f ihc iht ihf =>
    simp only [auxEqs]
    split
    · rename_i s hs
      rw [AN_append, AN_auxThm, auxName_kbname, AN_auxThm, auxName_kbname, AN_append, AN_append,
        AN_iteThms]
      have hc := ihc.mono (a' := i + 1) (b' := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd))
        (by simp [size] <;> omega) (by simp [size] <;> omega)
      have htf := Spec.app iht ihf (by simp [size] <;> omega) (lo := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd))
        (hi := i + size (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f)) (by simp [size] <;> omega)
        (by simp [size] <;> omega)
      have hall := Spec.app hc htf (by omega) (lo := i + 1)
        (hi := i + size (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f)) (by simp [size] <;> omega)
        (by simp [size] <;> omega)
      have hkb : Spec d i (i + 1) [kbname d i true, kbname d i false] := by
        refine ⟨?_, fun n hn => ?_⟩
        · simp [kbname]
        · simp at hn; rcases hn with rfl | rfl
          · exact ⟨i, by omega, by omega, isAt_kbname d i true⟩
          · exact ⟨i, by omega, by omega, isAt_kbname d i false⟩
      have h2 := Spec.app hkb hall (by omega) (lo := i)
        (hi := i + size (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f)) (by omega) (by simp [size] <;> omega)
      exact h2.perm (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; omega)
    · simp only [AN, List.filterMap_nil, List.append_nil]
      exact ihc.mono (by simp [size] <;> omega) (by simp [size] <;> omega)
  | case4 i Γ f a _ _ ihf iha =>
    rw [auxEqs.eq_4 _ _ _ _ _ f a (by assumption) (by assumption)]
    rw [AN_append]
    exact Spec.app ihf iha (by omega) (by omega) (by simp [size] <;> omega)
  | case5 x i Γ h1 h2 h3 h4 =>
    rw [auxEqs.eq_5 _ _ _ _ _ _ h1 h2 h3 h4]
    exact Spec.nil d _ _

theorem splitDots_nodot : ∀ (acc cs : List Char), '.' ∉ cs → splitDots acc cs = [String.ofList (acc.reverse ++ cs)]
  | acc, [], _ => by simp [splitDots]
  | acc, c :: cs, h => by
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    rw [show splitDots acc (c :: cs) = splitDots (c :: acc) cs from splitDots.eq_3 acc c cs (fun e => hc e)]
    rw [splitDots_nodot (c :: acc) cs hcs]; simp

/-- a dot-free name is one component -/
theorem trName_nodot {s : String} (h : '.' ∉ s.toList) : trName s = .str .anonymous s := by
  unfold trName; rw [splitDots_nodot [] _ h]; simp [trComp, rootStr]

theorem auxName_one (s : String) : auxNameOf? ((Name.str .anonymous s).str "eq") = none := by
  simp [auxNameOf?, isAuxName]

/-- per def: the aux names are distinct and at that def -/
theorem auxName_notAux {d : Name} (h : isAuxName d = false) : auxNameOf? (d.str "eq") = none := by
  simp [auxNameOf?, h]

/-- per def (any def name that is not aux-shaped): the aux names are distinct and at that def -/
theorem defNames_spec' (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hA : isAuxName (trName e.1) = false) :
    (AN (defEqs sig k e)).Nodup ∧ ∀ m ∈ AN (defEqs sig k e), ∃ j, IsAt (trName e.1) j m := by
  obtain ⟨n, ty, val⟩ := e
  suffices Spec (trName n) 0 (size val + size val + 1000000000) (AN (defEqs sig k (n, ty, val))) ∨
      ∃ a b, Spec (trName n) a b (AN (defEqs sig k (n, ty, val))) by
    rcases this with h | ⟨a, b, h⟩
    · exact ⟨h.1, fun m hm => let ⟨j, _, _, hj⟩ := h.2 m hm; ⟨j, hj⟩⟩
    · exact ⟨h.1, fun m hm => let ⟨j, _, _, hj⟩ := h.2 m hm; ⟨j, hj⟩⟩
  right
  unfold defEqs
  dsimp only
  split
  · exact ⟨0, 0, Spec.nil _ _ _⟩
  · split
    · exact ⟨0, 0, Spec.nil _ _ _⟩
    · rename_i ps res hsig b hb
      split
      · rename_i ls M fi z T s
        split
        · refine ⟨2 + size (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)),
            1 + size (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) + 1 + size T + size s, ?_⟩
          simp only [AN, List.filterMap_append, List.filterMap_cons, auxName_str (show "zero" ≠ "eq" by decide),
            auxName_str (show "succ" ≠ "eq" by decide), List.filterMap_nil, List.nil_append]
          exact Spec.app (auxNames_spec sig k _ _ _ _) (auxNames_spec sig k _ _ _ _) (by simp [size] <;> omega)
            (by simp [size] <;> omega) (by simp [size] <;> omega)
        · exact ⟨0, 0, Spec.nil _ _ _⟩
      · refine ⟨0, 0 + size b, ?_⟩
        simp only [AN, List.filterMap_cons, auxName_notAux hA]
        exact auxNames_spec sig k _ _ _ _

theorem isAt_def {d d' : Name} {j j' : Nat} {n : Name} (h : IsAt d j n) (h' : IsAt d' j' n) : d = d' := by
  unfold IsAt kname kbname at h h'
  rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;> simp at h' <;> first | exact h'.1 | exact h'.1.symm | skip

theorem nodup_flatMap' {α β : Type} {f : α → List β} : ∀ {l : List α}, (∀ x ∈ l, (f x).Nodup) →
    l.Pairwise (fun a b => ∀ m, m ∈ f a → m ∉ f b) → (l.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h1, h2 => by
    rw [List.flatMap_cons]
    refine List.nodup_append.2 ⟨h1 a (by simp), nodup_flatMap' (fun x hx => h1 x (by simp [hx])) (List.pairwise_cons.1 h2).2,
      fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
    exact (List.pairwise_cons.1 h2).1 b hb x hx hxb

/-- **the program's aux names are pairwise distinct**, for distinct def names that `trName` keeps apart and that are
not aux-shaped -/
theorem allNames_nodup' (k : Nat) (o : List (String × X × X)) (hnd : (o.map (·.1)).Nodup)
    (hinj : ∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a.1 = b.1)
    (hA : ∀ e ∈ o, isAuxName (trName e.1) = false) : (AN (allEqs k o)).Nodup := by
  unfold allEqs AN
  rw [List.filterMap_flatMap]
  refine nodup_flatMap' (fun e he => (defNames_spec' _ k e (hA e he)).1) ?_
  have hp : o.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.1 hnd
  refine hp.imp_of_mem fun {a b} ha hb hab => ?_
  intro m hm1 hm2
  obtain ⟨j, h1⟩ := (defNames_spec' _ k a (hA a ha)).2 m hm1
  obtain ⟨j', h2⟩ := (defNames_spec' _ k b (hA b hb)).2 m hm2
  exact hab (hinj a ha b hb (isAt_def h1 h2))

theorem isAux_one (s : String) : isAuxName (.str .anonymous s) = false := by simp [isAuxName]

theorem defNames_spec (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hn : '.' ∉ e.1.toList) : (AN (defEqs sig k e)).Nodup ∧ ∀ m ∈ AN (defEqs sig k e), ∃ j, IsAt (trName e.1) j m :=
  defNames_spec' sig k e (by rw [trName_nodot hn]; exact isAux_one _)

/-- the dot-free special case -/
theorem allNames_nodup (k : Nat) (o : List (String × X × X)) (hnd : (o.map (·.1)).Nodup)
    (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) : (AN (allEqs k o)).Nodup :=
  allNames_nodup' k o hnd (fun a ha b hb e => by
      rw [trName_nodot (hdot a ha), trName_nodot (hdot b hb)] at e; simpa using e)
    (fun e he => by rw [trName_nodot (hdot e he)]; exact isAux_one _)

/-- a key-unique association list returns a member's value -/
theorem lookup_of_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, (l.map Prod.fst).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: l, a, b, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp [List.lookup]
    · have ha : a ≠ a' := fun e => hn.1 (e ▸ List.mem_map.2 ⟨(a, b), h, rfl⟩)
      simp only [List.lookup]
      rw [show (a == a') = false from beq_false_of_ne ha]
      exact lookup_of_nodup hn.2 h

/-- a lookup past a prefix that lacks the key -/
theorem lookup_append_none {α β : Type} [BEq α] {l1 l2 : List (α × β)} {a : α} (h : l1.lookup a = none) :
    (l1 ++ l2).lookup a = l2.lookup a := by
  induction l1 with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a', b'⟩ := p
    cases hb : (a == a') with
    | true => simp [List.lookup, hb] at h
    | false =>
      have e : ((a', b') :: (l ++ l2)).lookup a = (l ++ l2).lookup a := by simp [List.lookup, hb]
      have h' : l.lookup a = none := by simpa [List.lookup, hb] using h
      rw [List.cons_append, e]; exact ih h'

end Bridge.GenNorm
