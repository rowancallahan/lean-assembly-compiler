/- Nano/SelfHost/Bridge/EraseTree: the eraser's check on trees.  `era`: a node without its names and frees.  `Ok`: what the walk in the ownership stage checks at
each node, `Rg`: what the ownership check has to add (arity and range of the new slots).  `ok_er`: if the old def is typed, these give the relation `Er`. -/
import Nano.SelfHost.Bridge.EraseSem
import Nano.SelfHost.Bridge.MainOk
namespace NanoMain
open ParSpec Templates

/-- a `free`? -/
def isF : Nd → Bool
  | .prim p _ => p == 10
  | _ => false

/-- the ownership stage names a CONTINUE's next state, and a value that is itself a pair of one, as a pair of one: `v`, the value, with the erased form `o`, stands for the field -/
def un1 : Nd → Nd → Nd
  | .pair [_], .pair [o] => o
  | _, o => o
theorem un1_np {v o : Nd} (h : ∀ x, v ≠ .pair [x]) : un1 v o = o := by
  unfold un1; split
  · rename_i x _; exact absurd rfl (h x)
  · rfl
theorem one_or (v : Nd) : (∃ x, v = .pair [x]) ∨ ∀ x, v ≠ .pair [x] := by
  by_cases h : ∃ x, v = .pair [x]
  · exact .inl h
  · exact .inr fun x e => h ⟨x, e⟩

mutual
/-- the node without its names (slots from `b` on; `ρ` = what they stand for) and its frees -/
def era (b : Nat) : Nd → (Nat → Nd) → Nd
  | .const v, _ => .const v
  | .loc s w, ρ => if s < b then .loc s w else ρ s
  | .bin op x y, ρ => .bin op (era b x ρ) (era b y ρ)
  | .ite c x y t e, ρ => .ite c (era b x ρ) (era b y ρ) (era b t ρ) (era b e ρ)
  | .letE s w v bd, ρ =>
    if s < b then .letE s w (era b v ρ) (era b bd ρ) else if isF v then era b bd ρ else era b bd fun k => if k = s then un1 v (era b v ρ) else ρ k
  | .pair cs, ρ => .pair (eraL b cs ρ)
  | .call i as, ρ => .call i (eraL b as ρ)
  | .prim p as, ρ => .prim p (eraL b as ρ)
  | .loop z s, ρ => .loop (era b z ρ) (era b s ρ)
  | .cont e, ρ => .cont (era b e ρ)
def eraL (b : Nat) : List Nd → (Nat → Nd) → List Nd
  | [], _ => []
  | x :: l, ρ => era b x ρ :: eraL b l ρ
end

mutual
/-- the first place (the node begins at word `y`) where slot `q` is read, outside of every `if`, every `let` of an old slot and every `free`; 0: none -/
def fst (q b : Nat) : Nd → Nat → Nat
  | .const _, _ => 0
  | .loc s _, y => if s = q then y else 0
  | .bin _ x z, y => if fst q b x (y + 2) = 0 then fst q b z (y + 2 + x.ser.length) else fst q b x (y + 2)
  | .ite .., _ => 0
  | .letE s _ v bd, y =>
    if s < b then 0 else if isF v then fst q b bd (y + 3 + v.ser.length) else
    if fst q b v (y + 3) = 0 then fst q b bd (y + 3 + v.ser.length) else fst q b v (y + 3)
  | .pair cs, y => fstL q b cs (y + 2)
  | .call _ as, y => fstL q b as (y + 3)
  | .prim _ as, y => fstL q b as (y + 2)
  | .loop z s, y => if fst q b z (y + 1) = 0 then fst q b s (y + 1 + z.ser.length) else fst q b z (y + 1)
  | .cont e, y => fst q b e (y + 1)
def fstL (q b : Nat) : List Nd → Nat → Nat
  | [], _ => 0
  | x :: l, y => if fst q b x y = 0 then fstL q b l (y + x.ser.length) else fst q b x y
end

/-- names in scope: slot, number of words, the one place where it may be read -/
abbrev Sc := List (Nat × Nat × Nat)
def Dj (γ : Sc) (s w : Nat) : Prop := ∀ x ∈ γ, x.1 + x.2.1 ≤ s ∨ s + w ≤ x.1

mutual
/-- what the walk checks; `c = false`: inside of a named value -/
def Ok (b : Nat) : Nd → Sc → Bool → Nat → Prop
  | .const _, _, _, _ => True
  | .loc s w, γ, _, y => b ≤ s → (s, w, y) ∈ γ
  | .bin _ x z, γ, c, y => Ok b x γ c (y + 2) ∧ Ok b z γ c (y + 2 + x.ser.length)
  | .ite _ x z t e, γ, c, y => Ok b x γ c (y + 2) ∧ Ok b z γ c (y + 2 + x.ser.length) ∧ Ok b t γ c (y + 2 + x.ser.length + z.ser.length) ∧
      Ok b e γ c (y + 2 + x.ser.length + z.ser.length + t.ser.length)
  | .letE s w v bd, γ, c, y =>
    if s < b then Ok b v γ c (y + 3) ∧ Ok b bd γ c (y + 3 + v.ser.length)
    else Dj γ s w ∧ if isF v then w = 1 ∧ (∃ q, v = .prim 10 [.loc q 1]) ∧ Ok b bd γ c (y + 3 + v.ser.length)
    else 0 < w ∧ fst s b bd (y + 3 + v.ser.length) ≠ 0 ∧ Ok b v γ false (y + 3) ∧
      Ok b bd ((s, w, fst s b bd (y + 3 + v.ser.length)) :: γ) c (y + 3 + v.ser.length)
  | .pair cs, γ, c, y => OkEL b cs γ c (y + 2)
  | .call _ as, γ, c, y => OkEL b as γ c (y + 3)
  | .prim _ as, γ, c, y => OkEL b as γ c (y + 2)
  | .loop z s, γ, c, y => Ok b z γ c (y + 1) ∧ Ok b s γ c (y + 1 + z.ser.length)
  | .cont e, γ, c, y => c = true ∧ Ok b e γ c (y + 1)
def OkEL (b : Nat) : List Nd → Sc → Bool → Nat → Prop
  | [], _, _, _ => True
  | x :: l, γ, c, y => Ok b x γ c y ∧ OkEL b l γ c (y + x.ser.length)
end

mutual
/-- how many words a node gives; `I` = which defs are identities: a call of one gives its argument, as in OwnSpec -/
def ar (D : List Sig) (I : List Bool) : Nd → Nat
  | .const _ => 1
  | .loc _ w => w
  | .bin .. => 1
  | .ite _ _ _ t e => max (ar D I t) (ar D I e)
  | .letE _ _ _ bd => ar D I bd
  | .pair cs => arL D I cs
  | .call i as => if as.length == 1 && I.getD i false then arL D I as else match D[i]? with | some sg => sg.2.length | none => 0
  | .prim .. => 1
  | .loop z _ => ar D I z
  | .cont _ => 0
def arL (D : List Sig) (I : List Bool) : List Nd → Nat
  | [] => 0
  | x :: l => ar D I x + arL D I l
end

mutual
/-- no loop inside, the new slots lie below `n`, and a named value gives as many words as its name says -/
def Rg (D : List Sig) (I : List Bool) (b n : Nat) : Nd → Prop
  | .const _ => True
  | .loc _ _ => True
  | .bin _ x z => Rg D I b n x ∧ Rg D I b n z
  | .ite _ x z t e => Rg D I b n x ∧ Rg D I b n z ∧ Rg D I b n t ∧ Rg D I b n e
  | .letE s w v bd => (b ≤ s → s + w ≤ n ∧ if isF v then ∀ q, v = .prim 10 [.loc q 1] → q + 1 ≤ n else ar D I v = w) ∧ Rg D I b n v ∧ Rg D I b n bd
  | .pair cs => RgL D I b n cs
  | .call _ as => RgL D I b n as
  | .prim _ as => RgL D I b n as
  | .loop _ _ => False
  | .cont e => Rg D I b n e
def RgL (D : List Sig) (I : List Bool) (b n : Nat) : List Nd → Prop
  | [] => True
  | x :: l => Rg D I b n x ∧ RgL D I b n l
end

/-- the same for a def's body, which may be a loop -/
def RgB (D : List Sig) (I : List Bool) (b n : Nat) : Nd → Prop
  | .loop z s => Rg D I b n z ∧ Rg D I b n s
  | e => Rg D I b n e
theorem rgB_of {D : List Sig} {I : List Bool} {b n : Nat} {e : Nd} (h : Rg D I b n e) : RgB D I b n e := by
  cases e <;> first | exact h | exact h.elim

mutual
/-- no CONTINUE at an end of the node -/
def NC : Nd → Prop
  | .ite _ _ _ t e => NC t ∧ NC e
  | .letE _ _ _ bd => NC bd
  | .pair cs => NCL cs
  | .cont _ => False
  | _ => True
def NCL : List Nd → Prop
  | [] => True
  | c :: cs => NC c ∧ NCL cs
end
theorem nc_un1 {v o : Nd} (h : NC o) : NC (un1 v o) := by
  unfold un1; split
  · simp only [NC, NCL] at h; exact h.1
  · exact h

theorem nc_ty {D : List Sig} : ∀ {Γ S o ks}, TyN D Γ S o ks → NC o → TyN D Γ none o ks
  | _, _, _, _, .const, _ => .const
  | _, _, _, _, .loc h, _ => .loc h
  | _, _, _, _, .bin h a b, _ => .bin h a b
  | _, _, _, _, .ite h a b t e, hn => .ite h a b (nc_ty t hn.1) (nc_ty e hn.2)
  | _, _, _, _, .letE h1 h2 h3 h4 h5, hn => .letE h1 h2 h3 h4 (nc_ty h5 hn)
  | _, _, _, _, .pair h, _ => .pair h
  | _, _, _, _, .call h1 h2, _ => .call h1 h2
  | _, _, _, _, .prim h1 h2 h3, _ => .prim h1 h2 h3
  | _, _, _, _, .cont _, hn => hn.elim

/-- the defs that count as identities give as many words as they take -/
def IdOK (D : List Sig) (I : List Bool) : Prop := ∀ (i : Nat) ps rs, I.getD i false = true → D[i]? = some (ps, rs) → ps.length = rs.length
mutual
theorem ar_ty {D : List Sig} {I : List Bool} (hI : IdOK D I) : ∀ {Γ o ks}, TyN D Γ none o ks → ar D I o = ks.length
  | _, _, _, .const => rfl
  | _, _, _, .loc h => by
    have := congrArg List.length h.2; have h1 := h.1
    simp at this; simp only [ar]; omega
  | _, _, _, .bin .. => rfl
  | _, _, _, .ite _ _ _ t e => by simp only [ar, ar_ty hI t, ar_ty hI e, Nat.max_self]
  | _, _, _, .letE _ _ _ _ h => by simp only [ar]; exact ar_ty hI h
  | _, _, _, .pair h => by simp only [ar]; exact arL_ty hI h
  | _, _, _, .call hl h => by
    simp only [ar]; split
    · rename_i hc; simp only [Bool.and_eq_true] at hc; rw [arL_ty hI hl]; exact hI _ _ _ hc.2 h
    · simp only [h]
  | _, _, _, .prim _ h _ => by simp only [ar]; rcases kinds_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases h; rfl)
theorem arL_ty {D : List Sig} {I : List Bool} (hI : IdOK D I) : ∀ {Γ l ks}, TyL D Γ l ks → arL D I l = ks.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons h1 h2 _ => by simp only [arL, List.length_append, ar_ty hI h1, arL_ty hI h2]
end

theorem ar_un1 {D : List Sig} {I : List Bool} (v : Nd) {o : Nd} : ar D I (un1 v o) = ar D I o := by
  unfold un1; split
  · simp only [ar, arL, Nat.add_zero]
  · rfl
theorem eraL_length {b : Nat} {ρ : Nat → Nd} : ∀ l : List Nd, (eraL b l ρ).length = l.length
  | [] => rfl
  | _ :: l => by simp only [eraL, List.length_cons, eraL_length l]
theorem era_un1 {b : Nat} {ρ : Nat → Nd} {x : Nd} : un1 (.pair [x]) (era b (.pair [x]) ρ) = era b x ρ := by simp only [era, eraL, un1]

/-- the names in scope stand for values without CONTINUE, of the arity that the name says -/
def Sco (D : List Sig) (I : List Bool) (b : Nat) (γ : Sc) (ρ : Nat → Nd) : Prop := ∀ x ∈ γ, b ≤ x.1 ∧ 0 < x.2.1 ∧ NC (ρ x.1) ∧ ar D I (ρ x.1) = x.2.1

theorem Sco.up {D : List Sig} {I : List Bool} {b : Nat} {γ : Sc} {ρ : Nat → Nd} (h : Sco D I b γ ρ) {s w u : Nat} {o : Nd} (hb : b ≤ s) (hw : 0 < w) (hd : Dj γ s w) (h1 : NC o)
    (h2 : ar D I o = w) : Sco D I b ((s, w, u) :: γ) (fun k => if k = s then o else ρ k) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · simp only [ite_true]; exact ⟨hb, hw, h1, h2⟩
  · have := h x hx; have hd := hd x hx
    have : x.1 ≠ s := by omega
    simp only [this, ite_false]; exact h x hx

mutual
/-- a named value stands for a node without CONTINUE at an end -/
theorem nc_era {D : List Sig} {I : List Bool} {b n : Nat} : ∀ (e : Nd) {γ : Sc} {y : Nat} {ρ : Nat → Nd}, Ok b e γ false y → Rg D I b n e → Sco D I b γ ρ → NC (era b e ρ) ∧ ar D I (era b e ρ) = ar D I e
  | .const _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | .loc s w, γ, y, ρ, h, _, hs => by
    simp only [era]; split
    · exact ⟨trivial, rfl⟩
    · have := hs _ (h (by omega)); exact ⟨this.2.2.1, this.2.2.2⟩
  | .bin .., _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | .ite _ _ _ t e, _, _, _, h, r, hs => by
    simp only [Ok] at h; simp only [Rg] at r
    have a := nc_era t h.2.2.1 r.2.2.1 hs; have c := nc_era e h.2.2.2 r.2.2.2 hs
    exact ⟨⟨a.1, c.1⟩, by simp only [era, ar, a.2, c.2]⟩
  | .letE s w v bd, _, _, _, h, r, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era]
    split
    · rename_i hb; rw [ite_eq_left hb] at h; exact nc_era bd h.2 r.2.2 hs
    · rename_i hb; rw [ite_eq_right hb] at h
      obtain ⟨hd, h⟩ := h
      split
      · rename_i hf; rw [ite_eq_left hf] at h; exact nc_era bd h.2.2 r.2.2 hs
      · rename_i hf; rw [ite_eq_right hf] at h
        have r1 := (r.1 (by omega)).2; rw [ite_eq_right hf] at r1
        have a := nc_era v h.2.2.1 r.2.1 hs
        exact nc_era bd h.2.2.2 r.2.2 (hs.up (by omega) h.1 hd (nc_un1 a.1) ((ar_un1 v).trans (a.2.trans r1)))
  | .pair cs, _, _, _, h, r, hs => by
    simp only [Ok] at h; simp only [Rg] at r
    have a := ncL_era cs h r hs; exact ⟨a.2, by simp only [era, ar]; exact a.1⟩
  | .call i as, _, _, _, h, r, hs => by
    simp only [Ok] at h; simp only [Rg] at r
    exact ⟨trivial, by simp only [era, ar, eraL_length, (ncL_era as h r hs).1]⟩
  | .prim .., _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | .loop .., _, _, _, _, r, _ => r.elim
  | .cont _, _, _, _, h, _, _ => by simp only [Ok] at h; exact absurd h.1 (by decide)
theorem ncL_era {D : List Sig} {I : List Bool} {b n : Nat} : ∀ (l : List Nd) {γ : Sc} {y : Nat} {ρ : Nat → Nd}, OkEL b l γ false y → RgL D I b n l → Sco D I b γ ρ →
    arL D I (eraL b l ρ) = arL D I l ∧ NCL (eraL b l ρ)
  | [], _, _, _, _, _, _ => ⟨rfl, trivial⟩
  | x :: l, _, _, _, h, r, hs => by
    simp only [OkEL] at h; simp only [RgL] at r
    have a := nc_era x h.1 r.1 hs; have c := ncL_era l h.2 r.2 hs
    exact ⟨by simp only [eraL, arL, a.2, c.1], a.1, c.2⟩
end

/-! ## the place that `fst` finds makes the value one that is computed in any case -/
theorem dem_rd {v o : Nd} (h : Dem v o) : ∀ k, Templates.rd v k → Templates.rd o k := by
  have mem : ∀ {l : List Nd} {c : Nd}, c ∈ l → ∀ k, Templates.rd c k → rdL l k := by
    intro l; induction l with
    | nil => intro c h; cases h
    | cons x l ih => intro c hc k hk; simp only [rdL]; rcases List.mem_cons.1 hc with rfl | hc; exact .inl hk; exact .inr (ih hc k hk)
  induction h with
  | self => exact fun _ h => h
  | binL _ ih => exact fun k h => by simp only [Templates.rd]; exact .inl (ih k h)
  | binR _ ih => exact fun k h => by simp only [Templates.rd]; exact .inr (ih k h)
  | iteL _ ih => exact fun k h => by simp only [Templates.rd]; exact .inl (.inl (ih k h))
  | iteR _ ih => exact fun k h => by simp only [Templates.rd]; exact .inl (.inr (ih k h))
  | letV _ ih => exact fun k h => by simp only [Templates.rd]; exact .inl (ih k h)
  | letB _ hr ih => exact fun k h => by simp only [Templates.rd]; exact .inr ⟨ih k h, hr k h⟩
  | pair hc _ ih => exact fun k h => by simp only [Templates.rd]; exact mem hc k (ih k h)
  | call hc _ ih => exact fun k h => by simp only [Templates.rd]; exact mem hc k (ih k h)
  | prim hc _ ih => exact fun k h => by simp only [Templates.rd]; exact mem hc k (ih k h)
  | cont _ ih => exact fun k h => by simp only [Templates.rd]; exact ih k h
theorem dem_trans {u v o : Nd} (h1 : Dem u v) (h2 : Dem v o) : Dem u o := by
  induction h2 with
  | self => exact h1
  | binL _ ih => exact .binL ih
  | binR _ ih => exact .binR ih
  | iteL _ ih => exact .iteL ih
  | iteR _ ih => exact .iteR ih
  | letV _ ih => exact .letV ih
  | letB h hr ih => exact .letB ih fun k hk => hr k (dem_rd h1 k hk)
  | pair hc _ ih => exact .pair hc ih
  | call hc _ ih => exact .call hc ih
  | prim hc _ ih => exact .prim hc ih
  | cont _ ih => exact .cont ih

mutual
theorem fst_dem {D : List Sig} {b : Nat} : ∀ (e : Nd) {γ : Sc} {c : Bool} {y y' r w u : Nat} {ρ : Nat → Nd} {Γ S ks}, Ok b e γ c y → TyN D Γ S (era b e ρ) ks →
    (r, w, u) ∈ γ → 0 < w → b ≤ r → fst r b e y' ≠ 0 → Dem (ρ r) (era b e ρ) ∧ ∃ S' ks', TyN D Γ S' (ρ r) ks'
  | .const _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf => (hf rfl).elim
  | .loc s w0, _, _, _, _, r, _, _, ρ, _, _, _, _, ht, _, _, hb, hf => by
    simp only [fst] at hf
    by_cases h : s = r
    · subst h; simp only [era] at ht ⊢; rw [ite_eq_right (by omega)] at ht ⊢; exact ⟨.self, _, _, ht⟩
    · rw [ite_eq_right h] at hf; exact (hf rfl).elim
  | .bin op x z, _, _, _, _, r, _, _, ρ, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [era] at ht ⊢; simp only [fst] at hf
    cases ht with
    | bin _ t1 t2 =>
      split at hf
      · have a := fst_dem z h.2 t2 hm hw hb hf; exact ⟨.binR a.1, a.2⟩
      · have a := fst_dem x h.1 t1 hm hw hb hf; exact ⟨.binL a.1, a.2⟩
  | .ite .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf => (hf rfl).elim
  | .letE s w0 v bd, γ, c, y, y', r, w, u, ρ, Γ, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [era] at ht ⊢; simp only [fst] at hf
    by_cases hs : s < b
    · rw [ite_eq_left hs] at hf; exact (hf rfl).elim
    · rw [ite_eq_right hs] at h hf ht ⊢
      obtain ⟨hd, h⟩ := h
      by_cases hF : isF v = true
      · rw [ite_eq_left hF] at h hf ht ⊢; exact fst_dem bd h.2.2 ht hm hw hb hf
      · rw [ite_eq_right hF] at h hf ht ⊢
        have hne : r ≠ s := by have := hd _ hm; simp only at this; omega
        split at hf
        · have a := fst_dem bd h.2.2.2 ht (List.mem_cons_of_mem _ hm) hw hb hf
          simpa only [hne, ite_false] using a
        · have a := fst_dem bd h.2.2.2 ht (List.mem_cons_self ..) h.1 (by omega) h.2.1
          simp only [ite_true] at a
          obtain ⟨a1, S', ks', a2⟩ := a
          have c : Dem (ρ r) (un1 v (era b v ρ)) ∧ ∃ S' ks', TyN D Γ S' (ρ r) ks' := by
            match v, h.2.2.1, a2, hf with
            | .pair [x], h, a2, hf =>
              rw [era_un1] at a2 ⊢; simp only [Ok, OkEL] at h; simp only [fst, fstL] at hf
              split at hf
              · exact absurd rfl hf
              · exact fst_dem x h.1 a2 hm hw hb hf
            | .pair [], h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .pair (_ :: _ :: _), h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .const _, h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .loc _ _, h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .bin .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .ite .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .letE .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .call .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .prim .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .loop .., h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
            | .cont _, h, a2, hf => exact fst_dem _ h a2 hm hw hb hf
          exact ⟨dem_trans c.1 a1, c.2⟩
  | .pair cs, _, _, _, _, _, _, _, ρ, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [fst] at hf; simp only [era] at ht ⊢
    cases ht with
    | pair t => obtain ⟨o, h1, h2, h3⟩ := fstL_dem cs h t hm hw hb hf; exact ⟨.pair h1 h2, h3⟩
  | .call _ as, _, _, _, _, _, _, _, _, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [fst] at hf; simp only [era] at ht ⊢
    cases ht with
    | call t _ => obtain ⟨o, h1, h2, h3⟩ := fstL_dem as h t hm hw hb hf; exact ⟨.call h1 h2, h3⟩
  | .prim _ as, _, _, _, _, _, _, _, _, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [fst] at hf; simp only [era] at ht ⊢
    cases ht with
    | prim t _ _ => obtain ⟨o, h1, h2, h3⟩ := fstL_dem as h t hm hw hb hf; exact ⟨.prim h1 h2, h3⟩
  | .loop .., _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _, _, _ => by simp only [era] at ht; cases ht
  | .cont e, _, _, _, _, _, _, _, _, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [Ok] at h; simp only [fst] at hf; simp only [era] at ht ⊢
    cases ht with
    | cont t => have a := fst_dem e h.2 t hm hw hb hf; exact ⟨.cont a.1, a.2⟩
theorem fstL_dem {D : List Sig} {b : Nat} : ∀ (l : List Nd) {γ : Sc} {c : Bool} {y y' r w u : Nat} {ρ : Nat → Nd} {Γ ks}, OkEL b l γ c y → TyL D Γ (eraL b l ρ) ks →
    (r, w, u) ∈ γ → 0 < w → b ≤ r → fstL r b l y' ≠ 0 → ∃ o ∈ eraL b l ρ, Dem (ρ r) o ∧ ∃ S' ks', TyN D Γ S' (ρ r) ks'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf => (hf rfl).elim
  | x :: l, _, _, _, _, _, _, _, _, _, _, h, ht, hm, hw, hb, hf => by
    simp only [OkEL] at h; simp only [fstL] at hf; simp only [eraL] at ht ⊢
    cases ht with
    | cons t1 t2 _ =>
      split at hf
      · obtain ⟨o, h1, h2⟩ := fstL_dem l h.2 t2 hm hw hb hf; exact ⟨o, List.mem_cons_of_mem _ h1, h2⟩
      · exact ⟨_, List.mem_cons_self .., fst_dem x h.1 t1 hm hw hb hf⟩
end

/-! ## the relation -/
/-- what `Er` asks of an old node: it has a type without CONTINUE, with so many kinds -/
def GTy (D : List Sig) (o : Nd) (w : Nat) : Prop := ∃ Γ ks, TyN D Γ none o ks ∧ ks.length = w
def nms (γ : Sc) (ρ : Nat → Nd) : List Nm := γ.map fun x => (x.1, x.2.1, ρ x.1)

/-- the old slots that the named values read are known -/
def KnE (Γ : List (Option Kd)) (γ : Sc) (ρ : Nat → Nd) : Prop := ∀ x ∈ γ, ∀ k, Templates.rd (ρ x.1) k → ∃ kd, Γ[k]? = some (some kd)

theorem nms_up {γ : Sc} {ρ : Nat → Nd} {s w u : Nat} {o : Nd} (hw : 0 < w) (hd : Dj γ s w) (hp : ∀ x ∈ γ, 0 < x.2.1) :
    nms ((s, w, u) :: γ) (fun k => if k = s then o else ρ k) = (s, w, o) :: nms γ ρ := by
  simp only [nms, List.map_cons, ite_true, List.cons.injEq, true_and]
  refine List.map_congr_left fun x hx => ?_
  have := hd x hx; have := hp x hx
  rw [ite_eq_right (by omega)]

mutual
/-- **what the walk checks gives the relation**, for a node whose erased form is typed -/
theorem ok_er {D : List Sig} {I : List Bool} {b n : Nat} (hI : IdOK D I) : ∀ (e : Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd} {Γ S ks}, Ok b e γ c y → Rg D I b n e → TyN D Γ S (era b e ρ) ks →
    Γ.length = b → Sco D I b γ ρ → KnE Γ γ ρ → Er (GTy D) b n (nms γ ρ) e (era b e ρ)
  | .const _, _, _, _, _, _, _, _, _, _, _, _, _, _ => .const
  | .loc s w, γ, _, _, ρ, _, _, _, h, _, ht, hl, _, _ => by
    simp only [era] at ht ⊢
    by_cases hs : s < b
    · rw [ite_eq_left hs] at ht ⊢
      cases ht with
      | loc hk => exact .loc (hl ▸ hk.1)
    · rw [ite_eq_right hs]; exact .use (List.mem_map.2 ⟨_, h (by omega), rfl⟩)
  | .bin _ x z, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | bin _ t1 t2 => exact .bin (ok_er hI x h.1 r.1 t1 hl hs hk) (ok_er hI z h.2 r.2 t2 hl hs hk)
  | .ite _ x z t e, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | ite _ t1 t2 t3 t4 =>
      exact .ite (ok_er hI x h.1 r.1 t1 hl hs hk) (ok_er hI z h.2.1 r.2.1 t2 hl hs hk) (ok_er hI t h.2.2.1 r.2.2.1 t3 hl hs hk) (ok_er hI e h.2.2.2 r.2.2.2 t4 hl hs hk)
  | .letE s w v bd, γ, c, y, ρ, Γ, S, ks, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    by_cases hb : s < b
    · rw [ite_eq_left hb] at h ht ⊢
      cases ht with
      | letE t1 t2 t3 t4 t5 =>
        have fr : ∀ x ∈ γ, ∀ k, Templates.rd (ρ x.1) k → ¬ (s ≤ k ∧ k < s + w) := fun x hx k h1 h2 => by
          obtain ⟨kd, e⟩ := hk x hx k h1
          rw [t4 k h2.1 h2.2] at e; cases e
        refine .letE (hl ▸ t3) (fun x hx => ?_) (ok_er hI v h.1 r.2.1 t1 hl hs hk) (ok_er hI bd h.2 r.2.2 t5 (by rw [setK_length (by omega)]; exact hl) hs fun x hx k h1 => ?_)
        · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx; exact fr x' hx'
        · rw [setK_get_out (by omega) k (by have := fr x hx k h1; omega)]; exact hk x hx k h1
    · rw [ite_eq_right hb] at h ht ⊢
      obtain ⟨hd, h⟩ := h
      have r1 := r.1 (by omega)
      have hd' : ∀ x ∈ nms γ ρ, x.1 + x.2.1 ≤ s ∨ s + w ≤ x.1 := fun x hx => by
        obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx; exact hd x' hx'
      by_cases hF : isF v = true
      · rw [ite_eq_left hF] at h ht ⊢
        obtain ⟨rfl, ⟨q, rfl⟩, h⟩ := h
        rw [ite_eq_left hF] at r1
        exact .free (by omega) r1.1 (r1.2 q rfl) hd' (ok_er hI bd h r.2.2 ht hl hs hk)
      · rw [ite_eq_right hF] at h ht ⊢
        rw [ite_eq_right hF] at r1
        obtain ⟨h1, h2, h3, h4⟩ := h
        have a := fst_dem bd h4 ht (List.mem_cons_self ..) h1 (by omega) h2
        simp only [ite_true] at a
        obtain ⟨a1, S', ks', a2⟩ := a
        have nc := nc_era v h3 r.2.1 hs
        have a3 := nc_ty a2 (nc_un1 nc.1)
        have hw := (ar_un1 v).trans (nc.2.trans r1.2)
        have b1 := ok_er hI bd h4 r.2.2 ht hl (hs.up (by omega) h1 hd (nc_un1 nc.1) hw) fun x hx k hr => by
          rcases List.mem_cons.1 hx with rfl | hx
          · simp only [ite_true] at hr; exact rd_known a2.g.1 k hr
          · have := hd x hx; have hp := (hs x hx).2.1
            rw [ite_eq_right (by omega)] at hr; exact hk x hx k hr
        rw [nms_up h1 hd fun x hx => (hs x hx).2.1] at b1
        have ev : Er (GTy D) b n (nms γ ρ) v (un1 v (era b v ρ)) := by
          match v, h3, r.2.1, a3 with
          | .pair [x], h, r, a3 =>
            rw [era_un1] at a3 ⊢; simp only [Ok, OkEL] at h; simp only [Rg, RgL] at r
            exact .one (ok_er hI x h.1 r.1 a3 hl hs hk) ⟨_, _, a3, rfl⟩
          | .pair [], h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .pair (_ :: _ :: _), h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .const _, h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .loc _ _, h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .bin .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .ite .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .letE .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .call .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .prim .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .loop .., h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
          | .cont _, h, r, a3 => exact ok_er hI _ h r a3 hl hs hk
        exact .name (by omega) r1.1 hd' ev ⟨Γ, ks', a3, by rw [← ar_ty hI a3]; exact hw⟩ a1 b1
  | .pair cs, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | pair t => exact .pair (okL_er hI cs h r t hl hs hk)
  | .call _ as, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | call t _ => exact .call (okL_er hI as h r t hl hs hk)
  | .prim _ as, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | prim t hp _ => exact .prim (by rintro rfl; rcases kinds_cases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> exact absurd h.1 (by decide)) (okL_er hI as h r t hl hs hk)
  | .loop .., _, _, _, _, _, _, _, _, _, ht, _, _, _ => by simp only [era] at ht; cases ht
  | .cont e, _, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at ht ⊢
    cases ht with
    | cont t => exact .cont (ok_er hI e h.2 r t hl hs hk)
theorem okL_er {D : List Sig} {I : List Bool} {b n : Nat} (hI : IdOK D I) : ∀ (l : List Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd} {Γ ks}, OkEL b l γ c y → RgL D I b n l → TyL D Γ (eraL b l ρ) ks →
    Γ.length = b → Sco D I b γ ρ → KnE Γ γ ρ → ErL (GTy D) b n (nms γ ρ) l (eraL b l ρ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | x :: l, _, _, _, _, _, _, h, r, ht, hl, hs, hk => by
    simp only [OkEL] at h; simp only [RgL] at r; simp only [eraL] at ht ⊢
    cases ht with
    | cons t1 t2 _ => exact .cons (ok_er hI x h.1 r.1 t1 hl hs hk) (okL_er hI l h.2 r.2 t2 hl hs hk)
end

mutual
/-- without a loop inside, the erased node is no loop -/
theorem era_nl {D : List Sig} {I : List Bool} {b n : Nat} : ∀ (e : Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd}, Ok b e γ c y → Rg D I b n e →
    (∀ x ∈ γ, ∀ z s, ρ x.1 ≠ .loop z s) → ∀ z s, era b e ρ ≠ .loop z s
  | .const _, _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .loc s w, _, _, _, _, h, _, hs, z, s', hq => by
    simp only [era] at hq; split at hq
    · cases hq
    · exact hs _ (h (by omega)) z s' hq
  | .bin .., _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .ite .., _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .letE s w v bd, _, _, _, ρ, h, r, hs, z, s', hq => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [era] at hq
    by_cases hb : s < b
    · rw [ite_eq_left hb] at hq; cases hq
    · rw [ite_eq_right hb] at hq h
      by_cases hF : isF v = true
      · rw [ite_eq_left hF] at hq h; exact era_nl bd h.2.2.2 r.2.2 hs z s' hq
      · rw [ite_eq_right hF] at hq h
        have ev : ∀ z s, un1 v (era b v ρ) ≠ .loop z s := by
          match v, h.2.2.2.1, r.2.1 with
          | .pair [x], h, r =>
            rw [era_un1]; simp only [Ok, OkEL] at h; simp only [Rg, RgL] at r; exact era_nl x h.1 r.1 hs
          | .pair [], h, r => exact era_nl _ h r hs
          | .pair (_ :: _ :: _), h, r => exact era_nl _ h r hs
          | .const _, h, r => exact era_nl _ h r hs
          | .loc _ _, h, r => exact era_nl _ h r hs
          | .bin .., h, r => exact era_nl _ h r hs
          | .ite .., h, r => exact era_nl _ h r hs
          | .letE .., h, r => exact era_nl _ h r hs
          | .call .., h, r => exact era_nl _ h r hs
          | .prim .., h, r => exact era_nl _ h r hs
          | .loop .., h, r => exact era_nl _ h r hs
          | .cont _, h, r => exact era_nl _ h r hs
        refine era_nl bd h.2.2.2.2 r.2.2 (fun x hx => ?_) z s' hq
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only [ite_true]; exact ev
        · split
          · exact ev
          · exact hs x hx
  | .pair .., _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .call .., _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .prim .., _, _, _, _, _, _, _, _, _, h => by simp [era] at h
  | .loop .., _, _, _, _, _, r, _, _, _, _ => r.elim
  | .cont _, _, _, _, _, _, _, _, _, _, h => by simp [era] at h
end

/-! ## the assumptions can be met, and what the check refuses -/
/-- all assumptions of `ok_er` hold of `exNew` (it names two values and frees a list): the old def is what `era` leaves, and it is typed -/
theorem ex_ok : era 0 exNew.body (fun _ => .const 0) = exOld.body ∧ Ok 0 exNew.body [] true 6 ∧ Rg [] [] 0 3 exNew.body ∧ TyN [] [] none exOld.body [.b] ∧
    Sco [] [] 0 [] (fun _ => .const 0) ∧ KnE [] [] (fun _ => .const 0) := by
  have t5 : ∀ {ks}, TyL [] [] [] ks → ks = [] → TyN [] [] none (.prim 5 []) [.b] := fun h e => .prim (e ▸ h) rfl fun _ => rfl
  refine ⟨rfl, ?_, ?_, ?_, fun x hx => (by cases hx), fun x hx => (by cases hx)⟩
  · simp [exNew, Ok, OkEL, Dj, isF, fst, fstL, Nd.ser, serL]
  · simp [exNew, Rg, RgL, isF, ar]
  · refine .prim (ps := [.b, .w]) (.cons (k := [.b]) (ks := [.w]) (t5 .nil rfl) (.cons (k := [.w]) (ks := []) ?_ .nil (by simp)) (by simp)) rfl (by simp)
    exact .prim (ps := [.b]) (.cons (k := [.b]) (ks := []) (t5 .nil rfl) .nil (by simp)) rfl (by simp)
theorem ex_er : Er (GTy []) 0 3 [] exNew.body exOld.body := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ex_ok
  exact h1 ▸ ok_er (I := []) (fun i _ _ h => by simp at h) (ρ := fun _ => .const 0) exNew.body h2 h3 (h1 ▸ h4) rfl h5 h6

/-- a name that is only freed: `let t := bnew; let z := free t; bnew` -/
example : ¬ Ok 0 (.letE 0 1 (.prim 5 []) (.letE 1 1 (.prim 10 [.loc 0 1]) (.prim 5 []))) [] true 6 := by simp [Ok, isF, fst, fstL]
/-- a name for old slot 0 that is used behind a write to slot 0: without the condition the value would be 7 for the old def and 0 for the new one -/
example : ¬ Ok 1 (.letE 1 1 (.loc 0 1) (.letE 0 1 (.const 7) (.loc 1 1))) [] true 6 ∧
    era 1 (.letE 1 1 (.loc 0 1) (.letE 0 1 (.const 7) (.loc 1 1))) (fun _ => .const 0) = .letE 0 1 (.const 7) (.loc 0 1) ∧
    evF ⟨[], 5, []⟩ (.letE 1 1 (.loc 0 1) (.letE 0 1 (.const 7) (.loc 1 1))) [.w 0, .w 0] = .ok (.inl [.w 0]) ∧
    ev ⟨[], 5, []⟩ (.letE 0 1 (.const 7) (.loc 0 1)) [.w 0] = .ok (.inl [.w 7]) :=
  ⟨by simp [Ok, isF, fst], rfl, rfl, rfl⟩
end NanoMain
