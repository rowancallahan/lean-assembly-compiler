/- Nano/Lexer/LaySoundNl: the NL rule (a `let` without `;`, Nano/Lexer/LaySpec.lean) in C's layout scan: `l21` / `l22`
decide as `LaySpec.nlR` / `nlW`, `l23` closes the `let` as `nl` / `nlS`, `l24` records the offset (`con`); the offsets
the spec's scan reports are below the text length and at most one per step. -/
import Nano.Lexer.LaySound3
namespace LaySpec
open C

/-- the state with the `let` closed (`ro`: the positions left), as `nl` and `nlS` -/
def cut (s : St) (ro : Option (List Pos)) : St :=
  match ro with
  | some r => { s with ps := r, pk := 0 }
  | none => s

/-- C's code of the decision: 0 for no, else 1 + the number of positions left -/
def code (ro : Option (List Pos)) : Nat := (ro.map (fun (r : List Pos) => r.length + 1)).getD 0

/-- C's result of a scan: the offsets so far, the offsets from here on, the verdict -/
def fin (o : Buf) (r : Bool × List Nat) : Buf := bpush (o ++ r.2.map Nat.toUInt64) (bv r.1)

theorem cut_col (s : St) (ro : Option (List Pos)) : (cut s ro).col = s.col := by cases ro <;> rfl
theorem cut_depth (s : St) (ro : Option (List Pos)) : (cut s ro).depth = s.depth := by cases ro <;> rfl

theorem nlR_suffix {s : St} {kw : Bool} {r : List Pos} (h : nlR s kw = some r) : ∃ pre, s.ps = pre ++ r := by
  unfold nlR at h
  split at h
  · cases hp : popLet s.depth s.ps with
    | none => rw [hp] at h; cases h
    | some r' =>
      rw [hp] at h; simp only at h
      split at h
      · cases h; exact popLet_suffix _ _ _ hp
      · cases h
  · cases h

theorem nlW_suffix {x : List UInt8} {i j : Nat} {s : St} {r : List Pos} (h : nlW x i j s = some r) :
    ∃ pre, s.ps = pre ++ r := by
  unfold nlW at h
  split at h
  · cases h
  · exact nlR_suffix h

theorem popLet_lt (d : Nat) : ∀ (ps r : List Pos), popLet d ps = some r → r.length < ps.length
  | [], _, h => by simp [popLet] at h
  | (e, k, c) :: t, r, h => by
      simp only [popLet] at h; split at h
      · split at h
        · cases h; simp
        · have := popLet_lt d t r h; simp; omega
      · cases h

/-- `l21` is `nlR` (`q`: `l8`'s answer) -/
theorem l21_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (kw : Bool) :
    l21 h (bv kw) (code (popLet s.depth s.ps)).toUInt64 = (code (nlR s kw)).toUInt64 := by
  have hB := Bd.B32
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p1 : bget h 1 = bv s.bol := E.bol
  have p2 : bget h 2 = s.pk.toUInt64 := E.pk
  have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  have Bc := Bd.col; have Bpk := Bd.pk; have Bl := Bd.len
  have b1 : (s.pk.toUInt64 == 1) = (s.pk == 1) := nbeq (b := 1) (by omega) (by omega)
  unfold l21 nlR
  simp only [p0, p1, p2, p8, bvb1, b1]
  cases hp : popLet s.depth s.ps with
  | none =>
    simp only [code, Option.map_none, Option.getD_none, show ((0 : Nat).toUInt64 == 0) = true from rfl, ite_true]
    cases s.bol <;> cases (s.pk == 1) <;> rfl
  | some r =>
    obtain ⟨pre, hpre⟩ := popLet_suffix _ _ _ hp
    have hrl : r.length + 1 ≤ B := by have := popLet_lt _ _ _ hp; omega
    have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, u64_of _ (by omega)]; simp
    simp only [code, Option.map_some, Option.getD_some, z, Bool.false_eq_true, ite_false]
    cases hs : s.ps with
    | nil => rw [hs] at hp; simp [popLet] at hp
    | cons e t =>
      obtain ⟨d, k, c⟩ := e
      obtain ⟨-, t6, t7, -⟩ := top_eq E Bd hs
      have he := Bd.ps (d, k, c) (by rw [hs]; simp)
      simp only at he
      rw [← hs, t6, t7]
      have k0 : (k.toUInt64 == 0) = (k == 0) := nbeq (b := 0) (by omega) (by omega)
      have lt : (c.toUInt64 < s.col.toUInt64) ↔ c < s.col := U64.toU_lt _ _ (by omega) (by omega)
      simp only [k0, lt, topLe, hs]
      cases s.bol <;> cases (s.pk == 1) <;> cases kw <;> simp
      by_cases a : k = 0
      · simp [a]
      · by_cases b : c < s.col
        · have b' : ¬ s.col ≤ c := by omega
          simp [a, b, b']
        · have b' : s.col ≤ c := by omega
          simp [a, b, b']

theorem l21_eq0 {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) :
    l21 h 0 (code (popLet s.depth s.ps)).toUInt64 = (code (nlR s false)).toUInt64 := l21_eq E Bd false

theorem l21_eq1 {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) :
    l21 h 1 (code (popLet s.depth s.ps)).toUInt64 = (code (nlR s true)).toUInt64 := l21_eq E Bd true

/-- `l22` is `nlW` -/
theorem l22_eq (x : List UInt8) (i j : Nat) (hx : x.length < 2 ^ 32) (hij : i < j) (hj : j ≤ x.length) {h : Buf}
    {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) :
    l22 x i.toUInt64 j.toUInt64 h (code (popLet s.depth s.ps)).toUInt64 = (code (nlW x i j s)).toUInt64 := by
  have q18 := l18_eq x i j hx (by omega) hj
  have k3 := s3_w x i j hx (by omega) hj
  have e0 := l21_eq0 E Bd
  have e1 := l21_eq1 E Bd
  unfold l22 nlW wordNl
  generalize hw : (x.drop i).take (j - i) = w at q18 k3
  simp only [k3, q18, t1, t93, t97, t92, t98, t2, t32, t33, t34, e0, e1]
  by_cases a1 : w = LexSpec.DEF
  · subst a1; simp [code]
  by_cases a2 : w = LexSpec.PRIV
  · subst a2; simp [code]
  by_cases b1 : w = LexSpec.END
  · subst b1; simp [code]
  by_cases b2 : w = LexSpec.NS
  · subst b2; simp [code]
  by_cases b3 : w = LexSpec.SEC
  · subst b3; simp [code]
  simp only [a1, a2, b1, b2, b3, decide_false, Bool.false_eq_true, ite_false, or_self]
  by_cases m1 : w = [109, 97, 116, 99, 104]
  · subst m1; simp
  by_cases l1 : w = [108, 101, 116]
  · subst l1; simp
  by_cases l2 : w = [104, 97, 118, 101]
  · subst l2; simp
  by_cases f1 : w = [105, 102]
  · subst f1; simp
  by_cases f2 : w = [116, 104, 101, 110]
  · subst f2; simp [code]
  by_cases f3 : w = [101, 108, 115, 101]
  · subst f3; simp [code]
  by_cases f4 : w = [119, 105, 116, 104]
  · subst f4; simp [code]
  simp [m1, l1, l2, f1, f2, f3, f4]

/-- `l23` closes the `let` -/
theorem l23_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (ro : Option (List Pos))
    (hs : ∀ r, ro = some r → ∃ pre, s.ps = pre ++ r) :
    Enc (l23 h (code ro).toUInt64) (cut s ro) ∧ (l23 h (code ro).toUInt64).length = h.length ∧ Bnd (cut s ro) B := by
  have hB := Bd.B32
  cases ro with
  | none => exact ⟨E, rfl, Bd⟩
  | some r =>
    obtain ⟨pre, hpre⟩ := hs r rfl
    have hrl : r.length ≤ B := by have := congrArg List.length hpre; have := Bd.len; simp at *; omega
    have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, u64_of _ (by omega)]; simp
    have m1 : (r.length + 1).toUInt64 - 1 = r.length.toUInt64 := UInt64.toNat_inj.1 (by
      rw [usub (by rw [u64_of _ (by omega)]; simp), u64_of _ (by omega), u64_of _ (by omega)]; simp)
    simp only [l23, code, cut, Option.map_some, Option.getD_some, z, Bool.false_eq_true, ite_false, m1]
    refine ⟨Enc_pk (Enc_suffix E hpre) 0, by simp [BufL.length_bset], ?_⟩
    have Bs := Bnd_suffix Bd hpre
    exact ⟨Bs.B32, Bs.col, by simp, Bs.dcol, Bs.depth, Bs.len, Bs.ps⟩

/-- `l24` records the offset -/
theorem nl_fin (o : Buf) (ro : Option (List Pos)) (i : UInt64) (R : Bool × List Nat) (hc : code ro < 2 ^ 64) :
    fin (l24 o (code ro).toUInt64 i) R = fin o (con ro.isSome i.toNat R) := by
  cases ro with
  | none => rfl
  | some r =>
    simp only [code, Option.map_some, Option.getD_some] at hc
    have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, u64_of _ hc]; simp
    show fin (if ((r.length + 1).toUInt64 == 0) = true then o else bpush o i) R = _
    rw [z]; simp [con, fin, bpush]

theorem con_len (b : Bool) (i : Nat) (R : Bool × List Nat) : (con b i R).2.length ≤ R.2.length + 1 := by
  cases b <;> simp [con]

theorem con_mem {b : Bool} {i j : Nat} {R : Bool × List Nat} (h : j ∈ (con b i R).2) : j = i ∨ j ∈ R.2 := by
  cases b
  · exact Or.inr h
  · simpa [con] using h

/-- at most `3 f` offsets, each inside the text -/
def SitesOk (f : Nat) (x : List UInt8) (R : Bool × List Nat) : Prop := (R.2.length ≤ 3 * f) ∧ (∀ j ∈ R.2, j < x.length)

theorem ok_ite {f : Nat} {x : List UInt8} {c : Prop} [Decidable c] {a b : Bool × List Nat} (ha : SitesOk f x a)
    (hb : SitesOk f x b) : SitesOk f x (if c then a else b) := by split <;> assumption

/-- the scan reports at most one offset per step, each inside the text -/
theorem go_sites : ∀ (f : Nat) (x : List UInt8) (i : Nat) (s : St), SitesOk f x (go f x i s)
  | 0, x, i, s => by simp [go, SitesOk]
  | f + 1, x, i, s => by
      have D : ∀ (b : Bool) (j : Nat) (s' : St), i < x.length → SitesOk (f + 1) x (con b i (con true i (con true i (go f x j s')))) := by
        intro b j s' hi
        have ih := go_sites f x j s'
        refine ⟨?_, fun k hk => ?_⟩
        · have h1 := con_len b i (con true i (con true i (go f x j s')))
          have h2 := con_len true i (con true i (go f x j s'))
          have h3 := con_len true i (go f x j s')
          have := ih.1; omega
        · rcases con_mem hk with e | e
          · omega
          rcases con_mem e with e | e
          · omega
          rcases con_mem e with e | e
          · omega
          · exact ih.2 k e
      have C : ∀ (b : Bool) (j : Nat) (s' : St), i < x.length → SitesOk (f + 1) x (con b i (go f x j s')) := by
        intro b j s' hi
        have ih := go_sites f x j s'
        refine ⟨Nat.le_trans (con_len b i _) (by have := ih.1; omega), fun k hk => ?_⟩
        rcases con_mem hk with e | e
        · omega
        · exact ih.2 k e
      have P : ∀ (j : Nat) (s' : St), SitesOk (f + 1) x (go f x j s') :=
        fun j s' => ⟨Nat.le_trans (go_sites f x j s').1 (by omega), (go_sites f x j s').2⟩
      unfold go
      by_cases hi : i < x.length
      · simp only [hi, ite_true]
        repeat' (first | with_reducible exact P _ _ | with_reducible exact D _ _ _ hi | with_reducible exact C _ _ _ hi | apply ok_ite)
      · simp [hi, SitesOk]

end LaySpec
