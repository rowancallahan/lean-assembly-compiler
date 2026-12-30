-- SPDX-License-Identifier: GPL-2.0-only
import ShellPath
/-! # nano/next/shell.lean does what spec/Shell.lean says: from any place in a script to its end -/
namespace Script
open Shell (Word Piece State World Cmd Ran Gave)
open Parse (Ok OkW)
open Brain (answer tell who exec want cp ce pk bODY rAW cOL pTH)
/-- what is assumed of the disk and the world: a directory's text has typed letters only, a path has no new line in it, and the world is made of this disk -/
structure Fair (D : Disk) (W : World) : Prop where
  same : W.same = Prompt.capital
  names : ∀ d, W.names d = Prompt.names D d
  big : ∀ p t, D p = some t → p.getLast? = some 47 → ∀ b ∈ t, big b
  line : ∀ p t, D p = some t → 10 ∉ p
/-- so much can still come: work, and tools -/
def left (σ : State) : Nat := (67108864 - σ.work) * 1001 + (1000 - σ.tools)
theorem left_since {σ : State} {P : Pos} (h : Since σ P) : left P.state ≤ left σ := by unfold left; rw [h.2.1]; have := h.2.2; have := Nat.mul_le_mul_right 1001 (Nat.sub_le_sub_left this 67108864); omega
theorem left_less {σ : State} {n k : Nat} (h : σ.work + n ≤ 67108864) (hn : 1 ≤ n) (σ' : State) (h1 : σ'.work = σ.work + n) (h2 : σ'.tools = k) : left σ' < left σ := by
  unfold left; rw [h1]
  have : 67108864 - σ.work = (67108864 - (σ.work + n)) + n := by omega
  rw [this, Nat.add_mul]; omega
/-- it is shown for all that has less to come -/
def Below (D : Disk) (W : World) (N : Nat) : Prop := ∀ {x : Text} {t e l : UInt64} {s : S} {P : Pos} (μ : Text × Text) {ran : List Ran} {T : Text}, x.length < 2 ^ 28 → Seg x t e T → T.length < 7 * (1000 + l.toNat) → l.toNat ≤ 60000 →
  Rests x t e l s P → left P.state < N → P.state.ran = ran → ∃ a : Ask, on x t e l s = a.bytes ∧ Leads D W a μ ran (mean W P)
theorem goes_leads {D W N} (IH : Below D W N) {x : Text} {t e l : UInt64} {s : S} {P : Pos} (μ : Text × Text) {ran : List Ran} {T : Text} (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (hl : l.toNat ≤ 60000)
    (st : Stands x t e l s P) (hN : left P.state < N) (hr : P.state.ran = ran) : ∃ a : Ask, goes x t e l s = a.bytes ∧ Leads D W a μ ran (mean W P) := by
  have := seg.le
  obtain ⟨P', h1, h2, h3⟩ := goes_eq hx (by omega) hl st
  obtain ⟨a, g1, g2⟩ := IH μ hx seg hT hl h1 (Nat.lt_of_le_of_lt (left_since h3) hN) (h3.1.trans hr)
  exact ⟨a, g1, by rw [← h2]; exact g2⟩
/-- it stops here -/
theorem stop_leads {D W} {x : Text} (hx : x.length < 2 ^ 32) {k : UInt64} (hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) {s : S} {σ : State} (hv : s.v = codeV σ.vars) (hok : OkV σ.vars) (vl : (codeV σ.vars).length ≤ 60000) (μ : Text × Text) {ran} (hr : σ.ran = ran) :
    ∃ a : Ask, ends x k s = a.bytes ∧ Leads D W a μ ran (.error (reason k, σ)) := by
  have k1 : k ≠ 1 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨st, h1, h2, h3⟩ := ends_eq hx (k := k) (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hv vl (status := 0) (fun z => absurd z k1)
  rw [if_neg k1] at h1 h2
  exact ⟨_, h1, .over h3 ⟨by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, hr.symm, h2, hok, vl⟩⟩
theorem reason5 : reason 5 = Shell.many := rfl
/-- the words are there up to here; on with the rest of the row -/
theorem rest_leads {D W N} (IH : Below D W N) {x : Text} {t e l : UInt64} {s : S} {A : Aim} {k : List K} {o : List Out} {li : List In} {σ : State} {m : Nat} (μ : Text × Text) {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (sm : Same t e l k s σ m) (okk : OkK x t e k) (ok : OkA x t e s m k A) (sp : Seg x s.p e (li.flatMap codeI ++ codeA A k)) (tp : t.toNat ≤ s.p.toNat)
    (hli : ∀ i ∈ li, OkI A.signs i) (oo : ∀ i ∈ o, OkO A.signs i) (hr : s.r = codeOs o) (ol : (codeOs o).length ≤ 60000) (hN : left σ < N) (hran : σ.ran = ran) :
    ∃ a : Ask, rest x t e l s = a.bytes ∧ Leads D W a μ ran (do let (o, σ) ← fill W σ o li; after W A k o σ) := by
  have lx := seg.le; have hl : l.toNat ≤ 60000 := by rw [sm.l]; exact sm.lm
  unfold rest; rw [if_neg (by rw [hr, room_iff _ (by omega) _ (Parse.len_eq (by omega))]; exact Nat.not_lt.2 ol)]
  obtain ⟨c, r, cr, hc⟩ : ∃ c r, c :: r = codeA A k ∧ (c = 22 ∨ c = 31) := by cases A with | pipe n => exact ⟨_, _, rfl, .inl rfl⟩ | each i y a => exact ⟨_, _, rfl, .inr rfl⟩
  rw [← cr] at sp
  have f : (li.flatMap codeI).length < x.length := by have := sp.fuel; rw [List.length_append, List.length_cons] at this; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) this
  have R := row_eq (sg := A.signs) sm.ok sm.vm hc r li (len' x) s o hli oo sm.v sm.st hr ol sp (Nat.lt_of_le_of_lt (length_le_flat _ code_pos) f)
  obtain ⟨P, h1, h2, -, h3⟩ := rowed_eq hx cr sm okk ok sp tp (by omega) R (Nat.le_refl _)
  obtain ⟨a, g1, g2⟩ := goes_leads IH μ hx seg hT hl h1 (Nat.lt_of_le_of_lt (left_since h3) hN) (h3.1.trans hran)
  have h2 := h2 W; dsimp only at h2; exact ⟨a, g1, by rw [← h2]; exact g2⟩
/-! ## The word with a `*` -/
/-- where its directory ends in the row -/
theorem cuts {o d p : Text} (h : (o ++ (d ++ p)).length < 2 ^ 31) (hd : d = [] ∨ ∃ d', d = d' ++ [47]) (hp : 47 ∉ p) : let r := o ++ (d ++ p); let c := slash (len' r) r (len o) (len o)
    Seg r 0 (len o) o ∧ Seg r (len o) c d ∧ Seg r c (len r) p := by
  intro r c
  have ol : (len o).toNat = o.length := Parse.len_eq (by simp at h; omega)
  obtain ⟨j, a1, a2, a3⟩ := seg0 r (show (o ++ (d ++ p)).length < _ by omega) (rfl : r = o ++ (d ++ p))
  have : j = len o := UInt64.toNat_inj.1 (by rw [a3, ol]); subst this
  have S := slash_eq (d ++ p) (len' r) (len o) a2 a2.fuel d p rfl hp
  obtain ⟨j, b1, b2⟩ := a2.append
  have : j = c := UInt64.toNat_inj.1 (by
    have := b1.le
    rcases hd with rfl | ⟨d', z⟩
    · show _ = (slash _ _ _ _).toNat; rw [S.1 rfl]; simpa using this.1.symm
    · show _ = (slash _ _ _ _).toNat; rw [S.2 d' z]; omega)
  subst this; exact ⟨a1, b1, b2⟩
theorem work_stands {x : Text} {t e l : UInt64} {s : S} {A o w li k σ} (st : Stands x t e l s (.word A o w li k σ)) {w' : UInt64} {n : Nat} (h : w'.toNat = n) (hn : n ≤ 67108864) : Stands x t e l { s with wk := w' } (.word A o w li k { σ with work := n }) := by
  obtain ⟨a1, ⟨m, a2, a2'⟩, a3, a4, a5, a6, a7⟩ := st
  exact ⟨a1, ⟨m, ⟨a2.st, a2.tl, a2.tm, h, hn, a2.hd, a2.he, a2.hm, a2.v, a2.ok, a2.vm, a2.s, a2.l, a2.lm, a2.te⟩, by cases A <;> exact a2'⟩, a3, a4, a5, a6, a7⟩
/-- it found nothing -/
theorem alone_leads {D W N} (IH : Below D W N) {x : Text} {t e l : UInt64} {s : S} {A : Aim} {k : List K} {o : List Out} {w : Word} {li : List In} {σ : State} (μ : Text × Text) {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (st : Stands x t e l { s with ex := 2 } (.word A o w li k σ)) (hN : left σ < N) (hran : σ.ran = ran) :
    ∃ a : Ask, rest x t e l (alone s) = a.bytes ∧ Leads D W a μ ran (do let (o, σ) ← fill W σ (o ++ [.text (Shell.flat σ w)]) li; after W A k o σ) := by
  obtain ⟨-, ⟨m, sm, oka⟩, okk, sp, sq, sr, ns, okw, hli, oo, sz, tp⟩ := st
  dsimp only at sp sq sr tp
  have vb := value_big sm.ok okw.1
  obtain ⟨j, a1, a2, a3⟩ := seg0 s.r (by rw [sr, List.length_append, List.length_map]; omega) sr
  have jq : j = s.q := UInt64.toNat_inj.1 (by rw [a3, sq, Parse.len_eq (by omega)]); subst jq
  have r2 : (alone s).r = codeOs (o ++ [.text (Shell.flat σ w)]) := by
    show put (typed (len' s.r) s.r s.q (Brain.app (len' s.r) s.r 0 s.q [])) 15 = _
    rw [app_eq _ _ [] a1 a1.fuel, typed_eq _ vb _ _ a2 (by have := a2.fuel; simpa using this), codeOs_app]; simp [codeOs, codeO, Shell.flat, put_eq]
  refine rest_leads IH μ hx seg hT (s := alone s) (m := m) ⟨sm.st, sm.tl, sm.tm, sm.wk, sm.wm, sm.hd, sm.he, sm.hm, sm.v, sm.ok, sm.vm, sm.s, sm.l, sm.lm, sm.te⟩ okk (by cases A <;> exact oka) sp tp hli ?_ r2 ?_ hN hran
  · intro i hi; rcases List.mem_append.1 hi with hi | hi; exact oo i hi; rw [List.mem_singleton.1 hi]; exact flat_big sm.ok okw.1
  · rw [codeOs_app, List.length_append]; have : (codeOs [.text (Shell.flat σ w)]).length = (Shell.value σ w).length + 1 := by simp [codeOs, codeO, Shell.flat]
    omega
/-- what the word is worth, when its names are known -/
def worth (W : World) (A : Aim) (k : List K) (li : List In) (o : List Out) (t : Text) (F : List Text) (σ : State) : Shell.End := do
  let (a, σ) ← (if F = [] then .ok ([t], σ) else if F.any (·.head? = some 45) then .error (reason 8, σ) else if Shell.room < (codeOs o).length + Shell.size F then .error (Shell.many, σ) else .ok (F, σ) : Except (Text × State) (List Text × State))
  let (o, σ) ← fill W σ (o ++ a.map .text) li
  after W A k o σ
theorem lines_size (F : List Text) : (F.flatMap (· ++ [10])).length = Shell.size F := by
  induction F with | nil => rfl | cons a F ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Shell.size]
theorem st_len {t l h : UInt64} {s : S} {T : Text} (h1 : s.v.length ≤ 60000) (h2 : s.s.length ≤ 60000) (h3 : s.r.length ≤ 60000) (hT : T.length ≤ 440000) : (stateB h l t s T).length ≤ 700000 := by simp [stateB, numsB, le4]; omega
theorem len_num (t : Text) : num t = len t := rfl
theorem seg_all_end {x : Text} {e : UInt64} {z : Text} (h : Seg x e (len x) z) (hx : x.length < 2 ^ 31) {n : Nat} (hn : n = z.length) : e + UInt64.ofNat n = len x := UInt64.toNat_inj.1 (by
  have := h.le; have l := Parse.len_eq (x := x) (by omega); rw [UInt64.toNat_add, UInt64.toNat_ofNat', l]; omega)
/-- the names in order are there -/
theorem sorts_leads {D W N} (IH : Below D W N) {x : Text} {t e l : UInt64} {s : S} {A : Aim} {k : List K} {o : List Out} {w : Word} {li : List In} {σ : State} {μ : Text × Text} {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (st : Stands x t e l { s with ex := 2 } (.word A o w li k σ)) (hN : left σ < N) (hran : σ.ran = ran)
    {F : List Text} (F0 : F ≠ []) (F1 : F.any (·.head? = some 45) = false) (Fb : ∀ a ∈ F, ∀ b ∈ a, big b) (F10 : ∀ a ∈ F, 10 ∉ a) (hn : μ.2 = 0 :: F.flatMap (· ++ [10])) (nl : μ.2.length ≤ 900001) :
    ∃ a : Ask, sorts x t e l (UInt64.ofNat μ.2.length) s = a.bytes ∧ Leads D W a μ ran (worth W A k li o (Shell.flat σ w) (F.mergeSort (lineOrder false)) σ) := by
  have lx := seg.le
  obtain ⟨⟨k0, σ0, m0, sm0, ok0⟩, -, -, f4⟩ := facts st (by simp) (by simp)
  have sl := stack_len k0 ok0; have hl : l.toNat ≤ 60000 := by rw [sm0.l]; exact sm0.lm
  obtain ⟨K1, K2⟩ := kept seg st 4 (by decide) (by simp) (by simp)
  rw [show stateB 4 l t { s with ex := 2 } T = stateB 4 l t s T from rfl] at K1 K2
  have K1 : state x 4 l t t e 0 s = stateB 4 l t s T := K1
  have SL : (stateB 4 l t s T).length ≤ 700000 := st_len (by have := sm0.vm; have := sm0.v; dsimp only at this; rw [this]; omega) (by have := sm0.s; dsimp only at this; rw [this]; have := sm0.hm; omega) f4 (by omega)
  generalize stateB 4 l t s T = sb at *
  refine ⟨.sort sb (UInt64.ofNat μ.2.length), by unfold sorts; dsimp only; rw [K1]; rfl, .next (by show sb.length ≤ _; omega) ⟨_, _, _, .sort 0 (by rw [UInt64.toNat_ofNat']; omega)⟩ fun x' μ' r h => ?_⟩
  cases h with
  | sort b hnn =>
    have srt : Tool.sort.m (0 :: μ.2.drop 1) = 0 :: (F.mergeSort (lineOrder false)).flatMap (· ++ [10]) := by rw [hn, List.drop_one, List.tail_cons, sort_names F F10 (by rw [hn] at nl; simp only [List.length_cons] at nl; omega)]
    have perm := List.mergeSort_perm F (lineOrder false)
    have size : (Tool.sort.m (0 :: μ.2.drop 1)).length = μ.2.length := by
      rw [srt, hn, List.length_cons, List.length_cons, lines_size, lines_size]; congr 1; exact (perm.map (·.length + 1)).sum_nat
    rw [size, List.append_nil]
    have Gb : ∀ a ∈ F.mergeSort (lineOrder false), ∀ b ∈ a, big b := fun a ha => Fb a (perm.mem_iff.1 ha)
    have G10 : ∀ a ∈ F.mergeSort (lineOrder false), 10 ∉ a := fun a ha => F10 a (perm.mem_iff.1 ha)
    have G0 : F.mergeSort (lineOrder false) ≠ [] := fun z => F0 (by rw [z] at perm; exact List.nil_perm.1 perm)
    have G1 : (F.mergeSort (lineOrder false)).any (·.head? = some 45) = false := by
      rw [List.any_eq_false] at F1 ⊢; exact fun a ha => F1 a (perm.mem_iff.1 ha)
    generalize F.mergeSort (lineOrder false) = G at *
    rw [srt]
    have tl : ((0 :: G.flatMap (· ++ [10])).take 60001).length ≤ 60001 := by rw [List.length_take]; exact Nat.min_le_left _ _
    have x'l : (eventB 1 b μ.2.length ++ (sb ++ (0 :: G.flatMap (· ++ [10])).take 60001)).length < 2 ^ 28 := by simp only [List.length_append, eventB, le4, List.length_cons, List.length_nil] at tl ⊢; omega
    obtain ⟨t', e', s', g1, g2, g3, -, g5, g6, g7, g8⟩ := K2 1 b μ.2.length ((0 :: G.flatMap (· ++ [10])).take 60001) (by omega) (by omega)
    generalize eventB 1 b μ.2.length ++ (sb ++ (0 :: G.flatMap (· ++ [10])).take 60001) = x' at *
    rw [g1]
    obtain ⟨-, ⟨m, sm, oka⟩, okk, sp, sq, sr, ns, okw, hli, oo, sz, tp⟩ := g8
    dsimp only at sp sq sr tp
    have ql : (codeOs o).length ≤ 60000 := by omega
    obtain ⟨j, a1, a2, a3⟩ := seg0 s'.r (by rw [sr, List.length_append, List.length_map]; omega) sr
    have jq : j = s'.q := UInt64.toNat_inj.1 (by rw [a3, sq, Parse.len_eq (by omega)]); subst jq
    have e1 : act x' (1 : UInt8).toUInt64 (UInt64.ofNat μ.2.length) 4 l t' e' s' = rest x' t' e' l { s' with r := names (len' x') x' (e' + 1) (e' + UInt64.ofNat μ.2.length) (codeOs o) } := by
      rw [← List.nil_append (codeOs o), ← app_eq _ _ [] a1 a1.fuel]; rfl
    rw [e1]
    have E : worth W A k li o (Shell.flat σ w) G σ = if Shell.room < (codeOs o).length + Shell.size G then .error (Shell.many, σ) else (do let (o, σ) ← fill W σ (o ++ G.map .text) li; after W A k o σ) := by
      unfold worth; rw [if_neg G0, if_neg (by rw [G1]; decide)]; split <;> rfl
    rw [E]
    have g3l := g3.le; have lx' := Parse.len_eq (x := x') (by omega)
    have too : 60000 < (names (len' x') x' (e' + 1) (e' + UInt64.ofNat μ.2.length) (codeOs o)).length → (names (len' x') x' (e' + 1) (e' + UInt64.ofNat μ.2.length) (codeOs o)).length < 2 ^ 32 → Shell.room < (codeOs o).length + Shell.size G →
        ∃ a : Ask, rest x' t' e' l { s' with r := names (len' x') x' (e' + 1) (e' + UInt64.ofNat μ.2.length) (codeOs o) } = a.bytes ∧ Leads D W a (μ.1, 0 :: G.flatMap (· ++ [10])) ran (if Shell.room < (codeOs o).length + Shell.size G then .error (Shell.many, σ) else (do let (o, σ) ← fill W σ (o ++ G.map .text) li; after W A k o σ)) := fun h h2 h' => by
      rw [if_pos h']; unfold rest; rw [if_pos (by rw [room_iff _ h2 _ (Parse.len_eq h2)]; exact h)]
      exact stop_leads (by omega) (.inr (.inl rfl)) sm.v sm.ok sm.vm _ hran
    have sz2 : μ.2.length = 1 + Shell.size G := by rw [← size, srt, List.length_cons, lines_size]; omega
    by_cases short : μ.2.length ≤ 60001
    · have tk : (0 :: G.flatMap (· ++ [10])).take 60001 = 0 :: G.flatMap (· ++ [10]) := List.take_of_length_le (by rw [List.length_cons, lines_size]; omega)
      rw [tk] at g3
      obtain ⟨-, -, b2, -⟩ := Seg.cons g3
      have en : e' + UInt64.ofNat μ.2.length = len x' := seg_all_end g3 (by omega) (by rw [List.length_cons, lines_size]; omega)
      have nm := names_eq G G10 (len' x') (codeOs o) b2 b2.fuel
      rw [en, nm] at too ⊢
      have cl : (codeOs o ++ codeOs (G.map .text)).length = (codeOs o).length + Shell.size G := by rw [List.length_append, size_text]
      by_cases big : Shell.room < (codeOs o).length + Shell.size G
      · exact too (by rw [cl]; exact big) (by rw [cl]; omega) big
      · rw [if_neg big]
        refine rest_leads IH _ (by omega) g2 hT (m := m) ⟨sm.st, sm.tl, sm.tm, sm.wk, sm.wm, sm.hd, sm.he, sm.hm, sm.v, sm.ok, sm.vm, sm.s, sm.l, sm.lm, sm.te⟩ okk (by cases A <;> exact oka) sp tp hli (fun i hi => ?_) (by rw [codeOs_app]) (by rw [codeOs_app, cl]; exact Nat.le_of_not_lt big) hN hran
        rcases List.mem_append.1 hi with hi | hi; exact oo i hi; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi; exact Gb a ha
    · have zl : ((0 :: G.flatMap (· ++ [10])).take 60001).length = 60001 := by rw [List.length_take, List.length_cons, lines_size]; omega
      rw [zl] at g3l
      have i1 : (e' + 1).toNat = e'.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
      have i2 : (e' + UInt64.ofNat μ.2.length).toNat = e'.toNat + μ.2.length := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
      have nl' := names_long (len' x') x' (e' + 1) (e' + UInt64.ofNat μ.2.length) (codeOs o) (by omega) (by omega)
      have ll : len' x' = x'.length := rfl
      exact too (by omega) (by omega) (show 60000 < _ by omega)
theorem rd_out {x : Text} {p : UInt64} (h : x.length ≤ p.toNat) : rd x p = 0 := by simp [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem split_mem (n : Nat) : ∀ t : Text, t.length ≤ n → ∀ a ∈ t.splitOn 10, ∀ b ∈ a, b ∈ t ∧ b ≠ 10 := by
  induction n with
  | zero => intro t ht a ha b hb; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 ht); rw [Path.split_at, if_neg (by simp)] at ha; rw [List.mem_singleton.1 ha] at hb; cases hb
  | succ n ih =>
    intro t ht a ha b hb; rw [Path.split_at] at ha
    by_cases q : 10 ∈ t
    · rw [if_pos q] at ha
      have l : ((t.dropWhile (· != 10)).drop 1).length ≤ n := by
        have := (List.dropWhile_sublist (l := t) (· != 10)).length_le; have := List.length_pos_iff.2 (List.ne_nil_of_mem q); rw [List.length_drop]; omega
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨(List.takeWhile_sublist _).subset hb, by simpa using of_while hb⟩
      · have := ih _ l a ha b hb; exact ⟨(List.dropWhile_sublist _).subset (List.mem_of_mem_drop this.1), this.2⟩
    · rw [if_neg q] at ha; rw [List.mem_singleton.1 ha] at hb; exact ⟨hb, fun z => q (z ▸ hb)⟩
/-- a name is a piece of the directory's text -/
theorem names_from {t n : Text} (h : n ∈ Prompt.namesIn t) : ∀ b ∈ n, b ∈ t ∧ b ≠ 10 := by
  intro b hb; obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 h
  refine split_mem _ t (Nat.le_refl _) l hl b ?_
  unfold Prompt.nameOf at h; dsimp only at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  have h := Option.some.inj h
  have tw : ∀ (r : Text), b ∈ r.takeWhile (· ≠ 32) → b ∈ r := fun r h => (List.takeWhile_sublist _).subset h
  refine List.mem_of_mem_drop (i := (l.takeWhile (· ≠ 32)).length) (List.mem_of_mem_tail (tw _ ?_))
  rw [← h] at hb; split at hb; exact (List.dropLast_sublist _).subset hb; exact hb
theorem one_byte {x : Text} {e : UInt64} {b : UInt8} {r : Text} (h : Seg x e (len x) (b :: r)) : rd x e = b.toUInt64 := (Seg.cons h).2.1
/-- the directory is there -/
theorem fits_leads {D W N} (IH : Below D W N) (fair : Fair D W) {x : Text} {t e l : UInt64} {s : S} {A : Aim} {k : List K} {o : List Out} {w : Word} {li : List In} {σ : State} {μ : Text × Text} {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (st : Stands x t e l { s with ex := 2 } (.word A o w li k σ)) (hN : left σ < N) (hran : σ.ran = ran)
    (dl : μ.1.length ≤ 900000) (db : ∀ b ∈ μ.1, big b) (dn : Prompt.namesIn μ.1 = [] ∨ 10 ∉ (Shell.cut σ w).1) :
    ∃ a : Ask, fits x t e l (UInt64.ofNat μ.1.length) s = a.bytes ∧ Leads D W a μ ran (worth W A k li o (Shell.flat σ w) (Shell.found W σ w (Prompt.namesIn μ.1)) σ) := by
  have lx := seg.le
  obtain ⟨⟨k0, σ0, m0, sm0, ok0⟩, -, -, f4⟩ := facts st (by simp) (by simp)
  have sl := stack_len k0 ok0; have hl : l.toNat ≤ 60000 := by rw [sm0.l]; exact sm0.lm
  obtain ⟨K1, K2⟩ := kept seg st 3 (by decide) (by simp) (by simp)
  rw [show stateB 3 l t { s with ex := 2 } T = stateB 3 l t s T from rfl] at K1 K2
  have K1 : state x 3 l t t e 0 s = stateB 3 l t s T := K1
  have SL : (stateB 3 l t s T).length ≤ 700000 := st_len (by have := sm0.vm; have := sm0.v; dsimp only at this; rw [this]; omega) (by have := sm0.s; dsimp only at this; rw [this]; have := sm0.hm; omega) f4 (by omega)
  generalize stateB 3 l t s T = sb at *
  have st0 := st
  obtain ⟨-, ⟨m, sm, oka⟩, okk, sp, sq, sr, ns, okw, hli, oo, sz, tp⟩ := st0
  dsimp only at sp sq sr tp f4
  obtain ⟨d, p, e1, e2, e3, e4, e5, e6, e7, e8⟩ := parts sm.ok okw
  have db0 : 0 ∉ d := big_not e6 0 (by simp [big])
  rw [e1] at sr
  obtain ⟨c1, c2, c3⟩ := cuts (o := codeOs o) (d := d) (p := p) (by rw [← sr]; omega) e4 e5
  rw [← sr, ← sq] at c1 c2 c3
  have q1 : fits x t e l (UInt64.ofNat μ.1.length) s = (Ask.glob sb (d ++ 0 :: p ++ [0]) (UInt64.ofNat μ.1.length)).bytes := by
    unfold fits; dsimp only; rw [K1]
    rw [app_eq _ _ _ c2 c2.fuel, app_eq _ _ _ c3 c3.fuel]
    rw [show put (put (sb ++ d) 0 ++ p) 0 = sb ++ (d ++ 0 :: p ++ [0]) by simp [put_eq]]
    rw [show len (sb ++ (d ++ 0 :: p ++ [0])) - len sb = num (d ++ 0 :: p ++ [0]) from mid_len sb.length _ _ (by omega) (by simp) (by simp; omega)]; rfl
  -- what `glob` says
  have F10 : ∀ F, Glob.found d p μ.1 = F → ∀ a ∈ F, 10 ∉ a := fun F hF a ha z => by
    subst hF; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    have nn := (List.mem_filter.1 hn).1
    rcases List.mem_append.1 z with z | z
    · rcases dn with dn | dn; rw [dn] at nn; cases nn; rw [e2] at dn; exact dn z
    · exact (names_from nn _ z).2 rfl
  have Fb : ∀ F, Glob.found d p μ.1 = F → ∀ a ∈ F, ∀ b ∈ a, big b := fun F hF a ha b hb => by
    subst hF; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    have nn := (List.mem_filter.1 hn).1
    rcases List.mem_append.1 hb with z | z
    · exact e6 b z
    · exact db b (names_from nn b z).1
  have G : Glob.m (d ++ 0 :: p ++ [0] ++ μ.1) = Glob.spec d p μ.1 := by
    have := Glob.glob_eq d p μ.1 db0 e7 (by simp; omega); rw [← this]; simp
  have FE := found_eq W fair.same sm.ok okw.1 μ.1; rw [e2] at FE; dsimp only at FE; rw [← e3] at FE
  rw [← FE]; clear FE
  refine ⟨_, q1, .next (by show sb.length ≤ _; omega) ?_ fun x' μ' r h => ?_⟩
  · by_cases q : (Glob.m (d ++ 0 :: p ++ [0] ++ μ.1)).length ≤ 900001
    · exact ⟨_, _, _, .glob 0 (by rw [UInt64.toNat_ofNat']; omega) q⟩
    · exact ⟨_, _, _, .bigglob 0 0 (by rw [UInt64.toNat_ofNat']; omega) (by omega) (by decide)⟩
  generalize hF : Glob.found d p μ.1 = F at *
  have F10 := F10 F rfl; have Fb := Fb F rfl
  have perm := List.mergeSort_perm F (lineOrder false)
  have any : (F.mergeSort (lineOrder false)).any (·.head? = some 45) = F.any (·.head? = some 45) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]; exact ⟨fun ⟨a, h, h'⟩ => ⟨a, perm.mem_iff.1 h, h'⟩, fun ⟨a, h, h'⟩ => ⟨a, perm.mem_iff.2 h, h'⟩⟩
  have size : Shell.size (F.mergeSort (lineOrder false)) = Shell.size F := (perm.map fun a : Text => a.length + 1).sum_nat
  have spec : Glob.spec d p μ.1 = if F = [] then [1] else if F.any (·.head? = some 45) then [2] else 0 :: F.flatMap (· ++ [10]) := by unfold Glob.spec; rw [hF]
  have act1 : ∀ (x : Text) (n l t e : UInt64) (s : S), rd x e = 0 → act x (1 : UInt8).toUInt64 n 3 l t e s = sorts x t e l n s := fun x n l t e s h => by unfold act; rw [h]; rfl
  have act2 : ∀ (x : Text) (n l t e : UInt64) (s : S), rd x e = 1 → act x (1 : UInt8).toUInt64 n 3 l t e s = rest x t e l (alone s) := fun x n l t e s h => by unfold act; rw [h]; rfl
  have act3 : ∀ (x : Text) (n l t e : UInt64) (s : S), rd x e = 2 → act x (1 : UInt8).toUInt64 n 3 l t e s = ends x 8 s := fun x n l t e s h => by unfold act; rw [h]; rfl
  have act4 : ∀ (x : Text) (n l t e : UInt64) (s : S), rd x e ≠ 2 → act x (0 : UInt8).toUInt64 n 3 l t e s = ends x 5 s := fun x n l t e s h => by unfold act; simp [h]
  cases h with
  | bigglob b kn hnn hlong hk =>
    rw [G, spec] at hlong
    have F0 : ¬ F = [] := fun z => by rw [if_pos z] at hlong; simp at hlong
    rw [if_neg F0] at hlong
    have F1 : ¬ F.any (·.head? = some 45) = true := fun z => by rw [if_pos z] at hlong; simp at hlong
    rw [if_neg F1, List.length_cons, lines_size] at hlong
    obtain ⟨t', e', s', g1, g2, g3, -, g5, g6, g7, g8⟩ := K2 0 b kn [] hk (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g8 ⊢
    have x'l : (eventB 0 b kn ++ sb).length < 2 ^ 28 := by simp [eventB, le4]; omega
    generalize eventB 0 b kn ++ sb = x' at *
    have z : rd x' e' ≠ 2 := by have := g3.nil_eq; rw [this, rd_out (by rw [Parse.len_eq (by omega)]; omega)]; decide
    obtain ⟨-, ⟨m', sm', -⟩, -⟩ := g8
    rw [g1, act4 _ _ _ _ _ _ z]
    have E : worth W A k li o (Shell.flat σ w) (F.mergeSort (lineOrder false)) σ = .error (reason 5, σ) := by
      unfold worth; rw [if_neg (fun z => F0 (by rw [z] at perm; exact List.nil_perm.1 perm)), if_neg (by rw [any]; exact F1), if_pos (by rw [size]; show 60000 < _; omega)]; rfl
    rw [E]; exact stop_leads (by omega) (by simp) sm'.v sm'.ok sm'.vm _ (by simpa using hran)
  | glob b hnn hshort =>
    rw [G, spec] at hshort ⊢
    have go : ∀ S : Text, S.length ≤ 900001 → S ≠ [] → ∃ t' e' s', Script.m (eventB 1 b S.length ++ (sb ++ S.take 1)) = act (eventB 1 b S.length ++ (sb ++ S.take 1)) (1 : UInt8).toUInt64 (UInt64.ofNat S.length) 3 l t' e' s' ∧ (eventB 1 b S.length ++ (sb ++ S.take 1)).length < 2 ^ 28 ∧ Seg (eventB 1 b S.length ++ (sb ++ S.take 1)) t' e' T ∧
        rd (eventB 1 b S.length ++ (sb ++ S.take 1)) e' = (S.headD 0).toUInt64 ∧ s'.ex = 0 ∧ Stands (eventB 1 b S.length ++ (sb ++ S.take 1)) t' e' l { s' with ex := 2 } (.word A o w li k σ) := fun S h h' => by
      obtain ⟨c, S, rfl⟩ := List.exists_cons_of_ne_nil h'
      have x'l : (eventB 1 b (c :: S).length ++ (sb ++ (c :: S).take 1)).length < 2 ^ 28 := by simp [eventB, le4]; omega
      obtain ⟨t', e', s', g1, g2, g3, -, g5, -, -, g8⟩ := K2 1 b (c :: S).length ((c :: S).take 1) (by omega) (by omega)
      exact ⟨t', e', s', g1, x'l, g2, one_byte (b := c) (r := []) g3, g5, g8⟩
    by_cases F0 : F = []
    · rw [if_pos F0] at hshort ⊢
      obtain ⟨t', e', s', g1, g2, g3, g4, g5, g6⟩ := go [1] (by simp) (by simp)
      rw [g1, act2 _ _ _ _ _ _ g4]
      have E : worth W A k li o (Shell.flat σ w) (F.mergeSort (lineOrder false)) σ = (do let (o, σ) ← fill W σ (o ++ [.text (Shell.flat σ w)]) li; after W A k o σ) := by unfold worth; rw [F0, List.mergeSort_nil]; rfl
      rw [E]; exact alone_leads IH _ g2 g3 hT g6 hN (by simpa using hran)
    rw [if_neg F0] at hshort ⊢
    by_cases F1 : F.any (·.head? = some 45) = true
    · rw [if_pos F1] at hshort ⊢
      obtain ⟨t', e', s', g1, g2, g3, g4, g5, g6⟩ := go [2] (by simp) (by simp)
      obtain ⟨-, ⟨m', sm', -⟩, -⟩ := g6
      rw [g1, act3 _ _ _ _ _ _ g4]
      have E : worth W A k li o (Shell.flat σ w) (F.mergeSort (lineOrder false)) σ = .error (reason 8, σ) := by
        unfold worth; rw [if_neg (fun z => F0 (by rw [z] at perm; exact List.nil_perm.1 perm)), if_pos (by rw [any]; exact F1)]; rfl
      rw [E]; exact stop_leads (by omega) (by simp) sm'.v sm'.ok sm'.vm _ (by simpa using hran)
    · rw [if_neg F1] at hshort ⊢
      obtain ⟨t', e', s', g1, g2, g3, g4, g5, g6⟩ := go _ hshort (by simp)
      rw [g1, act1 _ _ _ _ _ _ g4]
      exact sorts_leads IH (μ := (μ.1, 0 :: F.flatMap (· ++ [10]))) g2 g3 hT g6 hN (by simpa using hran) F0 (Bool.eq_false_iff.2 F1) Fb F10 rfl hshort
theorem fill_word (W : World) (σ : State) (o : List Out) (w : Word) (li : List In) : fill W σ o (.word w :: li) = (do let (a, σ) ← Shell.expand W σ (codeOs o).length w; fill W σ (o ++ a.map .text) li) := rfl
/-- what a word with a `*` means, when the work for its directory was there -/
theorem mean_word {W : World} {A : Aim} {o : List Out} {w : Word} {li : List In} {k : List K} {σ σ1 : State} (ns : Shell.noStar w = false) (sz : (codeOs o).length + (Shell.value σ w).length + 1 ≤ 60000) {nm : List Text} {c : Nat}
    (hn : W.names (Shell.cut σ w).1 = some (nm, c)) (hp : Shell.pay σ c = .ok σ1) (hf : ∀ a, Shell.found W σ1 w a = Shell.found W σ w a) : mean W (.word A o w li k σ) = worth W A k li o (Shell.flat σ w) (Shell.found W σ w nm) σ1 := by
  unfold mean worth; dsimp only; rw [fill_word, expand_star W σ _ ns sz hn hp hf]
  generalize Shell.found W σ w nm = F
  generalize (if F = [] then _ else _ : Except (Text × State) (List Text × State)) = r
  cases r <;> rfl
theorem mean_stop {W : World} {A : Aim} {o : List Out} {w : Word} {li : List In} {k : List K} {σ : State} {c : Text × State} (h : Shell.expand W σ (codeOs o).length w = .error c) : mean W (.word A o w li k σ) = .error c := by
  unfold mean; dsimp only; rw [fill_word, h]; rfl
theorem act_big (x : Text) (n l t e : UInt64) (s : S) : act x (3 : UInt8).toUInt64 n 2 l t e s = ends x 7 s := by unfold act; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide)]
theorem act_no (x : Text) (n l t e : UInt64) (s : S) : act x (2 : UInt8).toUInt64 n 2 l t e s = (if (pay 65536 s).ex != 0 then ends x 9 (pay 65536 s) else rest x t e l (alone (pay 65536 s))) := by
  unfold act; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]; dsimp only
  rw [if_neg (show ¬ ((2 : UInt8).toUInt64 == 1) = true by decide)]; split; rfl; rw [if_neg (show ¬ ((2 : UInt8).toUInt64 == 1) = true by decide)]
theorem act_dir (x : Text) (n l t e : UInt64) (s : S) : act x (1 : UInt8).toUInt64 n 2 l t e s = (if (pay (65536 + 8 * n) s).ex != 0 then ends x 9 (pay (65536 + 8 * n) s) else fits x t e l n (pay (65536 + 8 * n) s)) := by
  unfold act; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]; dsimp only
  rw [if_pos (show ((1 : UInt8).toUInt64 == 1) = true by decide)]; split; rfl; rw [if_pos (show ((1 : UInt8).toUInt64 == 1) = true by decide)]
theorem word_leads {D W N} (IH : Below D W N) (fair : Fair D W) {x : Text} {t e l : UInt64} {s : S} {A : Aim} {k : List K} {o : List Out} {w : Word} {li : List In} {σ : State} (μ : Text × Text) {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (st : Stands x t e l s (.word A o w li k σ)) (hN : left σ < N + 1) (hran : σ.ran = ran) :
    ∃ a : Ask, on x t e l s = a.bytes ∧ Leads D W a μ ran (mean W (.word A o w li k σ)) := by
  have lx := seg.le
  obtain ⟨⟨k0, σ0, m0, sm0, ok0⟩, -, -, f4⟩ := facts st (by simp) (by simp)
  have sl := stack_len k0 ok0; have hl : l.toNat ≤ 60000 := by rw [sm0.l]; exact sm0.lm
  obtain ⟨K1, K2⟩ := kept seg st 2 (by decide) (by simp) (by simp)
  have SL : (stateB 2 l t s T).length ≤ 700000 := st_len (by rw [sm0.v]; have := sm0.vm; omega) (by rw [sm0.s]; have := sm0.hm; omega) f4 (by omega)
  generalize stateB 2 l t s T = sb at *
  have st0 := st
  obtain ⟨ex, ⟨m, sm, oka⟩, okk, sp, sq, sr, ns, okw, hli, oo, sz, tp⟩ := st0
  obtain ⟨d, p, e1, e2, e3, e4, e5, e6, e7, e8⟩ := parts sm.ok okw
  rw [e1] at sr
  obtain ⟨c1, c2, c3⟩ := cuts (o := codeOs o) (d := d) (p := p) (by rw [← sr]; omega) e4 e5
  rw [← sr, ← sq] at c1 c2 c3
  have pl : (if d = [] then [47] else d).length ≤ 60001 := by split; simp; omega
  have q1 : on x t e l s = (Ask.dir sb (if d = [] then [47] else d)).bytes := by
    unfold on; dsimp only; rw [ex, if_neg (by decide), if_pos (by rfl), K1, app_eq _ _ _ c2 c2.fuel]
    have b1 : (if len (sb ++ d) == len sb then put (sb ++ d) 47 else sb ++ d) = sb ++ (if d = [] then [47] else d) := by
      have b2 : (len (sb ++ d) = len sb) ↔ d = [] := by
        rw [← UInt64.toNat_inj, Parse.len_eq (by simp; omega), Parse.len_eq (by omega), List.length_append, ← List.length_eq_zero_iff]; omega
      by_cases q : d = []
      · rw [if_pos (by simp [q]), if_pos q, q]; simp [put_eq]
      · rw [if_neg (by simpa [b2] using q), if_neg q]
    rw [b1]; generalize (if d = [] then [47] else d) = pa at *
    rw [show len (sb ++ pa) - len sb = num pa from mid_len sb.length _ _ (by omega) (by simp) (by omega)]; rfl
  have nm : W.names (Shell.cut σ w).1 = match D (if d = [] then [47] else d) with | none => some ([], Shell.look) | some t => if t.length ≤ 900000 then some (Prompt.namesIn t, Shell.reading t) else none := by rw [fair.names, e2]; rfl
  have last : (if d = [] then [47] else d).getLast? = some 47 := by rcases e4 with rfl | ⟨d', rfl⟩; rfl; rw [if_neg (by simp)]; simp
  have nl : ∀ t, D (if d = [] then [47] else d) = some t → 10 ∉ d := fun t h z => by
    have := fair.line _ t h; rw [if_neg (List.ne_nil_of_mem z)] at this; exact this z
  -- the work for the directory
  have work : ∀ {x' t' e' : _} {s' : S} (c : UInt64) (n : Nat), c.toNat = n → n < 2 ^ 40 → 1 ≤ n → x'.length < 2 ^ 32 → s'.ex = 0 → Stands x' t' e' l { s' with ex := 2 } (.word A o w li k σ) →
      (∃ s1 : S, ∃ σ1 : State, pay c s' = s1 ∧ s1.ex = 0 ∧ Shell.pay σ n = .ok σ1 ∧ (∀ a, Shell.found W σ1 w a = Shell.found W σ w a) ∧ Shell.flat σ1 w = Shell.flat σ w ∧ (Shell.cut σ1 w) = Shell.cut σ w ∧ left σ1 < N ∧ σ1.ran = ran ∧ Stands x' t' e' l { s1 with ex := 2 } (.word A o w li k σ1)) ∨
      ((pay c s').ex ≠ 0 ∧ Shell.pay σ n = .error (reason 9, σ) ∧ ∀ μ, ∃ a : Ask, ends x' 9 (pay c s') = a.bytes ∧ Leads D W a μ ran (.error (reason 9, σ))) := fun {x' t' e' s'} c n hc hn n1 hx' ex' st' => by
    obtain ⟨-, ⟨m', sm', -⟩, -⟩ := id st'
    rcases pay_eq (s := s') sm'.wk sm'.wm c n hc hn with ⟨-, g1, g2, g3, g4⟩ | ⟨-, g1, g2⟩
    · refine .inl ⟨_, _, g1, ex', g4, fun _ => rfl, rfl, rfl, ?_, hran, work_stands st' g2 g3⟩
      have := left_less g3 n1 { σ with work := σ.work + n } rfl rfl; omega
    · refine .inr ⟨by rw [g1]; exact (by decide : (9 : UInt64) ≠ 0), g2, fun μ => ?_⟩
      rw [g1]; exact stop_leads hx' (by simp) (s := { s' with ex := 9 }) sm'.v sm'.ok sm'.vm μ hran
  rw [q1]; clear q1
  generalize (if d = [] then [47] else d) = pa at *
  refine ⟨_, rfl, .next (by show sb.length ≤ _; omega) ?_ fun x' μ' r h => ?_⟩
  · cases h : D pa with
    | none => exact ⟨_, _, _, .nodir 0 0 h (by decide)⟩
    | some t => by_cases q : t.length ≤ 900000
                · exact ⟨_, _, _, .dir 0 [] h q⟩
                · exact ⟨_, _, _, .bigdir 0 0 h (by omega) (by decide)⟩
  have stuck : Shell.expand W σ (codeOs o).length w = match W.names (Shell.cut σ w).1 with
      | none => .error (reason 7, σ)
      | some (nm, c) => (Shell.pay σ c >>= fun σ => if Shell.found W σ w nm = [] then .ok ([Shell.flat σ w], σ) else if (Shell.found W σ w nm).any (·.head? = some 45) then .error (reason 8, σ) else if Shell.room < (codeOs o).length + Shell.size (Shell.found W σ w nm) then .error (Shell.many, σ) else .ok (Shell.found W σ w nm, σ)) := by
    have fl : (Shell.flat σ w).length = (Shell.value σ w).length := by simp [Shell.flat]
    rw [Shell.expand]; dsimp only; rw [if_neg (by rw [fl]; show ¬ 60000 < _; omega), ns, if_neg (by decide)]
    cases W.names (Shell.cut σ w).1 with
    | none => rfl
    | some a =>
      obtain ⟨nm, c⟩ := a; dsimp only
      · cases h : Shell.pay σ c with
        | error e => rfl
        | ok σ1 => obtain rfl : σ1 = { σ with work := σ.work + c } := by unfold Shell.pay at h; split at h; cases h; exact (Except.ok.inj h).symm
                   rfl
  cases h with
  | bigdir b n hD hlong hn =>
    obtain ⟨t', e', s', g1, g2, g3, -, g5, g6, g7, g8⟩ := K2 3 b n [] hn (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g8 ⊢
    obtain ⟨-, ⟨m', sm', -⟩, -⟩ := g8
    rw [g1, act_big]
    rw [hD] at nm; dsimp only at nm; rw [if_neg (by omega)] at nm; rw [nm] at stuck
    rw [mean_stop stuck]; exact stop_leads (by simp [eventB, le4]; omega) (by simp) sm'.v sm'.ok sm'.vm _ (by simpa using hran)
  | nodir b n hD hn =>
    obtain ⟨t', e', s', g1, g2, g3, -, g5, g6, g7, g8⟩ := K2 2 b n [] hn (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g8 ⊢; rw [ex] at g8
    have x'l : (eventB 2 b n ++ sb).length < 2 ^ 28 := by simp [eventB, le4]; omega
    rw [hD] at nm; dsimp only at nm
    rw [g1, act_no]
    generalize eventB 2 b n ++ sb = x' at *
    rcases work (x' := x') 65536 Shell.look rfl (by decide) (by decide) (by omega) g5 g8 with ⟨s1, σ1, w1, w2, w3, w4, w5, w5', w6, w7, w8⟩ | ⟨w1, w2, w3⟩
    · rw [w1, if_neg (by rw [w2]; decide), mean_word ns sz nm w3 w4, show Shell.found W σ w [] = [] by simp [Shell.found]]
      have E : worth W A k li o (Shell.flat σ w) [] σ1 = (do let (o, σ) ← fill W σ1 (o ++ [.text (Shell.flat σ1 w)]) li; after W A k o σ) := by rw [w5]; unfold worth; rw [if_pos rfl]; rfl
      rw [E]; exact alone_leads IH _ x'l g2 hT w8 w6 (by simpa using w7)
    · rw [if_pos (by simpa using w1)]
      rw [nm] at stuck; simp only [w2] at stuck
      rw [mean_stop stuck]; simpa using w3 _
  | dir b raw hD hshort =>
    rename_i dt
    obtain ⟨t', e', s', g1, g2, g3, -, g5, g6, g7, g8⟩ := K2 1 b dt.length [] (by omega) (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g8 ⊢; rw [ex] at g8
    have x'l : (eventB 1 b dt.length ++ sb).length < 2 ^ 28 := by simp [eventB, le4]; omega
    have nl := nl dt hD
    rw [hD] at nm; dsimp only at nm; rw [if_pos hshort] at nm
    rw [g1, act_dir]
    generalize eventB 1 b dt.length ++ sb = x' at *
    have cw : (65536 + 8 * UInt64.ofNat dt.length).toNat = Shell.reading dt := by rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']; simp [Shell.reading, Shell.look]; omega
    rcases work (x' := x') _ _ cw (by simp [Shell.reading, Shell.look]; omega) (by simp [Shell.reading, Shell.look]; omega) (by omega) g5 g8 with ⟨s1, σ1, w1, w2, w3, w4, w5, w5', w6, w7, w8⟩ | ⟨w1, w2, w3⟩
    · rw [w1, if_neg (by rw [w2]; decide), mean_word ns sz nm w3 w4, ← w4, ← w5]
      exact fits_leads IH fair (μ := (dt, raw)) x'l g2 hT w8 w6 (by simpa using w7) hshort (fair.big _ _ hD last) (.inr (by rw [w5', e2]; exact nl))
    · rw [if_pos (by simpa using w1)]
      rw [nm] at stuck; simp only [w2] at stuck
      rw [mean_stop stuck]; simpa using w3 _
/-! ## A pipeline, and all together -/
theorem act_ran (x : Text) (n l t e : UInt64) (s : S) : act x (1 : UInt8).toUInt64 n 5 l t e s = goes x t e l { s with st := rd x 1, wk := most - n } := by
  unfold act; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
theorem act_much (x : Text) (n l t e : UInt64) (s : S) : act x (0 : UInt8).toUInt64 n 5 l t e s = ends x 9 s := by
  unfold act; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
theorem pipe_leads {D W N} (IH : Below D W N) {x : Text} {t e l : UInt64} {s : S} {o : List Out} {n : Nat} {k : List K} {σ : State} (μ : Text × Text) {ran : List Ran} {T : Text}
    (hx : x.length < 2 ^ 28) (seg : Seg x t e T) (hT : T.length < 7 * (1000 + l.toNat)) (st : Stands x t e l s (.pipe o n k σ)) (hN : left σ < N + 1) (hran : σ.ran = ran) :
    ∃ a : Ask, on x t e l s = a.bytes ∧ Leads D W a μ ran (mean W (.pipe o n k σ)) := by
  subst hran
  have lx := seg.le
  obtain ⟨⟨k0, σ0, m0, sm0, ok0⟩, -, -, f4⟩ := facts st (by simp) (by simp)
  have sl := stack_len k0 ok0; have hl : l.toNat ≤ 60000 := by rw [sm0.l]; exact sm0.lm
  obtain ⟨K1, K2⟩ := kept seg st 5 (by decide) (by simp) (by simp)
  have SL : (stateB 5 l t s T).length ≤ 700000 := st_len (by rw [sm0.v]; have := sm0.vm; omega) (by rw [sm0.s]; have := sm0.hm; omega) f4 (by omega)
  have cutS : stateB 5 l t s T = (numsB 5 l t T.length s ++ (s.v ++ s.s)) ++ (s.r ++ T) := by simp [stateB]
  generalize stateB 5 l t s T = sb at *
  obtain ⟨ex, sm, okk, sp, sr, ol, oo, n1, tp⟩ := id st
  have lf : (most - s.wk).toNat = 67108864 - σ.work := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [sm.wk]; exact sm.wm)), sm.wk]; rfl
  have at_ : (len sb - (e - t) - len s.r).toNat = (numsB 5 l t T.length s ++ (s.v ++ s.s)).length := by
    have h1 := congrArg List.length cutS; simp only [List.length_append] at h1 ⊢
    have h2 : (e - t).toNat = T.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    have h3 := Parse.len_eq (x := sb) (by omega); have h4 := Parse.len_eq (x := s.r) (by omega)
    have h5 : (len sb - (e - t)).toNat = sb.length - T.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  refine ⟨.pipe sb (len sb - (e - t) - len s.r) (codeOs o) (most - s.wk), by unfold on; dsimp only; rw [ex, if_pos (by rfl), K1, sr]; rfl, .next ⟨by omega, _, _, by rw [← sr]; exact cutS, at_⟩ ?_ fun x' μ' r h => ?_⟩
  · by_cases q : (Shell.result W σ.ran.length (back o)).work ≤ (most - s.wk).toNat
    · exact ⟨_, _, _, .pipe o μ rfl oo q⟩
    · exact ⟨_, _, _, .stopped o 0 0 μ rfl oo (by omega) (by decide)⟩
  cases h with
  | pipe o' m' hr oo' hw =>
    obtain rfl := codeOs_inj _ _ oo oo' hr
    generalize hg : Shell.result W σ.ran.length (back o) = g at *
    rw [lf] at hw ⊢
    obtain ⟨t', e', s', g1, g2, g3, g4, g5, g6, g7, g8⟩ := K2 1 g.status (67108864 - σ.work - g.work) [] (by omega) (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g4 g8
    have x'l : (eventB 1 g.status (67108864 - σ.work - g.work) ++ sb).length < 2 ^ 28 := by simp [eventB, le4]; omega
    rw [g1, act_ran, g4]
    generalize eventB 1 g.status (67108864 - σ.work - g.work) ++ sb = x' at *
    obtain ⟨-, sm', okk', sp', sr', -, -, -, tp'⟩ := g8
    have wm := sm.wm
    have w1 : (most - UInt64.ofNat (67108864 - σ.work - g.work)).toNat = σ.work + g.work := by
      have : (UInt64.ofNat (67108864 - σ.work - g.work)).toNat = 67108864 - σ.work - g.work := by rw [UInt64.toNat_ofNat']; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [this]; show _ ≤ 67108864; omega)), this]; show 67108864 - _ = _; omega
    have E : mean W (.pipe o n k σ) = mean W (.run k { σ with work := σ.work + g.work, status := g.status, ran := σ.ran ++ [⟨back o, g.status, g.output, g.said⟩], tools := σ.tools + n }) := by
      unfold mean runs; dsimp only; rw [hg, Shell.pay, if_neg (show ¬ Shell.mostWork < σ.work + g.work from (by omega : ¬ 67108864 < σ.work + g.work))]; rfl
    rw [E]
    refine goes_leads IH _ x'l g2 hT hl (P := .run k _) ⟨g5, ⟨rfl, ?_, sm'.tm, w1, by show σ.work + g.work ≤ _; omega, sm'.hd, sm'.he, sm'.hm, sm'.v, sm'.ok, sm'.vm, sm'.s, sm'.l, sm'.lm, sm'.te⟩, okk', sp', tp'⟩ ?_ (by show σ.ran ++ _ = _; rfl)
    · exact sm'.tl
    · have := sm'.tm; unfold left at hN; show (67108864 - (σ.work + g.work)) * 1001 + (1000 - (σ.tools + n)) < N
      have := Nat.mul_le_mul_right 1001 (show 67108864 - (σ.work + g.work) ≤ 67108864 - σ.work by omega); omega
  | stopped o' b n' m' hr oo' hw hn =>
    obtain rfl := codeOs_inj _ _ oo oo' hr
    rw [lf] at hw
    obtain ⟨t', e', s', g1, g2, g3, g4, g5, g6, g7, g8⟩ := K2 0 b n' [] hn (by simp [eventB, le4]; omega)
    rw [List.append_nil] at g1 g2 g3 g4 g8 ⊢
    obtain ⟨-, sm', -⟩ := g8
    have E : mean W (.pipe o n k σ) = .error (reason 9, σ) := by unfold mean runs; dsimp only; rw [Shell.pay, if_pos (show Shell.mostWork < _ from (by omega : 67108864 < σ.work + (Shell.result W σ.ran.length (back o)).work))]; rfl
    rw [g1, act_much, E]; exact stop_leads (by simp [eventB, le4]; omega) (by simp) sm'.v sm'.ok sm'.vm _ (by simp)
theorem below {D W} (fair : Fair D W) (N : Nat) : Below D W N := by
  induction N with
  | zero => intro x t e l s P μ ran T _ _ _ _ _ h; omega
  | succ N IH =>
    intro x t e l s P μ ran T hx seg hT hl R hN hran
    have lx := seg.le
    rcases R with ⟨σ, rfl, ex, sm⟩ | ⟨st, nr⟩
    · obtain ⟨a, h1, h2, h3⟩ := ends_eq (x := x) (by omega) (k := 1) (.inl rfl) sm.v sm.vm (status := σ.status) (fun _ => sm.st)
      rw [if_pos rfl] at h1 h2
      refine ⟨.over a [], ?_, .over h3 ⟨rfl, hran.symm, h2, sm.ok, sm.vm⟩⟩
      unfold on; dsimp only; rw [ex, if_neg (by decide), if_neg (by decide)]; exact h1
    · cases P with
      | run k σ => exact absurd rfl (nr k σ)
      | word A o w li k σ => exact word_leads IH fair μ hx seg hT st hN hran
      | pipe o n k σ => exact pipe_leads IH μ hx seg hT st hN hran
      | stop why σ =>
        obtain ⟨h1, rfl, h3, h4, h5⟩ := st
        have : on x t e l s = ends x s.ex s := by unfold on; dsimp only; rcases h1 with z | z | z | z <;> rw [z] <;> rfl
        rw [this]; exact stop_leads (by omega) (by rcases h1 with z | z | z | z <;> simp [z]) h3 h4 h5 μ hran
end Script
