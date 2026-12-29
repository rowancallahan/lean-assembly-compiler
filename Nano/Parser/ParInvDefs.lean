/- Nano/Parser/ParInvDefs: def-level machine lemmas (parser lead): the identifier skip `v86`, the def-table lookup `v8`
against box B's `findD`, and the def-start task 60 (`v127`). -/
import Nano.Parser.ParInvValRep
import Nano.Parser.ParInvTy
namespace ParInv
open C BufL ParSpec ParRun

/-- **v86** skips an identifier's spelling: from the first marker cell `a` it stops after the terminator and stores that position
in the cursor h[3] -/
theorem v86_skip : ∀ (nm : List UInt64) (n : Nat) (h : Buf) (a : UInt64), NameSeq h a nm →
    a.toNat + 2 * nm.length < (bget h 7).toNat → nm.length + 1 ≤ n →
    v86 n h a = bset h 3 (a + 2 * nm.length.toUInt64 + 1)
  | [], n + 1, h, a, hs, hl, _ => by
    simp only [NameSeq] at hs
    have ha : a < bget h 7 := by rw [UInt64.lt_iff_toNat_lt]; simpa using hl
    simp [v86, ha, hs]
  | c :: t, n + 1, h, a, hs, hl, hn => by
    simp only [NameSeq] at hs
    obtain ⟨h1, _, h3⟩ := hs
    have ha : a < bget h 7 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl; omega
    have h0 : (bget h (d11 + a) == 0) = false := by rw [h1]; decide
    have a2 : (a + 2).toNat = a.toNat + 2 := by
      have := (bget h 7).toNat_lt; rw [UInt64.toNat_add]; simp at hl ⊢; omega
    have ih := v86_skip t n h (a + 2) h3 (by rw [a2]; simp at hl; omega) (by simp at hn; omega)
    simp only [v86, ha, ite_true, h0, Bool.false_eq_true, ite_false, ih]
    congr 1
    simp [Nat.toUInt64]; grind
  | _, 0, _, _, _, _, hn => by simp at hn

theorem map_toNat_inj : ∀ {a b : List UInt64}, a.map UInt64.toNat = b.map UInt64.toNat → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt64.toNat_inj.mp h.1, map_toNat_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- `idxOf` (the machine's innermost 1-based match) is B's `findD` on the first `j` rows -/
theorem idxOf_findD (tab : List (UInt64 × List UInt64)) (ds : List DefR) (nx : List UInt64) (x : List Nat)
    (hx : nx.map UInt64.toNat = x) (hl : tab.length = ds.length)
    (hn : ∀ i (hi : i < tab.length) (hi' : i < ds.length), (tab[i].2).map UInt64.toNat = (ds[i]'hi').name) :
    ∀ j, j ≤ ds.length → idxOf tab nx j = ((findD (ds.take j) x).map (· + 1)).getD 0
  | 0, _ => by simp [idxOf, findD]
  | j + 1, hj => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, findD_snoc]
    simp only [idxOf]
    have hget : tab.getD j (0, []) = tab[j]'(by omega) := by simp [List.getD, show j < tab.length by omega]
    rw [hget, idxOf_findD tab ds nx x hx hl hn j (by omega)]
    have e := hn j (by omega) (by omega)
    have hlen : (ds.take j).length = j := by simp; omega
    by_cases hq : (tab[j]'(by omega)).2 = nx
    · have : (ds[j]'(by omega)).name = x := by rw [← e, hq, hx]
      simp [hq, this, hlen]
    · have : ¬ (ds[j]'(by omega)).name = x := by
        intro c; apply hq; apply map_toNat_inj; rw [e, c, hx]
      simp [hq, this]

/-- a table of name positions and spellings for the finished rows -/
theorem defTab_of {h : Buf} {st : St} {bb : Bool} (hD : DefsRep h st bb) (h7 : (bget h 7).toNat < 2 ^ 24) :
    ∃ tab : List (UInt64 × List UInt64), tab.length = st.defs.length ∧ DefTabRep h tab ∧
      ∀ i (hi : i < tab.length) (hi' : i < st.defs.length), (tab[i].2).map UInt64.toNat = (st.defs[i]'hi').name := by
  have hlt := hD.defsLe; have hrows := hD.row
  have key : ∀ n, n ≤ st.defs.length → ∃ tab : List (UInt64 × List UInt64), tab.length = n ∧
      (∀ i (hi : i < tab.length) (hi' : i < st.defs.length), bget h (d7 + 8 * i.toUInt64) = (tab[i]).1 ∧
        NameOK h (tab[i]).1 (tab[i]).2 ∧ (tab[i]).2.length < 2 ^ 24 ∧ (tab[i].2).map UInt64.toNat = (st.defs[i]'hi').name) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
    | succ n ih =>
      intro hn
      obtain ⟨tab, hl, ht⟩ := ih (by omega)
      obtain ⟨nm, hok, hmap⟩ := (hrows n (by omega)).1.name.1
      refine ⟨tab ++ [(bget h (d7 + 8 * n.toUInt64), nm)], by simp [hl], fun i hi hi' => ?_⟩
      by_cases hin : i < tab.length
      · rw [List.getElem_append_left hin]; exact ht i hin hi'
      · have hin' : i = n := by simp at hi; omega
        subst hin'
        rw [List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨by simp, hok, ?_, hmap⟩
        obtain ⟨_, _, hb⟩ := hok
        omega
  obtain ⟨tab, hl, ht⟩ := key st.defs.length (Nat.le_refl _)
  exact ⟨tab, hl, fun i hi => ⟨(ht i hi (by omega)).1, (ht i hi (by omega)).2.1, (ht i hi (by omega)).2.2.1⟩,
    fun i hi hi' => (ht i hi hi').2.2.2⟩

theorem defTabRows_of {h : Buf} {st : St} (hD : DefsRep h st true) (h7 : (bget h 7).toNat < 2 ^ 24) :
    ∃ tab : List (UInt64 × List UInt64), tab.length = (rows st).length ∧ DefTabRep h tab ∧
      ∀ i (hi : i < tab.length) (hi' : i < (rows st).length), (tab[i].2).map UInt64.toNat = ((rows st)[i]'hi').name := by
  obtain ⟨tab, hl, hT, hn⟩ := defTab_of hD h7
  have rc := hD.curRow
  simp only [ite_true] at rc
  obtain ⟨nm, hok, hmap⟩ := rc.1.1.name.1
  refine ⟨tab ++ [(bget h (d7 + 8 * st.defs.length.toUInt64), nm)], by simp [rows, hl], fun i hi => ?_, fun i hi hi' => ?_⟩
  · by_cases hin : i < tab.length
    · rw [List.getElem_append_left hin]; exact hT i hin
    · have : i = st.defs.length := by simp at hi; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [hl, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨by simp, hok, by obtain ⟨_, _, hb⟩ := hok; omega⟩
  · by_cases hin : i < tab.length
    · rw [List.getElem_append_left hin]
      have := hn i hin (by omega)
      simp only [rows]; rw [List.getElem_append_left (by omega)]; exact this
    · have : i = st.defs.length := by simp at hi; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [rows, hl, Nat.sub_self, List.getElem_cons_zero]
      rw [List.getElem_append_right (by omega)]; simp [hmap]

/-- **def lookup through the bucket chains**: among the first `jn` rows (finished defs, and the open one inside a def),
h[22] = index + 1 of the innermost row with the name at `p`, 0 if none; only the scratch cells 22 and 31 change -/
theorem v8_find {h : Buf} {st : St} {bb : Bool} {p : UInt64} {nm : List UInt64} (hD : DefsRep h st bb)
    (h7 : (bget h 7).toNat < 2 ^ 24) (hl : 31 < h.length) (hn : NameOK h p nm) (j : UInt64) (jn : Nat) (hj : j.toNat = jn)
    (hjn : jn ≤ (if bb then rows st else st.defs).length) :
    Same 22 h (v8 h j p) ∧
      bget (v8 h j p) 22 = (((findD ((if bb then rows st else st.defs).take jn) (nm.map UInt64.toNat)).map (· + 1)).getD 0).toUInt64 := by
  have hnm : nm.length < 2 ^ 24 := by obtain ⟨_, _, hb⟩ := hn; omega
  have hlen := hD.len
  have hH := hD.hash
  obtain ⟨tab, htl, hTab, hnames⟩ : ∃ tab : List (UInt64 × List UInt64), tab.length = (if bb then rows st else st.defs).length ∧
      DefTabRep h tab ∧ ∀ i (hi : i < tab.length) (hi' : i < (if bb then rows st else st.defs).length),
        (tab[i].2).map UInt64.toNat = ((if bb then rows st else st.defs)[i]'hi').name := by
    cases bb
    · exact defTab_of hD h7
    · exact defTabRows_of hD h7
  simp only [List.length_map] at hlen
  obtain ⟨hb, hc⟩ := hash_ok (tab := tab) hH (by rw [List.length_map]; exact htl) (fun i hi hi' => by simp only [List.getElem_map]; exact hnames i hi (by simpa using hi')) nm
  obtain ⟨hS, h22⟩ := v8_lookup tab p nm jn h j hj (by omega) (by omega) hl (by omega) hTab hb hc hn hnm
  exact ⟨hS, by rw [h22, idxOf_findD tab _ nm _ rfl htl (fun i hi hi' => hnames i hi hi') _ hjn]⟩

/-- **def lookup**: scanning the finished rows for the identifier at `p` finds nothing iff B's `findD` finds nothing; only the
scratch cells 22 and 31 change -/
theorem v8_findV {h : Buf} {st : St} {bb : Bool} {p : UInt64} {nm : List UInt64} (hD : DefsRep h st bb)
    (h7 : (bget h 7).toNat < 2 ^ 24) (hl : 31 < h.length) (hn : NameOK h p nm) :
    Same 22 h (v8 h (bget h 12) p) ∧
      bget (v8 h (bget h 12) p) 22 = (((findD st.defs (nm.map UInt64.toNat)).map (· + 1)).getD 0).toUInt64 := by
  have e12 := hD.nDefs
  have w := v8_find hD h7 hl hn (bget h 12) st.defs.length e12 (by cases bb <;> simp [rows])
  have t : (if bb then rows st else st.defs).take st.defs.length = st.defs := by cases bb <;> simp [rows]
  rwa [t] at w

theorem v8_findD {h : Buf} {st : St} {bb : Bool} {p : UInt64} {nm : List UInt64} (hD : DefsRep h st bb)
    (h7 : (bget h 7).toNat < 2 ^ 24) (hl : 31 < h.length) (hn : NameOK h p nm) :
    Same 22 h (v8 h (bget h 12) p) ∧
      (bget (v8 h (bget h 12) p) 22 = 0 ↔ findD st.defs (nm.map UInt64.toNat) = none) := by
  obtain ⟨hS, h22⟩ := v8_findV hD h7 hl hn
  refine ⟨hS, ?_⟩
  rw [h22]
  cases hf : findD st.defs (nm.map UInt64.toNat) with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.getD_some, reduceCtorEq, iff_false]
    intro e
    have := congrArg UInt64.toNat e
    have hj := findD_lt hf
    have hl512 := hD.defsLe
    simp [Nat.toUInt64] at this; omega

/-- an identifier token under the cursor -/
theorem tok_id {h ts : Buf} {p : UInt64} {toks : List Tok} (r : TokAt h p toks) (hT : TokensAt h ts) (hc : bget h (d11 + p) = 14) :
    ∃ nm rest, toks = .id (nm.map UInt64.toNat) :: rest ∧ NameOK h p nm ∧ TokAt h (p + 2 + 2 * nm.length.toUInt64) rest := by
  cases r with
  | nil e => exfalso; rw [e, hT.count, hT.sent0] at hc; exact absurd hc (by decide)
  | kw t _ b t5 t14 _ _ => rw [b] at hc; exact absurd hc t14
  | num _ _ b => rw [b] at hc; exact absurd hc (by decide)
  | id nm a x => exact ⟨nm, _, rfl, a, x⟩

/-! ## between defs: the representation without the task stack, current row zero -/
/-- C's `Rep` components except the task stack, with the def table BETWEEN defs (current row zero) -/
structure RepZ (h : Buf) (ts : Buf) (st : St) : Prop where
  tokens : TokensAt h ts
  tsLen : ts.length < 2 ^ 24
  status : bget h 0 = (if st.acc then 2 else 1)
  toks : TokAt h (bget h 3) st.toks
  nx : bget h 11 = st.nx.toUInt64
  binds : BindsRep h st.binds
  defs : DefsRep h st false
  arena : ArenaRep h st.arena st.vals
  ty : ∀ (s : Sh), st.ty = some s → ShapeCode h (bget h 25) s
  stash : ∀ (x : List Nat), st.stash = some x → NameAt h (bget h 29) x
  arm : bget h 30 = b01 st.arm
  sslot : bget h 32 = st.sslot.toUInt64
  out : OutRep h ts st.out

theorem repZ_of {h ts : Buf} {st : St} (r : Rep h ts st [.defs]) : RepZ h ts st ∧ TasksRep h st.arena [.defs] :=
  ⟨{
    tokens := r.tokens, tsLen := r.tsLen, status := r.status, toks := r.toks, nx := r.nx, binds := r.binds, defs := r.defs, arena := r.arena, ty := r.ty,
    stash := r.stash, arm := r.arm, sslot := r.sslot, out := r.out },
    r.tasks⟩

theorem repZ_bounds {h ts : Buf} {st : St} (r : RepZ h ts st) :
    (bget h 7).toNat < 2 ^ 32 ∧ ly%hsh ≤ h.length ∧ st.arena.length ≤ 16384 := by
  have rT := r.tokens; have rts := r.tsLen; have rA := r.arena; have rO := r.out
  exact ⟨by rw [rT.count]; simp; omega, by rw [rO.1]; omega, rA.arenaLe⟩

/-- RepZ only reads cells other than the cursor 3, the task count 5 and the scratch cells 22, 31 (the cursor through `toks`) -/
theorem repZ_frame {h h' ts : Buf} {st : St} {toks' : List Tok} (r : RepZ h ts st)
    (e : ∀ i : UInt64, i.toNat ≠ 3 → i.toNat ≠ 5 → i.toNat ≠ 22 → i.toNat ≠ 31 → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) (hK : TokAt h' (bget h' 3) toks') : RepZ h' ts { st with toks := toks' } := by
  have rT := r.tokens; have rts := r.tsLen; have r0 := r.status; have r3 := r.toks; have r11 := r.nx
  have rB := r.binds; have rD := r.defs; have rA := r.arena; have r25 := r.ty; have r29 := r.stash; have r30 := r.arm
  have r32 := r.sslot; have rO := r.out
  have hn : (bget h 7).toNat < 2 ^ 32 := by rw [rT.count]; simp; omega
  have c : ∀ n : UInt64, n.toNat ≠ 3 → n.toNat ≠ 5 → n.toNat ≠ 22 → n.toNat ≠ 31 → bget h' n = bget h n := e
  have et : TokAgree h h' := ⟨c 7 (by decide) (by decide) (by decide) (by decide), fun i hi => e i (by omega) (by omega) (by omega) (by omega)⟩
  have es : ShTabAgree h h' := fun i a _ => e i (by omega) (by omega) (by omega) (by omega)
  exact {
    tokens := tokensAt_frame rT et rts, tsLen := rts, status := by rw [c 0 (by decide) (by decide) (by decide) (by decide)]; exact r0, toks := hK,
    nx := by rw [c 11 (by decide) (by decide) (by decide) (by decide)]; exact r11,
    binds := binds_frame rB (c 4 (by decide) (by decide) (by decide) (by decide)) (fun i a _ => e i (by omega) (by omega) (by omega) (by omega)) et hn es,
    defs := defs_frame rD (c 12 (by decide) (by decide) (by decide) (by decide)) (c 27 (by decide) (by decide) (by decide) (by decide)) (c 26 (by decide) (by decide) (by decide) (by decide))
      (fun i a _ => e i (by omega) (by omega) (by omega) (by omega)) et hn es,
    arena := arena_frame rA (c 8 (by decide) (by decide) (by decide) (by decide)) (c 9 (by decide) (by decide) (by decide) (by decide))
      (fun i a _ => e i (by omega) (by omega) (by omega) (by omega)) es,
    ty := fun s hs => by rw [c 25 (by decide) (by decide) (by decide) (by decide)]; exact (r25 s hs).frame es,
    stash := fun x hx => by rw [c 29 (by decide) (by decide) (by decide) (by decide)]; exact nameAt_frame et (by omega) (r29 x hx),
    arm := by rw [c 30 (by decide) (by decide) (by decide) (by decide)]; exact r30,
    sslot := by rw [c 32 (by decide) (by decide) (by decide) (by decide)]; exact r32, out := out_frame rO ed }

/-- move the cursor in the between-defs representation -/
theorem repZ_cursor {g ts : Buf} {st : St} (R : RepZ g ts st) (p' : UInt64) {rest : List Tok} (hK : TokAt g p' rest) :
    RepZ (bset g 3 p') ts { st with toks := rest } := by
  obtain ⟨hn, hl, _⟩ := repZ_bounds R
  have cells : ∀ i : UInt64, i.toNat ≠ 3 → bget (bset g 3 p') i = bget g i := fun i a => bget_bset_other _ _ _ _ (by simp; omega)
  have et : TokAgree g (bset g 3 p') := ⟨cells 7 (by decide), fun i hi => cells i (by omega)⟩
  exact repZ_frame R (fun i a _ _ _ => cells i a) (drop_bset0 _ _ _ (by decide))
    (by rw [bget_bset_eq _ _ _ _ rfl (by simp; omega)]; exact tokAt_frame et hn hK)

/-! ## opening a def (task 60's success branch) -/
/-- a row whose own 8 cells and the parameter-code region agree -/
theorem rowRep_frame' {h h' : Buf} {j : Nat} {d : DefR} (r : RowRep h j d)
    (c : ∀ k : UInt64, k.toNat < 8 → bget h' (d7 + 8 * j.toUInt64 + k) = bget h (d7 + 8 * j.toUInt64 + k))
    (cc : RegAgree h h' ly%par ly%shp) (et : TokAgreeN h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') :
    RowRep h' j d := by
  have c0 := c 0 (by decide); simp only [UInt64.add_zero] at c0
  have a0 := r.name; have a1 := r.npw; have a2 := r.nni; have a3 := r.res; have a4 := r.loop; have a6 := r.nparams; have a5 := r.pfit; have ap := r.params
  refine {
    name := by rw [c0]; exact defAt_frameN et (by omega) a0, npw := by rw [c 1 (by decide)]; exact a1,
    nni := by rw [c 2 (by decide)]; exact a2, res := by rw [c 3 (by decide)]; exact a3.frame es,
    loop := by rw [c 4 (by decide)]; exact a4, nparams := by rw [c 6 (by decide)]; exact a6,
    pfit := by rw [c 5 (by decide)]; exact a5, params := fun i hi => ?_ }
  rw [c 5 (by decide), cc _ (by rw [parCell _ _ (by omega)]; omega) (by rw [parCell _ _ (by omega)]; omega)]
  exact (ap i hi).frame es

/-- the cells task 60 writes when it opens def row `j = h[12]` for the name at token position `p`; `z` is the name's bucket
cell: the row is pushed on its chain (slot 7 := the old head, the bucket := row j + 1) -/
def openW (G : Buf) (p z : UInt64) : Buf :=
  let j := bget G 12
  bset (bset (bset (bset (bset (bset (bset (bset (bset (bset G (d7 + 8 * j + 0) p) (d7 + 8 * j + 7) (bget G z)) z (j + 1))
    (d7 + 8 * j + 5) (bget G 27)) (d7 + 8 * j + 2) 0) 4 0) 8 0) 9 0) 11 0) 30 0

theorem rowIdx (j : UInt64) (hj : j.toNat < ly%cap) (k : UInt64) (hk : k.toNat < 8) :
    (d7 + 8 * j + k).toNat = 147520 + 8 * j.toNat + k.toNat := by
  have := defCell j.toNat hj k hk
  have e : j.toNat.toUInt64 = j := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
  rwa [e] at this

/-- a bucket cell -/
def BktZ (z : UInt64) : Prop := ly%hsh ≤ z.toNat ∧ z.toNat < ly%tok

theorem bktZ_of (x : UInt64) : BktZ (d9 + d10 + (x &&& 1023)) := by
  have : x &&& 1023 ≤ 1023 := UInt64.and_le_right
  rw [UInt64.le_iff_toNat_le] at this
  have e := bktCell (x &&& 1023) (by have : (1023 : UInt64).toNat = 1023 := rfl; omega)
  exact ⟨by omega, by have : (1023 : UInt64).toNat = 1023 := rfl; omega⟩

/-- cells task 60 does not write are unchanged -/
theorem openW_other (G : Buf) (p z : UInt64) (hj : (bget G 12).toNat < ly%cap) (i : UInt64)
    (h1 : i.toNat ≠ 4) (h2 : i.toNat ≠ 8) (h3 : i.toNat ≠ 9) (h4 : i.toNat ≠ 11) (h5 : i.toNat ≠ 30)
    (h6 : i.toNat ≠ 147520 + 8 * (bget G 12).toNat) (h7 : i.toNat ≠ 147520 + 8 * (bget G 12).toNat + 2)
    (h8 : i.toNat ≠ 147520 + 8 * (bget G 12).toNat + 5) (h9 : i.toNat ≠ 147520 + 8 * (bget G 12).toNat + 7)
    (h10 : i.toNat ≠ z.toNat) : bget (openW G p z) i = bget G i := by
  have r0 := rowIdx (bget G 12) hj 0 (by decide)
  have r2 := rowIdx (bget G 12) hj 2 (by decide)
  have r5 := rowIdx (bget G 12) hj 5 (by decide)
  have r7 := rowIdx (bget G 12) hj 7 (by decide)
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (5 : UInt64).toNat = 5 from rfl, show (7 : UInt64).toNat = 7 from rfl, Nat.add_zero] at r0 r2 r5 r7
  unfold openW
  rw [bget_bset_other _ _ _ _ (by simp; omega), bget_bset_other _ _ _ _ (by simp; omega), bget_bset_other _ _ _ _ (by simp; omega),
    bget_bset_other _ _ _ _ (by simp; omega), bget_bset_other _ _ _ _ (by simp; omega), bget_bset_other _ _ _ _ (by rw [r2]; omega),
    bget_bset_other _ _ _ _ (by rw [r5]; omega), bget_bset_other _ _ _ _ (by omega), bget_bset_other _ _ _ _ (by rw [r7]; omega),
    bget_bset_other _ _ _ _ (by rw [r0]; omega)]

theorem openW_len (G : Buf) (p z : UInt64) : (openW G p z).length = G.length := by simp [openW, length_bset]

/-- the cells task 60 writes -/
theorem openW_vals (G : Buf) (p z : UInt64) (hj : (bget G 12).toNat < ly%cap) (hz : BktZ z) (hl : ly%tok ≤ G.length) :
    let r := d7 + 8 * bget G 12
    bget (openW G p z) 4 = 0 ∧ bget (openW G p z) 8 = 0 ∧ bget (openW G p z) 9 = 0 ∧ bget (openW G p z) 11 = 0 ∧
    bget (openW G p z) 30 = 0 ∧ bget (openW G p z) r = p ∧ bget (openW G p z) (r + 2) = 0 ∧ bget (openW G p z) (r + 5) = bget G 27 ∧
    bget (openW G p z) 12 = bget G 12 ∧ bget (openW G p z) 27 = bget G 27 ∧
    bget (openW G p z) (r + 7) = bget G z ∧ bget (openW G p z) z = bget G 12 + 1 := by
  intro r
  have r0 := rowIdx (bget G 12) hj 0 (by decide)
  have r2 := rowIdx (bget G 12) hj 2 (by decide)
  have r5 := rowIdx (bget G 12) hj 5 (by decide)
  have r7 := rowIdx (bget G 12) hj 7 (by decide)
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (5 : UInt64).toNat = 5 from rfl, show (7 : UInt64).toNat = 7 from rfl, Nat.add_zero, UInt64.add_zero] at r0 r2 r5 r7
  obtain ⟨z1, z2⟩ := hz
  have L : ∀ (b : Buf) (i v : UInt64), (bset b i v).length = b.length := fun _ _ _ => length_bset _ _ _
  have e12 := openW_other G p z hj 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  have e27 := openW_other G p z hj 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  have hl' : ∀ b : Buf, b.length = G.length → ∀ i : UInt64, i.toNat < ly%tok → i.toNat < b.length := fun b hb i hi => by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e12, e27, ?_, ?_⟩ <;> unfold openW <;> simp only [UInt64.add_zero]
  · rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide),
      bget_bset_other _ _ _ _ (by decide), bget_bset_eq _ _ _ _ rfl (by simp only [L]; (try simp) <;> omega)]
  · rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide),
      bget_bset_eq _ _ _ _ rfl (by simp only [L]; (try simp) <;> omega)]
  · rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_eq _ _ _ _ rfl (by simp only [L]; (try simp) <;> omega)]
  · rw [bget_bset_other _ _ _ _ (by decide), bget_bset_eq _ _ _ _ rfl (by simp only [L]; (try simp) <;> omega)]
  · rw [bget_bset_eq _ _ _ _ rfl (by simp only [L]; (try simp) <;> omega)]
  · rw [bget_bset_other _ _ _ _ (by rw [r0]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r0]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r0]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r0]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r0]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r0, r2]; omega),
      bget_bset_other _ _ _ _ (by rw [r0, r5]; omega), bget_bset_other _ _ _ _ (by rw [r0]; omega),
      bget_bset_other _ _ _ _ (by rw [r0, r7]; omega), bget_bset_eq _ _ _ _ rfl (by rw [r0]; omega)]
  · rw [bget_bset_other _ _ _ _ (by rw [r2]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r2]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r2]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r2]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r2]; (try simp) <;> omega), bget_bset_eq _ _ _ _ rfl (by simp only [L]; rw [r2]; omega)]
  · rw [bget_bset_other _ _ _ _ (by rw [r5]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r5]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r5]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r5]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r5]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r2, r5]; omega),
      bget_bset_eq _ _ _ _ rfl (by simp only [L]; rw [r5]; omega)]
  · rw [bget_bset_other _ _ _ _ (by rw [r7]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r7]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r7]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r7]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [r7]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r2, r7]; omega),
      bget_bset_other _ _ _ _ (by rw [r5, r7]; omega), bget_bset_other _ _ _ _ (by rw [r7]; omega),
      bget_bset_eq _ _ _ _ rfl (by simp only [L]; rw [r7]; omega)]
  · rw [bget_bset_other _ _ _ _ (by (try simp) <;> omega), bget_bset_other _ _ _ _ (by (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by (try simp) <;> omega), bget_bset_other _ _ _ _ (by (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [r2]; omega),
      bget_bset_other _ _ _ _ (by rw [r5]; omega), bget_bset_eq _ _ _ _ rfl (by simp only [L]; omega)]

/-- **open a def**: from the between-defs representation (current row zero) to the representation inside the new def, for any
final heap that agrees with `openW` outside the cursor, the task count and the task records -/
theorem rep_open {G H ts : Buf} {st : St} {fs' : List Frame} {p : UInt64} {x : List Nat} {u : Bool} {toks' : List Tok}
    (R : RepZ G ts st) (hx : DefAt G p x u) (hj : (bget G 12).toNat < ly%cap)

    (z : UInt64) (hzz : d9 + d10 + bktN x = z)
    (ag : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 3 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) → bget H i = bget (openW G p z) i)
    (ed : H.drop ly%tok = G.drop ly%tok) (hK : TokAt H (bget H 3) toks')
    (hT : TasksRep H [] fs') (hD : inDefF fs' = true) :
    Rep H ts { st with toks := toks', cur := DefR.fresh x u, binds := [], vals := [], arena := [], nx := 0, arm := false } fs' := by
  obtain ⟨hn, _, har⟩ := repZ_bounds R
  have hlen : ly%tok ≤ G.length := by rw [R.out.1]; omega
  have hDG := R.defs.hash
  simp only [Bool.false_eq_true, ite_false] at hDG
  have rT := R.tokens; have rts := R.tsLen; have r0 := R.status; have r3 := R.toks; have r11 := R.nx
  have rB := R.binds; have rD := R.defs; have rA := R.arena; have r25 := R.ty; have r29 := R.stash; have r30 := R.arm
  have r32 := R.sslot; have rO := R.out
  have d12 := rD.nDefs; have dlt := rD.defsLe; have d27 := rD.pfreeLe; have drows := rD.row; have dcur := rD.curRow; have dz := rD.zeroAbove; have d0 := rD.pfreeZero
  obtain ⟨ds26, ds, dsd⟩ := rD.shRows
  simp only [Bool.false_eq_true, ite_false] at dcur
  have hjN : (bget G 12).toNat = st.defs.length := d12
  have dlt' : st.defs.length < ly%cap := by omega
  have hz : BktZ z := by rw [← hzz]; exact bktZ_of _
  obtain ⟨v4, v8, v9, v11, v30, vR0, vR2, vR5, v12, v27, vR7, vZ⟩ := openW_vals G p z hj hz hlen
  -- agreement with G outside the written cells
  have oth : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 3 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) → i.toNat ≠ 4 → i.toNat ≠ 8 →
      i.toNat ≠ 9 → i.toNat ≠ 11 → i.toNat ≠ 30 → i.toNat ≠ 147520 + 8 * st.defs.length → i.toNat ≠ 147520 + 8 * st.defs.length + 2 →
      i.toNat ≠ 147520 + 8 * st.defs.length + 5 → i.toNat ≠ 147520 + 8 * st.defs.length + 7 → i.toNat ≠ z.toNat → bget H i = bget G i := by
    intro i a5 a3 a64 a4 a8 a9 a11 a30 b0 b2 b5 b7 bz
    rw [ag i a5 a3 a64]; exact openW_other G p z hj i a4 a8 a9 a11 a30 (by omega) (by omega) (by omega) (by omega) bz
  have big : ∀ i : UInt64, ly%par ≤ i.toNat → i.toNat ≠ z.toNat → bget H i = bget G i := fun i hi hz' =>
    oth i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hz'
  have cell : ∀ i : UInt64, i.toNat < 64 → i.toNat ≠ 3 → i.toNat ≠ 4 → i.toNat ≠ 5 → i.toNat ≠ 8 → i.toNat ≠ 9 → i.toNat ≠ 11 →
      i.toNat ≠ 30 → bget H i = bget G i :=
    fun i hk a3 a4 a5 a8 a9 a11 a30 => oth i a5 a3 (by omega) a4 a8 a9 a11 a30 (by omega) (by omega) (by omega) (by omega)
      (by have := hz.1; omega)
  have et : TokAgreeN G H := ⟨cell 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun i hi _ => big i (by omega) (by have := hz.2; omega)⟩
  have es : ShTabAgree G H := fun i a b => big i (by omega) (by have := hz.1; omega)
  have w : ∀ i : UInt64, (i.toNat = 4 ∨ i.toNat = 8 ∨ i.toNat = 9 ∨ i.toNat = 11 ∨ i.toNat = 30 ∨ i.toNat = 12 ∨ i.toNat = 27) →
      bget H i = bget (openW G p z) i := fun i hi => ag i (by omega) (by omega) (by omega)
  have u : ∀ n : Nat, n < 64 → (n.toUInt64).toNat = n := fun n hn => by simp [Nat.toUInt64]; omega
  -- the row cells
  have rc : ∀ k : UInt64, k.toNat < 8 → bget H (d7 + 8 * st.defs.length.toUInt64 + k) = bget (openW G p z) (d7 + 8 * st.defs.length.toUInt64 + k) :=
    fun k hk => ag _ (by rw [defCell _ dlt' k hk]; omega) (by rw [defCell _ dlt' k hk]; omega) (by rw [defCell _ dlt' k hk]; omega)
  have hj' : bget G 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [d12]; simp [Nat.toUInt64]; omega
  have rz : ∀ k : UInt64, k.toNat < 7 → k.toNat ≠ 0 → k.toNat ≠ 2 → k.toNat ≠ 5 → bget H (d7 + 8 * st.defs.length.toUInt64 + k) = 0 :=
    fun k hk' a0 a2 a5 => by
      have hk : k.toNat < 8 := by omega
      rw [rc k hk, ← hj', openW_other G p z hj _ (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; omega)
        (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; omega)
        (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; omega)
        (by rw [rowIdx _ hj k hk]; omega) (by rw [rowIdx _ hj k hk]; have := hz.1; omega), hj']
      exact dcur dlt' k hk
  refine { tokens := tokensAt_frameN rT et rts, tsLen := rts, status := ?_, toks := hK, nx := ?_, binds := ?_, defs := ?_, arena := ?_, ty := ?_, stash := ?_, arm := ?_, sslot := ?_, out := ?_, tasks := hT }
  · rw [cell 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r0
  · rw [w 11 (by decide), v11]; rfl
  · exact ⟨by rw [w 4 (by decide), v4]; rfl, by simp, fun i hi => absurd hi (by simp)⟩
  · rw [hD]
    refine {
      nDefs := by rw [w 12 (by decide), v12]; exact d12, defsLe := dlt, pfreeLe := by rw [w 27 (by decide), v27]; exact d27,
      row := fun j hj => ?_, curRow := ?_, below := ?_, zeroAbove := fun j h1 h2 => ?_, pfreeZero := fun i h1 h2 => ?_, shRows := ?_, hashRows := ?_ }
    · have hj : j < st.defs.length := hj
      obtain ⟨rr, rs⟩ := drows j hj
      refine ⟨rowRep_frame' rr (fun k hk => ?_) (fun i a b => big i a (by have := hz.1; omega)) et hn es, ?_⟩
      · exact oth _ (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega)
          (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega)
          (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega)
          (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; omega)
          (by rw [defCell j (by omega) k hk]; omega) (by rw [defCell j (by omega) k hk]; have := hz.1; omega)
      · rw [w 27 (by decide), v27, oth (d7 + 8 * j.toUInt64 + 5) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; have := hz.1; (try simp) <;> omega)]
        exact rs
    · simp only [ite_true]
      rw [hj'] at vR0 vR2 vR5
      have c0 : bget H (d7 + 8 * st.defs.length.toUInt64) = p := by
        have := rc 0 (by decide); simp only [UInt64.add_zero] at this; rw [this]; exact vR0
      have c2 : bget H (d7 + 8 * st.defs.length.toUInt64 + 2) = 0 := by rw [rc 2 (by decide)]; exact vR2
      have c5 : bget H (d7 + 8 * st.defs.length.toUInt64 + 5) = bget G 27 := by rw [rc 5 (by decide)]; exact vR5
      refine ⟨⟨{
        name := ?_, npw := ?_, nni := ?_, res := ?_, loop := ?_, nparams := ?_, pfit := ?_,
        params := fun i hi => absurd hi (by simp [DefR.fresh]) }, ?_⟩, dlt'⟩
      · rw [c0]; exact defAt_frameN et (by omega) hx
      · rw [rz 1 (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [c2]; rfl
      · rw [rz 3 (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [rz 4 (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [rz 6 (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [c5]; simp [DefR.fresh]; omega
      · rw [c5, w 27 (by decide), v27]; simp [DefR.fresh]
    · intro _ j hj
      have hj : j < st.defs.length := hj
      have rs := (drows j hj).2
      rw [hj'] at vR5
      rw [rc 5 (by decide), vR5, oth (d7 + 8 * j.toUInt64 + 5) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega) (by rw [defCell j (by omega) 5 (by decide)]; (try simp) <;> omega)
          (by rw [defCell j (by omega) 5 (by decide)]; have := hz.1; (try simp) <;> omega)]
      exact rs
    · have h1 : st.defs.length < j := h1
      exact fun k hk => by
        rw [oth _ (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega)
          (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega)
          (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega)
          (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega) (by rw [defCell j h2 k hk]; omega)
          (by rw [defCell j h2 k hk]; have := hz.1; omega)]
        exact dz j h1 h2 k hk
    · rw [w 27 (by decide), v27] at h1
      have e : (d6 + i.toUInt64).toNat = ly%par + i := by
        rw [UInt64.toNat_add]; simp [Nat.toUInt64, show (d6 : UInt64).toNat = ly%par from rfl]; omega
      rw [big _ (by rw [e]; omega) (by rw [e]; have := hz.1; omega)]
      exact d0 i h1 h2
    · have c26 : bget H 26 = bget G 26 := cell 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨by rw [c26]; exact ds26, fun k h1 h2 => by
        rw [big _ (by rw [shRow0 k h2]; omega) (by rw [shRow0 k h2]; have := hz.1; omega)]; exact ds k (by rw [← c26]; exact h1) h2, fun k hk => by
        rw [c26] at hk
        obtain ⟨l, r, sa, sb, sw⟩ := dsd k hk
        have cq : ∀ q : UInt64, q.toNat < 3 → bget H (d6 + d8 + 3 * k.toUInt64 + q) = bget G (d6 + d8 + 3 * k.toUInt64 + q) :=
          fun q hq => big _ (by rw [shRowK k (by omega) q hq]; omega) (by rw [shRowK k (by omega) q hq]; have := hz.1; omega)
        have cq0 := cq 0 (by decide); simp only [UInt64.add_zero] at cq0
        exact ⟨l, r, by rw [cq0]; exact sa.frame es, by rw [cq 1 (by decide)]; exact sb.frame es, by rw [cq 2 (by decide)]; exact sw⟩⟩
    · -- the new row on its bucket chain
      have hb := hashRep_snoc (ns := st.defs.map DefR.name) x hDG
        (fun b hb hne => by
          rw [big _ (by rw [bktCell b hb]; omega) (by
            rw [bktCell b hb, ← hzz, bktCell (bktN x) (bkt_lt _)]; intro e; exact hne (UInt64.toNat_inj.mp (by omega)))])
        (by rw [hzz, ag z (by have := hz.1; omega) (by have := hz.1; omega) (by have := hz.1; omega), vZ, hj']; simp)
        (fun i hi => by
          have hi' : i < ly%cap := by simp at hi; omega
          exact oth _ (by rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; omega)
            (by rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; omega)
            (by rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; omega) (by simp at hi; rw [slot7Cell i hi']; omega)
            (by simp at hi; rw [slot7Cell i hi']; omega) (by simp at hi; rw [slot7Cell i hi']; omega)
            (by simp at hi; rw [slot7Cell i hi']; omega) (by rw [slot7Cell i hi']; have := hz.1; omega))
        (by simp only [List.length_map]; rw [rc 7 (by decide), ← hj', hzz]; exact vR7)
      simpa [rows, DefR.fresh] using hb
  · exact ArenaRepI.rep (I := fun _ => []) {
      nArena := by rw [w 9 (by decide), v9]; rfl, arenaLe := by simp, nVals := by rw [w 8 (by decide), v8]; rfl, valsLe := by simp,
      recs := fun u hu => absurd hu (by simp), ops := fun k hk => absurd hk (by simp), opsInj := fun k1 _ h1 => absurd h1 (by simp),
      opsSep := fun k1 _ h1 => absurd h1 (by simp) }
  · intro s hs
    rw [cell 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (r25 s hs).frame es
  · intro y hy
    rw [cell 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact nameAt_frameN et (by omega) (r29 y hy)
  · rw [w 30 (by decide), v30]; rfl
  · rw [cell 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r32
  · exact out_frameT rO ed

/-! ## task 60 -/

/-- a token list at the end of the token region is empty -/
theorem tokAt_end {h : Buf} {p : UInt64} {toks : List Tok} (r : TokAt h p toks) (he : p = bget h 7) : toks = [] := by
  cases r with
  | nil _ => rfl
  | kw _ hp => rw [he] at hp; exact absurd hp (by simp)
  | num _ hp => rw [he] at hp; exact absurd hp (by simp)
  | id _ hn =>
    obtain ⟨_, _, hb⟩ := hn
    rw [he] at hb; omega

/-- task 60's write sequence, as Par1 spells it, is `openW` (bucket cell `z` of the name, read after the first write) -/
theorem openW_eq (G : Buf) (x : UInt64) (hj : (bget G 12).toNat < ly%cap) :
    (let h := bset G (d7 + 8 * bget G 12 + 0) x
     let z41 := d9 + d10 + (v84 16777216 h (x + 1) 0 &&& 1023)
     let h := bset h (d7 + 8 * bget h 12 + 7) (bget h z41)
     let h := bset h z41 (bget h 12 + 1)
     let h := bset h (d7 + 8 * bget h 12 + 5) (bget h 27)
     let h := bset h (d7 + 8 * bget h 12 + 2) 0
     bset (bset (bset (bset (bset h 4 0) 8 0) 9 0) 11 0) 30 0) =
    openW G x (d9 + d10 + (v84 16777216 (bset G (d7 + 8 * bget G 12 + 0) x) (x + 1) 0 &&& 1023)) := by
  simp only []
  generalize hz : d9 + d10 + (v84 16777216 (bset G (d7 + 8 * bget G 12 + 0) x) (x + 1) 0 &&& 1023) = z
  have bz : BktZ z := by rw [← hz]; exact bktZ_of _
  have r0 := rowIdx (bget G 12) hj 0 (by decide)
  have r7 := rowIdx (bget G 12) hj 7 (by decide)
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (7 : UInt64).toNat = 7 from rfl, Nat.add_zero] at r0 r7
  have a12 : bget (bset G (d7 + 8 * bget G 12 + 0) x) 12 = bget G 12 := bget_bset_other _ _ _ _ (by rw [r0]; simp; omega)
  have a27 : bget (bset G (d7 + 8 * bget G 12 + 0) x) 27 = bget G 27 := bget_bset_other _ _ _ _ (by rw [r0]; simp; omega)
  have az : bget (bset G (d7 + 8 * bget G 12 + 0) x) z = bget G z := bget_bset_other _ _ _ _ (by rw [r0]; have := bz.1; omega)
  have b12 : ∀ v, bget (bset (bset G (d7 + 8 * bget G 12 + 0) x) (d7 + 8 * bget G 12 + 7) v) 12 = bget G 12 := fun v => by
    rw [bget_bset_other _ _ _ _ (by rw [r7]; simp; omega), a12]
  have c12 : ∀ v w, bget (bset (bset (bset G (d7 + 8 * bget G 12 + 0) x) (d7 + 8 * bget G 12 + 7) v) z w) 12 = bget G 12 := fun v w => by
    rw [bget_bset_other _ _ _ _ (by have := bz.1; simp; omega), b12]
  have c27 : ∀ v w, bget (bset (bset (bset G (d7 + 8 * bget G 12 + 0) x) (d7 + 8 * bget G 12 + 7) v) z w) 27 = bget G 27 := fun v w => by
    rw [bget_bset_other _ _ _ _ (by have := bz.1; simp; omega), bget_bset_other _ _ _ _ (by rw [r7]; simp; omega), a27]
  have d12 : ∀ v w u, bget (bset (bset (bset (bset G (d7 + 8 * bget G 12 + 0) x) (d7 + 8 * bget G 12 + 7) v) z w)
      (d7 + 8 * bget G 12 + 5) u) 12 = bget G 12 := fun v w u => by
    have r5 := rowIdx (bget G 12) hj 5 (by decide)
    simp only [show (5 : UInt64).toNat = 5 from rfl] at r5
    rw [bget_bset_other _ _ _ _ (by rw [r5]; simp; omega), c12]
  simp only [a12, az, b12, c12, c27, d12, openW]

theorem drop_openW (G : Buf) (p z : UInt64) (hj : (bget G 12).toNat < ly%cap) (hz : BktZ z) :
    (openW G p z).drop ly%tok = G.drop ly%tok := by
  have r0 := rowIdx (bget G 12) hj 0 (by decide)
  have r2 := rowIdx (bget G 12) hj 2 (by decide)
  have r5 := rowIdx (bget G 12) hj 5 (by decide)
  have r7 := rowIdx (bget G 12) hj 7 (by decide)
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (2 : UInt64).toNat = 2 from rfl, show (5 : UInt64).toNat = 5 from rfl,
    show (7 : UInt64).toNat = 7 from rfl, Nat.add_zero] at r0 r2 r5 r7
  have db : ∀ (h : Buf) (i v : UInt64), i.toNat < ly%tok → (bset h i v).drop ly%tok = h.drop ly%tok :=
    fun h i v hi => by simp only [bset]; exact List.drop_set_of_lt hi
  unfold openW
  rw [db _ _ _ (by decide), db _ _ _ (by decide), db _ _ _ (by decide), db _ _ _ (by decide),
    db _ _ _ (by decide), db _ _ _ (by rw [r2]; omega), db _ _ _ (by rw [r5]; omega), db _ _ _ hz.2,
    db _ _ _ (by rw [r7]; omega), db _ _ _ (by rw [r0]; omega)]

theorem drop_v85 : ∀ (n : Nat) (h : Buf) (a b : UInt64), (v85 n h a b).drop ly%hsh = h.drop ly%hsh
  | 0, h, a, b => by simp only [v85]; exact drop_bset0 _ _ _ (by decide)
  | n + 1, h, a, b => by
    simp only [v85]
    split
    · split
      · split
        · split
          · exact drop_bset0 _ _ _ (by decide)
          · split
            · exact drop_v85 n h _ _
            · exact drop_bset0 _ _ _ (by decide)
        · exact drop_bset0 _ _ _ (by decide)
      · exact drop_bset0 _ _ _ (by decide)
    · exact drop_bset0 _ _ _ (by decide)

theorem drop_v83 : ∀ (n : Nat) (h : Buf) (j x c : UInt64), (v83 n h j x c).drop ly%hsh = h.drop ly%hsh
  | 0, h, j, x, c => by simp only [v83]; exact drop_bset0 _ _ _ (by decide)
  | n + 1, h, j, x, c => by
    simp only [v83]
    repeat' split
    all_goals first
      | exact drop_bset0 _ _ _ (by decide)
      | exact drop_v83 n h _ _ _
      | (rw [drop_bset0 _ _ _ (by decide), drop_v85])
      | (rw [drop_v83 n, drop_v85])

theorem drop_v8 (h : Buf) (j x : UInt64) : (v8 h j x).drop ly%hsh = h.drop ly%hsh := drop_v83 _ _ _ _ _

set_option maxHeartbeats 400000 in
/-- **task 60** (`v127`, between defs): validation of the previous def's arena, then either ACCEPT (end of tokens: status 2, the
heap facts the glue needs) or OPEN the next def (`def` NAME, name not yet defined, row capacity) and push 61/73 (`: …` header) or
66 (binders).  `hW`: B's input test mod 2^64; `hI`/`hC`: the pure arena invariants of reachable states; `hne`: def names non-empty. -/
theorem h_defs {h ts : Buf} {st : St} (r : Rep h ts st [.defs]) (hW : IsInpW) (hI : ArenaInv st) (hC : ∀ m ∈ st.arena, m.tag = 8 → m.a < st.defs.length)
    (hacc0 : st.acc = false) (hs : bget (step h) 0 ≠ 0) :
    (bget (step h) 0 = 1 → ∃ fr st', stepF .defs st = some (fr, st') ∧ Rep (step h) ts st' fr) ∧
    (bget (step h) 0 = 2 → ∃ st', stepF .defs st = some ([], st') ∧ st'.acc = true ∧
      (step h).length = ly%(tok + 1) + ts.length + st'.out.length ∧ (step h).drop (ly%(tok + 1) + ts.length) = st'.out ∧
      DefsRep (step h) st' false) := by
  obtain ⟨RZ, rK0⟩ := repZ_of r
  obtain ⟨hn0, hl0, har0⟩ := repZ_bounds RZ
  obtain ⟨E, _, _⟩ := step_top rK0 (by omega) hn0 har0
  have R1 : RepZ (bset h 5 ([] : List Frame).length.toUInt64) ts st := by
    have e5 : ∀ i : UInt64, i.toNat ≠ 5 → bget (bset h 5 ([] : List Frame).length.toUInt64) i = bget h i :=
      fun i a5 => bget_bset_other h 5 i _ (fun e => a5 (by rw [← e]; rfl))
    have et : TokAgree h (bset h 5 ([] : List Frame).length.toUInt64) := ⟨e5 7 (by decide), fun i hi => e5 i (by omega)⟩
    have := repZ_frame (toks' := st.toks) RZ (fun i _ a5 _ _ => e5 i a5) (drop_bset0 _ _ _ (by decide))
      (by rw [e5 3 (by decide)]; exact tokAt_frame et hn0 RZ.toks)
    exact this
  have g5 : bget (bset h 5 ([] : List Frame).length.toUInt64) 5 = 0 := bget_bset_eq _ _ _ _ rfl (by simp; omega)
  generalize (taskAt h ([] : List Frame).length).a = a at E
  generalize (taskAt h ([] : List Frame).length).b = b at E
  generalize bset h 5 ([] : List Frame).length.toUInt64 = g at E R1 g5
  have ev : step h = v127 g a b := by rw [E]; rfl
  rw [ev] at hs ⊢
  obtain ⟨hn, hlen, har⟩ := repZ_bounds R1
  have rT := R1.tokens; have rts := R1.tsLen; have r3 := R1.toks
  have rD := R1.defs; have rA := R1.arena
  have h7 : bget g 7 = ts.length.toUInt64 := rT.count
  have h7n : (bget g 7).toNat < 2 ^ 24 := by rw [h7]; simp [Nat.toUInt64]; omega
  have s0 : ∀ g' : Buf, bget (bset g' 0 0) 0 = 0 := bget_bset_zero
  -- validation
  have hv : v209 16777216 g 0 = 1 := by
    have h9 : (bget g 9).toNat ≤ 16384 := by rw [rA.nArena]; exact har
    rcases (v209_eq g (bget g 9).toNat 16777216 0 (by simp) (by simp) (by omega)).2 with e | e
    · exact e
    · exfalso; apply hs; unfold v127; rw [e]; exact s0 g
  have hall := v209_nodeOK hW rA rD hI hC hv
  have c0 : ¬ ((v209 16777216 g 0 == 0) = true) := by rw [hv]; decide
  -- accept
  by_cases hacc : bget g 3 = bget g 7
  · have ca : (bget g 3 == bget g 7) = true := by simp [hacc]
    have htk := tokAt_end r3 hacc
    have ev2 : v127 g a b = bset g 0 2 := by unfold v127; rw [ite_eq_right c0, ite_eq_left ca]
    rw [ev2]
    have L : (bset g 0 2).length = g.length := length_bset _ _ _
    refine ⟨fun e => absurd e (by rw [bget_bset_eq _ _ _ _ rfl (by simp; omega)]; decide), fun _ => ⟨{ st with acc := true }, by simp [stepF, hall, htk], rfl, ?_, ?_, ?_⟩⟩
    · rw [L, R1.out.1]; simp; omega
    · have := R1.out.2
      simp only [bset]
      rw [List.drop_set_of_lt (by simp; omega), show ly%(tok + 1) + ts.length = ly%tok + ts.length + 1 by omega]; exact this
    · exact defs_frame rD (bget_bset_other _ _ _ _ (by decide)) (bget_bset_other _ _ _ _ (by decide)) (bget_bset_other _ _ _ _ (by decide))
        (fun i a _ => bget_bset_other _ _ _ _ (by simp; omega)) ⟨bget_bset_other _ _ _ _ (by decide), fun i hi => bget_bset_other _ _ _ _ (by simp; omega)⟩ hn
        (fun i a _ => bget_bset_other _ _ _ _ (by simp; omega))
  have ca : ¬ ((bget g 3 == bget g 7) = true) := by simpa using hacc
  obtain ⟨u, hk1'⟩ : ∃ u : Bool, bget g (d11 + bget g 3) = if u then 21 else 1 := by
    by_cases h21 : bget g (d11 + bget g 3) = 21
    · exact ⟨true, h21⟩
    by_cases hc : bget g (d11 + bget g 3) = 1
    · exact ⟨false, hc⟩
    · exfalso; apply hs; unfold v127; rw [ite_eq_right c0, ite_eq_right ca, ite_eq_right (by simp [h21, hc])]; exact s0 g
  have c1 : ((if bget g (d11 + bget g 3) == 21 then 1 else bget g (d11 + bget g 3)) == 1) = true := by rw [hk1']; cases u <;> rfl
  obtain ⟨rest, et1, hK1⟩ := tok_kw (t := if u then 21 else 1) r3 rT rts hk1' (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide)
  replace et1 : st.toks = .k (if u then 21 else 1) :: rest := by rw [et1]; cases u <;> rfl
  have R2 := repZ_cursor R1 (bget g 3 + 1) hK1
  unfold v127 at hs ⊢
  rw [ite_eq_right c0, ite_eq_right ca, ite_eq_left c1] at hs ⊢
  simp only [] at hs ⊢
  have hl3 : 3 < g.length := by omega
  have g13 : bget (bset g 3 (bget g 3 + 1)) 3 = bget g 3 + 1 := bget_bset_eq _ _ _ _ rfl (by simpa using hl3)
  have tok1 : ∀ i : UInt64, i.toNat ≠ 3 → bget (bset g 3 (bget g 3 + 1)) i = bget g i := fun i a => bget_bset_other _ _ _ _ (by simp; omega)
  have r3' := R2.toks
  simp only at r3'
  rw [g13] at hs ⊢ r3'
  generalize hg1 : bset g 3 (bget g 3 + 1) = g1 at hs ⊢ R2 tok1 r3'
  generalize hp : bget g 3 + 1 = p at hs ⊢ R2 hK1 r3' hg1
  have hlen1 : g1.length = g.length := by rw [← hg1]; simp [length_bset]
  -- the name token
  have hk14 : bget g1 (d11 + p + 0) = 14 := by
    by_cases hc : bget g1 (d11 + p + 0) = 14
    · exact hc
    · exfalso; apply hs; rw [ite_eq_right (by simpa using hc)]; exact s0 _
  rw [ite_eq_left (by rw [hk14]; rfl)] at hs ⊢
  obtain ⟨nm, r', et2, hnm, hK2⟩ := tok_id r3' R2.tokens (by simpa using hk14)
  have h7' : (bget g1 7).toNat < 2 ^ 24 := by rw [tok1 7 (by decide)]; exact h7n
  obtain ⟨hS, hiff⟩ := v8_findD R2.defs h7' (by omega) hnm
  generalize hg2 : v8 g1 (bget g1 12) p = g2 at hs ⊢ hS hiff
  have hz : bget g2 22 = 0 := by
    by_cases hc : bget g2 22 = 0
    · exact hc
    · exfalso; apply hs; rw [ite_eq_right (by simpa using hc)]; exact s0 _
  rw [ite_eq_left (by rw [hz]; rfl)] at hs ⊢
  have hj : bget g2 12 < d2 := by
    by_cases hc : bget g2 12 < d2
    · exact hc
    · exfalso; apply hs; rw [ite_eq_right hc]; exact s0 _
  rw [ite_eq_left hj] at hs ⊢
  have hfd : findD st.defs (nm.map UInt64.toNat) = none := hiff.mp hz
  have hl2 : g2.length = g.length := by rw [hS.1, hlen1]
  have et12a : TokAgree g1 g2 := ⟨hS.2 7 (by decide) (by decide), fun i hi => hS.2 i (by omega) (by omega)⟩
  have hK2a : TokAt g2 (bget g2 3) rest := by rw [hS.2 3 (by decide) (by decide)]; exact tokAt_frame et12a (repZ_bounds R2).1 R2.toks
  have R3 := repZ_frame (toks' := rest) R2 (fun i _ _ a22 a31 => hS.2 i a22 a31) (by rw [← hg2, drop_v8]) hK2a
  have g23 : bget g2 3 = p := by rw [hS.2 3 (by decide) (by decide)]; rw [← hg1]; exact bget_bset_eq _ _ _ _ rfl (by simpa using hl3)
  rw [g23] at hs ⊢
  have hpb : p.toNat + 1 + 2 * nm.length < (bget g1 7).toNat := hnm.2.2
  have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hseq : NameSeq g2 (p + 1) nm := nameSeq_same hS (by decide) nm (p + 1) (by rw [hp1]; omega) hnm.2.1
  have g27 : bget g2 7 = bget g1 7 := hS.2 7 (by decide) (by decide)
  have hv86 := v86_skip nm 16777216 g2 (p + 1) hseq (by rw [hp1, g27]; omega) (by omega)
  rw [hv86] at hs ⊢
  have hq' : p + 1 + 2 * nm.length.toUInt64 + 1 = p + 2 + 2 * nm.length.toUInt64 := by grind
  rw [hq'] at hs ⊢
  have et12 : TokAgree g1 g2 := ⟨g27, fun i hi => hS.2 i (by omega) (by omega)⟩
  have hK2' : TokAt g2 (p + 2 + 2 * nm.length.toUInt64) r' := tokAt_frame et12 (by omega) hK2
  have R4 := repZ_cursor R3 _ hK2'
  generalize hq : p + 2 + 2 * nm.length.toUInt64 = q at hs ⊢ R4 hK2'
  have hG12 : bget (bset g2 3 q) 12 = bget g2 12 := bget_bset_other _ _ _ _ (by decide)
  have hjG : (bget (bset g2 3 q) 12).toNat < ly%cap := by rw [hG12]; exact UInt64.lt_iff_toNat_lt.mp hj
  generalize hG : bset g2 3 q = G at hs ⊢ R4 hG12 hjG
  have eW := openW_eq G p hjG
  simp only [] at eW
  rw [eW] at hs ⊢
  -- the bucket cell of the name
  have hnmG : NameOK G p nm := by
    have et1G : TokAgree g1 G := ⟨by rw [← hG, bget_bset_other _ _ _ _ (by decide)]; exact g27, fun i hi => by
      rw [← hG, bget_bset_other _ _ _ _ (by simp; omega)]; exact hS.2 i (by omega) (by omega)⟩
    exact nameOK_frame et1G (by omega) hnm
  have hzv : d9 + d10 + (v84 16777216 (bset G (d7 + 8 * bget G 12 + 0) p) (p + 1) 0 &&& 1023) = d9 + d10 + bktN (nm.map UInt64.toNat) := by
    have r0 := rowIdx (bget G 12) hjG 0 (by decide)
    simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at r0
    have s0 := same_bset (147520 + 8 * (bget G 12).toNat) G _ p (Or.inl r0)
    have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; have := hnmG.2.2; omega
    have hseq0 := nameSeq_same s0 (by omega) nm (p + 1) (by rw [hp1]; have := hnmG.2.2; omega) hnmG.2.1
    rw [v84_hash nm 16777216 _ (p + 1) 0 (by have := hnmG.2.2; omega) hseq0, bktN_map]; rfl
  rw [hzv] at hs ⊢
  generalize hZ : d9 + d10 + bktN (nm.map UInt64.toNat) = Z at hs ⊢
  have hZb : BktZ Z := by rw [← hZ]; exact bktZ_of _
  have hlG : G.length = g.length := by rw [← hG, length_bset, hl2]
  have G3 : bget G 3 = q := by rw [← hG]; exact bget_bset_eq _ _ _ _ rfl (by rw [hl2]; simpa using hl3)
  have rowne : ∀ i : UInt64, i.toNat < 64 → i.toNat ≠ 4 → i.toNat ≠ 8 → i.toNat ≠ 9 → i.toNat ≠ 11 → i.toNat ≠ 30 →
      bget (openW G p Z) i = bget G i := fun i hi a4 a8 a9 a11 a30 =>
    openW_other G p Z hjG i a4 a8 a9 a11 a30 (by omega) (by omega) (by omega) (by omega) (by have := hZb.1; omega)
  have big : ∀ i : UInt64, ly%tok ≤ i.toNat → bget (openW G p Z) i = bget G i := fun i hi =>
    openW_other G p Z hjG i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := hZb.2; omega)
  have W3 : bget (openW G p Z) 3 = q := by rw [rowne 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact G3
  rw [W3] at hs ⊢
  have rKG : (bget G 5).toNat = 0 := by
    rw [← hG, bget_bset_other _ _ _ _ (by decide), hS.2 5 (by decide) (by decide), ← hg1, bget_bset_other _ _ _ _ (by decide), g5]; rfl
  have hW5 : (bget (openW G p Z) 5).toNat = 0 := by rw [rowne 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rKG
  have hlW : 12352 ≤ (openW G p Z).length := by rw [openW_len]; omega
  have hn' : (bget G 7).toNat < 2 ^ 32 := (repZ_bounds R4).1
  have hx : DefAt G p (nm.map UInt64.toNat) u := by
    have hp0 : p = bget g 3 + 1 := hp.symm
    have hp1' : p.toNat = (bget g 3).toNat + 1 := by rw [hp0, UInt64.toNat_add]; have := TokAt.le r3; simp; omega
    refine ⟨?_, by omega, ?_⟩
    rotate_left
    · rw [show p - 1 = bget g 3 by rw [hp0]; simp, ← hk1', ← hG]
      have hle := TokAt.le r3
      have hb : (d11 + bget g 3).toNat = ly%tok + (bget g 3).toNat := by rw [UInt64.toNat_add, d11v]; simp; omega
      rw [bget_bset_other _ _ _ _ (by rw [hb]; simp; omega), hS.2 _ (by omega) (by omega), tok1 _ (by omega)]
    have et1G : TokAgree g1 G := ⟨by rw [← hG, bget_bset_other _ _ _ _ (by decide)]; exact g27, fun i hi => by
      rw [← hG, bget_bset_other _ _ _ _ (by simp; omega)]; exact hS.2 i (by omega) (by omega)⟩
    exact ⟨nm, nameOK_frame et1G (by omega) hnm, rfl⟩
  have rKG' := R4.toks
  simp only [G3] at rKG'
  have hqle : q.toNat ≤ (bget G 7).toNat := TokAt.le rKG'
  have hq184 : ly%tok ≤ (d11 + q).toNat := by rw [UInt64.toNat_add, d11v]; simp; omega
  have tokq : bget (openW G p Z) (d11 + q + 0) = bget G (d11 + q) := by rw [UInt64.add_zero]; exact big _ hq184
  have hT0 : TasksRep (bset (openW G p Z) 3 (q + 1)) [] [] := ⟨by rw [bget_bset_other _ _ _ _ (by decide)]; exact hW5, by simp,
    fun k hk => absurd hk (by simp)⟩
  by_cases h8 : bget G (d11 + q) = 8
  · obtain ⟨r2, et3, hK3⟩ := tok_kw (t := 8) rKG' R4.tokens R4.tsLen h8 (by decide) (by decide) (by decide)
    have c8 : (bget (openW G p Z) (d11 + q + 0) == 8) = true := by rw [tokq, h8]; rfl
    rw [ite_eq_left c8]
    have hl0 : 12352 ≤ (bset (openW G p Z) 3 (q + 1)).length := by rw [length_bset]; exact hlW
    have h70 : (bget (bset (openW G p Z) 3 (q + 1)) 7).toNat < 2 ^ 32 := by
      rw [bget_bset_other _ _ _ _ (by decide), rowne 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn'
    have T1 := tasks_push .afterColon 0 0 hT0 (by simp) hl0 h70 (by simp) trivial
    have hg1 : (bget (bset (openW G p Z) 3 (q + 1)) 5).toNat < 4096 := by rw [bget_bset_other _ _ _ _ (by decide)]; omega
    obtain ⟨L1, _, B1, U1⟩ := v1_eff (bset (openW G p Z) 3 (q + 1)) 73 0 0 hg1 hl0
    have g05 : (bget (bset (openW G p Z) 3 (q + 1)) 5).toNat = 0 := by rw [bget_bset_other _ _ _ _ (by decide)]; exact hW5
    have T2 := tasks_push .tyAtom 0 0 T1 (by simp) (by rw [show (Frame.afterColon).code.toUInt64 = 73 from rfl, L1]; exact hl0)
      (by rw [show (Frame.afterColon).code.toUInt64 = 73 from rfl, U1 7 (by decide) (Or.inl (by rw [g05]; decide))]; exact h70)
      (by simp) trivial
    simp only [show (Frame.afterColon).code.toUInt64 = 73 from rfl, show (Frame.tyAtom).code.toUInt64 = 61 from rfl] at T2
    have g15 : (bget (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 5).toNat = 1 := by rw [B1, UInt64.toNat_add, g05]; simp
    have hg2 : (bget (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 5).toNat < 4096 := by rw [g15]; decide
    obtain ⟨L2, _, _, U2⟩ := v1_eff (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0 hg2 (by rw [L1]; exact hl0)
    have agH : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 3 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) →
        bget (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0) i = bget (openW G p Z) i := by
      intro i a5 a3 a64
      rw [U2 i a5 (by rw [g15]; omega), U1 i a5 (by rw [g05]; omega), bget_bset_other _ _ _ _ (by simp; omega)]
    have H3 : bget (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0) 3 = q + 1 := by
      rw [U2 3 (by decide) (by rw [g15]; decide), U1 3 (by decide) (by rw [g05]; decide)]
      exact bget_bset_eq _ _ _ _ rfl (by rw [openW_len, hlG]; simpa using hl3)
    have etH : TokAgreeN G (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0) :=
      ⟨by rw [agH 7 (by decide) (by decide) (by decide)]; exact rowne 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       fun i hi _ => by rw [agH i (by omega) (by omega) (by omega)]; exact big i hi⟩
    have hK : TokAt (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0) (bget (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0) 3) r2 := by
      rw [H3]; exact tokAt_frameN etH hn' hK3
    have ed : (v1 (v1 (bset (openW G p Z) 3 (q + 1)) 73 0 0) 61 0 0).drop ly%tok = G.drop ly%tok := by
      rw [← drop_openW G p Z hjG hZb]
      exact drop_up (by rw [drop_v1 _ _ _ _, drop_v1 _ _ _ _,
        drop_bset0 _ _ _ (by decide)])
    have RF := rep_open R4 hx hjG Z hZ agH ed hK T2 (by decide)
    refine ⟨fun _ => ⟨_, _, ?_, RF⟩, fun e => absurd e (by rw [RF.status]; simp [hacc0])⟩
    simp [stepF, hall, et1, et2, et3, hfd, defTok_ne, defTok_eq]
  · have c8 : ¬ ((bget (openW G p Z) (d11 + q + 0) == 8) = true) := by rw [tokq]; simpa using h8
    rw [ite_eq_right c8]
    have hT0' : TasksRep (openW G p Z) [] [] := ⟨hW5, by simp, fun k hk => absurd hk (by simp)⟩
    have h70 : (bget (openW G p Z) 7).toNat < 2 ^ 32 := by
      rw [rowne 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn'
    have T1 := tasks_push .binders 0 0 hT0' (by simp) hlW h70 (by simp) trivial
    simp only [show (Frame.binders).code.toUInt64 = 66 from rfl] at T1
    obtain ⟨L1, _, _, U1⟩ := v1_eff (openW G p Z) 66 0 0 (by rw [hW5]; decide) hlW
    have agH : ∀ i : UInt64, i.toNat ≠ 5 → i.toNat ≠ 3 → (i.toNat < 64 ∨ 12352 ≤ i.toNat) →
        bget (v1 (openW G p Z) 66 0 0) i = bget (openW G p Z) i := fun i a5 a3 a64 => U1 i a5 (by rw [hW5]; omega)
    have H3 : bget (v1 (openW G p Z) 66 0 0) 3 = q := by rw [U1 3 (by decide) (by rw [hW5]; decide)]; exact W3
    have etH : TokAgreeN G (v1 (openW G p Z) 66 0 0) :=
      ⟨by rw [agH 7 (by decide) (by decide) (by decide)]; exact rowne 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       fun i hi _ => by rw [agH i (by omega) (by omega) (by omega)]; exact big i hi⟩
    have hK : TokAt (v1 (openW G p Z) 66 0 0) (bget (v1 (openW G p Z) 66 0 0) 3) r' := by rw [H3]; exact tokAt_frameN etH hn' rKG'
    have ed : (v1 (openW G p Z) 66 0 0).drop ly%tok = G.drop ly%tok := by
      rw [← drop_openW G p Z hjG hZb]
      exact drop_up (drop_v1 _ _ _ _)
    have RF := rep_open R4 hx hjG Z hZ agH ed hK T1 (by decide)
    refine ⟨fun _ => ⟨_, _, ?_, RF⟩, fun e => absurd e (by rw [RF.status]; simp [hacc0])⟩
    have hr' : ∀ r2, r' ≠ Tok.k 8 :: r2 := fun r2 e => h8 (UInt64.toNat_inj.mp (by rw [tok_cell_k rKG' e]; rfl))
    simp only [stepF, hall, et1, et2, hfd, defTok_ne, defTok_eq, Bool.not_true, Bool.false_eq_true, ite_false, UInt64.toNat_ofNat]
    all_goals (try split) <;> (try (rename_i r2 he; exact absurd he (hr' r2))) <;> (try rfl)

end ParInv
