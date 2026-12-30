/- Nano/Lexer/DsTop: **the desugar stage as a whole** (`C.t10`, `DsSpec.ds`): it meets its specification (`t10_sound`), its
output is a token buffer of the parser (`ds_tokWF`), and a text without any of the rewritten forms is unchanged (`ds_id`). -/
import Nano.Lexer.TypTok
import Nano.Lexer.BldTok
import Nano.Lexer.BytSound
import Nano.Lexer.HoleSound
namespace DsSpec
open C ParSpec NanoMain

/-- the stages before the def-name check: whole tokens, the words 100 to 106 still among them, every character a byte -/
theorem dsN_tokT {ts c0 : List UInt64} (ht : TokLM ts) (h : dsN ts = some c0) : TokTW c0 ∧ c0.length < 2 ^ 24 := by
  unfold dsN at h
  obtain ⟨m0, hm0, h0⟩ := Option.bind_eq_some_iff.1 h
  unfold dsF at hm0
  obtain ⟨m', hm', h1⟩ := Option.bind_eq_some_iff.1 hm0
  obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.1 hm'
  unfold dsM at hm
  obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 hm
  obtain ⟨d, hd, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨p1, hp1, h2'⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨b', hb', h2''⟩ := Option.bind_eq_some_iff.1 h2'
  obtain ⟨p2, hp2, h2''⟩ := Option.bind_eq_some_iff.1 h2''
  obtain ⟨b3, hb3, h2''⟩ := Option.bind_eq_some_iff.1 h2''
  unfold dsQ at h2''
  obtain ⟨c, hc, h3⟩ := Option.bind_eq_some_iff.1 h2''
  obtain ⟨c', hc', h3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨v, hv, h4⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨w, l⟩ := ds0_tokWF (cmpDs_tok (vals_tokWF (pipe_tokWF (ctrDs_tokWF (fnDs_tokWF (BldSpec.bld_tokWF (LstSpec.lst_tokWF (ops_tokWF (prj_tokWF (dots_tokWF (frame_tokWF ht _ _ _ _ hb) hd) hq) hp) hp1) hb') hp2) hb3) hc) hc') hv) h4
  obtain ⟨⟨toks, w'⟩, l'⟩ := dsW_tokWF (dsS_tokWF w hs) (by rw [dsS_len hs]; exact l) h1
  exact ⟨holes_tok _ _ _ _ _ w' h0, by rw [holes_len _ _ _ _ h0]; exact l'⟩


/-- the words before the desugaring are bytes -/
theorem tokLB_byte {p : Bool} {ts : List UInt64} (h : TokLB p ts) : ∀ w ∈ ts, w.toNat < 256 := by
  have one : ∀ {t : UInt64} {r : List UInt64}, t ≤ 121 → (∀ w ∈ r, w.toNat < 256) → ∀ w ∈ t :: r, w.toNat < 256 := by
    intro t r ht hr w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have := UInt64.le_iff_toNat_le.1 ht; simp only [UInt64.reduceToNat] at this; omega
    · exact hr w hw
  have nm : ∀ {m r : List UInt64}, (∀ b ∈ m, b.toNat < 256) → (∀ w ∈ r, w.toNat < 256) → ∀ w ∈ m.flatMap (fun c => [1, c]) ++ 0 :: r, w.toNat < 256 := by
    intro m r hm hr w hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨c, hc, rfl | rfl⟩ | rfl | hw
    · decide
    · exact hm _ hc
    · decide
    · exact hr w hw
  induction h with
  | nil => simp
  | kw t _ _ hk _ ih =>
    refine one ?_ ih
    have := dsTag_le hk; rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
  | num bs _ hb _ ih =>
    intro w hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · decide
    · exact hb w hw
    · exact ih w hw
  | id m _ hb _ ih => rw [List.cons_append]; exact one (by decide) (nm hb.1 ih)
  | sc o n _ ih =>
    intro w hw; rcases List.mem_append.1 hw with hw | hw
    · unfold LexSpec.scopeTok at hw; split at hw
      · rw [List.mem_singleton.1 hw]; cases o <;> decide
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | ⟨c, -, rfl | rfl⟩ | rfl
        · cases o <;> decide
        · decide
        · decide
        · have := c.toNat_lt; simpa using this
        · decide
    · exact ih w hw
  | pp t hk _ ih => exact one (by rcases hk with rfl | rfl <;> decide) ih
  | op t hk _ ih => exact one (by rcases hk with rfl | rfl | rfl | rfl <;> decide) ih
  | cm t _ hk _ ih => exact one (hk.elim (fun h => UInt64.le_trans h (by decide)) (fun h => UInt64.le_trans h.2 (by decide))) ih
  | fn t _ hk _ ih => exact one (UInt64.le_trans hk (by decide)) ih
  | pr t _ _ hk _ ih => exact one (UInt64.le_trans hk (by decide)) ih

/-- `keep` passes the words on -/
theorem keep_eq {a b : List UInt64} (h : NameSpec.keep a = some b) : b = a := by
  unfold NameSpec.keep at h; split at h <;> cases h; rfl

/-- **the desugared words are well formed**, and every def has a proper name (`TypSound.DefNm`: bytes, no dot, no prelude word, no root name of Lean) -/
theorem ds_tokDefs {ts ts' : List UInt64} (ht : TokLX ts) (h : ds ts = some ts') : (∃ t, TokM ts' t ∧ BytSound.DefsOkM t) ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  split at hz
  case isFalse => cases hz
  have ht := props_tokWF ht hz
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a', hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, g⟩, l⟩ := dsA_tokWF (dsN_tokT ht ha) hA
  cases keep_eq hb
  have hk : NameSpec.namesOk a' = true := by
    unfold NameSpec.keep at hb; split at hb
    · assumption
    · cases hb
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t', g', d⟩, l'⟩ := TypSound.tyDs_tokWF ⟨t, g, TypSound.roots_of g _ hk⟩ l hc
  exact (BytSound.i0_ok l' g' d).2 _ h
theorem ds_tokWF {ts ts' : List UInt64} (ht : TokLX ts) (h : ds ts = some ts') : TokWF ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨⟨t, g, -⟩, l⟩ := ds_tokDefs ht h; exact ⟨⟨t, g⟩, l⟩

/-- **the desugar stage meets its specification**: if `C.t10` accepts the lexer's words, its output is their desugaring `ds` -/
theorem t392_ok (t : Buf) (h : t392 (bget t 0) = 1) : first t = true := by
  have e : ∀ k : UInt64, t392 k = 1 → (k == 1 || k == 105 || k == 107 || (decide (48 ≤ k) && decide (k ≤ 51))) = true := by
    intro k; unfold t392; simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i h; intro _; right; rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.1 h; rw [UInt64.toNat_sub] at this; have := k.toNat_lt; simp at *; omega
    · (repeat' split) <;> simp_all
  cases t with
  | nil => exact absurd h (by decide)
  | cons k r => exact e k h
theorem t10_sound (t : Buf) (ht : t.length < 16777216) (hT : TokLX t) (h : t10 t ≠ []) : ds t = some (t10 t) := by
  unfold t10 at h ⊢; simp only at h ⊢
  by_cases h1 : t392 (bget t 0) = 1
  case neg => rw [ite_eq_right (by simp [h1])] at h; exact absurd rfl h
  rw [ite_eq_left (by simp [h1])] at h ⊢
  have z0 : i0 [] = [] := by decide
  have z : i0 (t255 []) = [] := by decide
  by_cases hj : j10 (t137 (t92 (t138 16777216 t 0 0 0))) = 1
  · rw [ite_eq_left (by simp [hj])] at h ⊢
    have hA : t137 (t92 (t138 16777216 t 0 0 0)) ≠ [] := fun e => h (by rw [e]; exact z)
    have h92 : t92 (t138 16777216 t 0 0 0) ≠ [] := fun e => hA (by rw [e]; decide)
    obtain ⟨hp, hl0⟩ := PropSpec.t138_props t ht (fun e => h92 (by rw [e]; decide))
    obtain ⟨hm, hl92⟩ := t92_sound _ hl0 (tokLB_byte (props_tokWF hT hp)) h92
    obtain ⟨ha, hl⟩ := t137_sound _ hl92 hA
    have hd := dsA_tokWF (dsN_tokT (props_tokWF hT hp) hm) ha
    have hb := tokT_byte hd.1.choose_spec
    have hk := NameSpec.j10_sound _ (by omega) hj
    have h2 := (TypSound.t255_ok hl hb).resolve_left (fun e => h (by rw [e]; exact z0))
    obtain ⟨⟨t', g', d⟩, l'⟩ := TypSound.tyDs_tokWF ⟨_, hd.1.choose_spec, TypSound.roots_of hd.1.choose_spec _ hk⟩ hl h2
    unfold ds; rw [ite_eq_left (t392_ok t h1), hp, Option.bind_some, hm, Option.bind_some, ha, Option.bind_some]
    unfold NameSpec.keep; rw [ite_eq_left hk, Option.bind_some, h2, Option.bind_some]
    exact (BytSound.i0_ok l' g' d).1.resolve_left h
  · rw [ite_eq_right (by simp [hj])] at h; exact absurd rfl h

/-- a token buffer without operator forms, `match`, … (`dsN_id`), with no def named like a root name and no dot in a name:
`ds` is the identity -/
theorem ds_id {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) (hm : noMatch (ts.length + 1) ts = true)
    (hl : ts.length < 2 ^ 24) (hn : noNilLet (ts.length + 1) ts = true) (hc : noRw (ts.length + 1) ts = true)
    (hs : noSwap (ts.length + 1) ts false = true) (hw : noWild (ts.length + 1) ts = true) (hv : ValSpec.noVal (ts.length + 1) ts [0] 0 = true)
    (ho : OpSpec.noOp (ts.length + 1) ts [] = true) (hf : FunSpec.chk (ts.length + 1) ts 0 1 = 1) (hp : DotSpec.hasOpt (ts.length + 1) ts = false) (hb : BldSpec.has 0 (ts.length + 1) ts = false ∧ BldSpec.anyBare (ts.length + 1) ts = false)
    (ha : AscSpec.noAsc AscSpec.IDN (ts.length + 1) ts = true ∧ AscSpec.noAsc AscSpec.IDK (ts.length + 1) ts = true) (hk : NameSpec.namesOk ts = true)
    (hy : TypSpec.noTy (ts.length + 1) ts = true) (h1 : first ts = true) (hB : BytSpec.has (ts.length + 1) ts = false) : ds ts = some ts := by
  unfold ds PropSpec.props; rw [ite_eq_left h1, props_id ht _ (by omega), Option.bind_some, dsN_id ht hm hl hn hc hs hw hv ho hf hp hb, Option.bind_some]
  unfold AscSpec.dsA; simp only [ha.1, ha.2, Bool.and_self, ite_true]; rw [Option.bind_some]
  unfold NameSpec.keep; rw [ite_eq_left hk, Option.bind_some]
  unfold TypSpec.tyDs; rw [ite_eq_left hy, Option.bind_some]
  unfold BytSpec.byts; rw [hB]; rfl


end DsSpec
