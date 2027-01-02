/- Nano/Parser/ParInvRep: Layer 3 (machine ↔ spec) representation relations that do not depend on the task `Frame`
(see Testing/notes/archive/NANO_V2_PARINV_DESIGN.md).  Box C owns this file; box D builds handler lemmas on it.
* `TokAt h p toks`  : the token region from cursor `p` decodes to the spec tokens `toks` (numerals: 8 byte words, each < 256).
* `RNRep h u n ids` / `KidsR h f ns ids` : the arena record u (8 words at d5 + 8u: tag, a, b, shape code, pending, first child, count,
  next) and its child chain represent box B's Layer-2 tree `n : ParRun.RN` EXACTLY; `ids` = the records read (u first).
* `ShOpt h c o` : shape code ↔ `Option Sh` (0 ↔ none).
* `ArenaRep h arena vals` : h[9] = |arena|, record u ↔ arena[u] for every u; h[8] = |vals|, operand k (TOP = 0) is a node id r with
  arena[r] = vals[k], distinct roots, and a root lies in no other node's subtree (so relinking roots is local). -/
import Nano.Parser.ParRep
import Nano.Parser.ParRun
namespace ParInv
open C BufL ParSpec

/-! ## tokens -/
/-- the token words from cursor `p` decode to `toks` (cf. `ParSpec.detokA`), ending at the token count h[7] -/
inductive TokAt (h : Buf) : UInt64 → List Tok → Prop
  | nil {p : UInt64} : p = bget h 7 → TokAt h p []
  | kw {p : UInt64} {r : List Tok} (t : UInt64) : p < bget h 7 → bget h (d11 + p) = t → t ≠ 5 → t ≠ 14 → okTagM t.toNat = true →
      TokAt h (p + 1) r → TokAt h p (.k t.toNat :: r)
  | num {p : UInt64} {r : List Tok} (bs : List UInt64) : p < bget h 7 → bget h (d11 + p) = 5 → bs.length = 8 →
      (∀ i, i < 8 → bget h (d11 + (p + 1 + i.toUInt64)) = bs.getD i 0) → (∀ b ∈ bs, b.toNat < 256) →
      TokAt h (p + 9) r → TokAt h p (.num (bytesVal (bs.map UInt64.toNat)) :: r)
  | id {p : UInt64} {r : List Tok} (nm : List UInt64) : NameOK h p nm →
      TokAt h (p + 2 + 2 * nm.length.toUInt64) r → TokAt h p (.id (nm.map UInt64.toNat) :: r)

/-! ## arena nodes ↔ Layer-2 trees -/
/-- field `k` of node `u` (record of 8 words at d5 + 8u) -/
def fld (h : Buf) (u : UInt64) (k : UInt64) : UInt64 := bget h (d5 + 8 * u + k)

/-- shape code ↔ optional shape (code 0 = none: the CONTINUE state tuple, a binder not typed yet) -/
def ShOpt (h : Buf) (c : UInt64) : Option Sh → Prop
  | none => c = 0
  | some s => ShapeCode h c s

theorem ShapeCode.det {h : Buf} {c : UInt64} {s s' : Sh} (r : ShapeCode h c s) (r' : ShapeCode h c s') : s = s' := by
  induction r generalizing s' with
  | pr h5 h6 el er _ _ _ iha ihb =>
    cases r' with
    | pr _ _ el' er' _ ra rb =>
      subst el er el' er'
      rw [iha ra, ihb rb]
    | _ => simp at h5 h6
  | _ => cases r' with
    | pr h5 h6 => simp at h5 h6
    | _ => rfl


/-- a shape code decodes to one optional shape -/
theorem ShOpt.det' {h : Buf} {c : UInt64} {o o' : Option Sh} (r : ShOpt h c o) (r' : ShOpt h c o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' => simp only [ShOpt] at r r'; subst r; cases r' with | pr h5 h6 => simp at h5 h6
  | some s =>
    cases o' with
    | none => simp only [ShOpt] at r r'; subst r'; cases r with | pr h5 h6 => simp at h5 h6
    | some s' => exact congrArg some (ShapeCode.det r r')


theorem ShapeCode.low {h : Buf} {c : UInt64} {s : Sh} (r : ShapeCode h c s) (hc : ¬ 16383 < c) : c.toNat < 5 + 8192 := by
  cases r <;> first | decide | omega | exact absurd (by decide) hc
theorem ShapeCode.bound {h : Buf} {c : UInt64} {s : Sh} (r : ShapeCode h c s) : c.toNat < 16389 := by
  cases r <;> first | decide | omega


/-- code 0 is "no type yet" -/
theorem ShOpt.zero {h : Buf} {o : Option Sh} (r : ShOpt h 0 o) : o = none := ShOpt.det' (o' := none) r rfl

/-- a plain number becomes a UInt64 (code 1) -/
theorem ShOpt.toUw {h : Buf} {c : UInt64} {o : Option Sh} (r : ShOpt h c o) : ShapeCode h (if c = 0 ∨ c = 16385 ∨ c = 16387 then 1 else c) (ParRun.uwS o) := by
  cases o with
  | none => simp only [ShOpt] at r; subst r; exact .uw
  | some s =>
    by_cases e : c = 16385
    · subst e; rw [show s = .big from ShapeCode.det r .big, ite_eq_left (.inr (.inl rfl))]; exact .uw
    by_cases e' : c = 16387
    · subst e'; rw [show s = .huge from ShapeCode.det r .huge, ite_eq_left (.inr (.inr rfl))]; exact .uw
    · rw [ite_eq_right (by simp [ShapeCode.ne0 r, e, e'])]
      have : ParRun.uwS (some s) = s := by
        cases s <;> first
          | rfl
          | (exact absurd (by cases r; rfl) e)
          | (exact absurd (by cases r; rfl) e')
      rw [this]; exact r

/-- a plain number becomes a Nat (code 4) -/
theorem ShOpt.toNt {h : Buf} {c : UInt64} {o : Option Sh} (r : ShOpt h c o) : ShapeCode h (if c = 0 ∨ c = 16385 ∨ c = 16387 then 4 else c) (ParRun.ntS o) := by
  cases o with
  | none => simp only [ShOpt] at r; subst r; exact .nt
  | some s =>
    by_cases e : c = 16385
    · subst e; rw [show s = .big from ShapeCode.det r .big, ite_eq_left (.inr (.inl rfl))]; exact .nt
    by_cases e' : c = 16387
    · subst e'; rw [show s = .huge from ShapeCode.det r .huge, ite_eq_left (.inr (.inr rfl))]; exact .nt
    · rw [ite_eq_right (by simp [ShapeCode.ne0 r, e, e'])]
      have : ParRun.ntS (some s) = s := by
        cases s <;> first
          | rfl
          | (exact absurd (by cases r; rfl) e)
          | (exact absurd (by cases r; rfl) e')
      rw [this]; exact r

/-- a loop's counter (no code) is a Nat -/
theorem ShOpt.toNt0 {h : Buf} {c : UInt64} {o : Option Sh} (r : ShOpt h c o) : ShapeCode h (if c = 0 then 4 else c) (o.getD .nt) := by
  cases o with
  | none => simp only [ShOpt] at r; subst r; exact .nt
  | some s => rw [ite_eq_right (ShapeCode.ne0 r)]; exact r

theorem v219_num {h : Buf} {a b : UInt64} {sa sb : Option Sh} (ha : ShOpt h a sa) (hb : ShOpt h b sb) (hn : v219 a b ≠ 0) : ParRun.numJ sa sb = true ∧ v219 a b = b + 1 := by
  have B : ∀ {c : UInt64} {s : Sh}, ShapeCode h c s → b = c → sb = some s := fun r e => ShOpt.det' hb (e ▸ r : ShOpt h b (some _))
  have r4 : b - 16384 < 4 ↔ (b = 16384 ∨ b = 16385 ∨ b = 16386 ∨ b = 16387) := by
    have := b.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have r2 : b - 16386 < 2 ↔ (b = 16386 ∨ b = 16387) := by
    have := b.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  unfold v219 at hn ⊢
  by_cases a0 : a = 0
  · subst a0; rw [show sa = none from ha.zero]
    by_cases b1 : b = 1
    · rw [B .uw b1, b1]; decide
    by_cases b4 : b = 4
    · rw [B .nt b4, b4]; decide
    by_cases bb : b - 16384 < 4
    · rcases r4.1 bb with e | e | e | e
      · rw [B .b8 e, e]; decide
      · rw [B .big e, e]; decide
      · rw [B .w32 e, e]; decide
      · rw [B .huge e, e]; decide
    · simp [b1, b4, bb] at hn
  by_cases a5 : a = 16385
  · subst a5; rw [show sa = some .big from ShOpt.det' (o' := some .big) ha ShapeCode.big]
    by_cases b1 : b = 1
    · rw [B .uw b1, b1]; decide
    by_cases b4 : b = 4
    · rw [B .nt b4, b4]; decide
    by_cases bb : b - 16386 < 2
    · rcases r2.1 bb with e | e
      · rw [B .w32 e, e]; decide
      · rw [B .huge e, e]; decide
    · simp [b1, b4, bb] at hn
  by_cases a7 : a = 16387
  · subst a7; rw [show sa = some .huge from ShOpt.det' (o' := some .huge) ha ShapeCode.huge]
    by_cases b1 : b = 1
    · rw [B .uw b1, b1]; decide
    by_cases b4 : b = 4
    · rw [B .nt b4, b4]; decide
    · simp [b1, b4] at hn
  · simp [a0, a5, a7] at hn

/-- **the common type** (`v216` ↔ `joinS`) -/
theorem v216_join {h : Buf} {a b : UInt64} {sa sb : Option Sh} (ha : ShOpt h a sa) (hb : ShOpt h b sb) (hne : v216 a b ≠ 0) :
    ∃ w, ParRun.joinS sa sb = some w ∧ ShOpt h (v216 a b - 1) w := by
  unfold v216 at hne ⊢
  simp only [beq_iff_eq] at hne ⊢
  by_cases c1 : a = b
  · subst c1
    exact ⟨sa, by simp [ParRun.joinS, ShOpt.det' ha hb], by simpa using ha⟩
  rw [ite_eq_right c1] at hne ⊢
  unfold ParRun.joinS
  by_cases e : sa = sb
  · subst e
    -- equal shapes with different codes: not two plain numbers
    exact ⟨sa, by simp, by
      split at hne
      · rename_i p; rw [ite_eq_left p]; rw [(v219_num ha hb (by intro z; rw [z] at p; simp at p)).2]; simpa using hb
      · rename_i p; rw [ite_eq_right p]; rw [(v219_num hb ha hne).2]; simpa using ha⟩
  rw [ite_eq_right e]
  split at hne
  · rename_i p
    obtain ⟨h1, h2⟩ := v219_num ha hb (by intro z; rw [z] at p; simp at p)
    rw [ite_eq_left p, ite_eq_left h1, h2]; exact ⟨sb, rfl, by simpa using hb⟩
  · rename_i p
    obtain ⟨h1, h2⟩ := v219_num hb ha hne
    have h3 := ParRun.numJ_anti e h1
    rw [ite_eq_right p, h3, ite_eq_right (by simp), ite_eq_left h1, h2]; exact ⟨sa, rfl, by simpa using ha⟩

/-- the test `v216 a b == b + 1`: a value of type `a` fits the type `b` -/
theorem v216_fits {h : Buf} {a b : UInt64} {sa sb : Option Sh} (ha : ShOpt h a sa) (hb : ShOpt h b sb) (e : v216 a b = b + 1) :
    ParRun.joinS sa sb = some sb := by
  have hlt : b.toNat < 16389 := by
    cases sb with
    | none => simp only [ShOpt] at hb; subst hb; decide
    | some s => exact ShapeCode.bound hb
  obtain ⟨w, h1, h2⟩ := v216_join ha hb (by
    rw [e]; intro z; have := congrArg UInt64.toNat z; rw [UInt64.toNat_add] at this; simp at this; omega)
  rw [e, UInt64.add_sub_cancel] at h2
  rw [h1, ShOpt.det' h2 hb]

open ParRun in
mutual
inductive RNRep (h : Buf) : UInt64 → RN → List UInt64 → Prop
  | mk {u : UInt64} {t a b : Nat} {sh : Option Sh} {p : Bool} {ks : List RN} {ids : List UInt64} :
      fld h u 0 = t.toUInt64 → fld h u 1 = a.toUInt64 → fld h u 2 = b.toUInt64 → ShOpt h (fld h u 3) sh →
      fld h u 4 = (if p then 1 else 0) → fld h u 6 = ks.length.toUInt64 → t < 2 ^ 64 → (t ≠ 2 → t ≠ 5 → a < 2 ^ 64 ∧ b < 2 ^ 64) →
      KidsR h (fld h u 5) ks ids → RNRep h u (.mk t a b sh p ks) (u :: ids)
inductive KidsR (h : Buf) : UInt64 → List RN → List UInt64 → Prop
  | nil {f : UInt64} : KidsR h f [] []
  | cons {f : UInt64} {n : RN} {ns : List RN} {i1 ids : List UInt64} :
      RNRep h f n i1 → KidsR h (fld h f 7) ns ids → KidsR h f (n :: ns) (i1 ++ ids)
end

/-! ## arena frame rule -/
theorem RNRep.mem {h : Buf} {u : UInt64} {n : ParRun.RN} {ids : List UInt64} (r : RNRep h u n ids) : u ∈ ids := by
  cases r; simp

theorem RNRep.head {h : Buf} {u : UInt64} {n : ParRun.RN} {ids : List UInt64} (r : RNRep h u n ids) : ∃ t, ids = u :: t := by
  cases r; exact ⟨_, rfl⟩

/-- cells of the records `ids` (all 8 fields) agree -/
def RecAgree (h h' : Buf) (ids : List UInt64) : Prop := ∀ v ∈ ids, ∀ k : UInt64, k.toNat < 8 → fld h' v k = fld h v k

/-- the shape table region `[ly%shp, ly%shp + 3·8192)` agrees -/
def ShTabAgree (h h' : Buf) : Prop := ∀ i : UInt64, ly%shp ≤ i.toNat → i.toNat < ly%shp + 3 * 8192 → bget h' i = bget h i

theorem shapeRow (c : UInt64) (h1 : 5 ≤ c.toNat) (h2 : c.toNat < 5 + 8192) (k : UInt64) (hk : k.toNat < 3) :
    (d6 + d8 + 3 * (c - 5) + k).toNat = ly%shp + 3 * (c.toNat - 5) + k.toNat := by
  have e5 : (c - 5).toNat = c.toNat - 5 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have e3 : (3 * (c - 5)).toNat = 3 * (c.toNat - 5) := by
    rw [UInt64.toNat_mul, e5, show (3 : UInt64).toNat = 3 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have a1 : (d6 + d8 : UInt64).toNat = ly%shp := rfl
  have a2 : (d6 + d8 + 3 * (c - 5)).toNat = ly%shp + 3 * (c.toNat - 5) := by
    rw [UInt64.toNat_add, a1, e3]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, a2]; exact Nat.mod_eq_of_lt (by omega)

theorem ShapeCode.frame {h h' : Buf} {c : UInt64} {s : Sh} (r : ShapeCode h c s) (e : ShTabAgree h h') : ShapeCode h' c s := by
  induction r with
  | uw => exact .uw
  | bf => exact .bf
  | ls => exact .ls
  | nt => exact .nt
  | b8 => exact .b8
  | big => exact .big
  | w32 => exact .w32
  | huge => exact .huge
  | any => exact .any
  | pr h1 h2 hl hr hw _ _ il ir =>
    have r0 := shapeRow _ h1 h2 0 (by decide)
    have r1 := shapeRow _ h1 h2 1 (by decide)
    have r2 := shapeRow _ h1 h2 2 (by decide)
    simp only [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      show (2 : UInt64).toNat = 2 from rfl, Nat.add_zero] at r0 r1 r2
    exact .pr h1 h2 (by rw [e _ (by omega) (by omega)]; exact hl) (by rw [e _ (by omega) (by omega)]; exact hr)
      (by rw [e _ (by omega) (by omega)]; exact hw) il ir

theorem ShOpt.frame {h h' : Buf} {c : UInt64} {o : Option Sh} (r : ShOpt h c o) (e : ShTabAgree h h') : ShOpt h' c o := by
  cases o with
  | none => exact r
  | some s => exact ShapeCode.frame (h := h) r e

mutual
/-- a subtree's representation only reads its own records and the shape table (the root's next field is not read) -/
theorem RNRep.frame {h h' : Buf} {u : UInt64} {n : ParRun.RN} {ids : List UInt64} (r : RNRep h u n ids)
    (e0 : ∀ k : UInt64, k.toNat < 7 → fld h' u k = fld h u k) (e : RecAgree h h' ids.tail) (es : ShTabAgree h h') :
    RNRep h' u n ids := by
  have g : ∀ k : UInt64, k.toNat < 7 → fld h u k = fld h' u k := fun k hk => (e0 k hk).symm
  match r with
  | .mk a0 a1 a2 a3 a4 a6 x y k =>
    exact .mk (by rw [← g 0 (by decide)]; exact a0) (by rw [← g 1 (by decide)]; exact a1) (by rw [← g 2 (by decide)]; exact a2)
      (by rw [← g 3 (by decide)]; exact a3.frame es) (by rw [← g 4 (by decide)]; exact a4) (by rw [← g 6 (by decide)]; exact a6) x y
      (by rw [← g 5 (by decide)]; exact k.frame e es)

theorem KidsR.frame {h h' : Buf} {f : UInt64} {ns : List ParRun.RN} {ids : List UInt64} (r : KidsR h f ns ids)
    (e : RecAgree h h' ids) (es : ShTabAgree h h') : KidsR h' f ns ids := by
  match r with
  | .nil => exact .nil
  | .cons (i1 := i1) nr k =>
    have hm : f ∈ i1 := nr.mem
    have g : ∀ k : UInt64, k.toNat < 8 → fld h' f k = fld h f k := e f (List.mem_append_left _ hm)
    exact .cons (nr.frame (fun k hk => g k (by omega)) (fun v hv => e v (List.mem_append_left _ (List.mem_of_mem_tail hv))) es)
      (by rw [g 7 (by decide)]; exact k.frame (fun v hv => e v (List.mem_append_right _ hv)) es)
end

/-! ## the arena and the operand stack -/
/-- operand stack position k (0 = bottom) -/
def opAt (h : Buf) (k : Nat) : UInt64 := bget h (d3 + k.toUInt64)

open ParRun in
/-- the arena and the operand stack, with the records each record reads (`I`) named -/
structure ArenaRepI (h : Buf) (arena vals : List RN) (I : Nat → List UInt64) : Prop where
  /-- h[9]: the number of records -/
  nArena : (bget h 9).toNat = arena.length
  arenaLe : arena.length ≤ 16384
  /-- h[8]: the operand stack depth -/
  nVals : (bget h 8).toNat = vals.length
  valsLe : vals.length ≤ 4096
  /-- record u is arena[u]; it reads the records `I u` (no duplicates, all allocated) -/
  recs : ∀ (u : Nat) (hu : u < arena.length),
    (RNRep h u.toUInt64 (arena[u]'hu) (I u)) ∧ ((I u).Nodup) ∧ (∀ (x : UInt64), x ∈ I u → x.toNat < arena.length)
  /-- operand k (TOP = 0) is a record id whose node is vals[k], and it is the root of what it reads -/
  ops : ∀ (k : Nat) (hk : k < vals.length), let r := opAt h (vals.length - 1 - k)
    ∃ hr : r.toNat < arena.length, (arena[r.toNat]'hr = vals[k]'hk) ∧ (∀ (u : Nat), u < arena.length → r ∈ I u → r.toNat = u)
  /-- distinct operand positions hold distinct ids -/
  opsInj : ∀ (k1 k2 : Nat), k1 < vals.length → k2 < vals.length → opAt h k1 = opAt h k2 → k1 = k2
  /-- distinct operands read disjoint records -/
  opsSep : ∀ (k1 k2 : Nat), k1 < vals.length → k2 < vals.length → k1 ≠ k2 →
    ∀ (x : UInt64), x ∈ I (opAt h k1).toNat → x ∉ I (opAt h k2).toNat

open ParRun in
/-- record u ↔ arena[u] (records read: `I u`, nodup, all allocated); operand k (TOP = 0) ↔ vals[k]: `ArenaRepI` for some `I` -/
structure ArenaRep (h : Buf) (arena vals : List RN) : Prop where
  exI : ∃ (I : Nat → List UInt64), ArenaRepI h arena vals I

open ParRun in
theorem ArenaRepI.rep {h : Buf} {arena vals : List RN} {I : Nat → List UInt64} (r : ArenaRepI h arena vals I) : ArenaRep h arena vals :=
  ⟨⟨I, r⟩⟩

namespace ArenaRep
open ParRun
variable {h : Buf} {arena vals : List RN}
theorem nArena (r : ArenaRep h arena vals) : (bget h 9).toNat = arena.length := r.exI.elim fun _ x => x.nArena
theorem arenaLe (r : ArenaRep h arena vals) : arena.length ≤ 16384 := r.exI.elim fun _ x => x.arenaLe
theorem nVals (r : ArenaRep h arena vals) : (bget h 8).toNat = vals.length := r.exI.elim fun _ x => x.nVals
theorem valsLe (r : ArenaRep h arena vals) : vals.length ≤ 4096 := r.exI.elim fun _ x => x.valsLe
end ArenaRep

end ParInv
