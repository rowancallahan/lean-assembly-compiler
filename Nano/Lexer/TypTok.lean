/- Nano/Lexer/TypTok: what the types stage writes is a token buffer of the parser (`ParSpec.TokWF`): the words 100 to 106 and
the holes of the templates are gone.  Every def in it has a proper name (`DefsOk`): the coverage theorem (Nano/Expr/AcceptP.lean)
needs that, and variables may have names with dots. -/
import Nano.Lexer.TypStage
import Nano.Lexer.DsTok
import Nano.Lexer.NameSound
namespace TypSound
open C DsSpec TypSpec ParSpec NanoMain
variable {ss : List S} {ds : List D}

/-- a piece of words that is a sequence of the parser's tokens -/
def Fg (a : W) : Prop := ∀ r t, TokL r t → ∃ ta, TokL (a ++ r) (ta ++ t) ∧ Tok.k 1 ∉ ta
/-- a def's name: bytes, no dot, no prelude word, no root name of Lean -/
def DefNm (n : List Nat) : Prop := (∀ c ∈ n, c < 256) ∧ (46 ∉ n) ∧ (n ∉ preW.map (·.map UInt8.toNat)) ∧ (n ∉ NameSpec.rootNames)
def DefsOk (t : List Tok) : Prop := ∀ n post, (Tok.k 1 :: .id n :: post) <:+ t → DefNm n
/-- before this stage: no def has a root name of Lean -/
def RootsOk (t : List Tok) : Prop := ∀ n post, (Tok.k 1 :: .id n :: post) <:+ t → n ∉ NameSpec.rootNames
def TokQ (ts : W) : Prop := ∃ t, TokT ts t ∧ RootsOk t
theorem RootsOk.tail {a : Tok} {t : List Tok} (h : RootsOk (a :: t)) : RootsOk t := fun n post hs => h n post (hs.trans (List.suffix_cons _ _))
/-- an identifier token -/
def IdG (n : W) : Prop := ∃ m : W, m ≠ [] ∧ NmB m ∧ n = 14 :: m.flatMap (fun c => [1, c]) ++ [0]
/-- a template: tokens, once a name is put in its holes -/
def Tm (a : W) : Prop := ∀ n, IdG n → Fg (sub n a)

theorem dl (l : W) : (14 :: (l ++ [0])).dropLast = 14 :: l := by rw [← List.cons_append]; exact List.dropLast_concat
theorem Fg.nil : Fg [] := fun _ _ h => ⟨[], h, by simp⟩
theorem Fg.app {a b : W} (ha : Fg a) (hb : Fg b) : Fg (a ++ b) := fun r t h => by
  obtain ⟨tb, h1, h2⟩ := hb r t h
  obtain ⟨ta, h3, h4⟩ := ha _ _ h1
  exact ⟨ta ++ tb, by simpa using h3, by simp [h2, h4]⟩
theorem Fg.kw (k : UInt64) (h : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) : Fg [k] := fun r t hr => by
  simp at h
  refine ⟨[.k k.toNat], .kw k h.1.1.1 h.1.1.2 h.2 hr, ?_⟩
  simp only [List.mem_singleton, Tok.k.injEq]; intro e; exact h.1.2 (UInt64.toNat_inj.1 e.symm)
theorem Fg.cons (k : UInt64) (h : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) {a : W} (ha : Fg a) : Fg (k :: a) := (Fg.kw k h).app ha
theorem Fg.kws : ∀ (l : W), (l.all fun k => (k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true → Fg l
  | [], _ => .nil
  | k :: l, h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact .cons k (by simpa using h.1) (Fg.kws l h.2)
theorem Fg.id {n : W} (h : IdG n) : Fg n := fun r t hr => by
  obtain ⟨m, h1, h2, rfl⟩ := h; exact ⟨[.id (m.map UInt64.toNat)], by simpa using TokG.id (P := NmOK) m ⟨h1, h2⟩ hr, by simp⟩
theorem Fg.flat : ∀ (l : List W), (∀ a ∈ l, Fg a) → Fg l.flatten
  | [], _ => .nil
  | a :: l, h => by rw [List.flatten_cons]; exact (h a (by simp)).app (Fg.flat l fun a ha => h a (by simp [ha]))
theorem Fg.sep (k : UInt64) (hk : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) : ∀ (l : List W), (∀ a ∈ l, Fg a) → Fg (TypSpec.sep k l)
  | [], _ => .nil
  | [a], h => h a (by simp)
  | a :: b :: l, h => by
    rw [TypSpec.sep]
    · exact ((h a (by simp)).app (.kw k hk)).app (Fg.sep k hk (b :: l) fun a ha => h a (by simp [ha]))
    · simp

theorem fg_uid : Fg UID := .id ⟨[64], by decide, by decide, rfl⟩
theorem fg_nid : Fg NID := .id ⟨[38], by decide, by decide, rfl⟩
theorem fg_bid : Fg BID := .id ⟨[64, 98], by decide, by decide, rfl⟩
theorem fg_lid : Fg LID := .id ⟨[64, 108], by decide, by decide, rfl⟩
theorem fg_num0 : Fg [5, 0, 0, 0, 0, 0, 0, 0, 0] := fun r t hr => ⟨[.num _], by simpa using TokG.num [0, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) hr, by simp⟩
theorem opn_fg (c : Nat) (b : Bool) : Fg (opn c b) := by
  cases b
  · exact .nil
  simp only [opn, ite_true]
  split
  · exact ((Fg.kws [6] (by decide)).app fg_bid).app (.kws [6] (by decide))
  split
  · exact ((Fg.kws [6] (by decide)).app fg_lid).app ((Fg.kws [6] (by decide)).app (fg_num0.app (.kws [15] (by decide))))
  split
  · exact ((Fg.kws [6] (by decide)).app fg_nid).app (.kws [6] (by decide))
  · exact ((Fg.kws [6] (by decide)).app fg_uid).app (.kws [6] (by decide))
theorem shut_fg (b : Bool) : Fg (shut b) := by
  cases b
  · exact .nil
  · exact .kws [7, 7] (by decide)

/-! ### templates -/
theorem sub_app (n a b : W) : sub n (a ++ b) = sub n a ++ sub n b := by simp [sub]
theorem sub_flat (n : W) : ∀ l : List W, sub n l.flatten = (l.map (sub n)).flatten
  | [] => rfl
  | a :: l => by rw [List.flatten_cons, sub_app, sub_flat n l]; rfl
theorem sub_sep (n : W) (k : UInt64) (hk : k ≠ H) : ∀ l : List W, sub n (TypSpec.sep k l) = TypSpec.sep k (l.map (sub n))
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    rw [TypSpec.sep, sub_app, sub_app, sub_sep n k hk (b :: l)]
    · simp [TypSpec.sep, sub, hk]
    · simp
theorem sub_same {n a : W} (h : ∀ w ∈ a, w.toNat < 256) : sub n a = a := by
  induction a with
  | nil => rfl
  | cons w a ih =>
    have hw : w ≠ H := by intro e; have := h w (by simp); subst e; simp [H] at this
    have : sub n (w :: a) = [w] ++ sub n a := by simp [sub, hw]
    rw [this, ih fun w hw => h w (by simp [hw])]; rfl
theorem flat_byte {m : W} (h : ∀ b ∈ m, b.toNat < 256) : ∀ w ∈ m.flatMap (fun c => [1, c]) ++ [0], w.toNat < 256 := by
  intro w hw; simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨c, hc, rfl | rfl⟩ | rfl
  · decide
  · exact h _ hc
  · decide
theorem Tm.app {a b : W} (ha : Tm a) (hb : Tm b) : Tm (a ++ b) := fun n h => by rw [sub_app]; exact (ha n h).app (hb n h)
theorem Tm.nil : Tm [] := fun _ _ => .nil
theorem Tm.kws (l : W) (h : (l.all fun k => (k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) : Tm l := fun n _ => by
  rw [sub_same]
  · exact .kws l h
  · intro w hw; have := List.all_eq_true.1 h w hw; simp only [Bool.and_eq_true] at this
    have := okTag_le w this.2; omega
theorem Tm.flat (l : List W) (h : ∀ a ∈ l, Tm a) : Tm l.flatten := fun n hn => by
  rw [sub_flat]; exact .flat _ fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact h b hb n hn
theorem Tm.sep (k : UInt64) (hk : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) (l : List W) (h : ∀ a ∈ l, Tm a) : Tm (TypSpec.sep k l) := fun n hn => by
  rw [sub_sep n k (by intro e; subst e; simp [okTag, H] at hk)]
  exact .sep k hk _ fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact h b hb n hn

/-- the hole, a dot and a name -/
theorem sub_hole {n x : W} (hn : IdG n) {m : W} (hm : m ≠ []) (hb : ∀ b ∈ m, b.toNat < 256) (hx : x = m.flatMap (fun c => [1, c]) ++ [0]) :
    IdG (sub n ([H, 1, 46] ++ x)) := by
  obtain ⟨a, h1, h2, rfl⟩ := hn
  subst hx
  refine ⟨a ++ 46 :: m, by simp, nmB_dot ?_ (by simp), ?_⟩
  · intro b hb'; rcases List.mem_append.1 hb' with h | h
    · exact h2.1 b h
    · rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact hb b h
  · rw [sub_app, sub_same (flat_byte hb)]
    simp [sub, H, dl]
theorem dot_id {n x : W} (hn : IdG n) (hx : IdG x) : IdG (sub n (dot x)) := by
  obtain ⟨m, h1, h2, rfl⟩ := hx; exact sub_hole hn h1 h2.1 (by simp)
theorem Tm.dot {x : W} (hx : IdG x) : Tm (TypSpec.dot x) := fun _ hn => .id (dot_id hn hx)
theorem rep_flat : ∀ j : Nat, (List.replicate j ([1, 36] : W)).flatten = (List.replicate j (36 : UInt64)).flatMap (fun c => [1, c])
  | 0 => rfl
  | j + 1 => by simp [List.replicate_succ, rep_flat j]
theorem Tm.rest (j : Nat) : Tm (TypSpec.rest j) := fun n hn => by
  unfold TypSpec.rest; rw [List.append_assoc]
  exact .id (sub_hole hn (m := List.replicate (j + 1) 36) (by simp) (fun b hb => by rw [List.eq_of_mem_replicate hb]; decide) (by rw [rep_flat]))
theorem Tm.hole : Tm [H, 0] := fun n hn => by
  have : sub n [H, 0] = n := by obtain ⟨m, -, -, rfl⟩ := hn; simp [sub, H, dl]
  rw [this]; exact .id hn
/-- a template in a template -/
theorem sub_sub {n x : W} (hx : IdG x) : ∀ t : W, sub n (sub (dot x) t) = sub (sub n (dot x)) t := by
  have key : sub n (dot x).dropLast = (sub n (dot x)).dropLast := by
    obtain ⟨m, -, hb, rfl⟩ := hx
    have e2 : dot (14 :: m.flatMap (fun c => [1, c]) ++ [0]) = ([H, 1, 46] ++ m.flatMap (fun c => [1, c])) ++ [0] := by simp [dot]
    have e1 : (dot (14 :: m.flatMap (fun c => [1, c]) ++ [0])).dropLast = [H, 1, 46] ++ m.flatMap (fun c => [1, c]) := by
      rw [e2]; exact List.dropLast_concat
    rw [e1, e2, sub_app n _ [0]]; exact (List.dropLast_concat (l₁ := sub n _) (b := 0)).symm
  intro t; induction t with
  | nil => rfl
  | cons w t ih =>
    have c : ∀ m : W, sub m (w :: t) = (if w = H then m.dropLast else [w]) ++ sub m t := fun m => rfl
    rw [c, c, sub_app, ih]; congr 1
    split
    · exact key
    · rename_i hw; simp [sub, hw]
theorem Tm.sub {t x : W} (ht : Tm t) (hx : IdG x) : Tm (TypSpec.sub (TypSpec.dot x) t) := fun n hn => by
  rw [sub_sub hx]; exact ht _ (dot_id hn hx)

/-- a template of a value: words of the parser and names that start with the hole -/
inductive Tp : W → Prop
  | nil : Tp []
  | kw (k : UInt64) {r : W} : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true → Tp r → Tp (k :: r)
  | hole {m r : W} : (∀ b ∈ m, b.toNat < 256) → Tp r → Tp (H :: m.flatMap (fun c => [1, c]) ++ 0 :: r)
theorem Tp.app {a b : W} (ha : Tp a) (hb : Tp b) : Tp (a ++ b) := by
  induction ha with
  | nil => exact hb
  | kw k h _ ih => exact .kw k h ih
  | hole h _ ih => have := Tp.hole h ih; simpa using this
theorem Tp.sep (k : UInt64) (hk : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true) : ∀ (l : List W), (∀ a ∈ l, Tp a) → Tp (TypSpec.sep k l)
  | [], _ => .nil
  | [a], h => h a (by simp)
  | a :: b :: l, h => by
    rw [TypSpec.sep]
    · exact ((h a (by simp)).app (.kw k hk .nil)).app (Tp.sep k hk (b :: l) fun a ha => h a (by simp [ha]))
    · simp
theorem Tp.hole0 : Tp [H, 0] := .hole (m := []) (by simp) .nil
theorem Tp.dot {x : W} (hx : IdG x) : Tp (TypSpec.dot x) := by
  obtain ⟨m, -, hb, rfl⟩ := hx
  have := Tp.hole (m := 46 :: m) (r := []) (by intro b h; rcases List.mem_cons.1 h with rfl | h; decide; exact hb.1 b h) .nil
  simpa [TypSpec.dot] using this
theorem Tp.sub {t x : W} (ht : Tp t) (hx : IdG x) : Tp (TypSpec.sub (TypSpec.dot x) t) := by
  induction ht with
  | nil => exact .nil
  | @kw k r h _ ih =>
    have hk : k ≠ H := by intro e; subst e; simp [okTag, H] at h
    have : TypSpec.sub (TypSpec.dot x) (k :: r) = k :: TypSpec.sub (TypSpec.dot x) r := by simp [TypSpec.sub, hk]
    rw [this]; exact .kw k h ih
  | @hole m r h _ ih =>
    obtain ⟨a, -, hb, rfl⟩ := hx
    have e : TypSpec.sub (TypSpec.dot (14 :: a.flatMap (fun c => [1, c]) ++ [0])) (H :: m.flatMap (fun c => [1, c]) ++ 0 :: r) =
        H :: (46 :: a ++ m).flatMap (fun c => [1, c]) ++ 0 :: TypSpec.sub (TypSpec.dot (14 :: a.flatMap (fun c => [1, c]) ++ [0])) r := by
      rw [show H :: m.flatMap (fun c => [1, c]) ++ 0 :: r = [H] ++ (m.flatMap (fun c => [1, c]) ++ [0]) ++ r by simp, sub_app, sub_app, sub_same (flat_byte h)]
      have : TypSpec.sub (TypSpec.dot (14 :: a.flatMap (fun c => [1, c]) ++ [0])) [H] = (TypSpec.dot (14 :: a.flatMap (fun c => [1, c]) ++ [0])).dropLast := by simp [TypSpec.sub]
      rw [this, show TypSpec.dot (14 :: a.flatMap (fun c => [1, c]) ++ [0]) = ([H, 1, 46] ++ a.flatMap (fun c => [1, c])) ++ [0] by simp [TypSpec.dot], List.dropLast_concat]; simp
    rw [e]; refine .hole (fun b hb' => ?_) ih
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hb'
    rcases hb' with rfl | h' | h'
    · decide
    · exact hb.1 b h'
    · exact h b h'
/-- the table holds templates -/
structure SOk (s : S) : Prop where
  type : Fg s.type
  val : Tm s.val
  split : Tm s.split
  flds : ∀ f ∈ s.flds, Tm f.val
  names : ∀ f ∈ s.flds, IdG f.name
  zer : Tp s.val
  name : ∃ m : W, m ≠ [] ∧ NmB m ∧ (46 : UInt64) ∉ m ∧ s.name = 14 :: m.flatMap (fun c => [1, c]) ++ [0]
def TOk (ss : List S) : Prop := ∀ s ∈ ss, SOk s

theorem TOk.row (h : TOk ss) {c : Nat} {s : S} (e : row ss c = some s) : SOk s := by
  unfold TypSpec.row at e; split at e
  · cases e
  · exact h s (List.mem_of_getElem? e)
theorem tyW_fg (h : TOk ss) (c : Nat) : Fg (tyW ss c) := by
  unfold tyW; split
  · rename_i s e; exact (h.row e).type
  · split
    · exact .kws _ (by decide)
    · split
      · exact .kws _ (by decide)
      · split <;> exact .kws _ (by decide)
theorem valW_fg (h : TOk ss) (c : Nat) {n : W} (hn : IdG n) : Fg (valW ss c n) := by
  unfold valW; split
  · rename_i s e; exact (h.row e).val n hn
  · exact .id hn
theorem splitW_fg (h : TOk ss) (c : Nat) {n : W} (hn : IdG n) : Fg (splitW ss c n) := by
  unfold splitW; split
  · rename_i s e; exact (h.row e).split n hn
  · exact .nil
theorem valW_tm (h : TOk ss) (c : Nat) {x : W} (hx : IdG x) : Tm (valW ss c (dot x)) := by
  unfold valW; split
  · rename_i s e; exact (h.row e).val.sub hx
  · exact .dot hx
theorem splitW_tm (h : TOk ss) (c : Nat) {x : W} (hx : IdG x) : Tm (splitW ss c (dot x)) := by
  unfold splitW; split
  · rename_i s e; exact (h.row e).split.sub hx
  · exact .nil

theorem valW_tp (h : TOk ss) (c : Nat) {x : W} (hx : IdG x) : Tp (valW ss c (dot x)) := by
  unfold valW; split
  · rename_i s e; exact (h.row e).zer.sub hx
  · exact .dot hx

theorem splits_tm : ∀ (fl : List Fld) (j : Nat) (cur : W), Tm cur → (∀ f ∈ fl, IdG f.name) → Tm (splits j cur fl)
  | [], _, _, _, _ => by unfold splits; exact .nil
  | [a], _, cur, hc, h => by
    unfold splits
    exact ((((Tm.kws [2] (by decide)).app (.dot (h a (by simp)))).app (.kws [9] (by decide))).app hc).app (.kws [13] (by decide))
  | [a, b], _, cur, hc, h => by
    unfold splits
    exact ((((((Tm.kws [2, 6] (by decide)).app (.dot (h a (by simp)))).app (.kws [15] (by decide))).app (.dot (h b (by simp)))).app (.kws [7, 9] (by decide))).app hc).app (.kws [13] (by decide))
  | a :: b :: c :: fl, j, cur, hc, h => by
    unfold splits
    exact (((((((Tm.kws [2, 6] (by decide)).app (.dot (h a (by simp)))).app (.kws [15] (by decide))).app (.rest j)).app (.kws [7, 9] (by decide))).app hc).app (.kws [13] (by decide))).app
      (splits_tm (b :: c :: fl) (j + 1) (rest j) (.rest j) fun f hf => h f (by simp [hf]))

/-- a name without a dot -/
def NdG (n : W) : Prop := ∃ m : W, m ≠ [] ∧ NmB m ∧ (46 : UInt64) ∉ m ∧ n = 14 :: m.flatMap (fun c => [1, c]) ++ [0]
theorem NdG.id {n : W} (h : NdG n) : IdG n := by obtain ⟨m, a, b, -, c⟩ := h; exact ⟨m, a, b, c⟩
theorem mkS_ok (h : TOk ss) {n : W} (hn : NdG n) {fs : List (W × Nat)} (hf : ∀ f ∈ fs, IdG f.1) : SOk (mkS ss n fs) := by
  have hv : ∀ f ∈ (fs.map fun (x, c) => ({ name := x, ty := c, val := valW ss c (dot x) } : Fld)), Tm f.val ∧ IdG f.name := by
    intro f hx; obtain ⟨⟨x, c⟩, h1, rfl⟩ := List.mem_map.1 hx; exact ⟨valW_tm h c (hf _ h1), hf _ h1⟩
  refine ⟨?_, ?_, ?_, fun f hx => (hv f hx).1, fun f hx => (hv f hx).2, ((Tp.kw 6 (by decide) .nil).app (.sep 15 (by decide) _ fun a ha => ?_)).app (.kw 7 (by decide) .nil), hn⟩
  rotate_right
  · obtain ⟨f, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨⟨x, c⟩, h1, rfl⟩ := List.mem_map.1 hx; exact valW_tp h c (hf _ h1)
  · exact ((Fg.kws [6] (by decide)).app (.sep 16 (by decide) _ fun a ha => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact tyW_fg h _)).app (.kws [7] (by decide))
  · exact ((Tm.kws [6] (by decide)).app (.sep 15 (by decide) _ fun a ha => by
      obtain ⟨f, hx, rfl⟩ := List.mem_map.1 ha; exact (hv f hx).1)).app (.kws [7] (by decide))
  · exact (splits_tm _ 0 _ .hole fun f hx => (hv f hx).2).app (.flat _ fun a ha => by
      obtain ⟨⟨x, c⟩, hx, rfl⟩ := List.mem_map.1 ha; exact splitW_tm h c (hf _ hx))

theorem mkM_ok (h : TOk ss) {n : W} (hn : NdG n) {cs : List (W × List (W × Nat))} (hf : ∀ c ∈ cs, ∀ f ∈ c.2, IdG f.1) : SOk (mkM ss n cs) := by
  have := mkS_ok h hn (fs := (n, 1) :: cs.flatMap (·.2)) fun f hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hn.id
    · obtain ⟨c, h1, h2⟩ := List.mem_flatMap.1 hx; exact hf c h1 f h2
  exact ⟨this.type, this.val, this.split, this.flds, this.names, this.zer, this.name⟩
theorem mkE_ok {n : W} (hn : NdG n) (cs : List W) (q : Bool) : SOk (mkE n cs q) :=
  ⟨.kws [3] (by decide), .hole, .nil, fun f hf => by simp [mkE] at hf, fun f hf => by simp [mkE] at hf, .hole0, hn⟩
theorem mkO_ok (h : TOk ss) (c : Nat) : SOk (mkO ss c) := by
  have := mkM_ok h (n := DotSpec.ON) (cs := [(DotSpec.NONEW, []), (DotSpec.SOMEW, [(DotSpec.fldN DotSpec.SOMEW 1, c)])]) ⟨[37, 111], by decide, by decide, by decide, rfl⟩ fun c hc f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases hf
    · simp only [List.mem_singleton] at hf; subst hf; exact ⟨[115, 111, 109, 101, 64, 49], by decide, by decide, rfl⟩
  exact ⟨this.type, this.val, this.split, this.flds, this.names, this.zer, this.name⟩
theorem addT_ok (h : TOk ss) {s : S} (hs : SOk s) : TOk (ss ++ [s]) ∧ TOk (addT ss s) := by
  have h1 : TOk (ss ++ [s]) := fun x hx => by rcases List.mem_append.1 hx with hx | hx; exact h x hx; rw [List.mem_singleton.1 hx]; exact hs
  refine ⟨h1, ?_⟩
  unfold addT; dsimp only; split
  · intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · rw [List.mem_singleton.1 hx]; exact mkO_ok h1 _
  · exact h1

/-! ### the name of a local with its fields -/
/-- characters: bytes, each after a 1 -/
def Chs (w : W) (m : W) : Prop := (∀ c ∈ m, c.toNat < 256) ∧ w = m.flatMap (fun c => [1, c])
theorem IdG.chs {n : W} (h : IdG n) : ∃ m, Chs ((n.drop 1).dropLast) m := by
  obtain ⟨m, -, hb, rfl⟩ := h
  exact ⟨m, hb.1, by rw [List.cons_append, List.drop_succ_cons, List.drop_zero]; exact List.dropLast_concat⟩
theorem path_chs (T : TOk ss) : ∀ (ps : List W) {c c' : Nat} {w : W}, path ss c ps = some (c', w) → ∃ m, Chs w.dropLast m ∧ w = m.flatMap (fun c => [1, c]) ++ [0] ∧ (ps = [] ∧ m = [] ∨ (46 : UInt64) ∈ m)
  | [], c, c', w, h => by simp only [path, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨[], ⟨by simp, by simp⟩, by simp, .inl ⟨rfl, rfl⟩⟩
  | x :: ps, c, c', w, h => by
    simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨f, ef, c2, w2, ep, rfl, rfl⟩ := h
    obtain ⟨m2, ⟨h1, -⟩, h3, -⟩ := path_chs T ps ep
    have : IdG f.name := by
      unfold proj at ef; split at ef
      · simp only [fld, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.exists, Prod.mk.injEq] at ef
        obtain ⟨_, f', ⟨st, hr, i, hi, g, hg, rfl, rfl⟩, rfl⟩ := ef
        have hg := List.mem_of_getElem? hg
        exact (T.row hr).names _ (by split at hg; exact hg; exact List.mem_of_mem_tail hg)
      · obtain ⟨st, hr, hg⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 ef).1
        split at hg
        · cases hg
        split at hg
        · cases hg
        exact (T.row hr).names _ (List.mem_of_getElem? hg)
    obtain ⟨m1, k1, k2⟩ := this.chs
    have e : [1, 46] ++ (f.name.drop 1).dropLast ++ w2 = (46 :: m1 ++ m2).flatMap (fun c => [1, c]) ++ [0] := by rw [k2, h3]; simp
    refine ⟨46 :: m1 ++ m2, ⟨?_, by rw [e]; exact List.dropLast_concat⟩, e, .inr (by simp)⟩
    intro c hc; simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    · decide
    · exact k1 c hc
    · exact h1 c hc
theorem pre_nodot : ∀ w ∈ preW.map (·.map UInt8.toUInt64), (46 : UInt64) ∉ w := by decide
theorem local_id (T : TOk ss) {env : List (W × Nat)} {a n : W} {c : Nat} (ha : IdG a) (h : local? ss env a = some (c, n)) : IdG n := by
  obtain ⟨m, m1, m2, rfl⟩ := ha
  obtain ⟨m0, ps, h1, h2, h3⟩ := pieces_flat m
  simp only [local?, List.cons_append, List.tail_cons, h1, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨c0, -, c1, w, ep, rfl, rfl⟩ := h
  obtain ⟨mw, ⟨w1, -⟩, w3, w4⟩ := path_chs T ps ep
  have e : (14 :: (m0.flatMap (fun c => [1, c]) ++ [0])).dropLast = 14 :: m0.flatMap (fun c => [1, c]) := dl _
  rcases w4 with ⟨rfl, rfl⟩ | w4
  · rw [h3 rfl] at e ⊢; exact ⟨m, m1, m2, by rw [w3, e]; simp⟩
  · refine ⟨m0 ++ mw, by intro h; simp only [List.append_eq_nil_iff] at h; rw [h.2] at w4; simp at w4, ⟨fun c hc => ?_, fun hp => pre_nodot _ hp (by simp [w4])⟩, by rw [w3, e]; simp⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact m2.1 c (h2 c hc)
    · exact w1 c hc

/-! ### the words read -/
theorem g_tail {k : UInt64} {r : W} (h : TokQ (k :: r)) (hk : ((k != 5) && (k != 14)) = true) : TokQ r := by
  obtain ⟨t, h, q⟩ := h; simp at hk
  cases h with
  | kw _ _ _ _ h0 => exact ⟨_, h0, q.tail⟩
  | num => simp at hk
  | id => simp at hk
/-- the first token -/
theorem g_split {ts a r : W} (ht : TokQ ts) (h : splitTok ts = some (a, r)) :
    TokQ r ∧ (IdG a ∨ (a.head? = some 5 ∧ Fg a) ∨ ∃ k, a = [k] ∧ k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) := by
  obtain ⟨t, ht, q⟩ := ht
  cases ht with
  | nil => simp [splitTok] at h
  | kw k h5 h14 hk h0 =>
    simp only [splitTok, h5, h14, ite_false] at h; cases h; exact ⟨⟨_, h0, q.tail⟩, .inr (.inr ⟨k, rfl, h5, h14, hk⟩)⟩
  | @num r0 t0 bs h8 hb h0 =>
    have e1 : (bs ++ r0).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r0).drop 8 = r0 := List.drop_left' h8
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h; simp only [e1, e2] at h; cases h
    exact ⟨⟨_, h0, q.tail⟩, .inr (.inl ⟨rfl, fun r t hr => ⟨[.num _], by simpa using TokG.num bs h8 hb hr, by simp⟩⟩)⟩
  | id nm hn hb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨⟨_, h0, q.tail⟩, .inl ⟨nm, hn, hb, by simp⟩⟩
theorem g_name {ts n r : W} (ht : TokQ ts) (h : name ts = some (n, r)) : IdG n ∧ TokQ r := by
  simp only [name, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, r', h1, h⟩ := h
  split at h
  · rename_i h14; cases h
    obtain ⟨g1, g2 | ⟨g2, -⟩ | ⟨k, rfl, -, g3, -⟩⟩ := g_split ht h1
    · exact ⟨g2, g1⟩
    · rw [g2] at h14; simp at h14
    · simp at h14; exact absurd h14 g3
  · cases h

/-! ### the words of constructors -/
theorem fg_mu : Fg MUW := .id ⟨[36], by decide, by decide, rfl⟩
theorem fg_le8 (i : Nat) : Fg (5 :: LexSpec.le8 i) := fun r t hr =>
  ⟨[.num _], by simpa using TokG.num (LexSpec.le8 i) (NanoMain.le8_spec i).1 (NanoMain.le8_spec i).2 hr, by simp⟩
theorem ctrW_fg (i : Nat) : Fg (ctrW i) := by
  have : ctrW i = [6] ++ UID ++ [6] ++ (5 :: LexSpec.le8 i) ++ [7, 7] := by simp [ctrW, UID]
  rw [this]; exact ((((Fg.kws [6] (by decide)).app fg_uid).app (.kws [6] (by decide))).app (fg_le8 i)).app (.kws [7, 7] (by decide))
theorem zer_skip (r : W) : ∀ m : W, zer true (m.flatMap (fun c => [1, c]) ++ 0 :: r) = zer false r
  | [] => by cases r <;> simp [zer]
  | c :: m => by have := zer_skip r m; simpa [zer] using this
theorem Tp.zeros {t : W} (h : Tp t) : Fg (TypSpec.zer false t) := by
  induction h with
  | nil => exact .nil
  | @kw k r h _ ih =>
    have hk : k ≠ H := by intro e; subst e; simp [okTag, H] at h
    simp only [zer, hk, ite_false]; exact .cons k h ih
  | @hole m r _ _ ih =>
    rw [List.cons_append]; simp only [zer, ite_true]; rw [zer_skip]; exact (ctrW_fg 0).app ih
theorem zeroW_fg (T : TOk ss) (c : Nat) : Fg (zeroW ss c) := by
  unfold zeroW; split
  · rename_i s e; exact (T.row e).zer.zeros
  · exact Tp.hole0.zeros
theorem zeros_fg (T : TOk ss) (l : List Nat) : Fg (l.flatMap fun t => [15] ++ zeroW ss t) := by
  rw [List.flatMap_def]; refine .flat _ fun a ha => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
  exact (Fg.kws [15] (by decide)).app (zeroW_fg T c)
theorem conA_fg (T : TOk ss) (c i : Nat) : Fg (conA ss c i) := by
  unfold conA; split
  · exact (((Fg.kws [6] (by decide)).app (ctrW_fg i)).app (zeros_fg T _)).app (by split <;> exact .kws _ (by decide))
  · exact ctrW_fg i
theorem conZ_fg (T : TOk ss) (c i : Nat) : Fg (conZ ss c i) := by
  unfold conZ; split
  · exact (zeros_fg T _).app (.kws [7] (by decide))
  · exact .nil
theorem tagW_fg (T : TOk ss) (c : Nat) : Fg (tagW ss c) := by
  unfold tagW; split
  · rename_i s e; split
    · exact .id (dot_id ⟨[36], by decide, by decide, rfl⟩ (NdG.id (T.row e).name))
    · exact fg_mu
  · exact fg_mu
theorem orW_fg {m : W} (hm : Fg m) : ∀ l : List Nat, Fg (orW m l)
  | [] => .nil
  | [i] => fg_le8 i
  | i :: j :: l => by
    have : orW m (i :: j :: l) = [32] ++ (5 :: LexSpec.le8 i) ++ [23] ++ m ++ [33] ++ m ++ [34] ++ orW m (j :: l) := by simp [orW]
    rw [this]
    exact (((((((Fg.kws [32] (by decide)).app (fg_le8 i)).app (.kws [23] (by decide))).app hm).app (.kws [33] (by decide))).app hm).app (.kws [34] (by decide))).app (orW_fg hm (j :: l))
theorem armW_fg (T : TOk ss) (c : Nat) (l : List Nat) : Fg (armW (tagW ss c) l) := by
  have hm := tagW_fg T c
  unfold armW
  refine ((((Fg.kws [32] (by decide)).app ?_).app (.kws [23] (by decide))).app hm).app (.kws [33] (by decide))
  split
  · exact orW_fg hm l
  · exact ((Fg.kws [6] (by decide)).app (orW_fg hm l)).app (.kws [7] (by decide))
/-- the name of the identity on a type: `@:` and the type's name -/
theorem tid_nd (T : TOk ss) (c : Nat) : ∃ m : W, NmB m ∧ DefNm (m.map UInt64.toNat) ∧ m ≠ [] ∧ tid ss c = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by
  have N : ∀ c, ∃ m : W, (∀ b ∈ m, b.toNat < 256) ∧ (46 : UInt64) ∉ m ∧ (match row ss c with | some s => s.name.drop 1 | none => [0]) = m.flatMap (fun c => [1, c]) ++ [0] := fun c => by
    cases e : row ss c with
    | none => exact ⟨[], by simp, by simp, rfl⟩
    | some s => obtain ⟨m, -, h2, h3, h4⟩ := (T.row e).name; exact ⟨m, h2.1, h3, by simp only [h4]; rfl⟩
  obtain ⟨m, h1, h2, h3⟩ : ∃ m : W, (∀ b ∈ m, b.toNat < 256) ∧ (46 : UInt64) ∉ m ∧ tid ss c = [14, 1, 64, 1, 58] ++ (m.flatMap (fun c => [1, c]) ++ [0]) := by
    unfold tid; dsimp only
    split
    · split
      · exact ⟨[32], by decide, by decide, rfl⟩
      · obtain ⟨m, h1, h2, h3⟩ := N (c - 1)
        exact ⟨32 :: m, by intro b hb; rcases List.mem_cons.1 hb with rfl | hb; decide; exact h1 b hb, by simp only [List.mem_cons, not_or]; exact ⟨by decide, h2⟩, congrArg (fun w => [14, 1, 64, 1, 58] ++ ([1, 32] ++ w)) h3⟩
    · obtain ⟨m, h1, h2, h3⟩ := N c; exact ⟨m, h1, h2, congrArg (fun w => [14, 1, 64, 1, 58] ++ w) h3⟩
  have at1 : ∀ w ∈ preW.map (·.map UInt8.toUInt64), w.head? ≠ some 64 := by decide
  have at2 : ∀ w ∈ preW.map (·.map UInt8.toNat), w.head? ≠ some 64 := by decide
  have at3 : ∀ w ∈ NameSpec.rootNames, w.head? ≠ some 64 := by decide +kernel
  refine ⟨64 :: 58 :: m, ⟨?_, fun h => at1 _ h rfl⟩, ⟨?_, ?_, fun h => at2 _ h rfl, fun h => at3 _ h rfl⟩, by simp, by rw [h3]; simp⟩
  · intro b hb; simp only [List.mem_cons] at hb; rcases hb with rfl | rfl | hb
    · decide
    · decide
    · exact h1 b hb
  · intro b hb; simp only [List.map_cons, List.mem_cons, List.mem_map] at hb; rcases hb with rfl | rfl | ⟨u, hu, rfl⟩
    · decide
    · decide
    · exact h1 u hu
  · intro hb; simp only [List.map_cons, List.mem_cons, List.mem_map] at hb; rcases hb with hb | hb | ⟨u, hu, e⟩
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
    · have : u = 46 := UInt64.toNat_inj.1 e; exact h2 (this ▸ hu)
theorem tid_fg (T : TOk ss) (c : Nat) : Fg (tid ss c) := by obtain ⟨m, a, -, b, e⟩ := tid_nd T c; exact .id ⟨m, b, a, e⟩
theorem named_g {ts r : W} {c : Nat} (ht : TokQ ts) (h : named ss ts = some (c, r)) : TokQ r := by
  unfold named at h; split at h
  · split at h
    · cases h; exact g_tail (g_tail ht (by decide)) (by decide)
    · cases h
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨n, r1, h1, c1, -, h⟩ := h
    have := (g_name (g_tail ht (by decide)) h1).2
    split at h <;> cases h
    exact this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨n, r1, h1, _, -, -, rfl⟩ := h
    exact (g_name ht h1).2

/-! ### expressions -/
def okF (st : List Fr) : Prop := ∀ f ∈ st, match f.k with | .letv x _ => IdG x | .wth _ _ p => IdG p | _ => True

theorem done_fg (T : TOk ss) {s : St} {c : Nat} {w : W} {s' : St} (h : done ss s c = some (w, s')) : Fg w ∧ (okF s.stk → okF s'.stk) := by
  obtain ⟨env, stk, e, c0, l⟩ := s
  unfold done at h
  split at h
  · cases h
  · split at h
    · rename_i p ps res mk e1 n l1 r hs
      simp only at hs; subst hs
      split at h
      · cases h
        refine ⟨by split <;> exact .kws _ (by decide), fun h f hf => ?_⟩
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · trivial
        · exact h f (by simp [hf])
      · split at h
        · cases h
        · cases h
          exact ⟨by split; exact .nil; split; exact .kws _ (by decide); exact conZ_fg T _ _, fun h f hf => h f (by simp only [back] at hf; simp [hf])⟩
    · cases h; exact ⟨.nil, fun h => h⟩
/-- a step: the words written, the rest, the names in the open parts -/
def StepG (s' : St) (w r : W) : Prop := Fg w ∧ TokQ r ∧ okF s'.stk
theorem fin_g (T : TOk ss) {s : St} (ok : okF s.stk) {c : Nat} {w0 r0 w r : W} {s' : St} (h : ((done ss s c).map fun (w', s2) => (w0 ++ w', s2, r0)) = some (w, s', r))
    (h0 : Fg w0) (hr : TokQ r0) : StepG s' w r := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨a, b, h1, rfl, rfl, rfl⟩ := h
  obtain ⟨g1, g2⟩ := done_fg T h1
  exact ⟨h0.app g1, hr, g2 ok⟩
theorem push_ok {s : St} (ok : okF s.stk) {k : K} {e : Nat} {l : Nat} (hk : match k with | .letv x _ => IdG x | .wth _ _ p => IdG p | _ => True) : okF (push s k e l).stk := by
  intro f hf; simp only [push, List.mem_cons] at hf
  rcases hf with rfl | hf
  · exact hk
  · exact ok f hf
theorem fldEq_g {c : Nat} {ts r : W} {i : Nat} {f : Fld} (ht : TokQ ts) (h : fldEq ss c ts = some (i, f, r)) : TokQ r := by
  simp only [fldEq, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨x, r1, h1, h⟩ := h
  have g := (g_name ht h1).2
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, _, _, _, rfl⟩ := h; exact g_tail g (by decide)
  · cases h
theorem keep_fg {s : S} (h : SOk s) {p : W} (hp : IdG p) (i j : Nat) : Fg (keep s p i j) := by
  unfold keep; rw [List.flatMap_def]
  refine .flat _ fun a ha => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
  exact (h.flds f (List.mem_of_mem_drop (List.mem_of_mem_take hf)) p hp).app (.kws _ (by decide))
theorem tail_fg {s : S} (h : SOk s) {p : W} (hp : IdG p) (i : Nat) : Fg (tail s p i) := by
  unfold TypSpec.tail; rw [List.flatMap_def]
  refine .flat _ fun a ha => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
  exact (Fg.kws _ (by decide)).app (h.flds f (List.mem_of_mem_drop hf) p hp)

theorem arity_tag {k : UInt64} {n : Nat} (h : prim k = some n) : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true := by
  have : 39 ≤ k ∧ k ≤ 47 := by
    unfold prim at h
    split at h
    · rename_i e; subst e; decide
    split at h
    · rename_i e; rcases e with rfl | rfl | rfl <;> decide
    split at h
    · rename_i e; subst e; decide
    split at h
    · rename_i e; exact ⟨UInt64.le_trans (by decide) e.1, e.2⟩
    · cases h
  have a := UInt64.le_iff_toNat_le.1 this.1; have b := UInt64.le_iff_toNat_le.1 this.2
  simp only [UInt64.reduceToNat] at a b
  have n5 : k ≠ 5 := by intro e; subst e; simp at a
  have n14 : k ≠ 14 := by intro e; subst e; simp at a
  have n1 : k ≠ 1 := by intro e; subst e; simp at a
  simp [n5, n14, n1, okTag]; omega
theorem op_tag {k : UInt64} (h : isOp k = true) : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true := by
  simp only [isOp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h
  have e : ∀ c : UInt64, k = c → k.toNat = c.toNat := fun c e => by rw [e]
  have n5 : k ≠ 5 := by intro e; subst e; revert h; decide
  have n14 : k ≠ 14 := by intro e; subst e; revert h; decide
  have n1 : k ≠ 1 := by intro e; subst e; revert h; decide
  have : (10 ≤ k.toNat ∧ k.toNat ≤ 12) ∨ k.toNat = 22 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ (26 ≤ k.toNat ∧ k.toNat ≤ 29) := by
    rcases h with (((h | h) | h) | h) | h
    · exact .inl h
    · exact .inr (.inl (e _ h))
    · exact .inr (.inr (.inl (e _ h)))
    · exact .inr (.inr (.inr (.inl (e _ h))))
    · exact .inr (.inr (.inr (.inr h)))
  simp [n5, n14, n1, okTag]; omega

theorem drop8_g : ∀ {r : W}, TokQ r → TokQ (r.dropWhile (· == 8))
  | [], h => h
  | k :: r, h => by
    simp only [List.dropWhile_cons]; split
    · rename_i e; have e := beq_iff_eq.1 e; subst e; exact drop8_g (g_tail h (by decide))
    · exact h
theorem arm_g {env : List (W × Nat)} {c : Nat} : ∀ (f : Nat) {seen l : List Nat} {ts r : W}, TokQ ts → arm ss env c f seen ts = some (l, r) → TokQ r
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, seen, l, ts, r, ht, h => by
    simp only [arm, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, c', i, -, h⟩ := h
    have g := drop8_g (g_name ht h1).2
    split at h
    · cases h
    split at h
    · rename_i e; rw [e] at g; cases h; exact g_tail g (by decide)
    · rename_i e; rw [e] at g; exact arm_g f (g_tail g (by decide)) h
    · cases h

theorem atom_g (T : TOk ss) {s : St} (ok : okF s.stk) {b : Bool} {c d : Nat} {w0 r0 w r : W} {s' : St} (h : ((done ss s c).map fun (w', s2) => (opn d b ++ w0 ++ shut b ++ w', s2, r0)) = some (w, s', r))
    (hw : Fg w0) (hr : TokQ r0) : StepG s' w r := fin_g T ok h (((opn_fg _ _).app hw).app (shut_fg _)) hr
theorem opnd_g (T : TOk ss) {s : St} (ok : okF s.stk) {ts w r : W} {s' : St} (ht : TokQ ts) (H : opnd ss ds s ts = some (w, s', r)) : StepG s' w r := by
  unfold opnd at H
  replace H := Option.bind_eq_some_iff.1 H
  obtain ⟨⟨a, r0⟩, h0, H⟩ := H
  simp only at H
  obtain ⟨g0, ga⟩ := g_split ht h0
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    · split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, h1, H⟩ := H
        obtain ⟨n1, l1⟩ := g_name (g_tail g0 (by decide)) h1
        split at H
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, h3, H⟩ := H
          obtain ⟨n3, l3⟩ := g_name (g_tail l1 (by decide)) h3
          split at H
          · split at H
            · cases H
            · cases H
              exact ⟨((((Fg.kws _ (by decide)).app (.id n1)).app (.kws _ (by decide))).app (.id n3)).app (.kws _ (by decide)),
                g_tail (g_tail l3 (by decide)) (by decide), push_ok ok trivial⟩
          · cases H
        · cases H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, h1, H⟩ := H
        obtain ⟨n1, l1⟩ := g_name g0 h1
        have W : Fg ([2] ++ x ++ [9]) := ((Fg.kws _ (by decide)).app (.id n1)).app (.kws _ (by decide))
        split at H
        · cases H
        split at H
        · cases H; exact ⟨W, g_tail l1 (by decide), push_ok ok n1⟩
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨c, r3, h3, H⟩ := H
          have l3 := named_g (g_tail l1 (by decide)) h3
          split at H
          · split at H
            · cases H; exact ⟨(W.app fg_uid).app (.kws [6] (by decide)), g_tail l3 (by decide), push_ok ok n1⟩
            split at H <;> cases H
            · exact ⟨(W.app (tid_fg T _)).app (.kws [6] (by decide)), g_tail l3 (by decide), push_ok ok n1⟩
            · exact ⟨W, g_tail l3 (by decide), push_ok ok n1⟩
          · cases H
        · cases H
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    split at H
    · split at H
      · cases H
      · simp only [Option.map_eq_some_iff, Prod.exists] at H
        obtain ⟨l, r1, h1, H⟩ := H
        have g1 := arm_g _ g0 h1
        split at H
        · cases H; exact ⟨.nil, g1, ok⟩
        · cases H; exact ⟨armW_fg T _ _, g1, push_ok ok trivial⟩
    · cases H
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H; exact ⟨.nil, g0, ok⟩
    · cases H
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    · cases H; exact ⟨.kws _ (by decide), g0, push_ok ok trivial⟩
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · rename_i k r1 _
      split at H
      · cases H
      split at H
      · rename_i hk; subst hk
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
        obtain ⟨_, -, _, -, H⟩ := H; cases H
        exact ⟨(Fg.kws [6] (by decide)).app (opn_fg _ _), g_tail g0 (by decide), push_ok ok trivial⟩
      split at H
      · rename_i hk; subst hk
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        split at H
        · cases H
        · cases H; exact ⟨(Fg.kws [6] (by decide)).app (opn_fg _ _), fldEq_g (g_tail g0 (by decide)) hf, push_ok ok trivial⟩
      split at H
      · rename_i hk; subst hk
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨p, r2, hn, c, _, -, H⟩ := H
        obtain ⟨n1, l1⟩ := g_name (g_tail g0 (by decide)) hn
        split at H
        · cases H
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨t', hr, k, f, r3, hf, H⟩ := H; cases H
          exact ⟨((Fg.kws [6] (by decide)).app (keep_fg (T.row hr) n1 _ _)).app (opn_fg _ _), fldEq_g l1 hf, push_ok ok n1⟩
      · cases H; exact ⟨(opn_fg _ _).app (.kws [6] (by decide)), g0, push_ok ok trivial⟩
    · cases H
  replace H := ite_some H
  rcases H with ⟨h5, H⟩ | ⟨-, H⟩
  · have h5 := h5
    have fa : Fg a := by
      rcases ga with g | ⟨-, g⟩ | ⟨k, rfl, g, -⟩
      · exact .id g
      · exact g
      · simp at h5; exact absurd h5 g
    exact atom_g T ok H fa g0
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · exact atom_g T ok H (.kws _ (by decide)) (g_tail g0 (by decide))
    · cases H
  replace H := ite_some H
  rcases H with ⟨h14, H⟩ | ⟨-, H⟩
  · have h14 := h14
    have na : IdG a := by
      rcases ga with g | ⟨g, -⟩ | ⟨k, rfl, -, g, -⟩
      · exact g
      · rw [g] at h14; simp at h14
      · simp at h14; exact absurd h14 g
    split at H
    · rename_i hl; exact atom_g T ok H (valW_fg T _ (local_id T na hl)) g0
    · split at H
      · split at H
        · exact fin_g T ok H ((conA_fg T _ _).app (conZ_fg T _ _)) g0
        split at H
        · cases H
        · cases H; exact ⟨conA_fg T _ _, g0, push_ok ok trivial⟩
      split at H
      · split at H
        · cases H
        · simp only [Option.bind_eq_some_iff] at H
          obtain ⟨d, -, H⟩ := H
          split at H
          · exact atom_g T ok H (.id na) g0
          · split at H
            · cases H
            · cases H; exact ⟨.id na, g0, push_ok ok trivial⟩
      · split at H
        · cases H
        · obtain ⟨_, -, H⟩ := Option.bind_eq_some_iff.1 H
          split at H
          · cases H
          obtain ⟨_, -, H⟩ := Option.map_eq_some_iff.1 H; cases H
          exact ⟨.kws _ (by decide), g0, push_ok ok trivial⟩
      · cases H
  · split at H
    · simp only [Option.bind_eq_some_iff] at H
      obtain ⟨n, hn, H⟩ := H
      have fk := Fg.kw _ (arity_tag hn)
      split at H
      · exact atom_g T ok H fk g0
      · split at H
        · cases H
        · cases H; exact ⟨fk, g0, push_ok ok trivial⟩
    · cases H

theorem close_g : ∀ (st : List Fr) {s s' : St}, s.stk = st → close st s = some s' → okF s.stk → okF s'.stk
  | [], s, s', _, H, h => by injection H with H; subst H; exact h
  | ⟨k, e, n, l⟩ :: r, s, s', hs, H, h => by
    cases k
    case els t =>
      simp only [close] at H
      split at H
      · refine close_g r (s := { back s ⟨.els t, e, n, l⟩ r with c := t }) rfl H fun f hf => h f ?_
        simp only [back] at hf; rw [hs]; simp [hf]
      · cases H
    all_goals (injection H with H; subst H; exact h)

theorem oper_g (T : TOk ss) {s : St} (ok : okF s.stk) {k : UInt64} {r0 w r : W} {s' : St} (h0 : TokQ (k :: r0)) (H : oper ss s k r0 = some (w, s', r)) : StepG s' w r := by
  unfold oper at H
  split at H
  · rename_i hk
    have hk := op_tag hk
    split at H
    · cases H; exact ⟨.kw _ hk, g_tail h0 (by simp only [Bool.and_eq_true] at hk ⊢; exact hk.1.1), ok⟩
    · cases H
  simp only [Option.bind_eq_some_iff] at H
  obtain ⟨s1, h1, H⟩ := H
  have ok1 := close_g _ rfl h1 ok
  clear h1 ok
  obtain ⟨env, stk, e, c, l⟩ := s1
  rcases stk with _ | ⟨⟨k', e2, n, l2⟩, st⟩
  · cases H
  have okf := ok1 ⟨k', e2, n, l2⟩ (by simp)
  have okb : okF st := fun f hf => ok1 f (by simp [hf])
  have S0 : ∀ {e' : Nat} {env' : List (W × Nat)}, okF (St.mk env' (⟨k', e2, n, l2⟩ :: st) e' 0 l).stk := fun {_ _} => ok1
  cases k' <;> simp only at H okf
  case letv x mm =>
    split at H
    · rename_i hk; obtain ⟨rfl, -⟩ := hk; cases H
      exact ⟨((show Fg (if mm = 1 then [7] else []) by split <;> exact .kws _ (by decide)).app (.kws [13] (by decide))).app (splitW_fg T _ okf), g_tail h0 (by decide), okb⟩
    · cases H
  case arm c1 seen ty =>
    split at H
    · cases H
    rename_i hk
    have hk : k = 110 := Decidable.not_not.1 fun e => hk (.inl e)
    subst hk
    have g1 := g_tail h0 (by decide)
    split at H
    · rename_i h34; cases H
      refine ⟨.kws _ (by decide), ?_, push_ok okb trivial⟩
      rcases r0 with _ | ⟨x, r1⟩
      · simp at h34
      · simp at h34; subst h34; exact g_tail g1 (by decide)
    · simp only [Option.map_eq_some_iff, Prod.exists] at H
      obtain ⟨l', r1, h1, H⟩ := H
      have g2 := arm_g _ g1 h1
      split at H
      · cases H; exact ⟨.kws _ (by decide), g2, push_ok okb trivial⟩
      · cases H; exact ⟨(Fg.kws [34] (by decide)).app (armW_fg T _ _), g2, push_ok okb trivial⟩
  case letp x y =>
    split at H
    · rename_i hk; subst hk; cases H; exact ⟨.kws _ (by decide), g_tail h0 (by decide), okb⟩
    · cases H
  case cond =>
    split at H
    · rename_i hk; subst hk
      split at H
      · cases H; exact ⟨(Fg.kws [23] (by decide)).app (show Fg (5 :: [1, 0, 0, 0, 0, 0, 0, 0]) from (by decide : LexSpec.le8 1 = [1, 0, 0, 0, 0, 0, 0, 0]) ▸ fg_le8 1), g_tail h0 (by decide), ok1⟩
      · cases H
    split at H
    · rename_i hk; split at H
      · cases H
        rcases hk with rfl | rfl | rfl <;> exact ⟨.kws _ (by decide), g_tail h0 (by decide), ok1⟩
      · cases H
    · split at H
      · rename_i hk; subst hk; cases H; exact ⟨.kws _ (by decide), g_tail h0 (by decide), push_ok okb trivial⟩
      · cases H
  case thn =>
    split at H
    · rename_i hk; subst hk; cases H; exact ⟨.kws _ (by decide), g_tail h0 (by decide), push_ok okb trivial⟩
    · cases H
  case par =>
    split at H
    · rename_i hk; subst hk; exact fin_g T okb H ((Fg.kws [7] (by decide)).app (shut_fg _)) (g_tail h0 (by decide))
    · split at H
      · rename_i hk; obtain ⟨rfl, -⟩ := hk; cases H; exact ⟨.kws _ (by decide), g_tail h0 (by decide), ok1⟩
      · cases H
  case anon c1 i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · rename_i hk; subst hk; cases H; exact ⟨((shut_fg _).app (.kws [15] (by decide))).app (opn_fg _ _), g_tail h0 (by decide), push_ok okb trivial⟩
      · cases H
    · split at H
      · split at H
        · rename_i hk; subst hk; exact fin_g T okb H ((shut_fg _).app (.kws [7] (by decide))) (g_tail (g_tail h0 (by decide)) (by decide))
        · cases H
      · cases H
  case recd c1 i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · rename_i hk; subst hk
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        split at H
        · cases H; exact ⟨((shut_fg _).app (.kws [15] (by decide))).app (opn_fg _ _), fldEq_g (g_tail h0 (by decide)) hf, push_ok okb trivial⟩
        · cases H
      · cases H
    · split at H
      · split at H
        · rename_i hk; subst hk; exact fin_g T okb H ((shut_fg _).app (.kws [7] (by decide))) (g_tail (g_tail h0 (by decide)) (by decide))
        · cases H
      · cases H
  case wth c1 i p =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, hr, H⟩ := H
    split at H
    · rename_i hk; subst hk
      simp only [Option.bind_eq_some_iff, Prod.exists] at H
      obtain ⟨j, _, _, hf, H⟩ := H
      split at H
      · cases H
        exact ⟨(((shut_fg _).app (.kws [15] (by decide))).app (keep_fg (T.row hr) okf _ _)).app (opn_fg _ _), fldEq_g (g_tail h0 (by decide)) hf, push_ok okb okf⟩
      · cases H
    · split at H
      · rename_i hk; subst hk
        split at H
        · exact fin_g T okb H (((shut_fg _).app (tail_fg (T.row hr) okf _)).app (.kws _ (by decide))) (g_tail (g_tail h0 (by decide)) (by decide))
        · cases H
      · cases H
  all_goals cases H

theorem expr_g (T : TOk ss) : ∀ (f : Nat) {s : St} {ts w r : W}, okF s.stk → TokQ ts → expr ss ds f s ts = some (w, r) → Fg w ∧ TokQ r
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, s, ts, w, r, ok, ht, h => by
    have go : ∀ {w1 : W} {s1 : St} {r1 : W}, StepG s1 w1 r1 → ((expr ss ds f s1 r1).map fun (o, r') => (w1 ++ o, r')) = some (w, r) → Fg w ∧ TokQ r := by
      intro w1 s1 r1 hs h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r', h1, rfl, rfl⟩ := h
      obtain ⟨i1, i2⟩ := expr_g T f hs.2.2 hs.2.1 h1
      exact ⟨hs.1.app i1, i2⟩
    unfold expr at h
    split at h
    · simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨w1, s1, r1, h1, h⟩ := h
      exact go (opnd_g T ok ht h1) h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨s1, -, h⟩ := h
        split at h
        · cases h; exact ⟨.nil, ht⟩
        · cases h
      · split at h
        · simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨w1, s1, r1, h1, h⟩ := h
          exact go (oper_g T ok ht h1) h
        · cases h

/-! ### declarations -/
theorem body_g (T : TOk ss) {bs : List (W × Nat)} (hb : ∀ b ∈ bs, IdG b.1) {res : Nat} {ts w r : W} (ht : TokQ ts) (h : body ss ds bs res ts = some (w, r)) :
    Fg w ∧ TokQ r := by
  unfold body at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨o, r', h1, rfl, rfl⟩ := h
    obtain ⟨g1, g2⟩ := expr_g T _ (by intro f hf; simp at hf; subst hf; trivial) ht h1
    exact ⟨(Fg.flat _ fun a ha => by obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha; exact splitW_fg T _ (hb b hb')).app g1, g2⟩
  · cases h
theorem plain_g : ∀ (ts : W) (d : Nat), TokQ ts → Fg (plainTy d ts).1 ∧ TokQ (plainTy d ts).2
  | [], d, h => by cases d <;> exact ⟨.nil, h⟩
  | k :: r, d, h => by
    simp only [plainTy]
    split
    · exact ⟨.nil, h⟩
    · split
      · rename_i hk
        have hk' : ((k != 5) && (k != 14) && (k != 1) && okTag k.toNat) = true := by
          rcases hk with rfl | rfl | rfl | rfl | ⟨a, b⟩
          · decide
          · decide
          · decide
          · decide
          · have a := UInt64.le_iff_toNat_le.1 a; have b := UInt64.le_iff_toNat_le.1 b
            simp only [UInt64.reduceToNat] at a b
            have n5 : k ≠ 5 := by intro e; subst e; simp at a
            have n14 : k ≠ 14 := by intro e; subst e; simp at a
            have n1 : k ≠ 1 := by intro e; subst e; simp at a
            simp [n5, n14, n1, okTag]; omega
        have g := plain_g r (if k = 6 then d + 1 else if k = 7 then d - 1 else d) (g_tail h (by simp only [Bool.and_eq_true] at hk' ⊢; exact hk'.1.1))
        exact ⟨.cons k hk' g.1, g.2⟩
      · exact ⟨.nil, h⟩
theorem ty_g (T : TOk ss) {ts w r : W} {c : Nat} (ht : TokQ ts) (h : ty ss ts = some (c, w, r)) : Fg w ∧ TokQ r := by
  unfold ty at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨c', r', hn, rfl, rfl, rfl⟩ := h
    exact ⟨tyW_fg T _, named_g ht hn⟩
  · have l := plain_g ts 0 ht
    simp only at h
    split at h <;> cases h
    exact l
theorem names_g : ∀ (f : Nat) (ts : W), TokQ ts → (∀ n ∈ (names f ts).1, IdG n) ∧ TokQ (names f ts).2
  | 0, ts, h => ⟨by simp [names], h⟩
  | f + 1, ts, h => by
    simp only [names]
    split
    · rename_i n r hn
      obtain ⟨a, b⟩ := g_name h hn; have ih := names_g f r b
      exact ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact a; exact ih.1 x hx, ih.2⟩
    · exact ⟨by simp, h⟩
theorem binders_g (T : TOk ss) : ∀ (f : Nat) {ts w r : W} {bs : List (W × Nat)}, TokQ ts → binders ss f ts = some (bs, w, r) → Fg w ∧ TokQ r ∧ ∀ b ∈ bs, IdG b.1
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, bs, ht, h => by
    unfold binders at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      have nl := names_g (f + 1) ts' (g_tail ht (by decide))
      simp only at h
      generalize names (f + 1) ts' = p at *
      obtain ⟨ns, r0⟩ := p
      simp only at h nl
      split at h
      · rename_i r1
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨c, w1, r2, h1, h⟩ := h
        have tl := ty_g T (g_tail nl.2 (by decide)) h1
        split at h
        · rename_i r3
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨bs', w', r4, h2, rfl, rfl, rfl⟩ := h
          obtain ⟨g1, g2, g3⟩ := binders_g T f (g_tail tl.2 (by decide)) h2
          refine ⟨((((((Fg.kws [6] (by decide)).app (.flat _ fun a ha => .id (nl.1 a ha))).app (.kws [8] (by decide))).app tl.1).app (.kws [7] (by decide)))).app g1, g2, fun b hb => ?_⟩
          simp only [List.mem_append, List.mem_map] at hb
          rcases hb with ⟨n, hn, rfl⟩ | hb
          · exact nl.1 n hn
          · exact g3 b hb
        · cases h
      · cases h
    · cases h; exact ⟨.nil, ht, by simp⟩
theorem arrows_g (T : TOk ss) : ∀ (f : Nat) {ts w r : W} {cs : List Nat}, TokQ ts → arrows ss f ts = some (cs, w, r) → Fg w ∧ TokQ r
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, cs, ht, h => by
    simp only [arrows, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨c, w1, r1, h1, h⟩ := h
    have tl := ty_g T ht h1
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨cs', w', r3, h2, rfl, rfl, rfl⟩ := h
      obtain ⟨g1, g2⟩ := arrows_g T f (g_tail tl.2 (by decide)) h2
      exact ⟨(tl.1.app (.kws _ (by decide))).app g1, g2⟩
    · cases h; exact tl
theorem pats_g : ∀ (f : Nat) {ts w r : W} {ns : List W}, TokQ ts → pats f ts = some (ns, w, r) → Fg w ∧ TokQ r ∧ ∀ n ∈ ns, IdG n
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, ns, ht, h => by
    unfold pats at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨n, r1, h1, l, w', r2, h2, rfl, rfl, rfl⟩ := h
      obtain ⟨n1, l1⟩ := g_name (g_tail ht (by decide)) h1
      obtain ⟨g1, g2, g3⟩ := pats_g f l1 h2
      exact ⟨((Fg.kws _ (by decide)).app (.id n1)).app g1, g2, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact n1; exact g3 x hx⟩
    · cases h; exact ⟨.kws _ (by decide), g_tail ht (by decide), by simp⟩
    · cases h
theorem zip_g : ∀ (ns : List W) (cs : List Nat), (∀ n ∈ ns, IdG n) → ∀ b ∈ ns.zip cs, IdG b.1 := fun ns cs h b hb =>
  h _ (List.of_mem_zip (a := b.1) (b := b.2) hb).1
/-- a number's token -/
theorem g_num {b1 b2 b3 b4 b5 b6 b7 b8 : UInt64} {r : W} (h : TokQ (5 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: r)) : TokQ r :=
  (g_split h (a := [5, b1, b2, b3, b4, b5, b6, b7, b8]) (r := r) (by simp [splitTok])).1
theorem fg_num (b : UInt64) (hb : b.toNat < 256) : Fg [5, b, 0, 0, 0, 0, 0, 0, 0] := fun r t hr =>
  ⟨[.num _], by simpa using TokG.num [b, 0, 0, 0, 0, 0, 0, 0] rfl (by simp; exact hb) hr, by simp⟩
theorem pre_g : ∀ (f : Nat) {ts w r : W} {ns : List W}, TokQ ts → pre f ts = (ns, w, r) → Fg w ∧ TokQ r ∧ ∀ n ∈ ns, IdG n
  | 0, ts, w, r, ns, ht, h => by simp only [pre] at h; cases h; exact ⟨.kws [] (by decide), ht, by simp⟩
  | f + 1, ts, w, r, ns, ht, h => by
    simp only [pre] at h
    split at h
    · rename_i n r1 hn
      obtain ⟨n1, l1⟩ := g_name ht hn
      cases hp : pre f r1 with
      | mk ns1 q =>
      obtain ⟨w1, r2⟩ := q
      obtain ⟨g1, g2, g3⟩ := pre_g f (g_tail l1 (by decide)) hp
      rw [hp] at h; cases h
      exact ⟨((Fg.id n1).app (.kws [15] (by decide))).app g1, g2, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact n1; exact g3 x hx⟩
    · cases h; exact ⟨.kws [] (by decide), ht, by simp⟩
theorem clause_g (T : TOk ss) {step : Bool} {cs : List Nat} {res : Nat} {ts w r : W} (ht : TokQ ts) (h : clause ss ds step cs res ts = some (w, r)) :
    Fg w ∧ TokQ r := by
  unfold clause at h
  split at h
  · rename_i r0
    have g0 := g_tail ht (by decide)
    cases hp : pre (r0.length + 1) r0 with
    | mk n0 q =>
    obtain ⟨w0, rr⟩ := q
    rw [hp] at h
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, wa, nb, r2, h2, ns, w', r3, h3, h⟩ := h
    obtain ⟨y1, y2, y3⟩ := pre_g _ g0 hp
    obtain ⟨g1, ga⟩ := g_split y2 h1
    have X : Fg wa ∧ TokQ r2 ∧ ∀ b ∈ nb, IdG b.1 := by
      split at h2
      · split at h2
        · rename_i hc; cases h2
          have na : IdG a := by
            rcases ga with g | ⟨g, -⟩ | ⟨k, rfl, -, g, -⟩
            · exact g
            · rw [g] at hc; simp at hc
            · have := hc.1; simp at this; exact absurd this g
          have e := List.take_append_drop 10 r1
          rw [hc.2] at e
          refine ⟨?_, g_num (g_tail (k := 10) (by rw [← e] at g1; exact g1) (by decide)), fun b hb => by simp at hb; subst hb; exact na⟩
          rw [hc.2]; exact (Fg.id na).app ((Fg.kws [10] (by decide)).app (fg_num 1 (by decide)))
        · cases h2
      · split at h2
        · rename_i hc; cases h2; subst hc; exact ⟨fg_num 0 (by decide), g1, by simp⟩
        · cases h2
    obtain ⟨x1, x2, x3⟩ := X
    obtain ⟨p1, p2, p3⟩ := pats_g _ x2 h3
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r4, h4, rfl, rfl⟩ := h
      obtain ⟨b1, b2⟩ := body_g T (fun b hb => by rcases List.mem_append.1 hb with hb | hb; exact zip_g _ _ (fun x hx => (List.mem_append.1 hx).elim (y3 x) (p3 x)) b hb; exact x3 b hb) p2 h4
      exact ⟨((((Fg.kws [18] (by decide)).app y1).app x1).app p1).app b1, b2⟩
  · cases h
theorem headDef_g (T : TOk ss) {ts w r : W} {bs : List (W × Nat)} {c : Nat} (ht : TokQ ts) (h : headDef ss ds ts = some (bs, c, w, r)) : Fg w ∧ TokQ r := by
  simp only [headDef, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨bs', w1, r1, h1, h⟩ := h
  obtain ⟨g1, g2, g3⟩ := binders_g T _ ht h1
  split at h
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨c', w2, r3, h2, h⟩ := h
    have tl := ty_g T (g_tail g2 (by decide)) h2
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r5, h3, rfl, rfl, rfl, rfl⟩ := h
      have bl := body_g T g3 (g_tail tl.2 (by decide)) h3
      exact ⟨(((g1.app (.kws _ (by decide))).app tl.1).app (.kws _ (by decide))).app bl.1, bl.2⟩
    · cases h
  · cases h
theorem headFuel_g (T : TOk ss) {n ts w r : W} {ps : List Nat} {c : Nat} (ht : TokQ ts) (h : headFuel ss ds n ts = some (ps, c, w, r)) : Fg w ∧ TokQ r := by
  simp only [headFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨cs, w1, r2, h1, z, r3, h2, s, r4, h3, rfl, rfl, rfl, rfl⟩ := h
  have a1 := arrows_g T _ ht h1; have a2 := clause_g T a1.2 h2; have a3 := clause_g T a2.2 h3
  exact ⟨(a1.1.app a2.1).app a3.1, a3.2⟩
theorem fldTy_g {ts r : W} {c : Nat} (g1 : TokQ ts) (h1 : fldTy ss ts = some (c, r)) : TokQ r := by
  unfold fldTy at h1; split at h1
  · cases h1; exact g_tail g1 (by decide)
  · cases h1; exact g_tail g1 (by decide)
  · cases h1; exact g_tail g1 (by decide)
  · cases h1; exact g_tail (g_tail g1 (by decide)) (by decide)
  · exact named_g g1 h1
theorem two_g : ∀ (f : Nat) {ts r : W} {l : List W}, TokQ ts → two ss f ts = some (l, r) → TokQ r ∧ ∀ x ∈ l, IdG x
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, r, l, ht, h => by
    unfold two at h; split at h
    · rename_i a r0 hn
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨x, r1, h1, h⟩ := h
      obtain ⟨n1, l1⟩ := g_name (g_name ht hn).2 h1
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨l', r2, h2, rfl, rfl⟩ := h
        obtain ⟨i1, i2⟩ := two_g f l1 h2
        exact ⟨i1, fun q hq => by rcases List.mem_cons.1 hq with rfl | hq; exact n1; exact i2 q hq⟩
      · cases h
    · cases h; exact ⟨ht, by simp⟩
theorem cflds_g : ∀ (f : Nat) {ts r : W} {l : List (W × Nat)}, TokQ ts → cflds ss f ts = some (l, r) → TokQ r ∧ ∀ q ∈ l, IdG q.1
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, r, l, ht, h => by
    unfold cflds at h; split at h
    · cases h
    · rename_i f' e h0; injection h0 with h0; subst h0
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨xs, r1, h1, h⟩ := h
      obtain ⟨g1, g2⟩ := two_g _ (g_tail ht (by decide)) h1
      split at h
      · simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨c, r2, h2, h⟩ := h
        have g3 := fldTy_g (g_tail g1 (by decide)) h2
        split at h
        · split at h
          · cases h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨l', r4, h4, rfl, rfl⟩ := h
          obtain ⟨g4, g5⟩ := cflds_g f (g_tail g3 (by decide)) h4
          refine ⟨g4, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact g2 x hx
          · exact g5 q hq
        · cases h
      · cases h
    · cases h; exact ⟨ht, by simp⟩
theorem ctrF_g : ∀ (f : Nat) {ts r : W} {l : List (W × List (W × Nat))}, TokQ ts → ctrF ss f ts = some (l, r) → TokQ r ∧ ∀ c ∈ l, ∀ q ∈ c.2, IdG q.1
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, r, l, ht, h => by
    unfold ctrF at h; split at h
    · rename_i c r0 hn
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨l1, r1, h1, cs, r2, h2, rfl, rfl⟩ := h
      obtain ⟨g1, g2⟩ := cflds_g _ (g_name ht hn).2 h1
      obtain ⟨g3, g4⟩ := ctrF_g f g1 h2
      exact ⟨g3, fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exact g2; exact g4 c hc⟩
    · cases h; exact ⟨ht, by simp⟩
theorem decls_g : ∀ (f : Nat) {ts r : W} {l : List (W × Nat)}, TokQ ts → decls ss f ts = some (l, r) → TokQ r ∧ ∀ q ∈ l, IdG q.1
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, r, l, ht, h => by
    unfold decls at h
    split at h
    · rename_i x r0 hn
      obtain ⟨n1, l1⟩ := g_name ht hn
      have g1 := g_tail l1 (by decide)
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨c, r1, h1, l', r2, h2, h⟩ := h
      have g2 := fldTy_g g1 h1
      obtain ⟨i1, i2⟩ := decls_g f g2 h2
      split at h
      · cases h
      · cases h; exact ⟨i1, fun q hq => by rcases List.mem_cons.1 hq with rfl | hq; exact n1; exact i2 q hq⟩
    · cases h; exact ⟨ht, by simp⟩

/-! ### the names of the defs -/
theorem pieces_nodot : ∀ m : W, (pieces (m.flatMap (fun c => [1, c]) ++ [0])).length = 1 → (46 : UInt64) ∉ m
  | [], _ => by simp
  | c :: m, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
    by_cases e : c = 46
    · subst e; rw [pieces_dot] at h
      have := List.length_pos_iff.2 (pieces_ne (m.flatMap (fun c => [1, c]) ++ [0])); simp only [List.length_cons] at h; omega
    · obtain ⟨p, ps, h1, h2⟩ := pieces_ch e (m.flatMap (fun c => [1, c]) ++ [0])
      have := pieces_nodot m (by rw [h1]; rw [h2] at h; simpa using h)
      simp only [List.mem_cons, not_or]; exact ⟨fun h => e h.symm, this⟩
theorem defNm_of {m : W} (hb : NmB m) (hd : (46 : UInt64) ∉ m) (hr : m.map UInt64.toNat ∉ NameSpec.rootNames) : DefNm (m.map UInt64.toNat) := by
  refine ⟨fun c hc => ?_, fun h => ?_, fun hp => ?_, hr⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc; exact hb.1 u hu
  · obtain ⟨u, hu, e⟩ := List.mem_map.1 h; have : u = 46 := UInt64.toNat_inj.1 e; exact hd (this ▸ hu)
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 hp
    refine hb.2 (List.mem_map.2 ⟨w, hw, ?_⟩)
    refine List.map_inj_right (f := UInt64.toNat) (fun a b h => UInt64.toNat_inj.1 h) |>.1 ?_
    rw [← e]; simp
theorem suf_app {x : List Tok} : ∀ {ta t : List Tok}, (Tok.k 1 :: x) <:+ ta ++ t → Tok.k 1 ∉ ta → (Tok.k 1 :: x) <:+ t
  | [], _, h, _ => h
  | a :: ta, t, h, n => by
    simp only [List.mem_cons, not_or] at n
    rcases List.suffix_cons_iff.1 h with h | h
    · injection h with h _; exact absurd h n.1
    · exact suf_app h n.2
/-- declarations: the parser's tokens, and every def with a proper name -/
def TopT (o : W) : Prop := ∃ t, TokL o t ∧ DefsOk t
theorem TopT.decl {m g o : W} (h1 : m ≠ []) (h2 : NmB m) (h3 : DefNm (m.map UInt64.toNat)) (hg : Fg g) (ho : TopT o) :
    TopT ([1] ++ (14 :: m.flatMap (fun c => [1, c]) ++ [0]) ++ g ++ o) := by
  obtain ⟨t, ht, q⟩ := ho
  obtain ⟨tg, h4, h5⟩ := hg _ _ ht
  refine ⟨_, by simpa using TokG.kw (P := NmOK) 1 (by decide) (by decide) (by decide) (TokG.id m ⟨h1, h2⟩ h4), fun n post hs => ?_⟩
  rcases List.suffix_cons_iff.1 hs with h | h
  · injection h with _ h; injection h with h _; injection h with h; rw [h]; exact h3
  rcases List.suffix_cons_iff.1 h with h | h
  · injection h with h _; cases h
  · exact q n post (suf_app h h5)
/-- the identities a new type needs -/
theorem tdef_top (T : TOk ss) (c : Nat) (r : W) {o : W} (h : TopT o) : TopT (tdef ss c r ++ o) := by
  unfold tdef; split
  · obtain ⟨m, a, d, b, e⟩ := tid_nd T c
    have ia : Fg [14, 1, 97, 0] := .id ⟨[97], by decide, by decide, rfl⟩
    have ty := tyW_fg T c
    have := TopT.decl (o := o) b a d ((((((Fg.kws [6] (by decide)).app ia).app (.kws [8] (by decide))).app ty).app (.kws [7, 8] (by decide))).app ((ty.app (.kws [9] (by decide))).app ia)) h
    rw [e]; simpa using this
  · exact h
theorem nd_of {n : W} (h : IdG n) (hp : (pieces n.tail).length = 1) : NdG n := by
  obtain ⟨m, a, b, rfl⟩ := h; exact ⟨m, a, b, pieces_nodot m (by simpa using hp), rfl⟩
theorem g_def {ts n r : W} (ht : TokQ (1 :: ts)) (h : name ts = some (n, r)) (hv : (pieces n.tail).length = 1) :
    ∃ m : W, m ≠ [] ∧ NmB m ∧ DefNm (m.map UInt64.toNat) ∧ n = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by
  obtain ⟨t, ht, q⟩ := ht
  cases ht with
  | kw _ _ _ _ h0 =>
    cases h0 with
    | nil => simp [name, splitTok] at h
    | kw k h5 h14 _ _ => simp only [name, splitTok, h5, h14, ite_false, Option.bind_some] at h; simp [h14] at h
    | num bs h8 _ _ =>
      simp only [name, List.cons_append, splitTok, ite_true, List.length_append, h8, show ∀ k, 8 ≤ 8 + k from fun k => by omega, Option.bind_some] at h
      simp at h
    | id m hn hb _ =>
      simp only [name, List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, Option.bind_some] at h
      simp only [List.head?_cons, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨m, hn, hb, defNm_of hb (pieces_nodot m (by simpa using hv)) (q _ _ (List.suffix_refl _)), by simp⟩

theorem nm_flat (nm r : W) : NameSpec.nm (nm.flatMap (fun c => [1, c]) ++ 0 :: r) = nm.map UInt64.toNat := by
  induction nm with
  | nil => rw [List.flatMap_nil, List.nil_append, NameSpec.nm_ne (by decide)]; rfl
  | cons c nm ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, NameSpec.nm_cons, ih]
theorem skip_flat (nm r : W) : NameSpec.skip (nm.flatMap (fun c => [1, c]) ++ 0 :: r) = r := by
  induction nm with
  | nil => rw [List.flatMap_nil, List.nil_append, NameSpec.skip_ne (by decide)]
  | cons c nm ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, NameSpec.skip_cons, ih]
/-- what the def-name check gives -/
theorem roots_of {ts : W} {t : List Tok} (h : TokT ts t) : ∀ f, NameSpec.okT f ts = true → RootsOk t := by
  induction h with
  | nil => intro f _ n post hs; have := hs.length_le; simp at this
  | @kw r toks t h5 h14 hok hr ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [NameSpec.okT, h5, h14, ite_false] at hf
      rcases List.suffix_cons_iff.1 hs with h | h
      · simp only [List.cons.injEq, Tok.k.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have ht : t = 1 := UInt64.toNat_inj.1 h1.symm
        subst h2
        rw [ite_eq_left ht] at hf
        cases hr with
        | @id r' _ nm hne _ _ =>
          simp only [List.cons_append, NameSpec.dn, nm_flat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf
          exact hf.1
      · refine ih f ?_ n post h
        split at hf
        · split at hf
          · exact (Bool.and_eq_true_iff.1 hf).2
          · exact hf
        · exact hf
  | @num r toks bs hb _ _ ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [List.cons_append, NameSpec.okT, ite_true] at hf
      rw [List.drop_left' hb] at hf
      rcases List.suffix_cons_iff.1 hs with h | h
      · cases h
      · exact ih f hf n post h
  | @id r toks nm hne _ _ ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [List.cons_append, NameSpec.okT] at hf
      rw [ite_eq_right (by decide)] at hf
      simp only [ite_true, skip_flat] at hf
      rcases List.suffix_cons_iff.1 hs with h | h
      · cases h
      · exact ih f hf n post h

theorem whe3 {w : UInt64} {P : Prop} (h : ¬ ((w ≠ WHE ∧ w ≠ 116 ∧ w ≠ 118) ∨ P)) : w = WHE ∨ w = 116 ∨ w = 118 :=
  Classical.byContradiction fun e => h (.inl ⟨fun a => e (.inl a), fun a => e (.inr (.inl a)), fun a => e (.inr (.inr a))⟩)
theorem top_g : ∀ (f : Nat) {ss : List S} {ds : List D} {ts o : W}, TOk ss → TokQ ts → top f ss ds ts = some o → TopT o
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, ss, ds, [], o, _, _, h => by simp only [top] at h; cases h; exact ⟨[], .nil, fun n post hs => by have := hs.length_le; simp at this⟩
  | f + 1, ss, ds, k :: ts, o, T, ht, h => by
    have h0 := h
    simp only [top, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨n, r, hn, h⟩ := h
    split at h
    · cases h
    rename_i hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hv
    have okn : (pieces n.tail).length = 1 := by have := hv.1; unfold okVar at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    -- a new type
    have next : ∀ {s : S} {r2 : W}, SOk s → TokQ r2 → ((top f (addT ss s) ds r2).map (defT ss s r2 ++ ·)) = some o → TopT o := by
      intro s r2 hs hr h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨T1, T2⟩ := addT_ok T hs
      have g := top_g f T2 hr h1
      unfold defT; dsimp only; rw [List.append_assoc]
      have g2 : TopT ((if isO ss 5 = true then tdef (addT ss s) (ss.length + 5 + 1) r2 else []) ++ o') := by
        split
        · exact tdef_top T2 _ _ g
        · exact g
      split
      · exact g2
      · exact tdef_top T1 _ _ g2
    split at h
    · rename_i hk; subst hk
      obtain ⟨n1, l1⟩ := g_name (g_tail ht (by decide)) hn
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        rename_i hw
        have hw : _ = WHE := Decidable.not_not.1 hw
        subst hw
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨fs, r2, h1, h⟩ := h
        obtain ⟨d1, d2⟩ := decls_g _ (g_tail l1 (by decide)) h1
        split at h
        · cases h
        exact next (mkS_ok T (nd_of n1 okn) d2) d1 h
      · cases h
    split at h
    · rename_i hk; subst hk
      obtain ⟨n1, l1⟩ := g_name (g_tail ht (by decide)) hn
      split at h
      · cases h
      split at h
      · simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨cs, r2, h1, h⟩ := h
        split at h
        · cases h
        rename_i hw
        have hw := whe3 hw
        obtain ⟨d1, d2⟩ := ctrF_g _ (g_tail l1 (by rcases hw with h | h | h <;> rw [h] <;> decide)) h1
        refine next ?_ d1 h
        split
        · exact mkE_ok (nd_of n1 okn) _ _
        · exact mkM_ok T (nd_of n1 okn) d2
      · cases h
    split at h
    · rename_i hk; subst hk
      obtain ⟨-, l1⟩ := g_name (g_tail ht (by decide)) hn
      obtain ⟨m, m1, m2, m3, em⟩ := g_def ht hn okn
      by_cases hr : isLp ss r = true
      · obtain ⟨r1, rfl⟩ : ∃ r1, r = 8 :: r1 := by
          unfold isLp at hr; split at hr
          · exact ⟨_, rfl⟩
          · cases hr
        rw [top_fuel hn hv.1 hv.2 hr] at h0
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h0
        obtain ⟨ps, c, w, r4, h1, o', h2, rfl⟩ := h0
        obtain ⟨g1, g2⟩ := headFuel_g T (g_tail l1 (by decide)) h1
        rw [em]; have := TopT.decl m1 m2 m3 ((Fg.kws [8] (by decide)).app g1) (top_g f T g2 h2); simpa using this
      · rw [top_def hn hv.1 hv.2 (by simpa using hr)] at h0
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h0
        obtain ⟨bs, c, w, r4, h1, o', h2, rfl⟩ := h0
        obtain ⟨g1, g2⟩ := headDef_g T l1 h1
        rw [em]; have := TopT.decl m1 m2 m3 g1 (top_g f T g2 h2); simpa using this
    · cases h

/-- a text that this stage leaves alone: no name has a dot -/
theorem noTy_tok {ts : W} {toks : List Tok} (h : TokT ts toks) : ∀ f, noTy f ts = true → RootsOk toks → TokL ts toks ∧ DefsOk toks := by
  induction h with
  | nil => exact fun _ _ _ => ⟨.nil, fun n post hs => by have := hs.length_le; simp at this⟩
  | @kw r toks k h5 h14 hk hr ih =>
    intro f h q; cases f with
    | zero => cases h
    | succ f =>
      simp only [noTy, splitTok, h5, h14, ite_false, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      have l : k.toNat ≤ 99 := by
        have : ¬ (99 : UInt64) < k := of_decide_eq_false h.1.1
        rw [UInt64.lt_iff_toNat_lt] at this; simp only [UInt64.reduceToNat] at this; omega
      have ok : okTag k.toNat = true := by
        unfold dsTag at hk; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
        rcases hk with hk | hk
        · exact hk
        · omega
      obtain ⟨g, d⟩ := ih f h.2 q.tail
      refine ⟨.kw k h5 h14 ok g, fun n post hs => ?_⟩
      rcases List.suffix_cons_iff.1 hs with e | e
      · have rt := q n post hs
        injection e with _ e; subst e
        cases hr with
        | id nm hn hb _ =>
          refine defNm_of hb (pieces_nodot nm ?_) rt
          cases f with
          | zero => cases h.2
          | succ f =>
            have h2 := h.2
            simp only [noTy, List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, Bool.and_eq_true,
              Bool.not_eq_true', Bool.or_eq_false_iff] at h2
            simpa using h2.1.2
      · exact d n post e
  | @num r toks bs h8 hb _ ih =>
    intro f h q; cases f with
    | zero => cases h
    | succ f =>
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      simp only [noTy, List.cons_append, splitTok, ite_true, List.length_append, h8, show 8 ≤ 8 + r.length by omega, e2, Bool.and_eq_true] at h
      obtain ⟨g, d⟩ := ih f h.2 q.tail
      refine ⟨.num bs h8 hb g, fun n post hs => ?_⟩
      rcases List.suffix_cons_iff.1 hs with e | e
      · cases e
      · exact d n post e
  | @id r toks nm hne hb _ ih =>
    intro f h q; cases f with
    | zero => cases h
    | succ f =>
      simp only [noTy, List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, Bool.and_eq_true] at h
      obtain ⟨g, d⟩ := ih f h.2 q.tail
      refine ⟨.id nm ⟨hne, hb⟩ g, fun n post hs => ?_⟩
      rcases List.suffix_cons_iff.1 hs with e | e
      · cases e
      · exact d n post e

/-- the text after the declaration of `Option UInt64` -/
theorem opt_g {r : W} (h : TokQ (DotSpec.OPT ++ r)) : TokQ r := by
  have nm : ∀ (m : W) {r : W}, TokQ (14 :: m.flatMap (fun c => [1, c]) ++ 0 :: r) → TokQ r := fun m r h => (g_split h (a := 14 :: m.flatMap (fun c => [1, c]) ++ [0]) (by
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some])).1
  have h1 := g_tail h (by decide)
  have h2 := g_tail (nm [37, 111] h1) (by decide)
  have h3 := nm [115, 111, 109, 101] (nm [110, 111, 110, 101] h2)
  have h4 := nm [97] (g_tail h3 (by decide))
  have h5 := nm [115, 111, 109, 101, 64, 49] h4
  exact g_tail (g_tail (g_tail h5 (by decide)) (by decide)) (by decide)
theorem defNm_at : DefNm [64] := by unfold DefNm; decide +kernel
theorem defNm_nat : DefNm [38] := by unfold DefNm; decide +kernel

/-- **the output of the types stage** -/
theorem tyDs_tokWF {ts o : W} (ht : TokQ ts) (hl : ts.length < 2 ^ 24) (h : tyDs ts = some o) : (∃ t, TokL o t ∧ DefsOk t) ∧ o.length < 2 ^ 24 := by
  unfold tyDs at h
  split at h
  · cases h; obtain ⟨t, ht, q⟩ := ht; exact ⟨⟨t, noTy_tok ht _ (by assumption) q⟩, hl⟩
  · obtain ⟨o1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have g : TopT o1 := by
      obtain ⟨o2, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
      by_cases hp : DotSpec.OPT.isPrefixOf ts = true
      · simp only [hp, ite_true] at h2 ⊢
        have T0 : TOk [mkO [] 1] := fun s hs => by rw [List.mem_singleton.1 hs]; exact mkO_ok (fun s hs => by cases hs) 1
        have hr : TokQ (ts.drop DotSpec.OPT.length) := by
          obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
          rw [List.drop_left]; exact opt_g ht
        rw [ite_eq_right (by simp)]; exact tdef_top T0 5 _ (top_g _ T0 hr h2)
      · simp only [Bool.eq_false_iff.2 hp, Bool.false_eq_true, ite_false] at h2 ⊢
        exact top_g _ (fun s hs => by cases hs) ht h2
    simp only at h
    have ia : Fg [14, 1, 97, 0] := .id ⟨[97], by decide, by decide, rfl⟩
    have ib : Fg [14, 1, 98, 0] := .id ⟨[98], by decide, by decide, rfl⟩
    have ic : Fg [14, 1, 99, 0] := .id ⟨[99], by decide, by decide, rfl⟩
    have GL : ∀ {o : W} (x : Bool), TopT o → TopT ((if x = true then LDEF else []) ++ o) := fun {o} x g => by
      cases x
      · exact g
      · exact TopT.decl (m := [64, 108]) (g := [6] ++ ([14, 1, 97, 0] ++ ([8, 3, 16, 37, 38, 7, 8, 37, 38, 9, 2, 6] ++ ([14, 1, 98, 0] ++ ([15] ++ ([14, 1, 99, 0] ++ ([7, 9] ++ ([14, 1, 97, 0] ++ ([13] ++ [14, 1, 99, 0])))))))))
          (by decide) (by decide) (by unfold DefNm; decide +kernel)
          ((Fg.kws [6] (by decide)).app (ia.app ((Fg.kws _ (by decide)).app (ib.app ((Fg.kws [15] (by decide)).app (ic.app ((Fg.kws [7, 9] (by decide)).app (ia.app ((Fg.kws [13] (by decide)).app ic))))))))) g
    have GB : ∀ {o : W} (x : Bool), TopT o → TopT ((if x = true then BDEF else []) ++ o) := fun {o} x g => by
      cases x
      · exact g
      · exact TopT.decl (m := [64, 98]) (g := [6] ++ ([14, 1, 97, 0] ++ ([8, 36, 7, 8, 36, 9] ++ [14, 1, 97, 0]))) (by decide) (by decide) (by unfold DefNm; decide +kernel)
          ((Fg.kws [6] (by decide)).app (ia.app ((Fg.kws [8, 36, 7, 8, 36, 9] (by decide)).app ia))) g
    have GU : ∀ {o : W} (x : Bool), TopT o → TopT ((if x = true then AscSpec.IDDEF else []) ++ o) := fun {o} x g => by
      cases x
      · exact g
      · exact TopT.decl (m := [64]) (g := [6] ++ ([14, 1, 97, 0] ++ ([8, 3, 7, 8, 3, 9] ++ [14, 1, 97, 0]))) (by decide) (by decide) defNm_at
          ((Fg.kws [6] (by decide)).app (ia.app ((Fg.kws [8, 3, 7, 8, 3, 9] (by decide)).app ia))) g
    have GN : ∀ {o : W} (x : Bool), TopT o → TopT ((if x = true then AscSpec.IDDEFK else []) ++ o) := fun {o} x g => by
      cases x
      · exact g
      · exact TopT.decl (m := [38]) (g := [6] ++ ([14, 1, 97, 0] ++ ([8, 35, 7, 8, 35, 9] ++ [14, 1, 97, 0]))) (by decide) (by decide) defNm_nat
          ((Fg.kws [6] (by decide)).app (ia.app ((Fg.kws [8, 35, 7, 8, 35, 9] (by decide)).app ia))) g
    have none : ∀ (x y : Bool) (d : W), (if x = true then [] else (if y = true then d else [])) = if (!x && y) = true then d else [] := by
      intro x y d; cases x <;> cases y <;> rfl
    simp only [none] at h
    have G := GU (!occurs UID (ts.length + 1) ts && occurs UID (o1.length + 1) o1) (GN (!occurs NID (ts.length + 1) ts && occurs NID (o1.length + 1) o1)
      (GB (occurs BID (o1.length + 1) o1) (GL (occurs LID (o1.length + 1) o1) g)))
    simp only [← List.append_assoc] at h G
    revert h G
    generalize (_ ++ o1 : W) = q
    intro h G
    split at h
    · rename_i hs; cases h; exact ⟨G, hs⟩
    · cases h
end TypSound
