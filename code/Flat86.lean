-- SPDX-License-Identifier: GPL-2.0-only
import X64
import Carry86
/-! # In ring 3 behind page tables, and on the flat machine: the same steps
nano's theorem for its compiler, and so `typed86` and `saved`, are about Kraken's x86-64 with one flat memory (`x86KStep`). A process of the sandbox runs behind page tables: nano's `Box.X64.step`, Kraken's instructions again, with every access looked up in tables that lie in the memory. Here: as long as the flat machine knows what to do, a step behind the tables is its step.
Assumed: the processor takes the instruction that nano's decoder reads from the bytes at rip (`fetch`), and what Kraken leaves open is one of its values. -/
namespace Flat
open Proven.Top X86K
open Box.X64 (Choice Way resolve)
/-! ## Two trees that differ only in the memory
`A`: the addresses where both memories have a byte. The flat one has no others; the other has, and there it stays `V` -/
structure Over (A : BitVec 64 → Prop) (V d D : DataMem) : Prop where
  own : ∀ x, A x → d[x]? = D[x]? ∧ (d[x]?).isSome
  out : ∀ x, ¬ A x → d[x]? = none ∧ D[x]? = V[x]?
variable {A : BitVec 64 → Prop} {V : DataMem}
/-- the same data but for the memories, which are `Over` each other -/
def Alike (A : BitVec 64 → Prop) (V : DataMem) (s t : MachineData) : Prop := Over A V s.dmem t.dmem ∧ { s with dmem := ∅ } = { t with dmem := ∅ }
/-- every address of the span has a byte in both -/
def Among (A : BitVec 64 → Prop) (r : Std.Rco AddressBound) : Prop := ∀ x : Nat, r.lower.val ≤ x → x < r.upper.val → A (BitVec.ofNat 64 x)
/-- `e` is the flat machine's; where it is stuck, nothing is said -/
inductive Pair (A : BitVec 64 → Prop) (V : DataMem) : Effects → Effects → Prop
  | done {s t pc} : Alike A V s t → Pair A V (.done ⟨s, pc⟩) (.done ⟨t, pc⟩)
  | undefined {α : Type} [NondetSupportingType α] {f g : α → Effects} : (∀ v : α, ∃ h, NondetSupportingType.from_hash h = v) → (∀ v, Pair A V (f v) (g v)) → Pair A V (.undefined f) (.undefined g)
  | read {r f g} : Among A r → Pair A V (f ()) (g ()) → Pair A V (.require_read_access r f) (.require_read_access r g)
  | write {r f g} : Among A r → Pair A V (f ()) (g ()) → Pair A V (.require_write_access r f) (.require_write_access r g)
  | stuck {e e'} : (∀ o t, x86Resolve o e t = none) → Pair A V e e'
/-- from `t` on, the oracle begins with `h`, `m` values -/
def With (o : Nat → UInt64) (t m : Nat) (h : Nat → UInt64) : Prop := ∀ j < m, o (t + j) = h j
theorem With.split {o : Nat → UInt64} {t m m' : Nat} {h h' : Nat → UInt64} (q : With o t (m + m') (fun j => if j < m then h j else h' (j - m))) : With o t m h ∧ With o (t + m) m' h' := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := q j (by omega); dsimp only at this; rwa [if_pos hj] at this
  · have := q (m + j) (by omega); dsimp only at this; rw [if_neg (by omega), Nat.add_sub_cancel_left] at this; rw [← this]; congr 1; omega
/-- **what the paged machine chooses, the flat one finds in its oracle; and then the paged one is not stopped**, if ring 3 may read where the flat one has bytes, unless it writes where it may only read -/
theorem Pair.ends {e e' : Effects} (T : Pair A V e e') {ok : Way → Nat → Prop} {c : Choice} (mr : ∀ x < 2 ^ 64, A (BitVec.ofNat 64 x) → ok .read x) : ∀ (k : Nat),
    resolve ok c e' k = none ∨ ∃ (m : Nat) (h : Nat → UInt64), (∀ (o : Nat → UInt64) (t : Nat), With o t m h → x86Resolve o e t = none) ∨
      ∃ a b, resolve ok c e' k = some b ∧ a.pc = b.pc ∧ Alike A V a.data b.data ∧ ∀ (o : Nat → UInt64) (t : Nat), With o t m h → x86Resolve o e t = some (a, t + m) := by
  induction T with
  | @done s s' pc h => intro k; exact .inr ⟨0, fun _ => 0, .inr ⟨⟨s, pc⟩, ⟨s', pc⟩, rfl, rfl, h, fun _ _ _ => rfl⟩⟩
  | @undefined α i f g sur _ ih =>
    intro k; rcases ih (c k α) (k + 1) with z | ⟨m, h, H⟩
    · exact .inl z
    right; obtain ⟨u, hu⟩ := sur (c k α)
    have key : ∀ (o : Nat → UInt64) (t : Nat), With o t (m + 1) (fun j => if j = 0 then u else h (j - 1)) → With o (t + 1) m h ∧ x86Resolve o (.undefined f) t = x86Resolve o (f (c k α)) (t + 1) := fun o t q => by
      have q0 := q 0 (by omega); simp only [Nat.add_zero, if_true] at q0
      refine ⟨fun j hj => ?_, by rw [← hu, ← q0]; rfl⟩
      have := q (j + 1) (by omega); simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, if_false] at this; rw [← this]; congr 1; omega
    refine ⟨m + 1, _, H.imp (fun n o t q => by rw [(key o t q).2]; exact n _ _ (key o t q).1) fun ⟨a, b, h1, h2, h3, h4⟩ => ⟨a, b, h1, h2, h3, fun o t q => by rw [(key o t q).2, h4 _ _ (key o t q).1]; congr 2; omega⟩⟩
  | @read s _ _ y _ ih =>
    intro k; have lt : s.upper.val ≤ 2 ^ 64 := Nat.le_of_lt_succ s.upper.isLt; rcases ih k with z | ⟨m, h, H⟩
    · left; unfold resolve; split; exacts [z, rfl]
    exact .inr ⟨m, h, H.imp id fun ⟨a, b, h1, h2⟩ => ⟨a, b, by unfold resolve; rw [if_pos fun x h1 h2 => mr x (by omega) (y x h1 h2)]; exact h1, h2⟩⟩
  | @write s _ _ y _ ih =>
    intro k; rcases ih k with z | ⟨m, h, H⟩
    · left; unfold resolve; split; exacts [z, rfl]
    by_cases q : ∀ a, s.lower.val ≤ a → a < s.upper.val → ok .write a
    · exact .inr ⟨m, h, H.imp id fun ⟨a, b, h1, h2⟩ => ⟨a, b, by unfold resolve; rw [if_pos q]; exact h1, h2⟩⟩
    · left; unfold resolve; rw [if_neg q]
  | stuck n => intro k; exact .inr ⟨0, fun _ => 0, .inl fun o t _ => n o t⟩
/-! ## Loads and stores -/
theorem get_bytes {d D : DataMem} (h : Over A V d D) (a : BitVec 64) (n : Nat) {i : Int} (l : Mem.loadInt d a n = some i) : Mem.loadInt D a n = some i ∧ ∀ j < n, A (a + BitVec.ofNat 64 j) := by
  have key : ∀ (l : List Nat) (r : List UInt8), (l.map fun i => Std.ExtHashMap.get? d (a + BitVec.ofNat 64 i)).mapM id = some r → (l.map fun i => Std.ExtHashMap.get? D (a + BitVec.ofNat 64 i)).mapM id = some r ∧ ∀ j ∈ l, A (a + BitVec.ofNat 64 j) := by
    intro l; induction l with
    | nil => intro r q; exact ⟨q, by simp⟩
    | cons j l ih =>
      intro r q; simp only [List.map_cons, List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q ⊢
      obtain ⟨b, q1, r', q2, rfl⟩ := q; obtain ⟨i1, i2⟩ := ih r' q2
      have aj : A (a + BitVec.ofNat 64 j) := Classical.byContradiction fun z => by have := (h.out _ z).1; rw [Std.ExtHashMap.get?_eq_getElem?, this] at q1; cases q1
      refine ⟨⟨b, ?_, r', i1, rfl⟩, fun x hx => ?_⟩
      · rw [Std.ExtHashMap.get?_eq_getElem?, ← (h.own _ aj).1, ← Std.ExtHashMap.get?_eq_getElem?]; exact q1
      · rcases List.mem_cons.1 hx with rfl | hx; exacts [aj, i2 x hx]
  unfold Mem.loadInt Mem.loadBytes at l ⊢; obtain ⟨r, l1, l2⟩ := Option.map_eq_some_iff.1 l
  obtain ⟨k1, k2⟩ := key _ r l1; exact ⟨by rw [k1, Option.map_some, l2], fun j hj => k2 j (List.mem_range.2 hj)⟩
theorem put_bytes {d D : DataMem} (h : Over A V d D) (a : BitVec 64) (n : Nat) (i : Int) (k : ∀ j < n, A (a + BitVec.ofNat 64 j)) : Over A V (Mem.storeInt d a n i) (Mem.storeInt D a n i) := by
  have g : ∀ (m : DataMem) (x : BitVec 64), (Mem.storeInt m a n i)[x]? = ((Int.toBytes n i).At a)[x]?.or m[x]? := fun m x => by
    unfold Mem.storeInt Mem.storeBytes; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [g, g, (h.own x hx).1]; refine ⟨rfl, ?_⟩; have := (h.own x hx).2; rw [(h.own x hx).1] at this
    cases ((Int.toBytes n i).At a)[x]? <;> simp [this]
  · have : ((Int.toBytes n i).At a)[x]? = none := Std.ExtHashMap.getElem?_eq_none (by
      rw [mem_At_iff]; rintro ⟨j, hj, rfl⟩; rw [Int.toBytes_length] at hj; exact hx (k j hj))
    rw [g, g, this, Option.none_or, Option.none_or]; exact h.out x hx
theorem twin_access {acc : Std.Rco AddressBound → (Unit → Effects) → Effects} (ha : ∀ r (f g : Unit → Effects), Among A r → Pair A V (f ()) (g ()) → Pair A V (acc r f) (acc r g)) {a n} {f g : Unit → Effects} (k : ∀ j < n.toNat, A (a + BitVec.ofNat 64 j)) (h : Pair A V (f ()) (g ())) : Pair A V (require_access acc a n f) (require_access acc a n g) := by
  have al := a.isLt; have nl := n.toNat_lt
  have low : ∀ x : Nat, a.toNat ≤ x → x < a.toNat + n.toNat → A (BitVec.ofNat 64 x) := fun x h1 h2 => by
    have := k (x - a.toNat) (by omega); rwa [show a + BitVec.ofNat 64 (x - a.toNat) = BitVec.ofNat 64 x from BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)] at this
  unfold require_access; dsimp only; split <;> rename_i q <;> simp only [UInt64.size, Fin.val_castSucc, BitVec.toFin, BitVec.val_toFin] at q
  · refine ha _ _ _ (fun x h1 h2 => ?_) h; simp only [Fin.val_castSucc, BitVec.val_toFin] at h1 h2; exact low x h1 h2
  · refine ha _ _ _ (fun x h1 h2 => ?_) (ha _ _ _ (fun x h1 h2 => ?_) h) <;> simp only [UInt64.size, Fin.val_castSucc, BitVec.val_toFin, Fin.val_last, Fin.val_zero] at h1 h2
    · exact low x h1 (by omega)
    · have := low (x + 2 ^ 64) (by omega) (by omega); rwa [show BitVec.ofNat 64 (x + 2 ^ 64) = BitVec.ofNat 64 x from BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)] at this
theorem bytes_nat (w : Width) : (UInt64.ofNat w.bytes).toNat = w.bytes := by cases w <;> rfl
variable {d D : DataMem} {r : Reg64s} {z : RegZmms} {q : StatusFlags} {u : Bool}
theorem twin_load (h : Over A V d D) {a : BitVec 64} {w : Width} {f g : w.type → MachineData → Effects} (k : ∀ v, Pair A V (f v ⟨r, z, q, u, d⟩) (g v ⟨r, z, q, u, D⟩)) :
    Pair A V (MachineData.load ⟨r, z, q, u, d⟩ a w f) (MachineData.load ⟨r, z, q, u, D⟩ a w g) := by
  unfold MachineData.load; cases l : Mem.loadInt d a w.bytes with
  | none => refine .stuck fun o t => ?_; unfold require_access; dsimp only; split <;> simp only [x86Resolve, l]
  | some i => obtain ⟨e, m⟩ := get_bytes h a _ l; refine twin_access (acc := require_read_access) (fun _ _ _ => .read) (by rwa [bytes_nat]) ?_; dsimp only; rw [e]; exact k _
theorem twin_store (h : Over A V d D) {a : BitVec 64} {w : Width} {v : w.type} {f g : MachineData → Effects} (k : ∀ d D, Over A V d D → Pair A V (f ⟨r, z, q, u, d⟩) (g ⟨r, z, q, u, D⟩)) :
    Pair A V (MachineData.store ⟨r, z, q, u, d⟩ a v f) (MachineData.store ⟨r, z, q, u, D⟩ a v g) := by
  unfold MachineData.store; cases l : Mem.loadInt d a w.bytes with
  | none => refine .stuck fun o t => ?_; unfold require_access; dsimp only; split <;> simp only [x86Resolve, l]
  | some i => obtain ⟨e, m⟩ := get_bytes h a _ l; refine twin_access (acc := require_write_access) (fun _ _ _ => .write) (by rwa [bytes_nat]) ?_; dsimp only; rw [e]; exact k _ _ (put_bytes h a _ _ m)
/-! ## The instructions of nano's decoder -/
theorem any_bool (v : Bool) : ∃ h, (NondetSupportingType.from_hash h : Bool) = v := by cases v; exacts [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩]
theorem any_flags (v : StatusFlags) : ∃ h, (NondetSupportingType.from_hash h : StatusFlags) = v := by
  obtain ⟨a, b, c, d, e, f⟩ := v
  refine ⟨(if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0) ||| (if e then 16 else 0) ||| (if f then 32 else 0), ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel
section
variable {_ : Labels} {_ : AddressSize} {p : Std.Rco Int64}
theorem twin_rm (h : Over A V d D) {w} {o : RegOrMem w} {f g : w.type → MachineData → Effects} (k : ∀ v, Pair A V (f v ⟨r, z, q, u, d⟩) (g v ⟨r, z, q, u, D⟩)) : Pair A V (o.interp ⟨r, z, q, u, d⟩ p f) (o.interp ⟨r, z, q, u, D⟩ p g) := by
  cases o; exacts [k _, twin_load h k]
theorem twin_operand (h : Over A V d D) {w} {o : Operand w} {f g : w.type → MachineData → Effects} (k : ∀ v, Pair A V (f v ⟨r, z, q, u, d⟩) (g v ⟨r, z, q, u, D⟩)) : Pair A V (o.interp ⟨r, z, q, u, d⟩ p f) (o.interp ⟨r, z, q, u, D⟩ p g) := by
  cases o; exacts [twin_rm h k, k _]
theorem twin_rel (h : Over A V d D) {o : RelRegOrMem} {f g : BitVec 64 → MachineData → Effects} (k : ∀ v, Pair A V (f v ⟨r, z, q, u, d⟩) (g v ⟨r, z, q, u, D⟩)) : Pair A V (o.interp ⟨r, z, q, u, d⟩ p f) (o.interp ⟨r, z, q, u, D⟩ p g) := by
  cases o; exacts [k _, k _, twin_load h k]
theorem twin_set (h : Over A V d D) {w} {o : Dst w} {v : w.type} {f g : MachineData → Effects} (k : ∀ r d D, Over A V d D → Pair A V (f ⟨r, z, q, u, d⟩) (g ⟨r, z, q, u, D⟩)) : Pair A V (MachineData.set ⟨r, z, q, u, d⟩ o v p f) (MachineData.set ⟨r, z, q, u, D⟩ o v p g) := by
  cases o; exacts [k _ _ _ h, twin_store h (k _)]
theorem masked_same (c : ShiftCountExpr) (w : Width) (d D : DataMem) : c.interpMasked ⟨r, z, q, u, d⟩ p w = c.interpMasked ⟨r, z, q, u, D⟩ p w := by cases c <;> rfl
end
/-- the operations that nano's decoder can give -/
inductive Known : Instr → Prop
  | mov {a w s t} : Known (.regular a w (.mov s t)) | movzx {a w w' s t} : Known (.regular a w (.movzx (w' := w') s t)) | lea {a w s t} : Known (.regular a w (.lea s t))
  | add {a w s t} : Known (.regular a w (.add s t)) | sub {a w s t} : Known (.regular a w (.sub s t)) | cmp {a w s t} : Known (.regular a w (.cmp s t)) | neg {a w s} : Known (.regular a w (.neg s))
  | and {a w s t} : Known (.regular a w (.and s t)) | or {a w s t} : Known (.regular a w (.or s t)) | xor {a w s t} : Known (.regular a w (.xor s t))
  | imul {a w c s t} : Known (.regular a w (.imul c s t)) | shl {a w s t} : Known (.regular a w (.shl s t)) | shr {a w s t} : Known (.regular a w (.shr s t))
  | jcc {a w c l} : Known (.regular a w (.jcc c l)) | jmp {a w t} : Known (.regular a w (.jmp t))
  | vmovIn {a k g} : Known (.avx a .W128 (.vmovIn .W64 (.xmm k) (.reg g))) | vmovOut {a k g} : Known (.avx a .W128 (.vmovOut .W64 (.reg g) (.xmm k)))
theorem known_twin [Labels] {i : Instr} (K : Known i) (h : Over A V d D) (p : Std.Rco Int64) :
    ∃ e e', i.interp ⟨r, z, q, u, d⟩ p (fun m => .done ⟨m, p.upper⟩) (fun a m => .done ⟨m, a⟩) = .require_exec_access p (fun _ => e) ∧ i.interp ⟨r, z, q, u, D⟩ p (fun m => .done ⟨m, p.upper⟩) (fun a m => .done ⟨m, a⟩) = .require_exec_access p (fun _ => e') ∧ Pair A V e e' := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  cases K
  all_goals dsimp only [Operation.interp, AvxOperation.interp]
  all_goals repeat' first
    | exact .done ⟨by assumption, rfl⟩
    | refine twin_operand (by assumption) fun _ => ?_ | refine twin_rm (by assumption) fun _ => ?_ | refine twin_rel (by assumption) fun _ => ?_
    | refine twin_set (by assumption) fun _ _ _ _ => ?_ | refine .undefined any_bool fun _ => ?_
    | rw [masked_same _ _ d D]
    | (refine iteInduction (motive := fun x => Pair A V x _) (fun c => ?_) (fun c => ?_) <;> simp only [c, if_true, if_false, Bool.false_eq_true])
/-- what the decoder says of a list of `n` bytes: one of these operations, and no longer than the list -/
def Fine (n : Nat) (o : Option X86Dec) : Prop := ∀ x, o = some x → Known x.instr ∧ x.length ≤ n
theorem fine_no {n} : Fine n none := fun _ h => nomatch h
theorem fine_yes {n i l t} (k : Known i) (h : l ≤ n) : Fine n (some ⟨i, l, t⟩) := fun _ e => by cases e; exact ⟨k, h⟩
theorem alu_known {op a b o} (h : x86Alu op a b = some o) : Known (.regular .W64 .W64 o) := by
  unfold x86Alu at h; repeat' split at h
  all_goals cases h
  all_goals constructor
theorem decode_fine (pc : Int64) (bs : List UInt8) : Fine bs.length (x86Decode pc bs) := by
  have m2 : ∀ {rex l}, Fine (l.length + 1) (x86Decode.x86DecodeMem2 pc rex l) := by
    intro rex l; unfold x86Decode.x86DecodeMem2; dsimp only [x86W]; repeat' split
    all_goals first | exact fine_no | exact fine_yes (by constructor) (by simp only [List.length_cons]; omega)
  have m1 : ∀ {rex l}, Fine (l.length + 1) (x86Decode.x86DecodeMem pc rex l) := by
    intro rex l; unfold x86Decode.x86DecodeMem; dsimp only [x86W]; repeat' split
    all_goals first | exact m2 | exact fine_no | exact fine_yes (by constructor) (by simp only [List.length_cons]; omega)
  unfold x86Decode; dsimp only [x86W]
  repeat' split
  all_goals first | exact m1 | exact fine_no | exact fine_yes (alu_known (by assumption)) (by simp only [List.length_cons]; omega) | skip
  all_goals (try unfold x86Xmm); (repeat' split)
  all_goals exact fine_yes (by constructor) (by simp only [List.length_cons]; omega)
/-- each byte that `x86Fetch` gives is one of the code's -/
theorem fetch_there (code : UInt64 → Option UInt8) (pc : UInt64) (j : Nat) (h : j < (x86Fetch code pc).length) : (code (pc + j.toUInt64)).isSome := by
  have g : ∀ (l : List Nat) (j : Nat), j < (((l.map fun i => code (pc + i.toUInt64)).takeWhile Option.isSome).filterMap id).length → ∃ i, l[j]? = some i ∧ (code (pc + i.toUInt64)).isSome := by
    intro l; induction l with
    | nil => intro j h; simp at h
    | cons a l ih =>
      intro j h; rw [List.map_cons, List.takeWhile_cons] at h
      cases c : code (pc + a.toUInt64) with
      | none => rw [c] at h; simp at h
      | some b =>
        rw [c] at h; simp only [Option.isSome_some, if_true, List.filterMap_cons, id, List.length_cons] at h
        cases j with
        | zero => exact ⟨a, rfl, by rw [c]; rfl⟩
        | succ j => exact ih j (by omega)
  obtain ⟨i, e, s⟩ := g _ j h
  have : i = j := by rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.1 e).1; simpa using this)] at e; exact (Option.some.inj e).symm
  rwa [this] at s
/-! ## One step, and many -/
section
open Box (Places allowed translate box_tables)
open Box.X64 (Fetch Room Mine Writable may view back view_get back_keeps step_safe step_loaded tables_same place_eq step_alike)
/-- **assumed of the processor**: where nano's decoder can read an instruction from the bytes of the code, the processor takes the same one. What it takes from other bytes is left open -/
def Reads (fetch : Fetch) (code : UInt64 → Option UInt8) : Prop := ∀ (mem : DataMem) (pc : Int64) (x : X86Dec), (∀ (a : UInt64) (b : UInt8), code a = some b → mem[a.toBitVec]? = some b) →
  x86Decode pc (x86Fetch code (UInt64.ofBitVec pc.toBitVec)) = some x → fetch mem pc = some (⟨fun _ => some x.target⟩, x.instr, Int64.ofNat x.length)
/-- **the process behind the page tables is where the flat machine is**: all registers and flags, rip, each byte of data, which ring 3 may read, and each byte of code, which it may execute, in the real memory. About all else nothing is said -/
structure Held (p : Places) (K : X86KState) (P : Box.X64.Sys) : Prop where
  cpu : { K.core.data with dmem := ∅ } = P.cpu
  pc : K.core.pc = P.pc
  tables : Box.Loaded p P.real
  data : ∀ (x : BitVec 64) (b : UInt8), K.core.data.dmem[x]? = some b → ∃ g, allowed p x.toNat = some g ∧ g.user = true ∧ P.real g.place = b
  code : ∀ (a : UInt64) (b : UInt8), K.code a = some b → ∃ g, allowed p a.toNat = some g ∧ g.user = true ∧ g.exec = true ∧ P.real g.place = b
/-- **a process that was interrupted goes on where it was**, whatever has happened to the memory outside its four areas and its tables: the registers, the flags and rip are what they were -/
theorem Held.again {p : Places} {K : X86KState} {P P' : Box.X64.Sys} (h : Held p K P) (cpu : P'.cpu = P.cpu) (pc : P'.pc = P.pc) (tables : Box.Loaded p P'.real) (mine : ∀ (q : Nat), Mine p q → P'.real q = P.real q) : Held p K P' := by
  have m : ∀ {a g}, allowed p a = some g → g.user = true → P'.real g.place = P.real g.place := fun e u => mine _ (by
    rcases place_eq p _ _ e u with k | k | k | k
    exacts [.inl ⟨k.1, k.2.1⟩, .inr (.inl ⟨k.1, k.2.1⟩), .inr (.inr (.inl ⟨k.1, k.2.1⟩)), .inr (.inr (.inr ⟨k.1, k.2.1⟩))])
  refine ⟨h.cpu.trans cpu.symm, h.pc.trans pc.symm, tables, fun x b e => ?_, fun a b e => ?_⟩
  · obtain ⟨g, h1, h2, h4⟩ := h.data x b e; exact ⟨g, h1, h2, by rw [m h1 h2, h4]⟩
  · obtain ⟨g, h1, h2, h3, h4⟩ := h.code a b e; exact ⟨g, h1, h2, h3, by rw [m h1 h2, h4]⟩
/-- the same code, and no address has gained or lost its data -/
def Keeps (K K' : X86KState) : Prop := (K'.code = K.code) ∧ (∀ (x : BitVec 64), (K'.core.data.dmem[x]?).isSome = (K.core.data.dmem[x]?).isSome)
theorem Keeps.trans {K K' K2 : X86KState} (h : Keeps K K') (h' : Keeps K' K2) : Keeps K K2 := ⟨h'.1.trans h.1, fun x => (h'.2 x).trans (h.2 x)⟩
/-- the same state with another oracle -/
def tuned (K : X86KState) (o : Nat → UInt64) (t : Nat) : X86KState := { K with oracle := o, tick := t }
variable {p : Places} (hp : Room p) (g : p.Good)
include hp g
/-- **one step**: if both machines have one, they are together again. The one behind the tables is stopped alone only where it would write to what it may only read -/
theorem step_held {K : X86KState} {P : Box.X64.Sys} {fetch : Fetch} (H : Held p K P) (R : Reads fetch K.code) (c : Choice) :
    Box.X64.step p.tables fetch c P = none ∨ ∃ (m : Nat) (h : Nat → UInt64), (∀ (o : Nat → UInt64) (t : Nat), With o t m h → x86KStep (tuned K o t) = none) ∨
      ∃ K' P', Box.X64.step p.tables fetch c P = some P' ∧ Held p K' P' ∧ Keeps K K' ∧ ∀ (o : Nat → UInt64) (t : Nat), With o t m h → x86KStep (tuned K o t) = some (tuned K' o (t + m)) := by
  have T := fun a h => box_tables p hp g P.real H.tables a h
  have seen : ∀ (a : BitVec 64) y, allowed p a.toNat = some y → y.user = true → (view P.real p.tables)[a]? = some (P.real y.place) := fun a y e u => by rw [view_get, T _ a.isLt, e]; simp only [u, if_true]
  cases dc : x86Decode K.core.pc (x86Fetch K.code (UInt64.ofBitVec K.core.pc.toBitVec)) with
  | none => exact .inr ⟨0, fun _ => 0, .inl fun o t _ => (by unfold x86KStep tuned; dsimp only; rw [dc])⟩
  | some x =>
    obtain ⟨kn, len⟩ := decode_fine _ _ x dc
    have ov : Over (fun a => (K.core.data.dmem[a]?).isSome) (view P.real p.tables) K.core.data.dmem (view P.real p.tables) := by
      refine ⟨fun a h => ⟨?_, h⟩, fun a h => ⟨by simpa using h, rfl⟩⟩
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h; obtain ⟨y, h1, h2, h4⟩ := H.data a b e; rw [e, seen a y h1 h2, h4]
    letI L : Labels := ⟨fun _ => some x.target⟩
    obtain ⟨e, e', q1, q2, pr⟩ := known_twin (r := K.core.data.regs) (z := K.core.data.zmms) (q := K.core.data.status) (u := K.core.data.df) kn ov ⟨K.core.pc, K.core.pc + Int64.ofNat x.length⟩
    have ma : ∀ a < 2 ^ 64, (K.core.data.dmem[BitVec.ofNat 64 a]?).isSome → may P.real p.tables .read a := fun a ha h => by
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h; obtain ⟨y, h1, h2, _⟩ := H.data _ b e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h1
      refine ⟨y, by rw [T a ha, h1], h2, trivial⟩
    have s1 : ∀ o t, x86KStep (tuned K o t) = (x86Resolve o e t).map fun r => { tuned K o t with core := r.1, tick := r.2 } := fun o t => by
      unfold x86KStep tuned; dsimp only; rw [dc]; dsimp only
      rw [show K.core.data = ⟨K.core.data.regs, K.core.data.zmms, K.core.data.status, K.core.data.df, K.core.data.dmem⟩ from rfl, q1]; rfl
    have ft : fetch (view P.real p.tables) P.pc = some (L, x.instr, Int64.ofNat x.length) := by
      rw [← H.pc]; refine R _ _ x (fun a b k => ?_) dc
      obtain ⟨y, h1, h2, _, h4⟩ := H.code a b k; rw [seen a.toBitVec y h1 h2, h4]
    have ex : ∀ j < ((K.core.pc + Int64.ofNat x.length) - K.core.pc).toBitVec.toNat, may P.real p.tables .exec ((K.core.pc.toBitVec.toNat + j) % 2 ^ 64) := by
      intro j hj
      have l16 : x.length < 2 ^ 64 := Nat.lt_of_le_of_lt len (Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (Nat.lt_of_le_of_lt (List.takeWhile_sublist _).length_le (by simp)))
      have hj : j < x.length := by
        rw [show K.core.pc + Int64.ofNat x.length - K.core.pc = Int64.ofNat x.length from Int64.toBitVec_inj.1 (by rw [Int64.toBitVec_sub, Int64.toBitVec_add]; generalize K.core.pc.toBitVec = u; generalize (Int64.ofNat x.length).toBitVec = w; bv_omega)] at hj
        simpa [Int64.toBitVec_ofNat', Nat.mod_eq_of_lt l16] using hj
      obtain ⟨b, k⟩ := Option.isSome_iff_exists.1 (fetch_there _ _ j (Nat.lt_of_lt_of_le hj len))
      obtain ⟨y, h1, h2, h3, _⟩ := H.code _ b k
      have n : (UInt64.ofBitVec K.core.pc.toBitVec + j.toUInt64).toNat = (K.core.pc.toBitVec.toNat + j) % 2 ^ 64 := by
        rw [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat', Nat.add_mod_mod]; rfl
      rw [n] at h1; exact ⟨y, by rw [T _ (Nat.mod_lt _ (by decide)), h1], h2, h3⟩
    have go : Box.X64.step p.tables fetch c P = (resolve (may P.real p.tables) c e' 0).map fun t => ⟨{ t.data with dmem := ∅ }, t.pc, back P.real p.tables t.data.dmem⟩ := by
      unfold Box.X64.step; rw [ft]; dsimp only
      rw [← H.cpu, ← H.pc]; rw [show ({ ({ K.core.data with dmem := ∅ } : MachineData) with dmem := view P.real p.tables } : MachineData) = ⟨K.core.data.regs, K.core.data.zmms, K.core.data.status, K.core.data.df, view P.real p.tables⟩ from rfl, q2]
      conv => lhs; unfold resolve
      rw [if_pos ex]
    rcases pr.ends (ok := may P.real p.tables) (c := c) ma 0 with n | ⟨m, h, E⟩
    · left; rw [go, n]; rfl
    refine .inr ⟨m, h, ?_⟩
    rcases E with n | ⟨a, b, r2, pc, al, r1⟩
    · exact .inl fun o t q => by rw [s1, n o t q]; rfl
    · right
      have s2 : Box.X64.step p.tables fetch c P = some ⟨{ b.data with dmem := ∅ }, b.pc, back P.real p.tables b.data.dmem⟩ := by rw [go, r2]; rfl
      refine ⟨{ K with core := a }, _, s2, ?_, ⟨rfl, fun x => ?_⟩, fun o t q => by rw [s1, r1 o t q]; rfl⟩
      rotate_left
      · by_cases h : (K.core.data.dmem[x]?).isSome
        · rw [h]; exact (al.1.own x h).2
        · rw [show (_ : Option UInt8) = none from (al.1.out x h).1, Bool.eq_false_iff.2 h]; rfl
      have ld := step_loaded hp g H.tables s2
      refine ⟨al.2, pc, ld, fun y b' k => ?_, fun y b' k => ?_⟩
      · have isA : (K.core.data.dmem[y]?).isSome := Classical.byContradiction fun z => by rw [(al.1.out y z).1] at k; cases k
        obtain ⟨b0, e0⟩ := Option.isSome_iff_exists.1 isA; obtain ⟨u, h1, h2, _⟩ := H.data y b0 e0
        refine ⟨u, h1, h2, back_keeps hp g H.tables _ y.toNat y.isLt u (by rw [T _ y.isLt, h1]) h2 b' ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← (al.1.own y isA).1]; exact k
      · obtain ⟨u, h1, h2, h3, h4⟩ := H.code y b' k
        refine ⟨u, h1, h2, h3, ?_⟩; rw [← h4]; refine step_safe hp g H.tables s2 _ fun w => ?_
        obtain ⟨-, -, o1, -⟩ := g.output; obtain ⟨-, -, w1, -⟩ := g.work; unfold Box.Apart at o1 w1; unfold Writable at w
        unfold allowed at h1; repeat' split at h1
        all_goals first
          | exact absurd h1 (by simp only [reduceCtorEq, not_false_eq_true])
          | (have z := Option.some.inj h1; subst z; first | exact absurd h3 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true | (dsimp only at w; omega))
/-- `n` steps of the flat machine -/
def steps : Nat → X86KState → Option X86KState
  | 0, K => some K
  | n + 1, K => (x86KStep K).bind (steps n)
/-- **`n` steps behind the page tables are `n` steps of the flat machine, or fewer: then it is stuck there, as at `int 0x80`**, and up to that point they were together. Or the machine behind the tables is stopped there. For whatever the processor chooses (`c`) there is an oracle, of which the flat machine reads `u` values -/
theorem run_held {fetch : Fetch} (n : Nat) (c : Nat → Choice) : ∀ {K : X86KState} {P : Box.X64.Sys}, Held p K P → Reads fetch K.code →
    ∃ (u : Nat) (h : Nat → UInt64) (i : Nat) (K' : X86KState), i ≤ n ∧ Held p K' (Box.X64.run p.tables fetch (fun k => c (k + (n - i))) i P) ∧ Keeps K K' ∧ (∀ (o : Nat → UInt64) (t : Nat), With o t u h → steps i (tuned K o t) = some (tuned K' o (t + u))) ∧
      (i = n ∨ (i < n ∧ Box.X64.step p.tables fetch (c (n - i - 1)) (Box.X64.run p.tables fetch (fun k => c (k + (n - i))) i P) = none) ∨ ∃ (m : Nat) (h' : Nat → UInt64), ∀ (o : Nat → UInt64) (t : Nat), With o t m h' → x86KStep (tuned K' o t) = none) := by
  induction n with
  | zero => intro K P H _; exact ⟨0, fun _ => 0, 0, K, Nat.le_refl _, H, ⟨rfl, fun _ => rfl⟩, fun o t _ => rfl, .inl rfl⟩
  | succ n ih =>
    intro K P H R; rcases step_held hp g H R (c n) with z | ⟨m, h, E | ⟨K1, P1, s2, H1, cd, E⟩⟩
    · exact ⟨0, fun _ => 0, 0, K, Nat.zero_le _, H, ⟨rfl, fun _ => rfl⟩, fun o t _ => rfl, .inr (.inl ⟨by omega, z⟩)⟩
    · exact ⟨0, fun _ => 0, 0, K, Nat.zero_le _, H, ⟨rfl, fun _ => rfl⟩, fun o t _ => rfl, .inr (.inr ⟨m, h, E⟩)⟩
    · obtain ⟨m', h', i, K', le, H', cd', E', st⟩ := ih H1 (by rw [cd.1]; exact R)
      refine ⟨m + m', fun j => if j < m then h j else h' (j - m), i + 1, K', by omega, ?_, cd.trans cd', fun o t q => ?_, st.imp (by omega) (Or.imp (fun ⟨l, z⟩ => ⟨by omega, ?_⟩) id)⟩
      · unfold Box.X64.run; rw [show i + (n + 1 - (i + 1)) = n by omega, s2]; rw [show n + 1 - (i + 1) = n - i by omega]; exact H'
      · obtain ⟨q1, q2⟩ := With.split q
        rw [steps, E o t q1, Option.bind_some, E' o (t + m) q2, Nat.add_assoc]
      · unfold Box.X64.run; rw [show i + (n + 1 - (i + 1)) = n by omega, s2]; rw [show n + 1 - (i + 1) = n - i by omega]; exact z
/-! ## The assumptions can be met -/
omit hp g in
theorem reads_some (code : UInt64 → Option UInt8) : ∃ fetch : Fetch, Reads fetch code :=
  ⟨fun _ pc => (x86Decode pc (x86Fetch code (UInt64.ofBitVec pc.toBitVec))).map fun x => (⟨fun _ => some x.target⟩, x.instr, Int64.ofNat x.length), fun _ _ x _ e => by dsimp only; rw [e]; rfl⟩
open Classical in
/-- each flat machine whose data and code are where ring 3 may read and execute, and not in the same place, lies behind any good tables -/
theorem held_some {K : X86KState} {real : Nat → UInt8} (tables : Box.Loaded p real)
    (data : ∀ (x : BitVec 64), (K.core.data.dmem[x]?).isSome → ∃ y, allowed p x.toNat = some y ∧ y.user = true) (apart : ∀ a < 2 ^ 64, (K.core.data.dmem[BitVec.ofNat 64 a]?).isSome → K.code (UInt64.ofNat a) = none)
    (code : ∀ (a : UInt64), (K.code a).isSome → ∃ y, allowed p a.toNat = some y ∧ y.user = true ∧ y.exec = true) : ∃ P, Held p K P := by
  let has (a : Nat) (b : UInt8) : Prop := K.core.data.dmem[BitVec.ofNat 64 a]? = some b ∨ K.code (UInt64.ofNat a) = some b
  have one : ∀ a < 2 ^ 64, ∀ b b', has a b → has a b' → b = b' := by
    have no : ∀ a < 2 ^ 64, ∀ b b', K.core.data.dmem[BitVec.ofNat 64 a]? = some b → K.code (UInt64.ofNat a) = some b' → False := fun a ha b b' h k => by rw [apart a ha (by rw [h]; rfl)] at k; cases k
    intro a ha b b' h k; rcases h with h | h <;> rcases k with k | k
    · rw [h] at k; exact Option.some.inj k
    · exact (no a ha _ _ h k).elim
    · exact (no a ha _ _ k h).elim
    · rw [h] at k; exact Option.some.inj k
  let Q (q : Nat) (b : UInt8) : Prop := ∃ a < 2 ^ 64, ∃ y, allowed p a = some y ∧ y.user = true ∧ y.place = q ∧ has a b
  let new : Nat → UInt8 := fun q => if h : ∃ b, Q q b then h.choose else real q
  have put : ∀ a < 2 ^ 64, ∀ y b, allowed p a = some y → y.user = true → has a b → new y.place = b := fun a ha y b e u h => by
    have k : ∃ b, Q y.place b := ⟨b, a, ha, y, e, u, rfl, h⟩
    show (dite _ _ _) = b; rw [dif_pos k]; obtain ⟨a', ha', y', e', u', pl, h'⟩ := k.choose_spec
    obtain rfl := Box.X64.place_inj p g _ _ _ _ e' e u' u pl; exact one _ ha' _ _ h' h
  refine ⟨⟨{ K.core.data with dmem := ∅ }, K.core.pc, new⟩, rfl, rfl, fun k hk => ?_, fun x b e => ?_, fun a b e => ?_⟩
  · rw [← tables k hk]; show (dite _ _ _) = _; rw [dif_neg]
    rintro ⟨b, a, -, y, e, u, pl, -⟩; have m := place_eq p _ _ e u
    obtain ⟨c1, -⟩ := g.code; obtain ⟨i1, -⟩ := g.input; obtain ⟨o1, -⟩ := g.output; obtain ⟨w1, -⟩ := g.work; unfold Box.Apart at c1 i1 o1 w1
    rcases m with m | m | m | m <;> omega
  · obtain ⟨y, h1, h2⟩ := data x (by rw [e]; rfl)
    exact ⟨y, h1, h2, put _ x.isLt y b h1 h2 (.inl (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact e))⟩
  · obtain ⟨y, h1, h2, h3⟩ := code a (by rw [e]; rfl)
    exact ⟨y, h1, h2, h3, put _ a.toNat_lt y b h1 h2 (.inr (by rw [UInt64.ofNat_toNat]; exact e))⟩
end
end Flat
