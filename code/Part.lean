-- SPDX-License-Identifier: GPL-2.0-only OR Apache-2.0
/- New text; nothing in it comes from GPL code. It needs only nano's `Spec.X86.Kraken` (Apache-2.0) and Kraken (MIT), so it can go into nano's repository under Apache-2.0. -/
import Spec.X86.Kraken
/-! # A run on a part of the memory is a run on all of it
nano's theorem speaks of a machine in which nothing is loaded but one program, its input, output and work memory. Here: what that machine does, a machine with more in its memory does as well, and it leaves the rest alone. -/
namespace Part
open Proven.Top
/-- `whole` has the registers of `part`; its code has that of `part`, and perhaps more; its data is that of `part`, and where `part` has none it is `rest` -/
structure Of (rest : BitVec 64 → Option UInt8) (part whole : X86KState) : Prop where
  pc : whole.core.pc = part.core.pc
  regs : whole.core.data.regs = part.core.data.regs
  zmms : whole.core.data.zmms = part.core.data.zmms
  status : whole.core.data.status = part.core.data.status
  df : whole.core.data.df = part.core.data.df
  oracle : whole.oracle = part.oracle
  tick : whole.tick = part.tick
  code : ∀ a b, part.code a = some b → whole.code a = some b
  data : ∀ a : BitVec 64, whole.core.data.dmem[a]? = (part.core.data.dmem[a]?).or (rest a)

/-- what the whole has besides, and at which addresses the part has memory -/
structure Rest where
  rest : BitVec 64 → Option UInt8
  has : BitVec 64 → Bool
/-- the same for the data memory alone -/
def More (f : Rest) (m M : DataMem) : Prop := (∀ a : BitVec 64, M[a]? = (m[a]?).or (f.rest a)) ∧ ∀ a : BitVec 64, (m[a]?).isSome = f.has a
def Data (f : Rest) (s S : MachineData) : Prop := ∃ M, S = { s with dmem := M } ∧ More f s.dmem M

theorem bytes_more {f : Rest} {m M : DataMem} (h : More f m M) (a : BitVec 64) (l : List Nat) {x : List UInt8} (e : l.mapM (fun i => m.get? (a + BitVec.ofNat 64 i)) = some x) :
    l.mapM (fun i => M.get? (a + BitVec.ofNat 64 i)) = some x := by
  induction l generalizing x with
  | nil => exact e
  | cons i l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨b, hb, y, hy, rfl⟩ := e
    refine ⟨b, ?_, y, ih hy, rfl⟩
    rw [Std.ExtHashMap.get?_eq_getElem?] at hb ⊢; rw [h.1, hb]; rfl
theorem load_more {f : Rest} {m M : DataMem} (h : More f m M) {a : BitVec 64} {n : Nat} {i : Int} (e : Mem.loadInt m a n = some i) : Mem.loadInt M a n = some i := by
  unfold Mem.loadInt Mem.loadBytes at e ⊢
  simp only [Option.map_eq_map, Option.map_eq_some_iff, List.mapM_map, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨x, hx, r⟩ := e
  exact ⟨x, bytes_more h a _ (by simpa [Function.comp_def] using hx), r⟩
theorem bytes_there {m : DataMem} (a : BitVec 64) (l : List Nat) {x : List UInt8} (e : l.mapM (fun i => m.get? (a + BitVec.ofNat 64 i)) = some x) : ∀ i ∈ l, (m[a + BitVec.ofNat 64 i]?).isSome := by
  induction l generalizing x with
  | nil => intro i h; cases h
  | cons i l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, y, hy, -⟩ := e; rw [Std.ExtHashMap.get?_eq_getElem?] at hb
    intro j hj; rcases List.mem_cons.1 hj with rfl | hj; rw [hb]; rfl; exact ih hy j hj
/-- Kraken writes only where there was something to load -/
theorem store_more {f : Rest} {m M : DataMem} (h : More f m M) (a : BitVec 64) (n : Nat) (i j : Int) (e : Mem.loadInt m a n = some j) : More f (Mem.storeInt m a n i) (Mem.storeInt M a n i) := by
  unfold Mem.storeInt Mem.storeBytes
  refine ⟨fun p => ?_, fun p => ?_⟩
  · show (M ∪ (Int.toBytes n i).At a)[p]? = ((m ∪ (Int.toBytes n i).At a)[p]?).or _
    rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union, h.1 p, Option.or_assoc]
  · show ((m ∪ (Int.toBytes n i).At a)[p]?).isSome = _
    rw [Std.ExtHashMap.getElem?_union, ← h.2 p]
    cases q : ((Int.toBytes n i).At a)[p]? with
    | none => rfl
    | some y =>
      have g : p ∈ (Int.toBytes n i).At a := Std.ExtHashMap.mem_iff_isSome_getElem?.2 (by rw [q]; rfl)
      obtain ⟨k, hk, rfl⟩ := (mem_At_iff _ _ _).1 g; rw [Int.toBytes_length] at hk
      unfold Mem.loadInt Mem.loadBytes at e
      simp only [Option.map_eq_map, Option.map_eq_some_iff, List.mapM_map, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨x, hx, r⟩ := e
      exact (bytes_there a _ (by simpa [Function.comp_def] using hx) k (List.mem_range.2 hk)).symm

/-- whatever comes out of `e`, the same comes out of `E`, with more memory -/
def Sim (f : Rest) (e E : Effects) : Prop := ∀ o t r, x86Resolve o e t = some r → ∃ R, x86Resolve o E t = some (R, r.2) ∧ R.pc = r.1.pc ∧ Data f r.1.data R.data
variable {f : Rest}
theorem sim_access {g : Std.Rco AddressBound → (Unit → Effects) → Effects} (hg : ∀ p k K, Sim f (k ()) (K ()) → Sim f (g p k) (g p K)) (a : BitVec 64) (n : UInt64) {k K : Unit → Effects} (h : Sim f (k ()) (K ())) :
    Sim f (require_access g a n k) (require_access g a n K) := by
  unfold require_access; dsimp only; split
  · exact hg _ _ _ h
  · exact hg _ _ _ (hg _ _ _ h)
theorem sim_load {s S : MachineData} (h : Data f s S) (a : BitVec 64) (w : Width) {k K : w.type → MachineData → Effects} (hk : ∀ v, Sim f (k v s) (K v S)) : Sim f (s.load a w k) (S.load a w K) := by
  obtain ⟨M, rfl, m⟩ := h
  unfold MachineData.load; apply sim_access (g := require_read_access) (fun _ _ _ h o t r hr => h o t r hr)
  dsimp only; cases e : Mem.loadInt s.dmem a w.bytes with
  | none => intro o t r hr; simp [x86Resolve] at hr
  | some i => rw [load_more m e]; exact hk _
theorem sim_store {s S : MachineData} (h : Data f s S) (a : BitVec 64) {w : Width} (v : w.type) {k K : MachineData → Effects} (hk : ∀ s S, Data f s S → Sim f (k s) (K S)) : Sim f (s.store a v k) (S.store a v K) := by
  obtain ⟨M, rfl, m⟩ := h
  unfold MachineData.store; apply sim_access (g := require_write_access) (fun _ _ _ h o t r hr => h o t r hr)
  dsimp only; cases e : Mem.loadInt s.dmem a w.bytes with
  | none => intro o t r hr; simp [x86Resolve] at hr
  | some i => rw [load_more m e]; exact hk _ _ ⟨_, rfl, store_more m a _ _ _ e⟩
theorem sim_undefined {α : Type} [NondetSupportingType α] {k K : α → Effects} (h : ∀ x, Sim f (k x) (K x)) : Sim f (undefined k) (undefined K) := fun o t r hr => h _ o (t + 1) r hr
theorem sim_done {s S : MachineData} (h : Data f s S) (p : Int64) : Sim f (.done ⟨s, p⟩) (.done ⟨S, p⟩) := by
  intro o t r hr; cases hr; exact ⟨_, rfl, rfl, h⟩

theorem Data.regs {s S : MachineData} (h : Data f s S) : S.regs = s.regs := by obtain ⟨M, rfl, _⟩ := h; rfl
theorem Data.status {s S : MachineData} (h : Data f s S) : S.status = s.status := by obtain ⟨M, rfl, _⟩ := h; rfl
theorem Data.zmms {s S : MachineData} (h : Data f s S) : S.zmms = s.zmms := by obtain ⟨M, rfl, _⟩ := h; rfl
theorem Data.reg {s S : MachineData} (h : Data f s S) {w} (r : Reg w) (v : w.type) : Data f (s.setReg r v) (S.setReg r v) := by obtain ⟨M, rfl, m⟩ := h; exact ⟨M, rfl, m⟩
theorem Data.flags {s S : MachineData} (h : Data f s S) (x : StatusFlags) : Data f { s with status := x } { S with status := x } := by obtain ⟨M, rfl, m⟩ := h; exact ⟨M, rfl, m⟩
theorem Data.avx {s S : MachineData} (h : Data f s S) {w : AvxWidth} (r : AvxReg w) (v : w.type) : Data f (s.setAvxReg r v) (S.setAvxReg r v) := by obtain ⟨M, rfl, m⟩ := h; exact ⟨M, rfl, m⟩
theorem sim_if {c : Prop} [Decidable c] {a b A B : Effects} (h : c → Sim f a A) (g : ¬c → Sim f b B) : Sim f (if c then a else b) (if c then A else B) := by split <;> rename_i q; exact h q; exact g q
section ops
variable [Labels] [AddressSize] {s S : MachineData} (p : Std.Rco Int64)
theorem sim_rm (h : Data f s S) {w} (o : RegOrMem w) {k K : w.type → MachineData → Effects} (hk : ∀ v, Sim f (k v s) (K v S)) : Sim f (o.interp s p k) (o.interp S p K) := by
  cases o with
  | reg r => simp only [RegOrMem.interp, h.regs]; exact hk _
  | mem a => simp only [RegOrMem.interp, h.regs]; exact sim_load h _ _ hk
theorem sim_operand (h : Data f s S) {w} (o : Operand w) {k K : w.type → MachineData → Effects} (hk : ∀ v, Sim f (k v s) (K v S)) : Sim f (o.interp s p k) (o.interp S p K) := by
  cases o with
  | regOrMem o => exact sim_rm p h o hk
  | imm v => exact hk _
theorem sim_set (h : Data f s S) {w} (d : Dst w) (v : w.type) {k K : MachineData → Effects} (hk : ∀ s S, Data f s S → Sim f (k s) (K S)) : Sim f (s.set d v p k) (S.set d v p K) := by
  cases d with
  | reg r => exact hk _ _ (h.reg r v)
  | mem a => simp only [MachineData.set, h.regs]; exact sim_store h _ v hk
/-- an instruction that nano's code can have -/
def Plain : {w : Width} → Operation w → Prop
  | _, .mov .. | _, .movzx .. | _, .add .. | _, .sub .. | _, .cmp .. | _, .and .. | _, .or .. | _, .xor .. | _, .neg .. | _, .imul .. | _, .shl .. | _, .shr .. | _, .lea .. | _, .jcc .. | _, .jmp .. => True
  | _, _ => False
theorem sim_shift (h : Data f s S) {w} (d : Dst w) {cf of : Bool} {v : w.type} {c1 c2 : Prop} [Decidable c1] [Decidable c2] {k K : MachineData → Effects} (hk : ∀ s S, Data f s S → Sim f (k s) (K S)) (g : Bool → Bool → Bool → StatusFlags) :
    Sim f (undefined fun af => (fun setcf : Bool → Effects => if c1 then setcf cf else undefined setcf) fun cf => (fun setof : Bool → Effects => if c2 then setof of else undefined setof) fun of => MachineData.set { s with status := g cf af of } d v p k)
      (undefined fun af => (fun setcf : Bool → Effects => if c1 then setcf cf else undefined setcf) fun cf => (fun setof : Bool → Effects => if c2 then setof of else undefined setof) fun of => MachineData.set { S with status := g cf af of } d v p K) := by
  have e : ∀ cf af of, Sim f (MachineData.set { s with status := g cf af of } d v p k) (MachineData.set { S with status := g cf af of } d v p K) := fun _ _ _ => sim_set p (h.flags _) d v hk
  refine sim_undefined fun af => ?_; dsimp only
  have o : ∀ cf, Sim f (if c2 then MachineData.set { s with status := g cf af of } d v p k else undefined fun of => MachineData.set { s with status := g cf af of } d v p k)
      (if c2 then MachineData.set { S with status := g cf af of } d v p K else undefined fun of => MachineData.set { S with status := g cf af of } d v p K) :=
    fun cf => sim_if (fun _ => e cf af of) fun _ => sim_undefined fun of => e cf af of
  exact sim_if (fun _ => o cf) fun _ => sim_undefined fun cf => o cf
theorem sim_op (h : Data f s S) {w} (i : Operation w) (hi : Plain i) {k K : MachineData → Effects} (hk : ∀ s S, Data f s S → Sim f (k s) (K S)) {j J : Int64 → MachineData → Effects} (hj : ∀ a s S, Data f s S → Sim f (j a s) (J a S)) :
    Sim f (i.interp p s k j) (i.interp p S K J) := by
  cases i <;> try exact hi.elim
  all_goals simp only [Operation.interp]
  case mov d o => refine sim_operand p h o fun v => ?_; exact sim_set p h d v hk
  case movzx d o => refine sim_rm p h o fun v => ?_; exact sim_set p h d _ hk
  case add d o => refine sim_operand p h o fun a => ?_; refine sim_rm p h d fun b => ?_; exact sim_set p (h.flags _) d _ hk
  case sub d o => refine sim_operand p h o fun a => ?_; refine sim_rm p h d fun b => ?_; exact sim_set p (h.flags _) d _ hk
  case cmp d o => refine sim_rm p h d fun a => ?_; refine sim_operand p h o fun b => ?_; exact hk _ _ (h.flags _)
  case and d o => refine sim_rm p h d fun a => ?_; refine sim_operand p h o fun b => ?_; refine sim_undefined fun _ => ?_; exact sim_set p (h.flags _) d _ hk
  case or d o => refine sim_rm p h d fun a => ?_; refine sim_operand p h o fun b => ?_; refine sim_undefined fun _ => ?_; exact sim_set p (h.flags _) d _ hk
  case xor d o => refine sim_rm p h d fun a => ?_; refine sim_operand p h o fun b => ?_; refine sim_undefined fun _ => ?_; exact sim_set p (h.flags _) d _ hk
  case neg d => refine sim_rm p h d fun a => ?_; exact sim_set p (h.flags _) d _ hk
  case imul d a b =>
    refine sim_rm p h a fun x => ?_; refine sim_operand p h b fun y => ?_; refine sim_set p h _ _ fun s S h => ?_
    refine sim_undefined fun _ => sim_undefined fun _ => sim_undefined fun _ => sim_undefined fun _ => ?_; exact hk _ _ (h.flags _)
  case shl d c =>
    refine sim_rm p h d fun a => ?_; rw [show c.interpMasked S p w = c.interpMasked s p w by cases c <;> simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, h.regs]]
    refine sim_if (fun _ => sim_set p h d _ hk) fun _ => ?_; exact sim_shift p h d hk fun cf af of => StatusFlags.from_result _ { cf, af, of }
  case shr d c =>
    refine sim_rm p h d fun a => ?_; rw [show c.interpMasked S p w = c.interpMasked s p w by cases c <;> simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, h.regs]]
    refine sim_if (fun _ => sim_set p h d _ hk) fun _ => ?_; exact sim_shift p h d hk fun cf af of => StatusFlags.from_result _ { cf, af, of }
  case lea d a => rw [h.regs]; exact hk _ _ (h.reg _ _)
  case jcc c l => rw [h.status]; exact sim_if (fun _ => hj _ _ _ h) fun _ => hk _ _ h
  case jmp t => cases t with
    | rel c => exact hj _ _ _ h
    | reg r => simp only [RelRegOrMem.interp, h.regs]; exact hj _ _ _ h
    | mem a => simp only [RelRegOrMem.interp, h.regs]; refine sim_load h _ _ fun v => ?_; exact hj _ _ _ h
end ops
/-! ## The decoder: more bytes behind an instruction change nothing, and what it gives is `Plain` -/
def Known : Instr → Prop
  | .regular _ _ op => Plain op
  | .avx _ _ (.vmovIn ..) | .avx _ _ (.vmovOut ..) => True
  | _ => False
theorem alu_plain {op : UInt8} {d s : Reg .W64} {o} (h : x86Alu op d s = some o) : Plain o := by
  unfold x86Alu at h
  repeat' (split at h; · cases h; trivial)
  cases h
theorem mem2_ok {pc rex l d} (h : x86Decode.x86DecodeMem2 pc rex l = some d) (r : List UInt8) : Known d.instr ∧ x86Decode.x86DecodeMem2 pc rex (l ++ r) = some d := by
  unfold x86Decode.x86DecodeMem2 at h; split at h
  · refine ⟨?_, by simp only [List.cons_append]; rw [x86Decode.x86DecodeMem2]; exact h⟩
    split at h
    · dsimp only at h; repeat' (split at h; · cases h; trivial)
      cases h
    · cases h
  · cases h
theorem mem_ok {pc rex l d} (h : x86Decode.x86DecodeMem pc rex l = some d) (r : List UInt8) : Known d.instr ∧ x86Decode.x86DecodeMem pc rex (l ++ r) = some d := by
  cases l with
  | nil => simp [x86Decode.x86DecodeMem] at h
  | cons op tail =>
    unfold x86Decode.x86DecodeMem at h ⊢; simp only [List.cons_append] at h ⊢
    split at h
    · rename_i q; rw [if_pos q]; split at h
      · refine ⟨?_, by simp only [List.cons_append]; exact h⟩; split at h <;> cases h; trivial
      · cases h
    · rename_i q; rw [if_neg q]; exact mem2_ok h r
theorem junk {op : UInt8} (h : op ∈ [15, 199, 193, 211, 129, 247, 255, 136]) (pc : Int64) (rex : UInt8) (l : List UInt8) (d s : Reg .W64) : x86Alu op d s = none ∧ x86Decode.x86DecodeMem pc rex (op :: l) = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
  · unfold x86Decode.x86DecodeMem; dsimp only; rw [if_neg (by decide)]; unfold x86Decode.x86DecodeMem2; split
    · split
      · rename_i e _; injection e with e1 e2; subst e1; rfl
      · rfl
    · rfl
theorem decode_ok {pc l d} (h : x86Decode pc l = some d) (r : List UInt8) : Known d.instr ∧ x86Decode pc (l ++ r) = some d := by
  unfold x86Decode at h
  split at h
  · refine ⟨?_, h⟩; split at h <;> cases h; trivial
  · refine ⟨?_, h⟩; dsimp only at h; split at h
    · split at h
      · cases h; trivial
      · split at h <;> cases h; trivial
    · cases h
  · refine ⟨?_, h⟩; cases h; trivial
  · rename_i rex rest n1 n2 n3
    split at h
    · cases h
    · rename_i q; have q' := q; simp only [ne_eq, Decidable.not_not] at q
      rw [List.cons_append]; unfold x86Decode
      split
      · rename_i e; injection e with e1 e2; subst e1; exact absurd q (by decide)
      · rename_i e; injection e with e1 e2; subst e1; exact absurd q (by decide)
      · rename_i e; injection e with e1 e2; subst e1; exact absurd q (by decide)
      · rename_i e; injection e with e1 e2; subst e1; subst e2
        rw [if_neg q']; clear n1 n2 n3 q q'; dsimp only at h ⊢
        split at h
        case h_3 =>
          split at h
          · rename_i q; refine ⟨?_, by simp only [List.cons_append]; rw [if_pos q]; exact h⟩; cases h; trivial
          · rename_i q; split at h
            · rename_i q2; split at h
              · refine ⟨?_, by simp only [List.cons_append]; rw [if_neg q, if_pos q2]; exact h⟩; cases h; trivial
              · cases h
            · cases h
        case h_4 => split at h <;> cases h; rename_i q; refine ⟨?_, if_pos q⟩; show Plain _; split <;> trivial
        case h_5 => split at h <;> cases h; rename_i q; refine ⟨?_, if_pos q⟩; show Plain _; split <;> trivial
        case h_10 =>
          split at h
          · rename_i q; refine ⟨?_, by simp only [List.cons_append]; rw [if_pos q]; exact h⟩; cases h; trivial
          · rename_i q; have := mem_ok h r; exact ⟨this.1, by simp only [List.cons_append] at this ⊢; rw [if_neg q]; exact this.2⟩
        case h_11 =>
          rename_i op m tail a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3
          have no : op ∉ [15, 199, 193, 211, 129, 247, 255, 136] := by
            intro o; have J := junk o pc rex (m :: tail); split at h
            · rw [(J _ _).1] at h; dsimp only at h; rw [(J (.low .rax .W64) (.low .rax .W64)).2] at h; cases h
            · rw [(J (.low .rax .W64) (.low .rax .W64)).2] at h; cases h
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
          obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := no
          have o9 : op ≠ 141 := by
            rintro rfl
            have M : x86Decode.x86DecodeMem pc rex (141 :: m :: tail) = none := by
              unfold x86Decode.x86DecodeMem; dsimp only; rw [if_neg (by decide)]; unfold x86Decode.x86DecodeMem2; split
              · rename_i e; injection e with _ e; injection e with _ e; subst e; exact (a10 _ _ _ _ _ rfl rfl).elim
              · rfl
            split at h
            · rw [show ∀ d s, x86Alu 141 d s = none from fun _ _ => rfl] at h; dsimp only at h; rw [M] at h; cases h
            · rw [M] at h; cases h
          simp only [List.cons_append]
          split
          case h_11 =>
            rename_i e; injection e with e1 e; injection e with e2 e; subst e1; subst e2; subst e
            split at h
            · rename_i q; rw [if_pos q]; generalize hx : x86Alu op _ _ = x at h ⊢
              cases x with
              | none => exact mem_ok h r
              | some x => refine ⟨?_, h⟩; cases h; exact alu_plain hx
            · rename_i q; rw [if_neg q]; exact mem_ok h r
          case h_12 => rename_i e; exact (e _ _ _ rfl).elim
          all_goals (rename_i e; injection e with e1 _; first | exact absurd e1 o1 | exact absurd e1 o2 | exact absurd e1 o3 | exact absurd e1 o4 | exact absurd e1 o5 | exact absurd e1 o6 | exact absurd e1 o7 | exact absurd e1 o8 | exact absurd e1 o9)
        case h_12 => cases h
        all_goals (split at h <;> cases h; rename_i q; exact ⟨trivial, if_pos q⟩)
      · rename_i e; exact absurd rfl (e _ _)
  · cases h
/-! ## One step, and a run -/
theorem fetch_split (n k : Nat) (g h : Nat → Option UInt8) (e : ∀ i b, g i = some b → h i = some b) :
    ∃ r, (((List.range' k n).map h).takeWhile Option.isSome).filterMap id = (((List.range' k n).map g).takeWhile Option.isSome).filterMap id ++ r := by
  induction n generalizing k with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons]
    cases q : g k with
    | none => exact ⟨_, by simp [List.takeWhile_cons]; rfl⟩
    | some b =>
      obtain ⟨r, hr⟩ := ih (k + 1)
      exact ⟨r, by rw [e k b q]; simp only [List.takeWhile_cons, Option.isSome_some, if_true, List.filterMap_cons, id, List.cons_append]; rw [hr]⟩
theorem sim_instr [Labels] {i : Instr} (hi : Known i) {s S : MachineData} (h : Data f s S) (p : Std.Rco Int64) {k K : MachineData → Effects} (hk : ∀ s S, Data f s S → Sim f (k s) (K S)) {j J : Int64 → MachineData → Effects} (hj : ∀ a s S, Data f s S → Sim f (j a s) (J a S)) :
    Sim f (i.interp s p k j) (i.interp S p K J) := by
  have acc : ∀ {a b : Unit → Effects}, Sim f (a ()) (b ()) → Sim f (require_exec_access p a) (require_exec_access p b) := fun h o t r hr => h o t r hr
  unfold Instr.interp; apply acc
  cases i with
  | regular a w op => exact @sim_op f _ (.mk a) s S p h w op hi _ _ hk _ _ hj
  | avx a w op =>
    cases op <;> try exact hi.elim
    case vmovIn n d o => simp only [AvxOperation.interp]; letI : AddressSize := .mk a; exact sim_rm p h o fun v => hk _ _ (h.avx _ _)
    case vmovOut n d o => simp only [AvxOperation.interp]; rw [h.zmms]; letI : AddressSize := .mk a; exact sim_set p h d _ hk
/-- **one step** -/
theorem Of.step {rest} {s S s' : X86KState} (h : Of rest s S) (e : x86K.step s = some s') : ∃ S', x86K.step S = some S' ∧ Of rest s' S' ∧ s'.code = s.code ∧ S'.code = S.code ∧ ∀ a : BitVec 64, (s'.core.data.dmem[a]?).isSome = (s.core.data.dmem[a]?).isSome := by
  obtain ⟨c, code, o, t⟩ := s; obtain ⟨C, Code, O, T⟩ := S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; dsimp only at *; subst h6; subst h7
  have hd : Data ⟨rest, fun a => (c.data.dmem[a]?).isSome⟩ c.data C.data := ⟨C.data.dmem, by rw [← h2, ← h3, ← h4, ← h5], h9, fun _ => rfl⟩
  change x86KStep _ = _ at e; show ∃ S', x86KStep _ = _ ∧ _
  unfold x86KStep at e ⊢; dsimp only at e ⊢; rw [h1]
  split at e
  · cases e
  · rename_i d hdec
    obtain ⟨r, hr⟩ : ∃ r, x86Fetch Code (UInt64.ofBitVec c.pc.toBitVec) = x86Fetch code (UInt64.ofBitVec c.pc.toBitVec) ++ r := by
      unfold x86Fetch; rw [List.range_eq_range']; exact fetch_split 16 0 _ _ fun i b => h8 _ b
    obtain ⟨hk, hd2⟩ := decode_ok hdec r
    rw [hr, hd2]; dsimp only
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨R, eR, rfl⟩ := e
    obtain ⟨R2, e2, p2, d2⟩ := @sim_instr _ ⟨fun _ => some d.target⟩ _ hk _ _ hd ⟨c.pc, c.pc + Int64.ofNat d.length⟩ _ _ (fun s S h => sim_done h _) _ _ (fun a s S h => sim_done h a) _ _ _ eR
    rw [e2]
    refine ⟨_, rfl, ⟨p2, d2.regs, d2.zmms, d2.status, ?_, rfl, rfl, h8, ?_⟩, rfl, rfl, d2.choose_spec.2.2⟩
    · obtain ⟨M, q, _⟩ := d2; dsimp only; rw [q]
    · obtain ⟨M, q, m⟩ := d2; dsimp only; rw [q]; exact m.1
/-- **a run on a part of the memory is a run on all of it**: the code stays, what is not in the part stays, and no address gains or loses memory -/
theorem Of.runs {rest} {s s' : x86K.State} {S : X86KState} (h : Of rest s S) (e : Runs x86K s s') : ∃ S', Runs x86K S S' ∧ Of rest s' S' ∧ s'.code = s.code ∧ S'.code = S.code ∧ ∀ a : BitVec 64, (s'.core.data.dmem[a]?).isSome = (s.core.data.dmem[a]?).isSome := by
  induction e generalizing S with
  | stop => exact ⟨S, .stop, h, rfl, rfl, fun _ => rfl⟩
  | step e _ ih =>
    obtain ⟨S1, e1, h1, c1, c2, d1⟩ := h.step e
    obtain ⟨S2, e2, h2, c3, c4, d2⟩ := ih h1
    exact ⟨S2, .step e1 e2, h2, c3.trans c1, c4.trans c2, fun a => (d2 a).trans (d1 a)⟩
end Part
#print axioms Part.Of.runs
