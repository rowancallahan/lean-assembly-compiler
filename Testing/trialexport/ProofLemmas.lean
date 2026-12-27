/- TRIAL: the lemmas ProofGen.lean's proofs are made of. Nothing here is trusted. -/
import Companion
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

/-- **what the tool proves of a program**: on every machine, every compiler with the owner's `CompileCorrect` that accepts `src`
gives code that finishes with `f input` in the output block (premises as in `nano_theorem`, and the output fits) -/
def CodeComputes (src : List UInt8) (f : List UInt8 → List UInt8) : Prop :=
  ∀ (machine : Machine) (compile : SrcC → Option CompiledA), CompileCorrect machine compile →
    ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
      ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
        (StartCorrect machine startState call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength) ∧
        ((f input).length ≤ call.outputLength)) →
      ∃ finishState, Finishes machine startState call (f input) finishState

theorem codeComputes {src : List UInt8} {o : List (String × X × X)} {f : List UInt8 → List UInt8}
    (hev : ∀ input, Ev (progOf o) [.l input] mainX (.l (f input))) (he : emitXs src = .ok o) : CodeComputes src f :=
  fun _ _ H compiled input s call hr => nano_lean_main H src o f ⟨he, hev⟩ compiled input s call hr

/-- the same for a machine whose loader must map the blocks (`CompileCorrectLoaded`, the form of the ARM and x86-64 theorems) -/
def CodeComputesLoaded (src : List UInt8) (f : List UInt8 → List UInt8) : Prop :=
  ∀ (machine : Machine) (executable writable : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA),
    CompileCorrectLoaded machine executable writable compile →
    ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
      ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
        (StartCorrect machine startState call compiled.code input) ∧ (LoaderMaps executable writable startState call compiled.code) ∧
        (memoryNeeded compiled input ≤ call.workLength) ∧ ((f input).length ≤ call.outputLength)) →
      ∃ finishState, Finishes machine startState call (f input) finishState

theorem codeComputesLoaded {src : List UInt8} {o : List (String × X × X)} {f : List UInt8 → List UInt8}
    (hev : ∀ input, Ev (progOf o) [.l input] mainX (.l (f input))) (he : emitXs src = .ok o) : CodeComputesLoaded src f :=
  fun _ _ _ _ H _ input _ _ hr => entrySrc_loaded H he hr.1 (Nat.lt_of_le_of_lt hr.2.2.1.inputSmall (by decide)) hr.2.1 (hev input) hr.2.2.1
    hr.2.2.2.1 hr.2.2.2.2.2 hr.2.2.2.2.1

def reads (t : List UInt8) (o : List (String × X × X)) : Bool :=
  match emitXs t with | .ok o' => o' == o | .error _ => false

theorem reads_ok {t : List UInt8} {o : List (String × X × X)} (h : reads t o = true) : emitXs t = .ok o := by
  unfold reads at h
  split at h
  · rename_i he; rw [he, eq_of_beq h]
  · cases h

variable {P : Prog} {env : List V}

/-- a literal that nano's reader must not take for a `Nat` (used as a def of the generated text) -/
def lit64 (a : UInt64) : UInt64 := a

/-- a closed operation: its value, which the kernel computes on `Nat` -/
theorem closed {a : UInt64} {k : Nat} (h : a.toNat = k) : V.w (UInt64.ofNat k) = V.w a := by subst h; rw [UInt64.ofNat_toNat]

theorem conv {e : X} {r r' : V} (h : Ev P env e r) (hr : r = r') : Ev P env e r' := hr ▸ h

/-- `if c then a else b`; `q` is the Bool nano's test gives -/
theorem ev_if {α : Type} (f : α → V) {c : Prop} [d : Decidable c] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : EvB P env C q) (hq : q = true ↔ c) (h1 : Ev P env t (f a)) (h2 : Ev P env e (f b)) :
    Ev P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e) (f (@ite α c d a b)) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact .iteT (hq.2 h ▸ hb) h1
  · have h' : q = false := by cases q; rfl; exact absurd (hq.1 rfl) h
    rw [ite_eq_right h]; exact .iteF (h' ▸ hb) h2

/-- the test is the negation of `c`: the arms are swapped -/
theorem ev_ifn {α : Type} (f : α → V) {c : Prop} [d : Decidable c] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : EvB P env C q) (hq : q = true ↔ ¬ c) (h1 : Ev P env t (f b)) (h2 : Ev P env e (f a)) :
    Ev P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e) (f (@ite α c d a b)) := by
  by_cases h : c
  · have h' : q = false := by cases q; rfl; exact absurd h (hq.1 rfl)
    rw [ite_eq_left h]; exact .iteF (h' ▸ hb) h2
  · rw [ite_eq_right h]; exact .iteT (hq.2 h ▸ hb) h1

/-- `match` on a literal, as Lean compiles it -/
theorem ev_lit {A α : Type} (f : α → V) {s k : A} [d : Decidable (s = k)] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : EvB P env C q) (hq : q = true ↔ s = k) (h1 : Ev P env t (f a)) (h2 : Ev P env e (f b)) :
    Ev P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e)
      (f (@dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b))) := by
  have : @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b) = if s = k then a else b := by
    by_cases h : s = k
    · subst h; simp
    · simp [h]
  rw [this]; exact ev_if f hb hq h1 h2

theorem dite_c {α : Type} {c : Prop} [d : Decidable c] {a b : α} : @dite α c d (fun _ => a) (fun _ => b) = @ite α c d a b := by
  by_cases h : c <;> simp [h]

theorem ite_bool {α : Type} {c : Prop} [d : Decidable c] {b : Bool} {t e : α} (h : b = true ↔ c) :
    @ite α c d t e = Bool.casesOn (motive := fun _ => α) b e t := by
  cases b
  · exact ite_eq_right fun hc => nomatch h.2 hc
  · exact ite_eq_left (h.1 rfl)

theorem dec_ite {c : Prop} [d : Decidable c] : @decide c d = @ite Bool c d true false := by by_cases h : c <;> simp [h]
theorem beq_ite {A : Type} [BEq A] {a b : A} : (a == b) = if (a == b) = true then true else false := by cases (a == b) <;> rfl

/-! ### tests: what nano's `==` / `<` on words says of Lean's proposition -/
theorem q_id {q : Bool} : q = true ↔ q = true := Iff.rfl
theorem q_dec {c : Prop} [Decidable c] : decide c = true ↔ c := decide_eq_true_iff
theorem q_eq {a b : UInt64} : (a == b) = true ↔ a = b := beq_iff_eq
theorem q_eqN {a b : Nat} : (a == b) = true ↔ a = b := beq_iff_eq
theorem q_le {a b : UInt64} : decide (b < a) = true ↔ ¬ a ≤ b := by simp [UInt64.not_le]
theorem q_leN {a b : Nat} : decide (b < a) = true ↔ ¬ a ≤ b := by simp
theorem q_bne {A : Type} [BEq A] {a b : A} : (a == b) = true ↔ ¬ (a != b) = true := by simp [bne]
theorem q_not {q : Bool} {c : Prop} (h : q = true ↔ c) : q = true ↔ ¬ ¬ c := by rw [Classical.not_not]; exact h
theorem b_and {p q : Bool} {c d : Prop} (h : p = true ↔ c) (h' : q = true ↔ d) : (p && q) = true ↔ c ∧ d := by simp [h, h']
theorem b_or {p q : Bool} {c d : Prop} (h : p = true ↔ c) (h' : q = true ↔ d) : (p || q) = true ↔ c ∨ d := by simp [h, h']
theorem b_not {p : Bool} {c : Prop} (h : p = true ↔ c) : (!p) = true ↔ ¬ c := by rw [← h]; simp

/-! ### narrow words: a `UIntN` is the word `x.toUInt64`; the wrap is a mask -/
theorem mask64 (x : UInt64) (k : Nat) (hk : k < 64) : x % UInt64.ofNat (2 ^ k) = x &&& UInt64.ofNat (2 ^ k - 1) := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2), Nat.and_two_pow_sub_one_eq_mod]

open Lean in
/-- the rules of `UInt8/16/32`: `T` its name, `w` the bits, `m = 2^w`, `k = 2^w - 1` -/
macro "narrow" T:ident w:num m:num k:num : command => do
  let n := T.getId; let c (s : String) := mkIdent (n ++ Name.mkSimple s); let r (s : String) := mkIdent (`nw ++ n ++ Name.mkSimple s)
  let back := mkIdent (`UInt64 ++ Name.mkSimple s!"toUInt64_to{n}"); let tt := mkIdent (`UInt64 ++ Name.mkSimple s!"to{n}")
  let a := mkIdent `a; let b := mkIdent `b
  `(theorem $(r "add") ($a $b : $T) : ($a + $b).toUInt64 = ($(a).toUInt64 + $(b).toUInt64) &&& $k := ($(c "toUInt64_add") $a $b).trans (mask64 _ $w (by decide))
    theorem $(r "sub") ($a $b : $T) : ($a - $b).toUInt64 = ($(a).toUInt64 - $(b).toUInt64) &&& $k := ($(c "toUInt64_sub") $a $b).trans (mask64 _ $w (by decide))
    theorem $(r "mul") ($a $b : $T) : ($a * $b).toUInt64 = ($(a).toUInt64 * $(b).toUInt64) &&& $k := ($(c "toUInt64_mul") $a $b).trans (mask64 _ $w (by decide))
    theorem $(r "div") ($a $b : $T) : ($a / $b).toUInt64 = $(a).toUInt64 / $(b).toUInt64 := $(c "toUInt64_div") $a $b
    theorem $(r "mod") ($a $b : $T) : ($a % $b).toUInt64 = $(a).toUInt64 % $(b).toUInt64 := $(c "toUInt64_mod") $a $b
    theorem $(r "and") ($a $b : $T) : ($a &&& $b).toUInt64 = $(a).toUInt64 &&& $(b).toUInt64 := $(c "toUInt64_and") $a $b
    theorem $(r "or") ($a $b : $T) : ($a ||| $b).toUInt64 = $(a).toUInt64 ||| $(b).toUInt64 := $(c "toUInt64_or") $a $b
    theorem $(r "xor") ($a $b : $T) : ($a ^^^ $b).toUInt64 = $(a).toUInt64 ^^^ $(b).toUInt64 := $(c "toUInt64_xor") $a $b
    theorem $(r "shl") ($a $b : $T) : ($a <<< $b).toUInt64 = ($(a).toUInt64 <<< ($(b).toUInt64 % $w)) &&& $k :=
      ($(c "toUInt64_shiftLeft") $a $b).trans (by rw [$(c "toUInt64_mod"):term]; exact mask64 _ $w (by decide))
    theorem $(r "shr") ($a $b : $T) : ($a >>> $b).toUInt64 = $(a).toUInt64 >>> ($(b).toUInt64 % $w) := $(c "toUInt64_shiftRight") $a $b
    theorem $(r "of") ($a : UInt64) : ($tt $a).toUInt64 = $a &&& $k := ($back $a).trans (mask64 _ $w (by decide))
    theorem $(r "lt") {$a $b : $T} : decide ($(a).toUInt64 < $(b).toUInt64) = true ↔ $a < $b := by rw [decide_eq_true_iff]; exact $(c "toUInt64_lt")
    theorem $(r "le") {$a $b : $T} : decide ($(b).toUInt64 < $(a).toUInt64) = true ↔ ¬ $a ≤ $b := by rw [decide_eq_true_iff, $(c "not_le"):term]; exact $(c "toUInt64_lt")
    theorem $(r "eq") {$a $b : $T} : ($(a).toUInt64 == $(b).toUInt64) = true ↔ $a = $b := by rw [beq_iff_eq]; exact $(c "toUInt64_inj"))

narrow UInt8 8 256 255
narrow UInt16 16 65536 65535
narrow UInt32 32 4294967296 4294967295
theorem nw.UInt64.not (a : UInt64) : ~~~a = a ^^^ 18446744073709551615 := by
  apply UInt64.toBitVec_inj.1; simp; exact (BitVec.xor_allOnes (x := a.toBitVec)).symm
theorem nw.UInt64.neg (a : UInt64) : -a = 0 - a := by simp

/-! ### `Int64`: the word `x.toUInt64` -/
theorem nw.Int64.add (a b : Int64) : (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := rfl
theorem nw.Int64.sub (a b : Int64) : (a - b).toUInt64 = a.toUInt64 - b.toUInt64 := rfl
theorem nw.Int64.mul (a b : Int64) : (a * b).toUInt64 = a.toUInt64 * b.toUInt64 := rfl
theorem nw.Int64.and (a b : Int64) : (a &&& b).toUInt64 = a.toUInt64 &&& b.toUInt64 := rfl
theorem nw.Int64.or (a b : Int64) : (a ||| b).toUInt64 = a.toUInt64 ||| b.toUInt64 := rfl
theorem nw.Int64.xor (a b : Int64) : (a ^^^ b).toUInt64 = a.toUInt64 ^^^ b.toUInt64 := rfl
theorem nw.Int64.neg (a : Int64) : (-a).toUInt64 = 0 - a.toUInt64 := nw.UInt64.neg a.toUInt64
theorem nw.Int64.eq {a b : Int64} : (a.toUInt64 == b.toUInt64) = true ↔ a = b := by
  rw [beq_iff_eq]; exact ⟨fun h => by cases a; cases b; exact congrArg Int64.ofUInt64 h, fun h => h ▸ rfl⟩
/-- signed `<` is unsigned `<` after adding 2^63 -/
theorem nw.Int64.lt {a b : Int64} : decide ((a.toUInt64 + 9223372036854775808) < (b.toUInt64 + 9223372036854775808)) = true ↔ a < b := by
  rw [decide_eq_true_iff, _root_.Int64.lt_iff_toBitVec_slt, BitVec.slt_iff_toInt_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add,
    BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have ha : a.toUInt64.toNat = a.toBitVec.toNat := rfl
  have hb : b.toUInt64.toNat = b.toBitVec.toNat := rfl
  have := a.toBitVec.isLt; have := b.toBitVec.isLt
  rw [ha, hb, show (9223372036854775808 : UInt64).toNat = 9223372036854775808 from rfl]
  split <;> split <;> omega
theorem nw.Int64.le {a b : Int64} : decide ((b.toUInt64 + 9223372036854775808) < (a.toUInt64 + 9223372036854775808)) = true ↔ ¬ a ≤ b := by
  rw [nw.Int64.lt, _root_.Int64.not_le]

end Trial
