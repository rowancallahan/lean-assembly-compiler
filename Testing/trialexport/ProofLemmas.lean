/- TRIAL: the lemmas ProofGen.lean's proofs are made of. Nothing here is trusted. -/
import Companion
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

/-- **what the tool proves of a program**: on every machine, every compiler with the owner's `CompileCorrect` that accepts `src`
gives code that finishes with `f input` in the output block (premises as in `nano_theorem`, and the output fits) -/
def CodeComputes (src : List UInt8) (f : List UInt8 → List UInt8) : Prop :=
  ∀ (machine : Machine) (compile : SrcC → Option CompiledA), CompileCorrect machine compile →
    ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
      ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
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
      ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
        (StartCorrect machine startState call compiled.code input) ∧ (LoaderMaps executable writable startState call compiled.code) ∧
        (memoryNeeded compiled input ≤ call.workLength) ∧ ((f input).length ≤ call.outputLength)) →
      ∃ finishState, Finishes machine startState call (f input) finishState

theorem codeComputesLoaded {src : List UInt8} {o : List (String × X × X)} {f : List UInt8 → List UInt8}
    (hev : ∀ input, Ev (progOf o) [.l input] mainX (.l (f input))) (he : emitXs src = .ok o) : CodeComputesLoaded src f :=
  fun _ _ _ _ H _ input _ _ hr => entrySrc_loaded H he hr.1 (Nat.lt_of_le_of_lt hr.2.2.2.1.inputSmall (by decide)) hr.2.1 (noBig_of hr.2.2.1) (hev input) hr.2.2.2.1
    hr.2.2.2.2.1 hr.2.2.2.2.2.2 hr.2.2.2.2.2.1

/-- `let (a, b) := t; f a b` without the `match` -/
theorem prod_casesOn {α β : Type} {γ : Sort u} (t : α × β) (f : α → β → γ) : Prod.casesOn (motive := fun _ => γ) t f = f t.1 t.2 := rfl

/-- `f x`, marked: the rules below push `f` (a structure's fields as pairs) to the ends of an `if` or a loop -/
def E {α β : Type} (f : α → β) (x : α) : β := f x
/-- given as a step: left to the kernel, `f x = E f x` may unfold `x` first and evaluate the program's tests -/
theorem E_rfl {α β : Type} (f : α → β) (x : α) : f x = E f x := rfl
theorem E_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : α) : E f (if c then a else b) = if c then E f a else E f b := by split <;> rfl
theorem E_dite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a : c → α) (b : ¬ c → α) :
    E f (if h : c then a h else b h) = if h : c then E f (a h) else E f (b h) := by split <;> rfl
theorem E_lit {A α β : Type} (f : α → β) (s k : A) (d : Decidable (s = k)) (a b : α) :      -- `match` on a literal, as Lean writes it
    E f (@dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b)) =
      @dite β (s = k) d (Eq.ndrec_symm (motive := fun _ => β) (E f a)) (fun _ => E f b) := by
  by_cases h : s = k
  · subst h; simp
  · simp [h]
/-- a list with elements, `[a, b]`: nano reads `put (put [] a) b` (Nano/Lexer/BldSpec.lean); these three turn the `put`s into the list -/
theorem put_nil (w : UInt64) : put [] w = [w.toUInt8] := rfl
theorem put_cons (a : UInt8) (l : List UInt8) (w : UInt64) : put (a :: l) w = a :: put l w := rfl
theorem lit8 (n : Nat) : UInt64.toUInt8 (no_index (OfNat.ofNat n)) = (OfNat.ofNat n : UInt8) := UInt64.toUInt8_ofNat' ..
/-- `match` on a literal as a plain `if`. Used first: a rule that rewrites `s` only in the test would leave `▸` with the old `s` -/
theorem lit_if {A α : Type} (s k : A) (d : Decidable (s = k)) [d' : Decidable (k = s)] (a b : α) :
    @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b) = @ite α (k = s) d' a b := by   -- the literal left, as nano writes it
  by_cases h : s = k
  · subst h; simp
  · simp [h, Ne.symm h]
/-- the same with the test as Lean writes it -/
theorem lit_if' {A α : Type} (s k : A) (d : Decidable (s = k)) (a b : α) :
    @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b) = @ite α (s = k) d a b := by
  by_cases h : s = k
  · subst h; simp
  · simp [h]
theorem fst_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) : (if c then a else b).1 = if c then a.1 else b.1 := E_ite Prod.fst c a b
theorem snd_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) : (if c then a else b).2 = if c then a.2 else b.2 := E_ite Prod.snd c a b
theorem fst_dite {α β : Type} (c : Prop) [Decidable c] (a : c → α × β) (b : ¬ c → α × β) :
    (if h : c then a h else b h).1 = if h : c then (a h).1 else (b h).1 := E_dite Prod.fst c a b
theorem snd_dite {α β : Type} (c : Prop) [Decidable c] (a : c → α × β) (b : ¬ c → α × β) :
    (if h : c then a h else b h).2 = if h : c then (a h).2 else (b h).2 := E_dite Prod.snd c a b
theorem fst_lit {A α β : Type} (s k : A) (d : Decidable (s = k)) (a b : α × β) :
    (@dite (α × β) (s = k) d (Eq.ndrec_symm (motive := fun _ => α × β) a) (fun _ => b)).1 =
      @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a.1) (fun _ => b.1) := E_lit Prod.fst s k d a b
theorem snd_lit {A α β : Type} (s k : A) (d : Decidable (s = k)) (a b : α × β) :
    (@dite (α × β) (s = k) d (Eq.ndrec_symm (motive := fun _ => α × β) a) (fun _ => b)).2 =
      @dite β (s = k) d (Eq.ndrec_symm (motive := fun _ => β) a.2) (fun _ => b.2) := E_lit Prod.snd s k d a b
theorem E_nat {α β : Type} (f : α → β) (n : Nat) (z : α) (s : Nat → α) :
    E f (Nat.casesOn (motive := fun _ => α) n z s) = Nat.casesOn (motive := fun _ => β) n (E f z) (fun k => E f (s k)) := by cases n <;> rfl
theorem E_natR {α β : Type} (f : α → β) (n : Nat) (z : α) (s : Nat → α) :
    E f (Nat.rec (motive := fun _ => α) z (fun k _ => s k) n) = Nat.rec (motive := fun _ => β) (E f z) (fun k _ => E f (s k)) n := by cases n <;> rfl
theorem E_prod {α β A B : Type} (f : α → β) (t : A × B) (g : A → B → α) :
    E f (Prod.casesOn (motive := fun _ => α) t g) = Prod.casesOn (motive := fun _ => β) t (fun a b => E f (g a b)) := rfl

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

/-- a call of an identity function of the text -/
theorem ev_typed (n : String) (T x : X) (v : V) (B : X) (h : P.lookup n = some B) (hB : B = .lam T (.bv 0)) (p : Ev P env x v) :
    Ev P env (.app (.c n []) x) v := .call (as := [x]) (vs := [v]) (.cons p .nil) (hB ▸ h) rfl (.bv rfl)
/-- the same for a helper written `let b := a; b` -/
theorem ev_typedL (n : String) (T x : X) (v : V) (B : X) (h : P.lookup n = some B) (hB : B = .lam T (.lt true T (.bv 0) (.bv 0))) (p : Ev P env x v) :
    Ev P env (.app (.c n []) x) v := .call (as := [x]) (vs := [v]) (.cons p .nil) (hB ▸ h) rfl (.lt (.bv rfl) (.bv rfl))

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
theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : bind (m := Id) x f = f x := rfl
theorem length_len' (x : List UInt8) : x.length = len' x := rfl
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

/-- signed division on the words: by the signs -/
def sdivW (a b : UInt64) : UInt64 :=
  if a < 9223372036854775808 then (if b < 9223372036854775808 then a / b else 0 - a / (0 - b))
  else if b < 9223372036854775808 then 0 - (0 - a) / b else (0 - a) / (0 - b)
/-- the remainder has the sign of the dividend -/
def smodW (a b : UInt64) : UInt64 :=
  if a < 9223372036854775808 then (if b < 9223372036854775808 then a % b else a % (0 - b))
  else if b < 9223372036854775808 then 0 - (0 - a) % b else 0 - (0 - a) % (0 - b)
def absW (a : UInt64) : UInt64 := if a < 9223372036854775808 then a else 0 - a

theorem msbW (a : UInt64) : a.toBitVec.msb = !decide (a < 9223372036854775808) := by
  have h : (a < 9223372036854775808) ↔ a.toBitVec.toNat < 9223372036854775808 := UInt64.lt_iff_toNat_lt
  have e : a.toBitVec.toNat = a.toNat := rfl
  rw [BitVec.msb_eq_decide]
  by_cases h' : a.toBitVec.toNat < 9223372036854775808
  · rw [decide_eq_true (h.2 h')]; simp; omega
  · rw [decide_eq_false (fun g => h' (h.1 g))]; simp; omega

theorem nw.Int64.div (a b : Int64) : (a / b).toUInt64 = sdivW a.toUInt64 b.toUInt64 := by
  apply UInt64.toBitVec_inj.1
  have h : (a / b).toUInt64.toBitVec = a.toBitVec.sdiv b.toBitVec := rfl
  have ha := msbW a.toUInt64; have hb := msbW b.toUInt64
  have ea : a.toUInt64.toBitVec = a.toBitVec := rfl
  have eb : b.toUInt64.toBitVec = b.toBitVec := rfl
  rw [ea] at ha; rw [eb] at hb
  rw [h, BitVec.sdiv_eq, ha, hb]; unfold sdivW
  by_cases h1 : a.toUInt64 < 9223372036854775808 <;> by_cases h2 : b.toUInt64 < 9223372036854775808 <;> simp [h1, h2, ea, eb]

theorem nw.Int64.mod (a b : Int64) : (a % b).toUInt64 = smodW a.toUInt64 b.toUInt64 := by
  apply UInt64.toBitVec_inj.1
  have h : (a % b).toUInt64.toBitVec = a.toBitVec.srem b.toBitVec := rfl
  have ha := msbW a.toUInt64; have hb := msbW b.toUInt64
  have ea : a.toUInt64.toBitVec = a.toBitVec := rfl
  have eb : b.toUInt64.toBitVec = b.toBitVec := rfl
  rw [ea] at ha; rw [eb] at hb
  rw [h, BitVec.srem_eq, ha, hb]; unfold smodW
  by_cases h1 : a.toUInt64 < 9223372036854775808 <;> by_cases h2 : b.toUInt64 < 9223372036854775808 <;> simp [h1, h2, ea, eb]

theorem nw.Int64.abs (a : Int64) : a.abs.toUInt64 = absW a.toUInt64 := by
  apply UInt64.toBitVec_inj.1
  have h : a.abs.toUInt64.toBitVec = a.toBitVec.abs := rfl
  have ha := msbW a.toUInt64
  have ea : a.toUInt64.toBitVec = a.toBitVec := rfl
  rw [ea] at ha
  rw [h, BitVec.abs, ha]; unfold absW
  by_cases h1 : a.toUInt64 < 9223372036854775808 <;> simp [h1, ea]

/-! ### `for i in [a:k]` in `Id` -/
/-- the loop: `n` rounds from index `i` (a word: Lean's `i.toUInt64`) -/
def rangeLoop {σ : Type} (f : UInt64 → σ → ForInStep σ) : Nat → UInt64 → σ → σ
  | 0, _, s => s
  | n + 1, i, s => match f i s with
    | .yield s' => rangeLoop f n (i + 1) s'
    | .done s' => s'

/-- the same when every round ends in `yield` -/
def rangeFold {σ : Type} (f : UInt64 → σ → σ) : Nat → UInt64 → σ → σ
  | 0, _, s => s
  | n + 1, i, s => rangeFold f n (i + 1) (f i s)

theorem list_loop {σ : Type} (f : Nat → σ → Id (ForInStep σ)) (g : UInt64 → σ → ForInStep σ) (h : ∀ i s, f i s = g (UInt64.ofNat i) s) :
    ∀ (n a : Nat) (s : σ), (forIn (m := Id) (List.range' a n 1) s f) = rangeLoop g n (UInt64.ofNat a) s
  | 0, _, _ => rfl
  | n + 1, a, s => by
    rw [List.range'_succ, List.forIn_cons, h]
    simp only [rangeLoop]
    have e : UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) := by simp
    cases g (UInt64.ofNat a) s with
    | done b => rfl
    | yield b => rw [e]; exact list_loop f g h n (a + 1) b

theorem range_loop {σ : Type} {r : Std.Legacy.Range} (f : Nat → σ → Id (ForInStep σ)) (g : UInt64 → σ → ForInStep σ)
    (h : ∀ i s, f i s = g (UInt64.ofNat i) s) (n : Nat) (hs : r.step = 1) (hn : r.stop - r.start = n) (s : σ) :
    (forIn (m := Id) r s f) = rangeLoop g n (UInt64.ofNat r.start) s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hs, Std.Legacy.Range.size, hs, show (r.stop - r.start + 1 - 1) / 1 = n by omega]
  exact list_loop f g h n _ s

theorem range_fold {σ : Type} {r : Std.Legacy.Range} (f : Nat → σ → Id (ForInStep σ)) (g : UInt64 → σ → σ)
    (h : ∀ i s, f i s = ForInStep.yield (g (UInt64.ofNat i) s)) (n : Nat) (hs : r.step = 1) (hn : r.stop - r.start = n) (s : σ) :
    (forIn (m := Id) r s f) = rangeFold g n (UInt64.ofNat r.start) s := by
  rw [range_loop f (fun i s => .yield (g i s)) h n hs hn s]
  have : ∀ (n : Nat) (i : UInt64) (s : σ), rangeLoop (fun i s => ForInStep.yield (g i s)) n i s = rangeFold g n i s := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih => intro i s; simp only [rangeLoop, rangeFold]; exact ih _ _
  exact this _ _ _

/-! ### enums: `==` and `=` compare the constructor numbers -/
theorem enum_beq {i j : Nat} (hi : Nat.ble i 18446744073709551615 = true) (hj : Nat.ble j 18446744073709551615 = true) :
    (UInt64.ofNat i == UInt64.ofNat j) = true ↔ (i == j) = true := by
  have hi := Nat.le_of_ble_eq_true hi; have hj := Nat.le_of_ble_eq_true hj
  rw [beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
  · intro h; rw [h]
theorem enum_eq {α : Type} {f : α → Nat} (of : Nat → α) (ho : ∀ a, of (f a) = a) {a b : α} (hi : Nat.ble (f a) 18446744073709551615 = true)
    (hj : Nat.ble (f b) 18446744073709551615 = true) : (UInt64.ofNat (f a) == UInt64.ofNat (f b)) = true ↔ a = b := by
  rw [enum_beq hi hj, beq_iff_eq]
  exact ⟨fun h => by rw [← ho a, ← ho b, h], fun h => by rw [h]⟩

/-! ### a list written out -/
/-- the bytes put one by one -/
def putAll (l : List UInt8) (s : List UInt8) : List UInt8 := match l with
  | [] => s
  | b :: r => putAll r (put s b.toUInt64)
theorem list_lit (l : List UInt8) : l = putAll l [] := by
  have : ∀ (l s : List UInt8), putAll l s = s ++ l := by
    intro l; induction l with
    | nil => intro s; simp [putAll]
    | cons b r ih => intro s; rw [putAll, ih]; simp [put]
  simp [this]

end Trial
