/- NAT-TRIAL: the two final statements (`CodeComputes` is ProofLemmas', `RightOrStops` is new), how a `PEv` proof gives them, and the rules of
the checked `Nat` operations. Only `CodeComputes` and `RightOrStops` have to be read; everything else is checked by the kernel. -/
import Res
import ProofLemmas
import NatDefs
import Nano.Main.CleanStop
import Nano.Expr.NatUse
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace NatTrial

/-- **the right answer or a visible stop**: on every machine, for every compiler with `CompileOutcome` that accepts `src`, every correctly
started run does one of these things:
* it has less work memory than the program needs on this input, and stops cleanly with status -12 and output length 0;
* the program computes a `Nat` of 2^64 or more on this input (`NoBig` fails), and the run stops cleanly with status -75 and output length 0;
* the reference semantics hits the buffer capacity on this input, and the run stops cleanly with status -105 and output length 0;
* `f input` has at most an eighth of the work block's bytes. If it fits the output block, the run ends normally with exactly `f input` there; if not, it stops cleanly with
  status -34 and output length 0, and the output block is as before. -/
def RightOrStops (src : List UInt8) (f : List UInt8 → List UInt8) : Prop :=
  ∀ (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop) (compile : SrcC → Option CompiledA),
    CompileOutcome machine ld compile →
    ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
      ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧
        (ld startState call compiled.code input)) →
      ((call.workLength < memoryNeeded compiled input) ∧ (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
      ((¬ NoBig src input) ∧ (∃ finishState, StopsWith machine bigStatus startState call finishState)) ∨
      ((¬ NoCap src input) ∧ (∃ finishState, StopsWith machine capStatus startState call finishState)) ∨
      (((f input).length ≤ call.workLength / 8) ∧
        (((call.outputLength < (f input).length) ∧ (∃ finishState, StopsWith machine roomStatus startState call finishState)) ∨
          (((f input).length ≤ call.outputLength) ∧ (∃ finishState, EndsWith machine startState call (f input) finishState))))

theorem namesOK {src o} (h : emitXs src = .ok o) : NamesOK (progOf o) := by
  obtain ⟨p, ds, st, dm, -, -, -, hn, -⟩ := emitXs_slice h; exact hn

/-- what `Sem` computes is what the per-program proof says -/
theorem sem_eq {src o} {f : List UInt8 → List UInt8} (he : emitXs src = .ok o)
    (hev : ∀ input, PEv (progOf o) [.l input] mainX (.l (f input))) {p input out} (hin : input.length < 2 ^ 64)
    (hp : pOf src = some p) (hs : Sem κC p input = .ok out) : out = f input := by
  obtain ⟨p', ds, st, dm, hp', hemit, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  cases hp.symm.trans hp'
  have h := hev input hn _ (Cap.eval_emit hemit hnd ⟨hin, Nat.le_refl _⟩ hm hmn hmp hmr hs)
  cases h; rfl

theorem codeComputes {src o} {f : List UInt8 → List UInt8} (hev : ∀ input, PEv (progOf o) [.l input] mainX (.l (f input)))
    (he : emitXs src = .ok o) : Trial.CodeComputes src f := by
  intro machine compile H compiled input s call ⟨hc, hcap, hbig, hst, hmem, hfit⟩
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨p, ds, st, dm, hp, hemit, hnd, -, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  rcases hs : Sem κC p input with e | out
  · cases e
    · exact absurd hs (hcap p hp)
    · exact absurd hs (sem_not_stuck hp κC input)
    · exact absurd ⟨κC, hs⟩ (noBig_of hbig p hp)
  · cases sem_eq he hev hin hp hs
    exact entrySrc H he hc hin hcap (noBig_of hbig) (eval_emit hemit hnd hin hm hmn hmp hmr hs) hst hfit hmem

theorem rightOrStops {src o} {f : List UInt8 → List UInt8} (hev : ∀ input, PEv (progOf o) [.l input] mainX (.l (f input)))
    (he : emitXs src = .ok o) : RightOrStops src f := by
  intro machine ld compile H compiled input s call hr
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hr.2.1.inputSmall (by decide)
  obtain ⟨hroom, hrun⟩ := H src compiled input s call hr
  by_cases hm : call.workLength < memoryNeeded compiled input
  · exact .inl ⟨hm, hroom hm⟩
  obtain ⟨p, -, -, -, hp, -⟩ := emitXs_slice he
  obtain ⟨hbig, hcap, hok⟩ := hrun (Nat.le_of_not_lt hm) p hp
  by_cases hb : BigNat p input
  · exact .inr (.inl ⟨fun hn => hn p hp hb, hbig hb⟩)
  rcases hs : Sem κC p input with e | out
  · cases e
    · exact .inr (.inr (.inl ⟨fun hn => hn p hp hs, hcap hb hs⟩))
    · exact absurd hs (sem_not_stuck hp κC input)
    · exact absurd ⟨κC, hs⟩ hb
  · cases sem_eq he hev hin hp hs; 
    exact .inr (.inr (.inr ⟨(hok _ hs).1, (Nat.lt_or_ge call.outputLength (f input).length).imp (fun q => ⟨q, (hok _ hs).2.2 q⟩) (fun q => ⟨q, (hok _ hs).2.1 q⟩)⟩))

theorem both {src o} {f : List UInt8 → List UInt8} (hev : ∀ input, PEv (progOf o) [.l input] mainX (.l (f input)))
    (he : emitXs src = .ok o) : (Trial.CodeComputes src f) ∧ (RightOrStops src f) := ⟨codeComputes hev he, rightOrStops hev he⟩

/-! ## `Nat` as a word -/
/-- `n` as a value: the word `n`, or, when it does not fit, a value that no word is equal to -/
def eN (n : Nat) : V := if n < 2 ^ 64 then .w (UInt64.ofNat n) else .l []

theorem eN_w {x : UInt64} {n : Nat} (h : x.toNat = n) : V.w x = eN n := by
  subst h; unfold eN; rw [ite_eq_left x.toNat_lt, UInt64.ofNat_toNat]
theorem w_eN {x : UInt64} {n : Nat} (h : V.w x = eN n) : x.toNat = n := by
  unfold eN at h; split at h
  · cases h; exact UInt64.toNat_ofNat_of_lt' (by assumption)
  · cases h
theorem eN_cases (n : Nat) : (∃ x : UInt64, x.toNat = n ∧ eN n = .w x) ∨ (eN n = .l []) := by
  by_cases h : n < 2 ^ 64
  · exact .inl ⟨UInt64.ofNat n, UInt64.toNat_ofNat_of_lt' h, by unfold eN; rw [ite_eq_left h]⟩
  · exact .inr (by unfold eN; rw [ite_eq_right h])

variable {P : Prog} {env : List V}

theorem conv {e : X} {r r' : V} (h : PEv P env e r) (hr : r = r') : PEv P env e r' := hr ▸ h

/-- a test with a known Bool: each arm may use its outcome -/
theorem iteW {ls T c d t e r} {q : Bool} (hc : PEvB P env c q) (h1 : q = true → PEv P env t r) (h2 : q = false → PEv P env e r) :
    PEv P env (apps (.c "ite" ls) [T, c, d, t, e]) r :=
  .ite' (fun hP h => h1 (hc hP _ h).symm) fun hP h => h2 (hc hP _ h).symm

theorem noEv {e : X} (h : ∀ r, PEv P env e r) : NoEv P env e := fun hP r hr => by
  cases (h (.n 0) hP r hr).symm.trans (h (.n 1) hP r hr)

/-! ### a value that is not a word stops every operation -/
theorem bin_l1 {n ls t1 t2 t3 i a b l r} (hn : n ∈ binNames) (ha : PEv P env a (.l l)) : PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) r :=
  .bin' hn (fun hP _ _ _ h _ _ => by cases ha hP _ h) fun hP _ _ _ h _ _ => by cases ha hP _ h
theorem bin_l2 {n ls t1 t2 t3 i a b l r} (hn : n ∈ binNames) (hb : PEv P env b (.l l)) : PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) r :=
  .bin' hn (fun hP _ _ _ _ h _ => by cases hb hP _ h) fun hP _ _ _ _ h _ => by cases hb hP _ h
theorem lt_l1 {ls T I a b l q} (ha : PEv P env a (.l l)) : PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) q :=
  .lt' (fun hP _ _ h _ => by cases ha hP _ h) fun hP _ _ h _ => by cases ha hP _ h
theorem lt_l2 {ls T I a b l q} (hb : PEv P env b (.l l)) : PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) q :=
  .lt' (fun hP _ _ _ h => by cases hb hP _ h) fun hP _ _ _ h => by cases hb hP _ h
theorem eq_l1 {ls ls' B T I a b tr l q} (ha : PEv P env a (.l l)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) q :=
  .eq' (fun hP _ _ h _ => by cases ha hP _ h) fun hP _ _ h _ => by cases ha hP _ h
theorem eq_l2 {ls ls' B T I a b tr l q} (hb : PEv P env b (.l l)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) q :=
  .eq' (fun hP _ _ _ h => by cases hb hP _ h) fun hP _ _ _ h => by cases hb hP _ h
/-- a test that has no outcome -/
theorem ite_no {ls T c d t e r} (h : ∀ q, PEvB P env c q) : PEv P env (apps (.c "ite" ls) [T, c, d, t, e]) r :=
  .ite' (fun hP h' => by cases h false hP _ h') fun hP h' => by cases h true hP _ h'

/-! ### the tests on `Nat` -/
theorem ltN {ls T I a b} {x y : Nat} (ha : PEv P env a (eN x)) (hb : PEv P env b (eN y)) :
    PEvB P env (apps (.c "LT.lt" ls) [T, I, a, b]) (decide (x < y)) := by
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · exact .lt ha hb
    · exact lt_l2 hb
  · exact lt_l1 ha
theorem eqN {ls ls' B T I a b tr} {x y : Nat} (ha : PEv P env a (eN x)) (hb : PEv P env b (eN y)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y) := by
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · have : (u.toNat == w.toNat) = (u == w) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact UInt64.toNat_inj
      rw [this]; exact .eq ha hb
    · exact eq_l2 hb
  · exact eq_l1 ha

/-! ### operations that need no check -/
theorem divN {ls t1 t2 t3 i a b} {x y : Nat} (ha : PEv P env a (eN x)) (hb : PEv P env b (eN y)) :
    PEv P env (apps (.c "HDiv.hDiv" ls) [t1, t2, t3, i, a, b]) (eN (x / y)) := by
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · exact conv (.bin rfl ha hb) (eN_w (UInt64.toNat_div u w))
    · exact bin_l2 (by decide) hb
  · exact bin_l1 (by decide) ha
theorem modN {ls t1 t2 t3 i a b} {x y : Nat} (ha : PEv P env a (eN x)) (hb : PEv P env b (eN y)) :
    PEv P env (apps (.c "HMod.hMod" ls) [t1, t2, t3, i, a, b]) (eN (x % y)) := by
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · exact conv (.bin rfl ha hb) (eN_w (UInt64.toNat_mod u w))
    · exact bin_l2 (by decide) hb
  · exact bin_l1 (by decide) ha
/-- a literal below 2^64 -/
theorem litN {ls k i} (h : k < 2 ^ 64) : PEv P env (apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (eN k) :=
  conv .litU (eN_w (UInt64.toNat_ofNat_of_lt' h))
/-- `x.toNat` is the same word -/
theorem ofU {e : X} {x : UInt64} (h : PEv P env e (.w x)) : PEv P env e (eN x.toNat) := conv h (eN_w rfl)
/-- every value of `e` is a word or a `Nat` -/
def IsW (P : Prog) (env : List V) (e : X) : Prop := NamesOK P → ∀ r, Cap.Ev P env e r → (∃ w, r = .w w) ∨ (∃ k, r = .n k)
theorem isW_bin {n ls t1 t2 t3 i a b} (hn : n ∈ binNames) : IsW P env (apps (.c n ls) [t1, t2, t3, i, a, b]) :=
  fun hP _ hr => by
    rcases bin_inv hP hn hr with ⟨_, _, z, -, -, -, rfl⟩ | ⟨_, _, z, -, -, -, rfl⟩
    · exact .inl ⟨z, rfl⟩
    · exact .inr ⟨z, rfl⟩
/-- `n.toUInt64` where the term can only be a word: the same term. In Lean it is `n % 2^64`; for `n ≥ 2^64` the run has already stopped -/
theorem toU {e : X} {n : Nat} (hw : IsW P env e) (h : PEv P env e (eN n)) : PEv P env e (.w (UInt64.ofNat n)) := by
  intro hP r hr
  rcases hw hP r hr with ⟨w, rfl⟩ | ⟨k, rfl⟩
  rotate_left; · rcases eN_cases n with ⟨x, -, e⟩ | e <;> cases (h hP _ hr).trans e
  rw [← w_eN (h hP _ hr), UInt64.ofNat_toNat]
/-- `n.toUInt64` in general: `n + 0`, which has a value only for a word -/
theorem toU0 {ls t1 t2 t3 i} {e z : X} {n : Nat} (h : PEv P env e (eN n)) (hz : PEv P env z (.w 0)) :
    PEv P env (apps (.c "HAdd.hAdd" ls) [t1, t2, t3, i, e, z]) (.w (UInt64.ofNat n)) :=
  .bin' (by decide) (fun hP x y w ha hb hw => by
    cases hz hP _ hb; cases hw
    rw [← w_eN (h hP _ ha), UInt64.ofNat_toNat]; simp) fun hP _ _ _ _ hb _ => by cases hz hP _ hb

/-! ## the overflow stop and the checked operations: Helpers.nano, as nano's front end reads it -/
-- lake does not see a change of Helpers.nano: change this number too (here and in ../trialexport/ProofGen.lean). A mismatch makes the kernel refuse `haslib`. v2
nano_defs Lib "Helpers.nano"

theorem push_no (hl : P.lookup "nano_push" = some Lib.X_nano_push) : ∀ (k : Nat) (l : List UInt64) (env : List V) (as : List X) (r : V),
    PEvL P env as [.n k, .b l] → κC < k + l.length → l.length ≤ κC → PEv P env (apps (.c "nano_push" []) as) r
  | 0, l, _, _, _, _, h1, h2 => absurd h1 (by omega)
  | k + 1, l, env, as, r, hs, h1, h2 => by
    refine .call hs hl rfl (.natS (.bv rfl) ?_)
    show PEv P [.n k, .b l, .n (k + 1)] (apps (.c "nano_push" []) [.bv 0, apps (.c "bpush" []) [.bv 1, _]]) r
    refine .call' hl fun hP vs b z hs' hst hb => ?_
    -- the step's arguments: `n` and `bpush b 0`, which has a value only below the capacity
    cases hs' with | cons h3 h4 => cases h4 with | cons h5 h6 => cases h6 with | nil =>
    cases PEv.bv (P := P) (i := 0) rfl hP _ h3
    by_cases hlt : l.length < κC
    · cases PEv.prim (n := "bpush") (vs := [.b l, .w 0]) (.cons (.bv rfl) (.cons .litU .nil)) rfl hP _ h5
      exact push_no hl k (l ++ [0]) [.b (l ++ [0]), .n k] [.bv 1, .bv 0] r (.cons (.bv rfl) (.cons (.bv rfl) .nil))
        (by simp; omega) (by simp; omega) hP z (.call (.cons (.bv rfl) (.cons (.bv rfl) .nil)) hl hst hb)
    · exact absurd h5 fun h5 => by
        have := PEv.prim' (P := P) (r := .n 0) (n := "bpush") (by decide) (fun hP vs z hs _ hc => by
          cases PEvL.cons (.bv rfl) (.cons .litU .nil) hP _ hs
          exact absurd (hc.push_lt rfl) hlt) hP _ h5
        have h7 := PEv.prim (n := "bpush") (vs := [.b l, .w 0]) (.cons (.bv rfl) (.cons .litU .nil)) rfl hP _ h5
        rw [this] at h7; cases h7

/-- the stop has no value: anything may be said of it -/
theorem trap {as : List X} {a : V} {r : V} (hl : P.lookup "nano_push" = some Lib.X_nano_push) (ht : P.lookup "nano_trap" = some Lib.X_nano_trap)
    (hs : PEvL P env as [a]) : PEv P env (apps (.c "nano_trap" []) as) r := by
  refine .call hs ht rfl (.prim' (n := "bsize") (as := [_]) (by decide) fun hP vs z hs' _ _ => ?_)
  cases hs' with | cons h _ =>
  have h (r : V) : _ = r := push_no hl 268435457 [] [a] _ r (.cons .litN (.cons (.prim .nil rfl) .nil)) (by decide) (by decide) hP _ h
  cases (h (.n 0)).symm.trans (h (.n 1))

/-- the program has the checked operations -/
structure HasLib (P : Prog) : Prop where
  push : P.lookup "nano_push" = some Lib.X_nano_push
  trap : P.lookup "nano_trap" = some Lib.X_nano_trap

theorem nadd (H : HasLib P) (hl : P.lookup "nano_nadd" = some Lib.X_nano_nadd) {as : List X} {x y : Nat} (hs : PEvL P env as [eN x, eN y]) :
    PEv P env (apps (.c "nano_nadd" []) as) (eN (x + y)) := by
  refine .call hs hl rfl ?_
  show PEv P [eN y, eN x] _ _
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
    · refine .lt (.bin rfl (.bv rfl) (.bv rfl)) (iteW (.lt (.bv rfl) (.bv rfl)) (fun _ => trap H.push H.trap (.cons (.bv rfl) .nil)) fun hq => .bv ?_)
      refine congrArg some (eN_w ?_)
      have hq := of_decide_eq_false hq
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hq
      rw [UInt64.toNat_add]
      have := u.toNat_lt; have := w.toNat_lt
      omega
    · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l2 (l := []) (by decide) (.bv rfl)))
  · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l1 (l := []) (by decide) (.bv rfl)))

theorem mul_small {u w : UInt64} (h : u ||| w < 4294967296) : u.toNat * w.toNat < 2 ^ 64 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_or] at h
  have h1 : u.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or h
  have h2 : w.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or h
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' h1 h2) (by decide)
theorem mul_back {u w : UInt64} (h0 : ¬ u = 0) (h : u * w / u = w) : (u * w).toNat = u.toNat * w.toNat := by
  have h0 : 0 < u.toNat := Nat.pos_of_ne_zero fun h => h0 (UInt64.toNat_inj.1 h)
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_div] at h
  have hle : (u * w).toNat ≤ u.toNat * w.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  refine Nat.le_antisymm hle ?_
  have := Nat.div_mul_le_self (u * w).toNat u.toNat
  rw [h, Nat.mul_comm] at this; exact this

theorem nmul (H : HasLib P) (hl : P.lookup "nano_nmul" = some Lib.X_nano_nmul) {as : List X} {x y : Nat} (hs : PEvL P env as [eN x, eN y]) :
    PEv P env (apps (.c "nano_nmul" []) as) (eN (x * y)) := by
  refine .call hs hl rfl ?_
  show PEv P [eN y, eN x] _ _
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
    · refine iteW (.lt (.bin rfl (.bv rfl) (.bv rfl)) .litU) (fun hq => conv (.bin rfl (.bv rfl) (.bv rfl)) (eN_w ?_)) fun _ =>
        iteW (.eq (.bv rfl) .litU) (fun hq => conv .litU (eN_w ?_)) fun hq =>
        .lt (.bin rfl (.bv rfl) (.bv rfl)) (iteW (.eq (.bin rfl (.bv rfl) (.bv rfl)) (.bv rfl)) (fun hq' => .bv (congrArg some (eN_w ?_)))
          fun _ => trap H.push H.trap (.cons (.bv rfl) .nil))
      · rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (mul_small (of_decide_eq_true hq))
      · rw [eq_of_beq hq]; simp
      · exact mul_back (fun h => by subst h; exact absurd hq (by decide)) (eq_of_beq hq')
    · exact ite_no fun _ => lt_l1 (l := []) (bin_l2 (l := []) (by decide) (.bv rfl))
  · exact ite_no fun _ => lt_l1 (l := []) (bin_l1 (l := []) (by decide) (.bv rfl))

/-- `Nat.succ x`, stated apart: the kernel would otherwise evaluate `x` to compare it with `x + 1` -/
theorem nsucc (H : HasLib P) (hl : P.lookup "nano_nadd" = some Lib.X_nano_nadd) {as : List X} {x y : Nat} (hy : y = 1) (hs : PEvL P env as [eN x, eN y]) :
    PEv P env (apps (.c "nano_nadd" []) as) (eN (Nat.succ x)) := by subst hy; exact nadd H hl hs

theorem nsub (hl : P.lookup "nano_nsub" = some Lib.X_nano_nsub) {as : List X} {x y : Nat} (hs : PEvL P env as [eN x, eN y]) :
    PEv P env (apps (.c "nano_nsub" []) as) (eN (x - y)) := by
  refine .call hs hl rfl ?_
  show PEv P [eN y, eN x] _ _
  rcases eN_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · rcases eN_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
    · refine iteW (.lt (.bv rfl) (.bv rfl)) (fun hq => conv .litU (eN_w ?_)) fun hq => conv (.bin rfl (.bv rfl) (.bv rfl)) (eN_w ?_)
      · have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true hq); simp; omega
      · exact UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.1 (of_decide_eq_false hq))
    · exact ite_no fun _ => lt_l2 (l := []) (.bv rfl)
  · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)

/-- the predecessor of a number that is not 0 -/
theorem pred' {ls t1 t2 t3 i a o} {k : Nat} (ha : PEv P env a (eN (k + 1))) (ho : PEv P env o (.w 1)) :
    PEv P env (apps (.c "HSub.hSub" ls) [t1, t2, t3, i, a, o]) (eN k) := by
  rcases eN_cases (k + 1) with ⟨u, hu, h⟩ | h <;> rw [h] at ha
  · refine conv (.bin rfl ha ho) (eN_w ?_)
    have : (1 : UInt64) ≤ u := by rw [UInt64.le_iff_toNat_le, hu]; simp
    rw [UInt64.toNat_sub_of_le _ _ this, hu]; rfl
  · exact bin_l1 (by decide) ha

theorem pred {ls t1 t2 t3 i a ls' j} {k : Nat} (ha : PEv P env a (eN (k + 1))) :
    PEv P env (apps (.c "HSub.hSub" ls) [t1, t2, t3, i, a, apps (.c "OfNat.ofNat" ls') [.c "UInt64" [], .nat 1, j]]) (eN k) := pred' ha .litU

/-- `len x` is `x.length`: the input is shorter than 2^64 -/
theorem lenN {a} {x : List UInt8} (ha : PEv P env a (.l x)) : PEv P env (apps (.c "len" []) [a]) (eN x.length) :=
  .prim' (by decide) fun hP vs z hs hz hc => by
    cases PEvL.cons ha .nil hP _ hs; cases hz
    exact eN_w (UInt64.toNat_ofNat_of_lt' (hc.len_lt rfl))

/-! ## what the tool's proofs are made of (names and argument order as in ProofLemmas) -/
theorem ev_if {α : Type} (f : α → V) {c : Prop} [d : Decidable c] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : PEvB P env C q) (hq : q = true ↔ c) (h1 : PEv P env t (f a)) (h2 : PEv P env e (f b)) :
    PEv P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e) (f (@ite α c d a b)) :=
  iteW hb (fun h => by rw [ite_eq_left (hq.1 h)]; exact h1)
    fun h => by rw [ite_eq_right (fun hc => by rw [hq.2 hc] at h; cases h)]; exact h2
/-- the test is the negation of `c`: the arms are swapped -/
theorem ev_ifn {α : Type} (f : α → V) {c : Prop} [d : Decidable c] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : PEvB P env C q) (hq : q = true ↔ ¬ c) (h1 : PEv P env t (f b)) (h2 : PEv P env e (f a)) :
    PEv P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e) (f (@ite α c d a b)) :=
  iteW hb (fun h => by rw [ite_eq_right (hq.1 h)]; exact h1)
    fun h => by rw [ite_eq_left (Classical.not_not.1 fun hc => by rw [hq.2 hc] at h; cases h)]; exact h2
/-- a call of an identity function of the text -/
theorem ev_typed (n : String) (T x : X) (v : V) (B : X) (h : P.lookup n = some B) (hB : B = .lam T (.bv 0)) (p : PEv P env x v) :
    PEv P env (.app (.c n []) x) v := .call (as := [x]) (vs := [v]) (.cons p .nil) (hB ▸ h) rfl (.bv rfl)
/-- the same for a helper written `let b := a; b` -/
theorem ev_typedL (n : String) (T x : X) (v : V) (B : X) (h : P.lookup n = some B) (hB : B = .lam T (.lt true T (.bv 0) (.bv 0))) (p : PEv P env x v) :
    PEv P env (.app (.c n []) x) v := .call (as := [x]) (vs := [v]) (.cons p .nil) (hB ▸ h) rfl (.lt (.bv rfl) (.bv rfl))

/-- `match` on a literal, as Lean compiles it -/
theorem ev_lit {A α : Type} (f : α → V) {s k : A} [d : Decidable (s = k)] {a b : α} {q : Bool} {l : List Nat} {T C D t e : X}
    (hb : PEvB P env C q) (hq : q = true ↔ s = k) (h1 : PEv P env t (f a)) (h2 : PEv P env e (f b)) :
    PEv P env (.app (.app (.app (.app (.app (.c "ite" l) T) C) D) t) e)
      (f (@dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b))) := by
  have : @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) a) (fun _ => b) = if s = k then a else b := by
    by_cases h : s = k
    · subst h; simp
    · simp [h]
  rw [this]; exact ev_if f hb hq h1 h2

def z0 : X := apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat 0, .app (.c "UInt64.instOfNat" []) (.nat 0)]
/-- `match n with | 0 => .. | k + 1 => ..` on a number `n` (variable `i`): a test for 0, and `k` = `n - 1` -/
theorem ev_natCase {α : Type} (f : α → V) (F : Nat → α) {n i : Nat} {D t x s : X} {T o : X} (hi : env[i]? = some (eN n)) (ho : PEv P env o (.w 1))
    (h1 : PEv P env x (f (F 0))) (h2 : ∀ k, PEv P (eN k :: env) s (f (F (k + 1)))) :
    PEv P env (apps (.c "ite" [1]) [T, apps (.c "Eq" [1]) [.c "Bool" [], apps (.c "BEq.beq" [0]) [U, beqInstU, .bv i, z0], .c "Bool.true" []], D, x,
      .lt true t (binX 2 (.bv i) o) s]) (f (F n)) := by
  refine iteW (eqN (x := n) (y := 0) (.bv hi) (litN (by decide))) (fun hq => ?_) fun hq => ?_
  · cases eq_of_beq hq; exact h1
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ne_of_beq_false hq; omega⟩
    exact .lt (pred' (.bv hi) ho) (h2 k)

/-- the arm of a loop's counter at 0: the stop -/
theorem stopArm (H : HasLib P) {nd t b r} : PEv P env (.lt nd t (apps (.c "nano_trap" []) [z0]) b) r :=
  NoEv.any (NoEv.lt (noEv fun _ => trap H.push H.trap (.cons (v := .w 0) .litU .nil)))

theorem toU_op {n : String} {ls t1 t2 t3 i a b} {k : Nat} (hn : binNames.contains n = true) (h : PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (eN k)) :
    PEv P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.w (UInt64.ofNat k)) := toU (isW_bin (by simpa using hn)) h
theorem toU_add0 {e z : X} {n : Nat} (h : PEv P env e (eN n)) (hz : PEv P env z (.w 0)) : PEv P env (binX 1 e z) (.w (UInt64.ofNat n)) := toU0 h hz

theorem ofNat8 (n : Nat) : UInt8.ofNat n = (UInt64.ofNat n).toUInt8 := by apply UInt8.toNat_inj.1; simp
theorem ofNat16 (n : Nat) : UInt16.ofNat n = (UInt64.ofNat n).toUInt16 := by apply UInt16.toNat_inj.1; simp
theorem ofNat32 (n : Nat) : UInt32.ofNat n = (UInt64.ofNat n).toUInt32 := by apply UInt32.toNat_inj.1; simp

end NatTrial
