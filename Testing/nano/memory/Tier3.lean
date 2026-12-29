/- Testing/nano/memory/Tier3: the statements of tier 3 of Testing/notes/MEMORY_TIERS.md, checked by Lean.  A design only: nano has none of it.
Part 1: a direct access, with a proof about the VALUE (in bounds, equal lengths, fits the capacity).
Part 2: a routine written by hand, with a proof about the ROUTINE (what it computes, what it may write).
Part 2 follows kim-em/asm_extern (Lean FRO, Apache-2.0), read at commit af9b63b6a51ffe6e750cd2563cb1577ae729a13f; no code is copied. -/
import Nano.SelfHost.Bridge.MainBridgeProg
import Nano.Run.EVSDefs
set_option linter.unusedVariables false
namespace Tier3
open NanoMain Templates

/-! ## 1. a proof about the value -/

/-- `bget` with a proof that the index is in bounds.  Lean checks `h` where it is called; nano drops it -/
def bgetD (b : Buf) (i : UInt64) (h : i.toNat < b.length) : UInt64 := b[i.toNat]

theorem bgetD_eq (b : Buf) (i : UInt64) (h : i.toNat < b.length) : bgetD b i h = bget b i := by
  simp [bgetD, bget, h]

/-- the machine side: the load alone, without the comparison (`Templates.bgetF` has it) -/
def bgetDF (hb : Nat) (a i : UInt64) (H : Hp) : Option (UInt64 × Hp) :=
  (hread hb H (a.toNat + 16 + 8 * i.toNat)).map fun x => (x, H)

/-- in bounds, the load alone gives Lean's value -/
theorem bgetD_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (hB : BufAt hb κ H a l) (i : UInt64) (h : i.toNat < l.length) :
    bgetDF hb a i H = some (bgetD l i h, H) := by
  obtain ⟨h1, -, h3, -, h5, -, -, -, h9⟩ := hB
  have e := hread_of (hb := hb) (H := H) (by omega) (by omega) (h9 _ h)
  simp [bgetDF, bgetD, e]

/-- `bpush` with a proof that the list is not full -/
def bpushD (κ : Nat) (b : Buf) (x : UInt64) (h : b.length < κ) : Buf := bpush b x

/-- the machine side: no comparison with the capacity -/
def bpushDF (hb : Nat) (a x : UInt64) (H : Hp) : Option (UInt64 × Hp) :=
  (hread hb H a.toNat).map fun n => (a, ⟨H.top, fun c => if c = a.toNat then some (n + 1) else if c = a.toNat + 16 + 8 * n.toNat then some x else H.m c⟩)

theorem bpushD_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (hB : BufAt hb κ H a l) (x : UInt64) (h : l.length < κ) :
    ∃ H', bpushDF hb a x H = some (a, H') ∧ BufAt hb κ H' a (bpushD κ l x h) ∧ ∀ c, ¬ InBuf κ a c → H'.m c = H.m c := by
  obtain ⟨H', e, hB', -, hm⟩ := bpush_at hB h x 0
  refine ⟨H', ?_, hB', hm⟩
  have hi := bufInfo_at hB
  obtain ⟨h1, -, h3, h4, h5, h6, h7, -, -⟩ := hB
  simp only [bpushF, hi, Option.bind_some, toNat_ofNat_lt (show κ < 2 ^ 64 by omega)] at e
  rw [ite_eq_left ⟨by rw [toNat_ofNat_lt (by omega)]; exact h, by rw [toNat_ofNat_lt (by omega)]; omega⟩] at e
  simpa [bpushDF, hread_of h1 (by omega) h7] using e

/-- what a test with `bsize` proves -/
theorem lt_of_bsize {b : Buf} {i : UInt64} (h : i < bsize b) : i.toNat < b.length :=
  Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.1 h) (by simp [bsize]; exact Nat.mod_le _ _)

/-- a worked program: two lists of equal length, one test per step instead of three -/
def dot : Nat → (a b : Buf) → a.length = b.length → UInt64 → UInt64 → UInt64
  | 0, a, b, e, i, s => s
  | n + 1, a, b, e, i, s =>
    if h : i < bsize a then dot n a b e (i + 1) (s + bgetD a i (lt_of_bsize h) * bgetD b i (e ▸ lt_of_bsize h)) else s

/-- the same program with today's guarded reads -/
def dotG : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, a, b, i, s => s
  | n + 1, a, b, i, s => if i < bsize a then dotG n a b (i + 1) (s + bget a i * bget b i) else s

theorem dot_eq : ∀ (n : Nat) (a b : Buf) (e : a.length = b.length) (i s : UInt64), dot n a b e i s = dotG n a b i s
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, b, e, i, s => by
    simp only [dot, dotG, bgetD_eq]
    split
    · exact dot_eq n a b e _ _
    · rfl

/-- how it enters the final theorem: a third reason to stop, beside `cap`.  `rd` is the meaning of a direct read in `Sem` -/
inductive StopD | cap | bounds | stuck
def rdD (l : List UInt64) (i : UInt64) : Except StopD UInt64 := if h : i.toNat < l.length then .ok l[i.toNat] else .error .bounds
/-- the premise for a program `src` with meaning `sem`, of the same form as `ExprSpec.NoCap` -/
def InBounds (sem : List UInt8 → List UInt8 → Except StopD (List UInt8)) (src input : List UInt8) : Prop := sem src input ≠ .error .bounds

theorem rdD_ok (l : List UInt64) (i : UInt64) (h : i.toNat < l.length) : rdD l i = .ok (bgetD l i h) := by simp [rdD, h, bgetD]

/-! ## 2. a proof about the routine -/

/-- what must be proved about a routine.  `f`: the plain Lean definition, on nano's values.  `P`: the kinds of the arguments (0 a word, 1 a list
given to the routine, 2 a list lent to it), `R`: the kinds of the results.  `run`: what the routine does to memory.  `C` from word `k` on: its code.
* `value`: `run` gives `f`'s value; a list it returns is new or one it was given; every block that it was not given is as before.
* `code`: the machine code does what `run` says, in nano's calling convention, inside its stack.
Both fields are the contracts that nano's proof uses today for every def that nano compiles, so a call of the routine needs no new proof. -/
structure ByHand (Pk : List Kd) (P R : List Nat) (f : List W → Except Stop (List W))
    (run : Nat → List UInt64 → Nat → Hp → Option (List UInt64 × Hp)) (KL : SimW.LayW) (C : List CallProbe.J) (k : Nat)
    (IG : CallProbe.St → Prop) (E0 : Nat) : Prop where
  value : ∀ hb κ, DefR hb κ Pk P R f (run hb)
  code : ∀ hb, DefXS KL C k P.length R.length IG hb E0 (run hb)

/-- the worked example: exchange the first two numbers of a list, in place.  The plain definition -/
def swap01 : Buf → Buf
  | x :: y :: r => y :: x :: r
  | b => b
/-- the routine: one test, two loads, two stores -/
def swapRun (hb : Nat) : List UInt64 → Nat → Hp → Option (List UInt64 × Hp)
  | [a], _, H => (hread hb H a.toNat).bind fun n =>
    if n.toNat < 2 then some ([a], H) else
    (hread hb H (a.toNat + 16)).bind fun x => (hread hb H (a.toNat + 16 + 8)).bind fun y =>
    some ([a], ⟨H.top, fun c => if c = a.toNat + 16 then some y else if c = a.toNat + 16 + 8 then some x else H.m c⟩)
  | _, _, _ => none

/-- the memory after `swapRun` holds `swap01 l`, and nothing outside the list's block has changed -/
theorem swap_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (hB : BufAt hb κ H a l) (sp : Nat) :
    ∃ H', swapRun hb [a] sp H = some ([a], H') ∧ BufAt hb κ H' a (swap01 l) ∧ H'.top = H.top ∧ ∀ c, ¬ InBuf κ a c → H'.m c = H.m c := by
  have hB' := hB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hB
  have k : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  have hn := hread_of h1 (by omega) h7
  match l, hB', h5, h7, h9, k, hn with
  | [], hB', _, _, _, k, hn => exact ⟨H, by simp [swapRun, hn], hB', rfl, fun _ _ => rfl⟩
  | [x], hB', _, _, _, k, hn => exact ⟨H, by simp [swapRun, hn], hB', rfl, fun _ _ => rfl⟩
  | x :: y :: r, _, h5, h7, h9, k, hn =>
    simp only [List.length_cons] at h5
    have hx := h9 0 (by simp)
    have hy := h9 1 (by simp)
    have rx := hread_of (hb := hb) (H := H) (by omega) (by omega) hx
    have ry := hread_of (hb := hb) (H := H) (by omega) (by omega) hy
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, List.getElem_cons_zero, List.getElem_cons_succ] at rx ry
    refine ⟨⟨H.top, fun c => if c = a.toNat + 16 then some y else if c = a.toNat + 16 + 8 then some x else H.m c⟩, ?_, ⟨h1, h2, h3, h4, by simpa [swap01] using h5, h6, ?_, ?_, ?_⟩, rfl, ?_⟩
    · simp only [swapRun, hn, Option.bind_some, k]
      rw [ite_eq_right (by simp), rx]; simp only [Option.bind_some]; rw [ry]; rfl
    · simpa [swap01, show a.toNat ≠ a.toNat + 16 + 8 by omega] using h7
    · simpa [swap01] using h8
    · intro i hi
      match i, hi with
      | 0, _ => simp [swap01]
      | 1, _ => simp [swap01]
      | i + 2, hi =>
        have := h9 (i + 2) (by simpa [swap01] using hi)
        simp only [List.getElem_cons_succ] at this
        simpa [swap01, show a.toNat + 16 + 8 * (i + 2) ≠ a.toNat + 16 by omega, show 8 * (i + 2) ≠ 8 by omega] using this
    · intro c hc; simp only [InBuf] at hc
      dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the first half of `ByHand` for the example: it computes `swap01` and writes only the block it was given -/
theorem swap_value (hb κ : Nat) : DefR hb κ [.b] [1] [1]
    (fun as => match as with | [.b l] => .ok [.b (swap01 l)] | _ => .error .stuck) (swapRun hb) := by
  intro σ args ws sp H rs H' hA h8 hhb hk ⟨la, lw, hv, _, _⟩ hs
  match args, ws, la, lw with
  | [.w x], [a], _, _ => simp [kOf, W.k] at hk
  | [.b l], [a], _, _ =>
    have ha : σ a.toNat = some l := hv 0 _ _ rfl rfl
    have hB := (hA.1 _ _ ha).2
    rw [show UInt64.ofNat a.toNat = a by simp] at hB
    obtain ⟨H1, e, hB1, ht, hm⟩ := swap_at hB sp
    rw [e] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    have ea : UInt64.ofNat a.toNat = a := by simp
    refine ⟨upd σ a.toNat (swap01 l), [.b (swap01 l)], rfl, aheap_update hA ha (by rw [ea]; exact hB1) ht (by rw [ea]; exact hm),
      by omega, by omega, rfl, rfl, ?_, ?_, ?_, grow_upd _ _ _⟩
    · intro j e x u hj hx hu
      match j with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hu; subst hj hx hu
        exact ⟨by simp [VR, upd], by simp, fun _ _ _ => .inr ⟨0, l, rfl, rfl, rfl⟩⟩
      | j + 1 => simp at hj
    · intro j j' l1 l2 u u' hne hj hj'
      match j, j' with
      | 0, 0 => exact absurd rfl hne
      | 0, j' + 1 => simp at hj'
      | j + 1, _ => simp at hj
    · intro c _ hn
      have : a.toNat ≠ c := hn 0 l a rfl rfl rfl
      simp [upd, Ne.symm this]

#print axioms swap_value
#print axioms bpushD_at
end Tier3
