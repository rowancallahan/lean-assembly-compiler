/- Nano/SelfHost/Bridge/MainBridge: the Sem ⇐ sv bridge, layers 1–3: heap representation, the ghost abstract heap, frame invariants under the ownership walk.
(one file for the former MainBridge, MainBridge2, MainBridge3; each part keeps its header, marked [name].) -/
import Nano.SelfHost.Bridge.MainTy
import Nano.Run.NdSem
import Nano.Ownership.OwnSpec

/- [MainBridge] the Sem ⇐ sv bridge, layer 1 — the heap representation of `Sem`'s buffers in E's heap
image (`Templates.Hp`, Nano/Run/HeapEV.lean) and the per-prim agreement of E's machine-level prims with `Sem`'s.
`BufAt hb κ H a l`: at address `a` a buffer [len][cap = κ][κ words] whose first |l| words are `l`. -/
namespace NanoMain
open Templates

def BufAt (hb κ : Nat) (H : Hp) (a : UInt64) (l : List UInt64) : Prop :=
  hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 16 + 8 * κ ≤ H.top ∧ a.toNat + 16 + 8 * κ < 2 ^ 62 ∧ l.length ≤ κ ∧
  κ < 2 ^ 40 ∧ H.m a.toNat = some (UInt64.ofNat l.length) ∧ H.m (a.toNat + 8) = some (UInt64.ofNat κ) ∧
  ∀ i (h : i < l.length), H.m (a.toNat + 16 + 8 * i) = some l[i]

theorem hread_of {hb : Nat} {H : Hp} {a : Nat} {v : UInt64} (h1 : hb ≤ a) (h2 : a < H.top) (h : H.m a = some v) :
    hread hb H a = some v := by simp [hread, h1, h2, h]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem bufInfo_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) :
    bufInfo hb H a = some (UInt64.ofNat l.length, UInt64.ofNat κ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  have e1 : hread hb H a.toNat = some (UInt64.ofNat l.length) := hread_of h1 (by omega) h7
  have e2 : hread hb H (a.toNat + 8) = some (UInt64.ofNat κ) := hread_of (by omega) (by omega) h8
  have k1 : (UInt64.ofNat κ).toNat = κ := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bufInfo, h1, h2, and_self, ite_true, e1, e2, Option.bind_some, k1, k2]
  rw [ite_eq_left ⟨h5, h3⟩]

/-- BSIZE -/
theorem bsize_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) (sp : Nat) :
    bsizeF hb a sp H = some (UInt64.ofNat l.length, H) := by
  obtain ⟨h1, -, h3, -, h5, -, h7, -⟩ := h
  simp [bsizeF, hread_of h1 (by omega) h7]

/-- BGET (out of range ⇒ 0, like `List.getD`) -/
theorem bget_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) (i : UInt64) (sp : Nat) :
    bgetF hb a i sp H = some (l.getD i.toNat 0, H) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, -, h9⟩ := h
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bgetF, hread_of h1 (by omega) h7, Option.bind_some, k2]
  by_cases hi : i.toNat < l.length
  · rw [ite_eq_left hi, ite_eq_left (by omega), hread_of (by omega) (by omega) (h9 _ hi)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [ite_eq_right hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i.toNat)]

/-- the cells of a buffer region -/
def InBuf (κ : Nat) (a : UInt64) (x : Nat) : Prop := a.toNat ≤ x ∧ x < a.toNat + 16 + 8 * κ

/-- BPUSH / PUT below capacity: the same address now holds `l ++ [v]`; only the buffer's own cells change -/
theorem bpush_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) (hl : l.length < κ)
    (v : UInt64) (sp : Nat) : ∃ H', bpushF hb a v sp H = some (a, H') ∧ BufAt hb κ H' a (l ++ [v]) ∧ H'.top = H.top ∧
      ∀ x, ¬ InBuf κ a x → H'.m x = H.m x := by
  have hi := bufInfo_at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have k1 : (UInt64.ofNat κ).toNat = κ := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bpushF, hi, Option.bind_some, k1, k2]
  rw [ite_eq_left ⟨hl, by omega⟩]
  refine ⟨_, rfl, ⟨h1, h2, h3, h4, by simp; omega, h6, ?_, ?_, ?_⟩, rfl, ?_⟩
  · simp only [ite_true, List.length_append, List.length_singleton]
    congr 1; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, k2, toNat_ofNat_lt (by omega)]
    simp; omega
  · simp only [show a.toNat + 8 ≠ a.toNat by omega, ite_false, show a.toNat + 8 ≠ a.toNat + 16 + 8 * l.length by omega, h8]
  · intro i hi
    simp only [show a.toNat + 16 + 8 * i ≠ a.toNat by omega, ite_false]
    by_cases e : i = l.length
    · subst e; simp
    · have hi' : i < l.length := by simp at hi; omega
      rw [ite_eq_right (by omega), h9 i hi', List.getElem_append_left hi']
  · intro x hx; simp only [InBuf] at hx
    dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- BSET: in range ⇒ `l.set i v` at the same address, else unchanged (like `List.set`) -/
theorem bset_at {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) (i v : UInt64) (sp : Nat) :
    ∃ H', bsetF hb a i v sp H = some (a, H') ∧ BufAt hb κ H' a (l.set i.toNat v) ∧ H'.top = H.top ∧
      ∀ x, ¬ InBuf κ a x → H'.m x = H.m x := by
  have hi := bufInfo_at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bsetF, hi, Option.bind_some, k2]
  by_cases hil : i.toNat < l.length
  · rw [ite_eq_left hil, ite_eq_left (by omega)]
    refine ⟨_, rfl, ⟨h1, h2, h3, h4, by simp; omega, h6, ?_, ?_, ?_⟩, rfl, ?_⟩
    · dsimp only; rw [ite_eq_right (by omega)]; simpa using h7
    · dsimp only; rw [ite_eq_right (by omega)]; exact h8
    · intro j hj
      simp only [List.length_set] at hj
      by_cases e : j = i.toNat
      · subst e; simp
      · dsimp only; rw [ite_eq_right (by omega), h9 j hj, List.getElem_set_ne (by omega)]
    · intro x hx; simp only [InBuf] at hx; dsimp only; rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hil]
    refine ⟨H, rfl, ?_, rfl, fun _ _ => rfl⟩
    rw [List.set_eq_of_length_le (by omega)]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- BNEW: a fresh empty buffer at the old heap top; older cells unchanged -/
theorem bnew_at {hb κ : Nat} {H H' : Hp} {a : UInt64} {env : Env} {sp : Nat} (hh : hb ≤ H.top) (h8 : H.top % 8 = 0)
    (h : bnewS κ env sp H = some (a, H')) :
    BufAt hb κ H' a [] ∧ H.top + 16 + 8 * κ = H'.top ∧ a.toNat = H.top ∧ ∀ x, x < H.top → H'.m x = H.m x := by
  unfold bnewS at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have ht : (UInt64.ofNat H.top).toNat = H.top := toNat_ofNat_lt (by omega)
    refine ⟨⟨by omega, by omega, by dsimp only; omega, by omega, by simp, hc.2.2, ?_, ?_, by simp⟩, by dsimp only; omega, ht, ?_⟩
    · simp [ht]
    · simp [ht]
    · intro x hx; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx]
  · simp at h

/-- the input as E sees it: length word and bytes as words -/
def inpW (inp : List UInt8) : Nat → UInt64 := fun k => (inp.getD k 0).toUInt64

/-- RD agrees with `Sem`'s `rd` (index past the end ⇒ 0) -/
theorem rd_agree (inp : List UInt8) (hl : inp.length < 2 ^ 64) (i : UInt64) (sp : Nat) (H : Hp) :
    rdF1 (UInt64.ofNat inp.length) (inpW inp) i sp H = some ((inp.getD i.toNat 0).toUInt64, H) := by
  simp only [rdF1, toNat_ofNat_lt hl, inpW]
  split
  · rfl
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : inp.length ≤ i.toNat)]

/- [MainBridge2] the Sem ⇐ sv bridge, layer 2 — a ghost ABSTRACT HEAP σ (block address ↦ the
buffer's list) represented in E's heap image, the value relation, and how BNEW / BPUSH / BSET change σ. -/
abbrev AH := Nat → Option (List UInt64)

/-- σ's blocks are buffers in `H`, pairwise disjoint -/
def AHeap (hb κ : Nat) (H : Hp) (σ : AH) : Prop :=
  (∀ a l, σ a = some l → a < 2 ^ 64 ∧ BufAt hb κ H (UInt64.ofNat a) l) ∧
  (∀ a b, a ≠ b → (σ a).isSome → (σ b).isSome → a + 16 + 8 * κ ≤ b ∨ b + 16 + 8 * κ ≤ a)

/-- a `Sem` value word and E's machine word -/
def VR (σ : AH) : W → UInt64 → Prop
  | .w x, u => u = x
  | .b l, u => σ u.toNat = some l

def upd (σ : AH) (a : Nat) (l : List UInt64) : AH := fun x => if x = a then some l else σ x

theorem bufAt_frame {hb κ : Nat} {H H' : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l)
    (ht : H.top ≤ H'.top) (hm : ∀ x, InBuf κ a x → H'.m x = H.m x) : BufAt hb κ H' a l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, Nat.le_trans h3 ht, h4, h5, h6, ?_, ?_, fun i hi => ?_⟩
  · rw [hm _ ⟨Nat.le_refl _, by omega⟩]; exact h7
  · rw [hm _ ⟨by omega, by omega⟩]; exact h8
  · have : i < κ := by omega
    rw [hm _ ⟨by omega, by omega⟩]; exact h9 i hi

/-- BPUSH / BSET on a σ-block: σ updated at that block only -/
theorem aheap_update {hb κ : Nat} {H H' : Hp} {σ : AH} {a : Nat} {l l' : List UInt64} (hA : AHeap hb κ H σ)
    (ha : σ a = some l) (hB : BufAt hb κ H' (UInt64.ofNat a) l') (ht : H'.top = H.top)
    (hm : ∀ x, ¬ InBuf κ (UInt64.ofNat a) x → H'.m x = H.m x) : AHeap hb κ H' (upd σ a l') := by
  obtain ⟨hA1, hA2⟩ := hA
  have hal := (hA1 a l ha).1
  have hta : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt hal
  refine ⟨fun b lb hb' => ?_, fun b c hbc hb1 hc1 => ?_⟩
  · unfold upd at hb'
    split at hb'
    · subst_vars; cases hb'; exact ⟨hal, hB⟩
    · rename_i hne
      obtain ⟨hbl, hbB⟩ := hA1 b lb hb'
      refine ⟨hbl, bufAt_frame hbB (by omega) fun x hx => hm x ?_⟩
      have hd := hA2 b a hne (by simp [hb']) (by simp [ha])
      have htb : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt hbl
      simp only [InBuf, hta, htb] at hx ⊢; omega
  · have e1 : (σ b).isSome ∨ b = a := by unfold upd at hb1; split at hb1 <;> simp_all
    have e2 : (σ c).isSome ∨ c = a := by unfold upd at hc1; split at hc1 <;> simp_all
    have ha' : (σ a).isSome := by simp [ha]
    rcases e1 with e1 | rfl <;> rcases e2 with e2 | rfl
    · exact hA2 b c hbc e1 e2
    · exact hA2 b c hbc e1 ha'
    · exact hA2 b c hbc ha' e2
    · exact absurd rfl hbc

/-- BNEW: a fresh block beyond every σ-block -/
theorem aheap_new {hb κ : Nat} {H H' : Hp} {σ : AH} {a : UInt64} (hA : AHeap hb κ H σ) (hB : BufAt hb κ H' a [])
    (htop : H.top + 16 + 8 * κ = H'.top) (hat : a.toNat = H.top) (hm : ∀ x, x < H.top → H'.m x = H.m x) :
    AHeap hb κ H' (upd σ a.toNat []) ∧ σ a.toNat = none := by
  obtain ⟨hA1, hA2⟩ := hA
  have hfresh : σ a.toNat = none := by
    cases e : σ a.toNat with
    | none => rfl
    | some l =>
      obtain ⟨-, hb⟩ := hA1 _ l e; have := hb.2.2.1; rw [toNat_ofNat_lt a.toNat_lt] at this; omega
  refine ⟨⟨fun b lb hb' => ?_, fun b c hbc hb1 hc1 => ?_⟩, hfresh⟩
  · unfold upd at hb'
    split at hb'
    · rename_i e; subst e; cases hb'; refine ⟨a.toNat_lt, ?_⟩; rw [show UInt64.ofNat a.toNat = a by simp]; exact hB
    · obtain ⟨hbl, hbB⟩ := hA1 b lb hb'
      refine ⟨hbl, bufAt_frame hbB (by omega) fun x hx => hm x ?_⟩
      have := hbB.2.2.1; simp only [InBuf] at hx; omega
  · have bnd : ∀ d, (σ d).isSome → d + 16 + 8 * κ ≤ H.top := by
      intro d hd
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hd
      obtain ⟨hdl, hdB⟩ := hA1 d l hl; have := hdB.2.2.1; rw [toNat_ofNat_lt hdl] at this; exact this
    have e1 : (σ b).isSome ∨ b = a.toNat := by unfold upd at hb1; split at hb1 <;> simp_all
    have e2 : (σ c).isSome ∨ c = a.toNat := by unfold upd at hc1; split at hc1 <;> simp_all
    rcases e1 with e1 | rfl <;> rcases e2 with e2 | rfl
    · exact hA2 b c hbc e1 e2
    · have := bnd b e1; omega
    · have := bnd c e2; omega
    · exact absurd rfl hbc

/- [MainBridge3] the Sem ⇐ sv bridge, layer 3 — invariants of one frame under O's ownership walk
(`OwnSpec.chk`): the environment invariant `EnvI`, the result invariant `ResI`, the heap change frame `Ch`. -/
/-- slot `s` is known in Γ -/
def Kn (Γ : List (Option Kd)) (s : Nat) : Prop := ∃ kd, Γ[s]? = some (some kd)

/-- slot `s` can be read: a word slot, or a live buffer slot -/
def Rd (Kk : List Nat) (F : List Bool) (s : Nat) : Prop := Kk.getD s 0 = 0 ∨ OwnSpec.dead F s = false

/-- **frame invariant**: readable known slots hold related values (words in word slots); a live OWNED buffer slot's
block is held by no other readable buffer slot -/
structure EnvI (σ : AH) (Kk : List Nat) (F : List Bool) (Γ : List (Option Kd)) (env : List W) (ew : Env) : Prop where
  len : env.length = Γ.length
  ty : EnvOK env Γ
  val : ∀ s, Kn Γ s → Rd Kk F s → ∃ v, env[s]? = some v ∧ VR σ v (ew s) ∧ (Kk.getD s 0 = 0 → ∃ x, v = .w x)
  dist : ∀ s t ls lt, s ≠ t → Kn Γ s → Kn Γ t → Kk.getD s 0 = 1 → Kk.getD t 0 ≠ 0 →
    OwnSpec.dead F s = false → OwnSpec.dead F t = false → env[s]? = some (.b ls) → env[t]? = some (.b lt) → ew s ≠ ew t

/-- slot `s` was consumed: live in `F`, dead in `F'` -/
def Cons (F F' : List Bool) (s : Nat) : Prop := OwnSpec.dead F s = false ∧ OwnSpec.dead F' s = true

/-- **change frame**: an existing block changes only if a buffer slot consumed between F and F' points to it -/
def Ch (σ σ' : AH) (Γ : List (Option Kd)) (F F' : List Bool) (env : List W) (ew : Env) : Prop :=
  ∀ a, (σ a).isSome → (∀ s l, Kn Γ s → Cons F F' s → env[s]? = some (.b l) → (ew s).toNat ≠ a) → σ' a = σ a

/-- no owned buffer entry of the list sits at address `u` -/
def OwnFree : List Nat → List W → List UInt64 → UInt64 → Prop
  | e :: es, x :: v, u' :: vs, u => (e = 1 → ∀ l, x = .b l → u' ≠ u) ∧ OwnFree es v vs u
  | _, _, _, _ => True

/-- **result invariant** for entries `es` (OwnSpec): < 4 related; 0 a word; 1 a buffer that no readable live buffer
slot holds and no later owned buffer entry repeats; a tagged entry = slot (e/4 − 1)'s value and word, of that kind -/
def ResI (σ : AH) (Kk : List Nat) (F : List Bool) (Γ : List (Option Kd)) (env : List W) (ew : Env) :
    List Nat → List W → List UInt64 → Prop
  | [], [], [] => True
  | e :: es, x :: v, u :: vs =>
    (e < 4 → VR σ x u) ∧ (e = 0 → ∃ y, x = .w y) ∧
    (e = 1 → ∀ l, x = .b l →
      (∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ u) ∧
      OwnFree es v vs u) ∧
    (4 ≤ e → u = ew (e / 4 - 1) ∧ env[e / 4 - 1]? = some x ∧ e % 4 = Kk.getD (e / 4 - 1) 0 ∧ Kn Γ (e / 4 - 1)) ∧
    ResI σ Kk F Γ env ew es v vs
  | _, _, _ => False

theorem ResI.len {σ Kk F Γ env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64},
    ResI σ Kk F Γ env ew es v vs → es.length = v.length ∧ v.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by have := ResI.len h.2.2.2.2; simp [this.1, this.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [ResI] at h

theorem leafS_some {V : Env → UInt64} {ew : Env} {sp : Nat} {H H' : Hp} {vs : List UInt64}
    (h : leafS V ew sp H = some (vs, H')) : vs = [V ew] ∧ H' = H := by
  unfold leafS at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  · cases h

theorem localS_some : ∀ (w s : Nat) {ew : Env} {sp : Nat} {H H' : Hp} {vs : List UInt64},
    localS s w ew sp H = some (vs, H') → vs = (List.range w).map (fun j => ew (s + j)) ∧ H' = H
  | 0, s, ew, sp, H, H', vs, h => by
    simp only [localS, nilS, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | w + 1, s, ew, sp, H, H', vs, h => by
    simp only [localS, pairS, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u1, H1⟩, h1, ⟨u2, H2⟩, h2, he⟩ := h
    obtain ⟨rfl, rfl⟩ := leafS_some h1
    obtain ⟨rfl, rfl⟩ := localS_some w (s + 1) h2
    simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, rfl⟩
    rw [List.range_succ_eq_map]; simp [Nat.add_comm, Nat.add_left_comm]

/-- a right operand brought to a register gives what its pushing semantics gives at some stack pointer -/
theorem right_run {K : SC} {b : ParSpec.Nd} {ew : Env} {sp : Nat} {H : Hp} {r : List UInt64 × Hp}
    (h : rightS b (sv K b) ew sp H = some r) : ∃ sp', sv K b ew sp' H = some r := by
  cases hl : leafR b with
  | none => rw [rightS_none hl] at h; exact ⟨sp, h⟩
  | some V =>
    rw [rightS_some hl] at h
    refine ⟨H.top + 8 + 8, ?_⟩
    rw [← h]
    unfold leafR at hl; split at hl
    · obtain rfl := Option.some.inj hl; simp [sv, leafS]
    · obtain rfl := Option.some.inj hl; simp [sv, localS, pairS, leafS, nilS]
    · cases hl
@[simp] theorem rightS_loc1 (s : Nat) (S : SemW) : rightS (.loc s 1) S = fun env _ H => some ([env s], H) := rfl

/-- dead flags only grow -/
def Mono (F F' : List Bool) : Prop := ∀ s, OwnSpec.dead F s = true → OwnSpec.dead F' s = true

theorem Mono.refl (F : List Bool) : Mono F F := fun _ h => h
theorem Mono.trans {F F1 F2 : List Bool} (h1 : Mono F F1) (h2 : Mono F1 F2) : Mono F F2 := fun s h => h2 s (h1 s h)

theorem Ch.trans {σ σ1 σ2 : AH} {Γ : List (Option Kd)} {F F1 F2 : List Bool} {env : List W} {ew : Env}
    (h1 : Ch σ σ1 Γ F F1 env ew) (h2 : Ch σ1 σ2 Γ F1 F2 env ew) (m1 : Mono F F1) (m2 : Mono F1 F2) :
    Ch σ σ2 Γ F F2 env ew := by
  intro a ha hn
  have e1 : σ1 a = σ a := h1 a ha fun s l hk hc hl => hn s l hk ⟨hc.1, m2 s hc.2⟩ hl
  rw [← e1]
  refine h2 a (by rw [e1]; exact ha) fun s l hk hc hl => hn s l hk ⟨?_, hc.2⟩ hl
  cases hd : OwnSpec.dead F s
  · rfl
  · have := m1 s hd; rw [hc.1] at this; cases this

theorem Ch.refl (σ : AH) (Γ F env ew) : Ch σ σ Γ F F env ew := fun _ _ _ => rfl

theorem live_of_mono {F F1 : List Bool} (m : Mono F F1) {s : Nat} (h : OwnSpec.dead F1 s = false) :
    OwnSpec.dead F s = false := by
  cases hd : OwnSpec.dead F s
  · rfl
  · have := m s hd; rw [h] at this; cases this

theorem EnvI.mono {σ Kk F F1 Γ env ew} (h : EnvI σ Kk F Γ env ew) (m : Mono F F1) : EnvI σ Kk F1 Γ env ew where
  len := h.len
  ty := h.ty
  val := fun s hk hr => h.val s hk (hr.imp id (live_of_mono m))
  dist := fun s t ls lt hst hs ht k1 k2 d1 d2 e1 e2 =>
    h.dist s t ls lt hst hs ht k1 k2 (live_of_mono m d1) (live_of_mono m d2) e1 e2

theorem ResI.mono {σ Kk F F1 Γ env ew} (m : Mono F F1) : ∀ {es : List Nat} {v : List W} {vs : List UInt64},
    ResI σ Kk F Γ env ew es v vs → ResI σ Kk F1 Γ env ew es v vs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨c1, c2, c3, c4, c5⟩ =>
    ⟨c1, c2, fun he l hl => let ⟨a, b⟩ := c3 he l hl; ⟨fun s ls k1 k2 d e => a s ls k1 k2 (live_of_mono m d) e, b⟩, c4,
      ResI.mono m c5⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [ResI] at h

theorem dead_set (F : List Bool) (s t : Nat) : OwnSpec.dead (F.set s true) t = (if t = s ∧ s < F.length then true else OwnSpec.dead F t) := by
  simp only [OwnSpec.dead, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : s = t
  · subst h; by_cases hl : s < F.length <;> simp [hl]
  · simp [h, Ne.symm h]

theorem consume_spec {F F1 : List Bool} {s : Nat} (h : OwnSpec.consume1 F s = some F1) :
    OwnSpec.dead F s = false ∧ OwnSpec.dead F1 s = true ∧ Mono F F1 ∧ ∀ t, t ≠ s → OwnSpec.dead F1 t = OwnSpec.dead F t := by
  unfold OwnSpec.consume1 at h
  split at h
  · cases h
  · rename_i hd
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.not_eq_true] at hd
    have hl : s < F.length := by
      refine Nat.lt_of_not_le fun hl => ?_
      simp only [OwnSpec.dead, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hd
      simp at hd
    refine ⟨hd, by rw [dead_set]; simp [hl], fun t ht => ?_, fun t ht => by rw [dead_set]; simp [ht]⟩
    rw [dead_set]; split <;> simp_all

end NanoMain
