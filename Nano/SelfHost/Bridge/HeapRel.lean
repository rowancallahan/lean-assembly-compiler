/- Nano/SelfHost/Bridge/HeapRel: how the lists of `Sem` lie in E's heap image: one block (`BufAt`), all blocks in use (`Blocks`), what the prims do to them. -/
import Nano.SelfHost.Bridge.MainTy
import Nano.Run.NdSem

/- [MainBridge] the Sem ⇐ sv bridge, layer 1 — the heap representation of `Sem`'s buffers in E's heap
image (`Templates.Hp`, Nano/Run/HeapEV.lean) and the per-prim agreement of E's machine-level prims with `Sem`'s.
`BufAt hb κ H a l`: at address `a` a buffer [len][cap = κ][κ words] whose first |l| words are `l`. -/
namespace NanoMain
open Templates

def BufR (hb r : Nat) (H : Hp) (a : UInt64) (l : List UInt64) : Prop :=
  hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 16 + 8 * r ≤ H.top ∧ a.toNat + 16 + 8 * r < 2 ^ 62 ∧ l.length ≤ r ∧
  r < 2 ^ 40 ∧ H.m a.toNat = some (UInt64.ofNat l.length) ∧ H.m (a.toNat + 8) = some (UInt64.ofNat r) ∧
  ∀ i (h : i < l.length), H.m (a.toNat + 16 + 8 * i) = some l[i]

theorem hread_of {hb : Nat} {H : Hp} {a : Nat} {v : UInt64} (h1 : hb ≤ a) (h2 : a < H.top) (h : H.m a = some v) :
    hread hb H a = some v := by simp [hread, h1, h2, h]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem BufR.info {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) :
    bufInfo hb H a = some (UInt64.ofNat l.length, UInt64.ofNat r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  have e1 : hread hb H a.toNat = some (UInt64.ofNat l.length) := hread_of h1 (by omega) h7
  have e2 : hread hb H (a.toNat + 8) = some (UInt64.ofNat r) := hread_of (by omega) (by omega) h8
  have k1 : (UInt64.ofNat r).toNat = r := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bufInfo, h1, h2, and_self, ite_true, e1, e2, Option.bind_some, k1, k2]
  rw [ite_eq_left ⟨h5, h3⟩]

/-- BSIZE -/
theorem BufR.size {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) (sp : Nat) :
    bsizeF hb a sp H = some (UInt64.ofNat l.length, H) := by
  obtain ⟨h1, -, h3, -, h5, -, h7, -⟩ := h
  simp [bsizeF, hread_of h1 (by omega) h7]

/-- BGET (out of range ⇒ 0, like `List.getD`) -/
theorem BufR.get {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) (i : UInt64) (sp : Nat) :
    bgetF hb a i sp H = some (l.getD i.toNat 0, H) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, -, h9⟩ := h
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [bgetF, hread_of h1 (by omega) h7, Option.bind_some, k2]
  by_cases hi : i.toNat < l.length
  · rw [ite_eq_left hi, ite_eq_left (by omega), hread_of (by omega) (by omega) (h9 _ hi)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [ite_eq_right hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i.toNat)]

/-- the cells of a buffer region -/
def InBuf (r : Nat) (a : UInt64) (x : Nat) : Prop := a.toNat ≤ x ∧ x < a.toNat + 16 + 8 * r
/-- the cells of a list that a write may change: all but the word that holds the room -/
def WrBuf (r : Nat) (a : UInt64) (x : Nat) : Prop := InBuf r a x ∧ x ≠ a.toNat + 8

/-- BPUSH / PUT below capacity: the same address now holds `l ++ [v]`; only the buffer's own cells change -/
theorem BufR.push {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) (hl : l.length < r)
    (v : UInt64) (sp : Nat) : ∃ H', bpushF hb a v sp H = some (a, H') ∧ BufR hb r H' a (l ++ [v]) ∧ H'.top = H.top ∧
      ∀ x, ¬ WrBuf r a x → H'.m x = H.m x := by
  have hi := h.info
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have k1 : (UInt64.ofNat r).toNat = r := toNat_ofNat_lt (by omega)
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
  · intro x hx; simp only [WrBuf, InBuf] at hx
    dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- BSET: in range ⇒ `l.set i v` at the same address, else unchanged (like `List.set`) -/
theorem BufR.set {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) (i v : UInt64) (sp : Nat) :
    ∃ H', bsetF hb a i v sp H = some (a, H') ∧ BufR hb r H' a (l.set i.toNat v) ∧ H'.top = H.top ∧
      ∀ x, ¬ WrBuf r a x → H'.m x = H.m x := by
  have hi := h.info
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
    · intro x hx; simp only [WrBuf, InBuf] at hx; dsimp only; rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hil]
    refine ⟨H, rfl, ?_, rfl, fun _ _ => rfl⟩
    rw [List.set_eq_of_length_le (by omega)]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### a list at an address, its room not named -/
/-- the room of the block at `a`: its second word -/
def room (H : Hp) (a : Nat) : Nat := ((H.m (a + 8)).getD 0).toNat

/-- the rooms that a block may have: that of one of the sizes.  For now all blocks have the largest room `κ`; **only `RoomOk.full` and `RoomOk.all` use this** -/
def RoomOk (κ r : Nat) : Prop := r = κ ∧ ∃ i, i < nSizes ∧ r = capOf i
theorem RoomOk.le {κ r : Nat} (h : RoomOk κ r) : r ≤ κ := Nat.le_of_eq h.1
/-- a block that is full has the largest room -/
theorem RoomOk.full {κ r n : Nat} (h : RoomOk κ r) (hn : n < κ) : n < r := h.1 ▸ hn
theorem RoomOk.all {κ r : Nat} (h : RoomOk κ r) : r = κ := h.1

/-- **the list `l` lies at `a`**, in a block with some room -/
def BufAt (hb κ : Nat) (H : Hp) (a : UInt64) (l : List UInt64) : Prop := ∃ r, RoomOk κ r ∧ BufR hb r H a l

section
variable {hb κ r : Nat} {H H' : Hp} {a : UInt64} {l l' : List UInt64}
theorem BufR.room (h : BufR hb r H a l) : room H a.toNat = r := by
  obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := h
  simp only [NanoMain.room, h8, Option.getD_some]; exact toNat_ofNat_lt (by omega)
theorem BufAt.at (h : BufAt hb κ H a l) : RoomOk κ (room H a.toNat) ∧ BufR hb (room H a.toNat) H a l := by
  obtain ⟨r, h1, h2⟩ := h; rw [h2.room]; exact ⟨h1, h2⟩
/-- a list is not longer than the longest one -/
theorem BufAt.len (h : BufAt hb κ H a l) : l.length ≤ κ ∧ l.length < 2 ^ 40 := by
  obtain ⟨r, h1, -, -, -, -, h5, h6, -⟩ := h; have := h1.le; omega
theorem bufInfo_at (h : BufAt hb κ H a l) : bufInfo hb H a = some (UInt64.ofNat l.length, UInt64.ofNat (room H a.toNat)) := h.at.2.info
theorem bsize_at (h : BufAt hb κ H a l) (sp : Nat) : bsizeF hb a sp H = some (UInt64.ofNat l.length, H) := h.at.2.size sp
theorem bget_at (h : BufAt hb κ H a l) (i : UInt64) (sp : Nat) : bgetF hb a i sp H = some (l.getD i.toNat 0, H) := h.at.2.get i sp
theorem bpush_at (h : BufAt hb κ H a l) (hl : l.length < κ) (v : UInt64) (sp : Nat) :
    ∃ H', bpushF hb a v sp H = some (a, H') ∧ BufAt hb κ H' a (l ++ [v]) ∧ H'.top = H.top ∧ ∀ x, ¬ WrBuf (room H a.toNat) a x → H'.m x = H.m x := by
  obtain ⟨H', h1, h2, h3⟩ := h.at.2.push (h.at.1.full hl) v sp; exact ⟨H', h1, ⟨_, h.at.1, h2⟩, h3⟩
/-- a push that works: the list was not full -/
theorem bpush_lt (h : BufAt hb κ H a l) {v : UInt64} {sp : Nat} {x : UInt64 × Hp} (e : bpushF hb a v sp H = some x) : l.length < κ := by
  have h1 := h.len; have h2 := h.at.1.le
  unfold bpushF at e
  rw [bufInfo_at h, Option.bind_some] at e
  split at e
  · rename_i c; simp only [toNat_ofNat_lt (show l.length < 2 ^ 64 by omega)] at c
    have := h.at.2.2.2.2.2.2.1; rw [toNat_ofNat_lt (show room H a.toNat < 2 ^ 64 by omega)] at c; omega
  · cases e
theorem bset_at (h : BufAt hb κ H a l) (i v : UInt64) (sp : Nat) :
    ∃ H', bsetF hb a i v sp H = some (a, H') ∧ BufAt hb κ H' a (l.set i.toNat v) ∧ H'.top = H.top ∧ ∀ x, ¬ WrBuf (room H a.toNat) a x → H'.m x = H.m x := by
  obtain ⟨H', h1, h2, h3⟩ := h.at.2.set i v sp; exact ⟨H', h1, ⟨_, h.at.1, h2⟩, h3⟩
end

/- [MainBridge2] the Sem ⇐ sv bridge, layer 2 — a ghost ABSTRACT HEAP σ (block address ↦ the
buffer's list) represented in E's heap image, the value relation, and how BNEW / BPUSH / BSET change σ. -/
abbrev AH := Nat → Option (List UInt64)

/-- two blocks lie apart -/
def ApartB (H : Hp) (a b : Nat) : Prop := a + 16 + 8 * room H a ≤ b ∨ b + 16 + 8 * room H b ≤ a

/-- σ's blocks are buffers in `H`, pairwise disjoint -/
def Blocks (hb κ : Nat) (H : Hp) (σ : AH) : Prop :=
  (∀ a l, σ a = some l → a < 2 ^ 64 ∧ BufAt hb κ H (UInt64.ofNat a) l) ∧
  (∀ a b, a ≠ b → (σ a).isSome → (σ b).isSome → ApartB H a b)

/-- a `Sem` value word and E's machine word -/
def VR (σ : AH) : W → UInt64 → Prop
  | .w x, u => u = x
  | .b l, u => σ u.toNat = some l

def upd (σ : AH) (a : Nat) (l : List UInt64) : AH := fun x => if x = a then some l else σ x

theorem BufR.frame {hb r : Nat} {H H' : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l)
    (ht : H.top ≤ H'.top) (hm : ∀ x, InBuf r a x → H'.m x = H.m x) : BufR hb r H' a l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, Nat.le_trans h3 ht, h4, h5, h6, ?_, ?_, fun i hi => ?_⟩
  · rw [hm _ ⟨Nat.le_refl _, by omega⟩]; exact h7
  · rw [hm _ ⟨by omega, by omega⟩]; exact h8
  · have : i < r := by omega
    rw [hm _ ⟨by omega, by omega⟩]; exact h9 i hi

theorem bufAt_frame {hb κ : Nat} {H H' : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l)
    (ht : H.top ≤ H'.top) (hm : ∀ x, InBuf (room H a.toNat) a x → H'.m x = H.m x) : BufAt hb κ H' a l := ⟨_, h.at.1, h.at.2.frame ht hm⟩

/-- BPUSH / BSET on a σ-block: σ updated at that block only -/
theorem aheap_update {hb κ : Nat} {H H' : Hp} {σ : AH} {a : Nat} {l l' : List UInt64} (hA : Blocks hb κ H σ)
    (ha : σ a = some l) (hB : BufAt hb κ H' (UInt64.ofNat a) l') (ht : H'.top = H.top)
    (hm : ∀ x, ¬ WrBuf (room H a) (UInt64.ofNat a) x → H'.m x = H.m x) : Blocks hb κ H' (upd σ a l') := by
  obtain ⟨hA1, hA2⟩ := hA
  have hal := (hA1 a l ha).1
  have hta : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt hal
  have hro : ∀ b, (σ b).isSome → room H' b = room H b := fun b hb' => by
    unfold room; rw [hm _ fun h => ?_]
    simp only [WrBuf, InBuf, hta] at h
    by_cases e : b = a
    · omega
    · have := hA2 b a e hb' (by simp [ha]); simp only [ApartB] at this; omega
  refine ⟨fun b lb hb' => ?_, fun b c hbc hb1 hc1 => ?_⟩
  · unfold upd at hb'
    split at hb'
    · subst_vars; cases hb'; exact ⟨hal, hB⟩
    · rename_i hne
      obtain ⟨hbl, hbB⟩ := hA1 b lb hb'
      refine ⟨hbl, bufAt_frame hbB (by omega) fun x hx => hm x ?_⟩
      have hd := hA2 b a hne (by simp [hb']) (by simp [ha])
      have htb : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt hbl
      simp only [ApartB] at hd; simp only [WrBuf, InBuf, hta, htb] at hx ⊢; omega
  · have e1 : (σ b).isSome ∨ b = a := by unfold upd at hb1; split at hb1 <;> simp_all
    have e2 : (σ c).isSome ∨ c = a := by unfold upd at hc1; split at hc1 <;> simp_all
    have ha' : (σ a).isSome := by simp [ha]
    have k1 : (σ b).isSome := e1.elim id fun q => q ▸ ha'
    have k2 : (σ c).isSome := e2.elim id fun q => q ▸ ha'
    unfold ApartB; rw [hro b k1, hro c k2]; exact hA2 b c hbc k1 k2

end NanoMain
