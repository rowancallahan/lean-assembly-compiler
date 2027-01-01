/- Nano/SelfHost/Bridge/HeapRel: how the lists of `Sem` lie in E's heap image: one block (`BufAt`), all blocks in use (`Blocks`), what the prims do to them. -/
import Nano.SelfHost.Bridge.Layout

/- [MainBridge] the Sem ⇐ sv bridge, layer 1 — the heap representation of `Sem`'s buffers in E's heap
image (`Templates.Hp`, Nano/Run/HeapEV.lean) and the per-prim agreement of E's machine-level prims with `Sem`'s.
`BufAt hb κ H a l`: at address `a` a buffer [len][cap = κ][κ words] whose first |l| words are `l`. -/
namespace NanoMain
open Templates

/-- **the list `l` lies at `a`**, in a block with room `r`: `BlkR` with the layout `lay64`, written out -/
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

/-- a number is written behind the list: the same block now holds `l ++ [v]`; only the block's own cells change -/
theorem BufR.push {hb r : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufR hb r H a l) (hl : l.length < r)
    (v : UInt64) : BufR hb r (putS a (UInt64.ofNat l.length) v H).2 a (l ++ [v]) ∧ ∀ x, ¬ WrBuf r a x → (putS a (UInt64.ofNat l.length) v H).2.m x = H.m x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have k2 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  simp only [putS, k2]
  refine ⟨⟨h1, h2, h3, h4, by simp; omega, h6, ?_, ?_, ?_⟩, ?_⟩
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
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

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

/-- the rooms that a block may have: that of one of the sizes; the longest list, `κ`, is what the largest size holds -/
def RoomOk (κ r : Nat) : Prop := κ = maxRoom ∧ ∃ i, i < nSizes ∧ r = capOf i
theorem RoomOk.le {κ r : Nat} (h : RoomOk κ r) : r ≤ κ := by
  obtain ⟨rfl, i, hi, rfl⟩ := h
  rcases Nat.lt_or_ge i (nSizes - 1) with q | q
  · exact Nat.le_of_lt (capOf_mono q)
  · rw [show i = nSizes - 1 by omega]; exact Nat.le_refl _

/-- **the list `l` lies at `a`**, in a block with some room -/
def BufAt (hb κ : Nat) (H : Hp) (a : UInt64) (l : List UInt64) : Prop := ∃ r, RoomOk κ r ∧ BufR hb r H a l
/-- a block at `a` holds `b`, its room not named -/
def BlkAt (hb κ : Nat) (H : Hp) (a : UInt64) (b : Blk) : Prop := ∃ r, RoomOk κ r ∧ BlkR hb r H a b
theorem bufAt_eq {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} : BufAt hb κ H a l = BlkAt hb κ H a l := rfl

section
variable {hb κ r : Nat} {H H' : Hp} {a : UInt64} {l l' : List UInt64}
theorem BlkR.room {b : Blk} (h : BlkR hb r H a b) : room H a.toNat = r := by
  obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := h
  simp only [NanoMain.room, h8, Option.getD_some]; exact toNat_ofNat_lt (by omega)
theorem BlkAt.at {b : Blk} (h : BlkAt hb κ H a b) : RoomOk κ (room H a.toNat) ∧ BlkR hb (room H a.toNat) H a b := by
  obtain ⟨r, h1, h2⟩ := h; rw [h2.room]; exact ⟨h1, h2⟩
theorem BufR.room (h : BufR hb r H a l) : room H a.toNat = r := BlkR.room (b := lay64.blk l) h
theorem BufAt.at (h : BufAt hb κ H a l) : RoomOk κ (room H a.toNat) ∧ BufR hb (room H a.toNat) H a l := BlkAt.at (b := lay64.blk l) h
/-- a list is not longer than the longest one -/
theorem BufAt.len (h : BufAt hb κ H a l) : l.length ≤ κ ∧ l.length < 2 ^ 40 := by
  obtain ⟨r, h1, -, -, -, -, h5, h6, -⟩ := h; have := h1.le; omega
theorem bufInfo_at (h : BufAt hb κ H a l) : bufInfo hb H a = some (UInt64.ofNat l.length, UInt64.ofNat (room H a.toNat)) := h.at.2.info
theorem bsize_at (h : BufAt hb κ H a l) (sp : Nat) : bsizeF hb a sp H = some (UInt64.ofNat l.length, H) := h.at.2.size sp
theorem bget_at (h : BufAt hb κ H a l) (i : UInt64) (sp : Nat) : bgetF hb a i sp H = some (l.getD i.toNat 0, H) := h.at.2.get i sp
theorem bset_at (h : BufAt hb κ H a l) (i v : UInt64) (sp : Nat) :
    ∃ H', bsetF hb a i v sp H = some (a, H') ∧ BufAt hb κ H' a (l.set i.toNat v) ∧ H'.top = H.top ∧ ∀ x, ¬ WrBuf (room H a.toNat) a x → H'.m x = H.m x := by
  obtain ⟨H', h1, h2, h3⟩ := h.at.2.set i v sp; exact ⟨H', h1, ⟨_, h.at.1, h2⟩, h3⟩
end

/- [MainBridge2] the Sem ⇐ sv bridge, layer 2 — a ghost ABSTRACT HEAP σ (block address ↦ the
block that lies there) represented in E's heap image, the value relation, and how BNEW / BPUSH / BSET change σ. -/
abbrev AH := Nat → Option Blk

/-- two blocks lie apart -/
def ApartB (H : Hp) (a b : Nat) : Prop := a + 16 + 8 * room H a ≤ b ∨ b + 16 + 8 * room H b ≤ a

/-- σ's blocks lie in `H`, pairwise disjoint -/
def Blocks (hb κ : Nat) (H : Hp) (σ : AH) : Prop :=
  (∀ a b, σ a = some b → a < 2 ^ 64 ∧ BlkAt hb κ H (UInt64.ofNat a) b) ∧
  (∀ a b, a ≠ b → (σ a).isSome → (σ b).isSome → ApartB H a b)

/-- a `Sem` value word and E's machine word -/
def VR (σ : AH) : W → UInt64 → Prop
  | .w x, u => u = x
  | .b l, u => σ u.toNat = some (lay64.blk l)

def upd (σ : AH) (a : Nat) (b : Blk) : AH := fun x => if x = a then some b else σ x

theorem BlkR.frame {hb r : Nat} {H H' : Hp} {a : UInt64} {b : Blk} (h : BlkR hb r H a b)
    (ht : H.top ≤ H'.top) (hm : ∀ x, InBuf r a x → H'.m x = H.m x) : BlkR hb r H' a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, Nat.le_trans h3 ht, h4, h5, h6, ?_, ?_, fun i hi => ?_⟩
  · rw [hm _ ⟨Nat.le_refl _, by omega⟩]; exact h7
  · rw [hm _ ⟨by omega, by omega⟩]; exact h8
  · have : i < r := by omega
    rw [hm _ ⟨by omega, by omega⟩]; exact h9 i hi

theorem blkAt_frame {hb κ : Nat} {H H' : Hp} {a : UInt64} {b : Blk} (h : BlkAt hb κ H a b)
    (ht : H.top ≤ H'.top) (hm : ∀ x, InBuf (room H a.toNat) a x → H'.m x = H.m x) : BlkAt hb κ H' a b := ⟨_, h.at.1, h.at.2.frame ht hm⟩

/-- BPUSH / BSET on a σ-block: σ updated at that block only -/
theorem aheap_update {hb κ : Nat} {H H' : Hp} {σ : AH} {a : Nat} {l l' : Blk} (hA : Blocks hb κ H σ)
    (ha : σ a = some l) (hB : BlkAt hb κ H' (UInt64.ofNat a) l') (ht : H'.top = H.top)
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
      refine ⟨hbl, blkAt_frame hbB (by omega) fun x hx => hm x ?_⟩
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
