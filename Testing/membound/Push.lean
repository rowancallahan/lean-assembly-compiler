/- Testing/membound/Push: a list that only grows.  `Grows hb H a n i`: the heap holds one such list, in block `a` with
`n` numbers, of block size `i`; every smaller block has been given back.  A push keeps this, and needs no more than
the stack pointer `sp` above the top of the NEW size. -/
import Nano.Run.RunsDef

namespace MemBound
open Templates CallProbe NanoMain ParSpec

/-- the heap's top when the list's block has size `i` -/
def topAt (hb i : Nat) : Nat := hb + 208 + 64 * 2 ^ i + 16 * i

structure Grows (hb : Nat) (H : Hp) (a : UInt64) (n i : Nat) : Prop where
  top : H.top = topAt hb i
  addr : a.toNat + 8 * capOf i + 24 = H.top
  len : H.m a.toNat = some (UInt64.ofNat n)
  cap : H.m (a.toNat + 8) = some (UInt64.ofNat (capOf i))
  down : H.m (H.top - 8) = some (UInt64.ofNat (H.top - hb))
  heads : ∀ j, i ≤ j → j < nSizes → H.m (hb + 8 * j) = some 0
  room : n ≤ capOf i
  small : i = 0 ∨ capOf i < 2 * n
  size : i < nSizes

theorem cap_eq (i : Nat) : capOf i = 4 * 2 ^ i := rfl

theorem toNat_of {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem read_in {hb : Nat} {H : Hp} {a : Nat} (h1 : hb ≤ a) (h2 : a < H.top) : hread hb H a = H.m a := by
  unfold hread; rw [ite_eq_left ⟨h1, h2⟩]

/-- where the list's block lies -/
theorem Grows.low {hb H a n i} (g : Grows hb H a n i) : hb + 216 ≤ a.toNat ∧ a.toNat % 8 = hb % 8 := by
  have h1 := g.top; have h2 := g.addr; rw [cap_eq] at h2; unfold topAt at h1
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e : a.toNat + 32 * 2 ^ i + 24 = hb + 208 + 64 * 2 ^ i + 16 * i := by omega
  have small : 32 * 2 ^ i + 16 * i ≥ 32 := by omega
  -- a = hb + 184 + 32 * 2^i + 16 * i
  refine ⟨by omega, by omega⟩

theorem Grows.info {hb H a n i} (g : Grows hb H a n i) (h8 : hb % 8 = 0) (big : H.top < 2 ^ 62) :
    bufInfo hb H a = some (UInt64.ofNat n, UInt64.ofNat (capOf i)) := by
  have lo := g.low
  have h2 := g.addr
  have c4 := capOf_pos i
  have r := g.room
  have n64 : n < 2 ^ 64 := by omega
  have c64 : capOf i < 2 ^ 64 := by omega
  unfold bufInfo
  rw [ite_eq_left (by omega), read_in (by omega) (by omega), read_in (by omega) (by omega), g.len, g.cap]
  simp only [Option.bind_some]
  rw [toNat_of n64, toNat_of c64, ite_eq_left (by omega)]

theorem startH_m (hb a : Nat) : (startH hb).m a = if a = hb + 216 then some (UInt64.ofNat 224) else
    if hb ≤ a ∧ a < hb + 216 ∧ (a - hb) % 8 = 0 then some 0 else none := rfl

/-- **a new list**: the first block of size 0 -/
theorem take_new {hb sp : Nat} (h8 : hb % 8 = 0) (hs : hb + 2272 ≤ sp) (big : sp < 2 ^ 62) :
    ∃ a H, takeF hb iniSize sp (startH hb) = .ok (a, H) ∧ Grows hb H a 0 0 := by
  have top0 : (startH hb).top = hb + 224 := rfl
  have hd : DownOk hb (startH hb) := by
    unfold DownOk
    rw [read_in (by rw [top0]; omega) (by rw [top0]; omega), top0]
    rw [startH_m, ite_eq_left (by omega)]
    congr 2; omega
  have head : hread hb (startH hb) (hb + 8 * 0) = some 0 := by
    rw [read_in (by omega) (by rw [top0]; omega), startH_m, ite_eq_right (by omega), ite_eq_left (by omega)]
  let H1 : Hp := ⟨hb + 272, fun a =>
      if a = hb + 216 then some 0 else if a = hb + 224 then some (UInt64.ofNat 4) else if a = hb + 264 then
      some (UInt64.ofNat 272) else if a < hb + 224 then (startH hb).m a else none⟩
  have new : newS hb 0 sp (startH hb) = some (UInt64.ofNat (hb + 216), H1) := by
    unfold newS
    rw [ite_eq_left (by rw [top0, cap_eq]; omega), top0]
    simp only [show capOf 0 = 4 from rfl, show hb + 224 - 8 = hb + 216 by omega,
      show hb + 224 + 8 * (4 + 2) = hb + 272 by omega, show hb + 224 + 8 * (4 + 1) = hb + 264 by omega,
      show hb + 272 - hb = 272 by omega]
    rfl
  have take : takeF hb iniSize sp (startH hb) = .ok (UInt64.ofNat (hb + 216), H1) := by
    show takeF hb 0 sp (startH hb) = .ok _
    unfold takeF takeS
    rw [ite_eq_left hd, ite_eq_left hd, head]
    simp only [ofO, Option.bind_some, Except.bind, ite_true, new]
  refine ⟨_, H1, take, ?_⟩
  · have aN : (UInt64.ofNat (hb + 216)).toNat = hb + 216 := toNat_of (by omega)
    have t : H1.top = hb + 272 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl rfl, by decide⟩
    · show hb + 272 = topAt hb 0
      unfold topAt; omega
    · rw [aN, cap_eq]
    · show (if _ then _ else _) = _
      rw [aN, ite_eq_left rfl]; rfl
    · show (if _ then _ else _) = _
      rw [aN, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rw [t]
      show (if _ then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 2; omega
    · intro j _ hj
      unfold nSizes at hj
      show (if _ then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [startH_m, ite_eq_right (by omega), ite_eq_left (by omega)]
    · exact Nat.zero_le _

/-- writing number `n` where there is room -/
theorem put_grows {hb : Nat} {H : Hp} {a : UInt64} {n i : Nat} (g : Grows hb H a n i) (h : n < capOf i)
    (small : i = 0 ∨ capOf i < 2 * (n + 1)) (v : UInt64) (big : H.top < 2 ^ 62) :
    Grows hb (putS a (UInt64.ofNat n) v H).2 a (n + 1) i := by
  have lo := g.low
  have h2 := g.addr
  have nN : (UInt64.ofNat n).toNat = n := toNat_of (by omega)
  have other : ∀ y, y ≠ a.toNat → y ≠ a.toNat + 16 + 8 * n → (putS a (UInt64.ofNat n) v H).2.m y = H.m y := by
    intro y h1 h2'
    show (if _ then _ else _) = _
    rw [ite_eq_right h1, nN, ite_eq_right h2']
  have topsame : (putS a (UInt64.ofNat n) v H).2.top = H.top := rfl
  refine ⟨g.top, g.addr, ?_, ?_, ?_, ?_, h, small, g.size⟩
  · show (if _ then _ else _) = _
    rw [ite_eq_left rfl]
    congr 1
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, nN, show (1 : UInt64).toNat = 1 from rfl, toNat_of (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [other _ (by omega) (by omega)]; exact g.cap
  · rw [topsame, other _ (by omega) (by omega)]; exact g.down
  · intro j hj hj'
    have := hj'; unfold nSizes at this
    rw [other _ (by omega) (by omega)]; exact g.heads j hj hj'

/-- **a full list moves to a block of the next size** (the old one is given back), and the number is written -/
theorem move_grows {hb sp : Nat} {H : Hp} {a : UInt64} {n i : Nat} (g : Grows hb H a n i) (full : n = capOf i)
    (next : i + 1 < nSizes) (h8 : hb % 8 = 0) (hs : topAt hb (i + 1) + 2000 ≤ sp) (big : sp < 2 ^ 62) (v : UInt64) :
    ∃ a' H', growF hb a (capOf i) sp H = .ok (a', H') ∧ Grows hb (putS a' (UInt64.ofNat n) v H').2 a' (n + 1) (i + 1) := by
  have lo := g.low
  have h2 := g.addr
  have htop := g.top
  have c4 := capOf_pos i
  have cs := capOf_succ i
  have size := g.size
  unfold nSizes at next size
  have cap28 : capOf (i + 1) ≤ 2 ^ 28 := capOf_lt (by unfold nSizes; omega)
  have topNext : topAt hb (i + 1) = H.top + 8 * (capOf (i + 1) + 2) := by
    rw [htop]; unfold topAt; rw [cap_eq, Nat.pow_succ]; omega
  have hd : DownOk hb H := by
    unfold DownOk; rw [read_in (by omega) (by omega)]; exact g.down
  have head1 : hread hb H (hb + 8 * (i + 1)) = some 0 := by
    rw [read_in (by omega) (by omega)]; exact g.heads _ (by omega) (by unfold nSizes; omega)
  -- the new block
  let c' := capOf (i + 1)
  let H1 : Hp := ⟨H.top + 8 * (c' + 2), fun y =>
    if y = H.top - 8 then some 0 else if y = H.top then some (UInt64.ofNat c') else if y = H.top + 8 * (c' + 1) then
    some (UInt64.ofNat (H.top + 8 * (c' + 2) - hb)) else if y < H.top then H.m y else none⟩
  have new : newS hb (i + 1) sp H = some (UInt64.ofNat (H.top - 8), H1) := by
    unfold newS; rw [ite_eq_left (by omega)]
  have take : takeF hb (i + 1) sp H = .ok (UInt64.ofNat (H.top - 8), H1) := by
    unfold takeF takeS
    rw [ite_eq_left hd, ite_eq_left hd, head1]
    simp only [ofO, Option.bind_some, Except.bind, ite_true, new]
  have aN : (UInt64.ofNat (H.top - 8)).toNat = H.top - 8 := toNat_of (by omega)
  have keep : ∀ y, y < H.top - 8 → H1.m y = H.m y := by
    intro y hy
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have full' : hread hb H1 a.toNat = some (UInt64.ofNat (capOf i)) := by
    rw [read_in (by omega) (show a.toNat < H.top + 8 * (c' + 2) by omega), keep _ (by omega), g.len, full]
  have fit : FitOk hb (H.top - 8) a.toNat (capOf i) c' H1.top := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold nSizes; omega
    · have : H.top % 8 = 0 := by rw [htop]; unfold topAt; omega
      omega
    · show H.top - 8 + 16 + 8 * c' ≤ H.top + 8 * (c' + 2); omega
    · right; omega
    · omega
    · rw [cap_eq]; omega
  -- copy, then give the old block back
  let H2 := copyH (H.top - 8) a.toNat (capOf i) H1
  have keep2 : ∀ y, y ≠ H.top - 8 → ¬ (H.top - 8 + 16 ≤ y ∧ y < H.top - 8 + 16 + 8 * capOf i) → H2.m y = H1.m y := by
    intro y h1 h3
    show (if _ then _ else _) = _
    rw [ite_eq_right h1, ite_eq_right (fun c => h3 ⟨c.1, c.2.1⟩)]
  have top2 : H2.top = H.top + 8 * (c' + 2) := rfl
  have down2 : DownOk hb H2 := by
    unfold DownOk
    rw [read_in (by rw [top2]; omega) (by rw [top2]; omega), top2,
      keep2 _ (by omega) (by omega)]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have cap2 : hread hb H2 (a.toNat + 8) = some (UInt64.ofNat (capOf i)) := by
    rw [read_in (by omega) (by rw [top2]; omega), keep2 _ (by omega) (by omega), keep _ (by omega), g.cap]
  have head2 : hread hb H2 (hb + 8 * i) = some 0 := by
    rw [read_in (by omega) (by rw [top2]; omega), keep2 _ (by omega) (by omega), keep _ (by omega)]
    exact g.heads _ (Nat.le_refl _) g.size
  let H3 : Hp := ⟨H2.top, fun y => if y = hb + 8 * i then some (UInt64.ofNat (a.toNat - hb)) else
    if y = a.toNat then some 0 else H2.m y⟩
  have give : giveS hb a H2 = some H3 := by
    unfold giveS
    rw [ite_eq_left down2, cap2]
    simp only [Option.bind_some]
    rw [toNat_of (show capOf i < 2 ^ 64 by omega), size_ok g.size]
    simp only [Option.bind_some, head2, Option.map_some]
    rfl
  have move : moveS hb a (capOf i) c' (UInt64.ofNat (H.top - 8)) H1 = some (UInt64.ofNat (H.top - 8), H3) := by
    unfold moveS
    rw [aN, ite_eq_left ⟨fit, full'⟩]
    show (giveS hb a H2).map _ = _
    rw [give]; rfl
  have grow : growF hb a (capOf i) sp H = .ok (UInt64.ofNat (H.top - 8), H3) := by
    unfold growF
    rw [size_ok g.size]
    simp only [ofO, Except.bind]
    rw [ite_eq_left (show i + 1 < nSizes by unfold nSizes; omega), take]
    simp only [Except.bind]
    rw [move]
  refine ⟨_, _, grow, ?_⟩
  have nN : (UInt64.ofNat n).toNat = n := toNat_of (by omega)
  have keep4 : ∀ y, y ≠ H.top - 8 → y ≠ H.top - 8 + 16 + 8 * n → y ≠ hb + 8 * i → y ≠ a.toNat →
      (putS (UInt64.ofNat (H.top - 8)) (UInt64.ofNat n) v H3).2.m y = H2.m y := by
    intro y h1 h3 h4 h5
    show (if _ then _ else _) = _
    rw [aN, ite_eq_right h1, nN, ite_eq_right h3]
    show (if _ then _ else _) = _
    rw [ite_eq_right h4, ite_eq_right h5]
  have top4 : (putS (UInt64.ofNat (H.top - 8)) (UInt64.ofNat n) v H3).2.top = H.top + 8 * (c' + 2) := rfl
  refine ⟨by rw [top4, topNext], ?_, ?_, ?_, ?_, ?_, ?_, ?_, next⟩
  · rw [aN, top4]; show H.top - 8 + 8 * c' + 24 = _; omega
  · show (if _ then _ else _) = _
    rw [ite_eq_left rfl]
    congr 1
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, nN, show (1 : UInt64).toNat = 1 from rfl, toNat_of (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [aN, keep4 _ (by omega) (by omega) (by omega) (by omega), keep2 _ (by omega) (by omega)]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [top4, keep4 _ (by omega) (by omega) (by omega) (by omega), keep2 _ (by omega) (by omega)]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro j hj hj'
    have := hj'; unfold nSizes at this
    rw [keep4 _ (by omega) (by omega) (by omega) (by omega), keep2 _ (by omega) (by omega), keep _ (by omega)]
    exact g.heads j (by omega) hj'
  · show n + 1 ≤ c'; omega
  · right; show c' < 2 * (n + 1); omega

/-- the size of the block after `n` pushes is small: `40 n + 288` bytes above the heap's base hold it -/
theorem topAt_le {hb i n : Nat} (h : i = 0 ∨ capOf i < 2 * n) : topAt hb i ≤ hb + 288 + 40 * n := by
  unfold topAt
  rcases h with rfl | h
  · omega
  · rw [cap_eq] at h
    have : i < 2 ^ i := Nat.lt_two_pow_self
    omega

/-- **a push**: with the stack `40 (n + 1) + 296` above the heap's base it cannot run out of room -/
theorem push {hb sp : Nat} {H : Hp} {a : UInt64} {n i : Nat} (g : Grows hb H a n i) (h8 : hb % 8 = 0)
    (few : n < 2 ^ 24) (hs : hb + 2288 + 40 * (n + 1) ≤ sp) (big : sp < 2 ^ 62) (v : UInt64) :
    ∃ a' H' i', bpushFF hb a v sp H = .ok (a', H') ∧ Grows hb H' a' (n + 1) i' := by
  have htop := g.top
  have le := topAt_le (hb := hb) g.small
  have hbig : H.top < 2 ^ 62 := by omega
  have c4 := capOf_pos i
  have r := g.room
  have c64 : capOf i < 2 ^ 64 := by
    have := capOf_lt g.size; omega
  have nN : (UInt64.ofNat n).toNat = n := toNat_of (by omega)
  unfold bpushFF
  rw [g.info h8 hbig]
  simp only [ofO, Except.bind, nN, toNat_of c64]
  by_cases h : n < capOf i
  · rw [ite_eq_left h]
    have small : i = 0 ∨ capOf i < 2 * (n + 1) := by
      rcases g.small with h0 | h1
      · exact .inl h0
      · exact .inr (by omega)
    exact ⟨_, _, i, rfl, put_grows g h small v hbig⟩
  · have full : n = capOf i := by omega
    have next : i + 1 < nSizes := by
      have size := g.size
      unfold nSizes at size ⊢
      rcases Nat.lt_or_ge i 25 with hi | hi
      · omega
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) hi
        rw [cap_eq] at full
        omega
    have notMax : ¬ maxRoom ≤ capOf i := by
      have := capOf_mono (show i < nSizes - 1 by unfold nSizes at next ⊢; omega)
      unfold maxRoom; omega
    rw [ite_eq_right h, ite_eq_right notMax]
    have room : topAt hb (i + 1) + 2000 ≤ sp := by
      have := topAt_le (hb := hb) (i := i + 1) (n := n + 1) (.inr (by rw [capOf_succ]; omega))
      omega
    obtain ⟨a', H', e, g'⟩ := move_grows g full next h8 room big v
    rw [e]
    exact ⟨_, _, i + 1, rfl, g'⟩

end MemBound
