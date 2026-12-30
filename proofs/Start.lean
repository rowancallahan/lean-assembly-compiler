-- SPDX-License-Identifier: GPL-2.0-only
import Keys
/-! # The start: what the firmware tells, and what `drive` makes of it. The screen gets its rows and columns and becomes black; each device is looked at: is it a FAT32 volume? -/
namespace Base
open Volumes (Volume)
def INFO : Nat := 0x1300000
/-- what the firmware offers as a disk: is one there? how long are its sectors, the number of the last one, and what is in them -/
structure Device where
  there : Bool
  bytes : Nat
  last : Nat
  sector : Nat → List UInt8
/-- what it says of the screen: points in a line, lines, points from one line to the next, the order of the colours (0: red first, 1: blue first), its memory; and the font, with the size of a letter -/
structure Display where
  (wide high step order room : Nat)
  (w h : UInt8)
  font : List UInt8
def le4 (n : Nat) : List UInt8 := Path.four n
/-- looks like the first sector of a FAT32 volume. If not, it is perhaps a table of partitions -/
def likeFat (b : List UInt8) : Bool :=
  b.getD 510 0 = 0x55 ∧ b.getD 511 0 = 0xAA ∧ b.getD 11 0 = 0 ∧ b.getD 12 0 ∈ [2, 4, 8, 16] ∧ b.getD 16 0 ≠ 0 ∧ b.getD 17 0 = 0 ∧ b.getD 18 0 = 0 ∧ b.getD 22 0 = 0 ∧ b.getD 23 0 = 0
/-- the first sector behind the tables -/
def tablesEnd (b : List UInt8) : UInt64 := (b.getD 14 0).toUInt64 + (b.getD 15 0).toUInt64 * 256 + (b.getD 16 0).toUInt64 * ((b.getD 36 0).toUInt64 + (b.getD 37 0).toUInt64 * 256 + (b.getD 38 0).toUInt64 * 65536 + (b.getD 39 0).toUInt64 * 16777216)
/-- a volume whose first sector cannot be read: nothing else is known of it -/
def unread : Volume := ⟨fun _ => List.replicate 512 0, false, 0, 0⟩
def count (last : Nat) : Nat := if last < 4294967295 then last + 1 else 4294967295
/-- what `drive` makes of device `i`: a volume, its device, the end of its tables; or nothing -/
def volumeOf (O : Outside) (i : Nat) (d : Device) : Option (Volume × UInt64 × UInt64) :=
  if d.there = false then none else
  if 512 ≤ d.bytes ∧ d.bytes ≤ 65536 ∧ (O.fetch i 0 d.bytes).isSome then
    (if likeFat (d.sector 0) then some (⟨d.sector, true, d.bytes, count d.last⟩, UInt64.ofNat i, tablesEnd (d.sector 0)) else none)
  else some (unread, 0, 0)
def found (O : Outside) (devs : List Device) : List (Volume × UInt64 × UInt64) := (devs.zipIdx.filterMap fun (d, i) => volumeOf O i d).take 255
/-- the volumes of this machine. More than 255 are not counted -/
def machine (O : Outside) (devs : List Device) : Machine := let f := found O devs; ⟨f.map (·.1), fun v => (f.getD v (unread, 0, 0)).2.1, fun v => (f.getD v (unread, 0, 0)).2.2⟩
/-- **the memory of the base before the first record, and what the firmware and its disks do**: assumed -/
structure Booted (O : Outside) (S : Display) (devs : List Device) (w : Mem) : Prop where
  screen : slice w INFO 24 = le4 S.wide ++ le4 S.high ++ le4 S.step ++ le4 S.order ++ le4 S.room ++ le4 devs.length
  numbers : S.wide < 2 ^ 32 ∧ S.high < 2 ^ 32 ∧ S.step < 2 ^ 32 ∧ S.order < 2 ^ 32 ∧ S.room < 2 ^ 32
  few : devs.length ≤ 4000
  device : ∀ i (h : i < devs.length), slice w (INFO + 32 + 16 * i) 16 = le4 (if devs[i].there then 1 else 0) ++ le4 devs[i].bytes ++ word (UInt64.ofNat devs[i].last)
  sizes : ∀ d ∈ devs, d.bytes < 2 ^ 32 ∧ d.last < 2 ^ 64 ∧ ∀ s, (d.sector s).length = 512
  font : slice w FONT (2 + S.font.length) = S.w :: S.h :: S.font
  font' : S.font.length = 95 * S.w.toNat * S.h.toNat ∧ S.font.length + 2 ≤ 65536
  zero : ∀ i < size, i < INFO ∨ INFO + 65536 ≤ i → i < FONT ∨ FONT + 65536 ≤ i → w i = 0
  long : ∀ d s n l, O.fetch d s n = some l → l.length = n
  first : ∀ i (h : i < devs.length) l, 512 ≤ devs[i].bytes → O.fetch i 0 devs[i].bytes = some l → l.take 512 = devs[i].sector 0
  same : ∀ i (h : i < devs.length), devs[i].bytes = 512 → ∀ s n l, O.fetch i s (n * 512) = some l → l = (List.range' s n).flatMap devs[i].sector
  devs : O.devs = devs.length
  shown : O.wide = 4 * S.step ∧ O.high = S.high
/-- how `drive` divides the screen -/
def Display.look (S : Display) : Look := ⟨(Screen.colsOf S.wide S.w.toNat).toUInt8, (Screen.rowsOf S.wide S.high S.w.toNat S.h.toNat).toUInt8, S.w, S.h, S.font, S.order = 0, 4 * S.step, S.high⟩
theorem m_start (c : Cells) (v : List UInt8) (h : c 4 = 0) : Drive.m (seen c v) = Drive.nxt (seen c v) 1 (Drive.iNF (seen c v)) 26 (Drive.cp (seen c v) (Drive.fNT (seen c v)) (Drive.iNF (seen c v) + 24) 2 []) := by phase h
theorem m_screen (c : Cells) (v : List UInt8) (h : c 4 = 1) : Drive.m (seen c v) = Drive.screen (seen c v) [] := by phase h
theorem m_device (c : Cells) (v : List UInt8) (h : c 4 = 2) : Drive.m (seen c v) = Drive.device (seen c v) [] := by phase h
theorem m_volume (c : Cells) (v : List UInt8) (h : c 4 = 3) : Drive.m (seen c v) = Drive.volume (seen c v) [] := by phase h
theorem le4_len (n : Nat) : (le4 n).length = 4 := rfl
theorem l4_four (c : Cells) (v : List UInt8) (p : UInt64) (i n : Nat) (h : p.toNat = 384 + i) (hi : i < 1000000) (hn : n < 2 ^ 32) (hv : ∀ j < 4, v.getD (i + j) 0 = (le4 n).getD j 0) : (Drive.l4 (seen c v) p).toNat = n := by
  have a : ∀ k : UInt64, k.toNat ≤ 3 → (p + k).toNat = 384 + (i + k.toNat) := fun k hk => by rw [UInt64.toNat_add]; omega
  unfold Drive.l4
  rw [rd_view c v p i h, rd_view c v (p + 1) (i + 1) (a 1 (by decide)), rd_view c v (p + 2) (i + 2) (a 2 (by decide)), rd_view c v (p + 3) (i + 3) (a 3 (by decide))]
  have h0 := hv 0 (by decide); have h1 := hv 1 (by decide); have h2 := hv 2 (by decide); have h3 := hv 3 (by decide)
  rw [Nat.add_zero] at h0; rw [h0, h1, h2, h3]
  simp only [le4, Path.four, List.getD_cons_zero, List.getD_cons_succ, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.toUInt8, UInt8.toNat_ofNat']; omega
def none' : Cells := fun _ => 0
theorem zero_slice {w : Mem} {a n : Nat} (h : ∀ i, a ≤ i → i < a + n → w i = 0) : slice w a n = List.replicate n 0 := by
  apply List.ext_getElem (by simp [slice]); intro i h1 h2; simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getElem_replicate]; exact h _ (by omega) (by omega)
/-- the first record of all: `drive`, on 384 bytes -/
def begin1 : List UInt8 := rcd 3 15 384 0
/-- `drive` sees nothing at first, and wants to know of the screen -/
theorem first_ok {O S devs w n out} (R : Ours O) (B : Booted O S devs w) (hr : Comes O n ⟨w, []⟩ begin1 out) :
    ∃ m < n, ∃ s c, s.drawn = [] ∧ Goes O m out s c (slice w INFO 24 ++ [S.w, S.h]) ∧ (∀ i, i ≠ 4 → c i = 0) ∧ c 4 = 1 ∧ (∀ i, 2097152 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i ≠ INFO + 24 → i ≠ INFO + 25 → s.mem i = w i) := by
  have z0 : ∀ a k, a + k ≤ INFO → slice w a k = List.replicate k 0 := fun a k h => zero_slice fun i i1 i2 => B.zero i (by simp only [INFO, size] at *; omega) (.inl (by omega)) (.inl (by simp only [INFO, FONT] at *; omega))
  have H : Holds w none' := fun i hi => by rw [z0 _ _ (by simp only [CELLS, INFO]; omega)]; show _ = word 0; decide
  unfold begin1 at hr
  rw [← List.append_nil (rcd 3 15 384 0)] at hr
  have e : slice w 0 (low 384) = seen none' [] := by
    rw [show low 384 = 384 from rfl, z0 _ _ (by decide), seen, List.append_nil, Cells.bytes]
    decide
  have g := run_drive (by decide) (by show O.program 15 (slice w 0 (low 384)) = _; rw [e]; exact R.drive _ (by decide)) (Drive.Long.m_some _) hr
  rw [m_start _ _ rfl, nxt_app, show Drive.iNF (seen none' []) = 0x1300000 from rfl, show Drive.fNT (seen none' []) = 0x1340000 from rfl, cp_0] at g
  have lF : low 0x1340000 = FONT := rfl
  have lI : low (0x1300000 + 24) = INFO + 24 := rfl
  have l2 : low 2 = 2 := rfl
  obtain ⟨m, hm, s2, r1, r2, r3⟩ := run_part (d := []) R [.cp 0x1340000 (0x1300000 + 24) 2] H ⟨⟨.inl (by rw [lI]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); decide⟩, trivial⟩ _ 1 0x1300000 26 (by decide) (by decide) (.inr (by decide)) (.inr (.inr (by decide))) g
  have f2 : slice w FONT 2 = [S.w, S.h] := by have := congrArg (List.take 2) B.font; rw [slice_take _ _ _ _ (by omega)] at this; exact this
  have ef : effect O (w, none') [.cp 0x1340000 (0x1300000 + 24) 2] = (write w (INFO + 24) [S.w, S.h], none') := by simp only [effect, Act.on, lF, lI, l2, f2]
  rw [ef] at r1 r2; dsimp only at r1 r2
  have vw : slice (write w (INFO + 24) [S.w, S.h]) (UInt64.toNat 0x1300000) (UInt64.toNat 26) = slice w INFO 24 ++ [S.w, S.h] := by
    show slice (write w (INFO + 24) [S.w, S.h]) INFO (24 + 2) = _
    rw [slice_append, slice_other _ _ _ _ _ (.inl (by omega))]; congr 1
  rw [vw] at r1
  exact ⟨m, by omega, s2, _, r3, r1, fun i hi => set_other _ _ _ _ hi, set_same .., fun i i1 i2 i3 i4 => by rw [r2.at i i1 i2, write_off _ _ _ _ (by simp; omega)]⟩
theorem wipe_app (f : Nat) (x : List UInt8) (h w : UInt64) : ∀ (y : UInt64) (o : List UInt8), Drive.wipe f x y h w o = o ++ Drive.wipe f x y h w [] := by
  induction f with
  | zero => intro y o; simp [Drive.wipe]
  | succ f ih => intro y o; rw [Drive.wipe, Drive.wipe]; split
                 · rw [ih, ih (o := Drive.rcd ..), rcd_eq, rcd_eq (o := []), nil_app, List.append_assoc]
                 · simp
/-- the screen is black -/
theorem wipe_ok {O : Outside} (hS : Short O) {x : List UInt8} (h wd : UInt64) (hO : wd.toNat ≤ O.wide ∧ h.toNat ≤ O.high) (hh : h.toNat ≤ 65536) (hw : wd.toNat ≤ 65536) (f : Nat) : ∀ {n s c out r} (y : UInt64), Holds s.mem c → y.toNat ≤ h.toNat → h.toNat ≤ y.toNat + 64 * f → (∀ i, CACHE ≤ i → i < CACHE + 4194304 → s.mem i = 0) →
    (∀ Y X, Y < y.toNat → X < wd.toNat → lit s.drawn Y X = some 0) → Comes O n s (Drive.wipe f x y h wd [] ++ r) out → ∃ m ≤ n, ∃ d, (∀ Y X, Y < h.toNat → X < wd.toNat → lit d Y X = some 0) ∧ Comes O m ⟨s.mem, d⟩ r out := by
  induction f with
  | zero => intro n s c out r y H h1 h2 hz hl hr; exact ⟨n, Int.le_refl _, s.drawn, fun Y X a b => hl Y X (by omega) b, hr⟩
  | succ f ih =>
    intro n s c out r y H h1 h2 hz hl hr
    rw [Drive.wipe] at hr
    by_cases q : y < h
    · rw [if_pos q, wipe_app, show Drive.rcd x (6 + 256 * wd) 0x1C00000 y (Drive.least x 64 (h - y)) [] = bytes [.draw wd 0x1C00000 y (Drive.least x 64 (h - y))] from draw_b x wd _ y _ [], List.append_assoc] at hr
      rw [lt64] at q
      have hd : (h - y).toNat = h.toNat - y.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
      have ln : (Drive.least x 64 (h - y)).toNat = min 64 (h.toNat - y.toNat) := by
        unfold Drive.least; split
        · rename_i z; rw [lt64, hd] at z; rw [show UInt64.toNat 64 = 64 from rfl] at *; omega
        · rename_i z; rw [lt64, hd] at z; rw [show UInt64.toNat 64 = 64 from rfl] at z; rw [hd]; omega
      generalize Drive.least x 64 (h - y) = k at hr ln
      have lC : low 0x1C00000 = CACHE := rfl
      have mul : k.toNat * wd.toNat ≤ 4194304 := Nat.le_trans (Nat.mul_le_mul (show k.toNat ≤ 64 by omega) hw) (by decide)
      obtain ⟨H1, m, hm, g⟩ := run_more (O := O) (d := s.drawn) hS (.draw wd 0x1C00000 y k) [] H ⟨⟨by show wd.toNat < 16777216 ∧ wd.toNat ≤ _ ∧ low y + low k ≤ _; rw [low_of y (by omega), low_of k (by omega)]; have := hO.1; have := hO.2; omega, by show low _ + low _ * wd.toNat ≤ _; rw [lC, low_of k (by omega)]; simp only [CACHE, size]; omega⟩, trivial⟩ hr
      have zs : slice s.mem CACHE (k.toNat * wd.toNat) = List.replicate (k.toNat * wd.toNat) 0 := zero_slice fun i i1 i2 => hz i i1 (by omega)
      have g : Comes O m ⟨s.mem, (wd.toNat, y.toNat, List.replicate (k.toNat * wd.toNat) 0) :: s.drawn⟩ (Drive.wipe f x (y + 64) h wd [] ++ r) out := by
        have e : drew O (s.mem, c) [.draw wd 0x1C00000 y k] ++ s.drawn = (wd.toNat, y.toNat, List.replicate (k.toNat * wd.toNat) 0) :: s.drawn := by
          simp only [drew, Act.drawn, lC]; rw [low_of y (by omega), low_of k (by omega), zs]; rfl
        rw [e] at g; exact g
      have y64 : (y + 64).toNat = y.toNat + 64 := by rw [UInt64.toNat_add, show UInt64.toNat 64 = 64 from rfl]; omega
      have dark : ∀ Y X, Y < y.toNat + k.toNat → X < wd.toNat → lit ((wd.toNat, y.toNat, List.replicate (k.toNat * wd.toNat) 0) :: s.drawn) Y X = some 0 := fun Y X y1 x1 => by
        rw [lit]; split
        · rename_i q; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
        · rename_i q; refine hl Y X (Nat.lt_of_not_le fun z => q ⟨z, x1, ?_⟩) x1
          rw [List.length_replicate]
          have : (Y - y.toNat + 1) * wd.toNat ≤ k.toNat * wd.toNat := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
      by_cases last : y.toNat + 64 ≤ h.toNat
      · obtain ⟨m2, hm2, d, d1, d2⟩ := ih (s := ⟨s.mem, (wd.toNat, y.toNat, List.replicate (k.toNat * wd.toNat) 0) :: s.drawn⟩) (y + 64) H (by omega) (by omega) hz (fun Y X a b => dark Y X (by omega) b) g
        exact ⟨m2, by omega, d, d1, d2⟩
      · have stop : Drive.wipe f x (y + 64) h wd [] = [] := by
          cases f with
          | zero => rfl
          | succ f => rw [Drive.wipe, if_neg (by rw [lt64]; omega)]
        rw [stop, nil_app] at g
        exact ⟨m, by omega, _, fun Y X a b => dark Y X (by omega) b, g⟩
    · rw [if_neg q, nil_app] at hr; rw [lt64] at q
      exact ⟨n, Int.le_refl _, s.drawn, fun Y X a b => hl Y X (by omega) b, hr⟩
/-- the entries that the first `k` devices give -/
def upTo (O : Outside) (devs : List Device) (k : Nat) : List (Volume × UInt64 × UInt64) := (devs.zipIdx.take k).filterMap fun (d, i) => volumeOf O i d
/-- after `k` devices -/
structure Scanned (O : Outside) (S : Display) (devs : List Device) (w0 : Mem) (k : Nat) (w : Mem) (c : Cells) : Prop where
  cols : c 5 = S.look.c.toUInt64
  rows : c 6 = S.look.r.toUInt64
  long : (c 7).toNat = (Step.start S.look.c S.look.r).length
  cmd : c 9 = 0
  heads : (c 31).toNat = 1 + 15 * min 254 (upTo O devs k).length
  w1 : c 33 = S.w.toUInt64
  h1 : c 34 = S.h.toUInt64
  red : c 36 = if S.look.red then 1 else 0
  dark : c 37 = 0
  vols : (c 39).toNat = min 255 (upTo O devs k).length
  many : (c 42).toNat = devs.length
  same : ∀ i, INFO + 26 ≤ i → i < HED ∨ SEC + 65536 ≤ i → i < ST ∨ ST + 8 ≤ i → w i = w0 i
  state : slice w ST (Step.start S.look.c S.look.r).length = Step.start S.look.c S.look.r
  head : slice w HED (1 + 15 * min 254 (upTo O devs k).length) = (min 255 (upTo O devs k).length).toUInt8 :: ((upTo O devs k).take 254).flatMap fun e => Path.info e.1
  map : ∀ j < min 254 (upTo O devs k).length, slice w (MAP + 16 * j) 16 = word ((upTo O devs k).getD j (unread, 0, 0)).2.1 ++ word ((upTo O devs k).getD j (unread, 0, 0)).2.2
  free : ∀ i, MAP + 16 * min 254 (upTo O devs k).length ≤ i → i < MAP + 4064 → w i = 0
theorem least_nat (x : List UInt8) (a b : UInt64) : (Drive.least x a b).toNat = min a.toNat b.toNat := by unfold Drive.least; split <;> (rename_i h; rw [lt64] at h; omega)
/-- **a screen that `drive` takes**: letters of at least one point; red first or blue first; lines of at most 65536 bytes, and at most so many; its memory holds them; 47 letters fit into a line, and 16 lines of letters below each other -/
structure Suits (S : Display) : Prop where
  letter : 0 < S.w.toNat ∧ 0 < S.h.toNat
  order : S.order ≤ 1
  lines : 4 * S.step ≤ 65536 ∧ S.high ≤ 65536
  room : S.high * (4 * S.step) ≤ S.room ∧ S.wide ≤ S.step
  cols : 47 ≤ S.wide / S.w.toNat
  rows : 16 ≤ S.high / S.h.toNat
/-- **the screen**: either it does not suit, and the machine stops, or it is black now, and the devices are next -/
theorem screen_ok {O S devs w0 n s c out} (R : Ours O) (B : Booted O S devs w0) (hr : Goes O n out s c (slice w0 INFO 24 ++ [S.w, S.h])) (c0 : ∀ i, i ≠ 4 → c i = 0) (c4 : c 4 = 1)
    (W : ∀ i, 2097152 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i ≠ INFO + 24 → i ≠ INFO + 25 → s.mem i = w0 i) (hd : s.drawn = []) :
    (out = none ∧ ¬Suits S) ∨ S.look.Ok ∧ 45 ≤ S.look.c.toNat ∧ 6 ≤ S.look.r.toNat ∧ ∃ m ≤ n, ∃ s2 c2 x sz, (∀ Y X, Y < S.look.high → X < S.look.wide → lit s2.drawn Y X = some 0) ∧ Holds s2.mem c2 ∧ Scanned O S devs w0 0 s2.mem c2 ∧ sz = c2 7 ∧ Comes O m s2 (Drive.dev x 0 (c2 42) sz []) out := by
  obtain ⟨H, hr⟩ := hr
  rw [m_screen _ _ c4] at hr
  generalize hv : slice w0 INFO 24 ++ [S.w, S.h] = v at hr
  have num := B.numbers
  have fw := B.few
  have get : ∀ (i j : Nat) (x : Nat), i < 6 → j < 4 → [S.wide, S.high, S.step, S.order, S.room, devs.length][i]? = some x → v.getD (4 * i + j) 0 = (le4 x).getD j 0 := fun i j x hi hj hx => by
    rw [← hv, B.screen]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have a1 : (Drive.l4 (seen c v) 384).toNat = S.wide := l4_four c v 384 0 _ rfl (by omega) num.1 fun j hj => get 0 j _ (by omega) hj rfl
  have a2 : (Drive.l4 (seen c v) 388).toNat = S.high := l4_four c v 388 4 _ rfl (by omega) num.2.1 fun j hj => get 1 j _ (by omega) hj rfl
  have a3 : (Drive.l4 (seen c v) 392).toNat = S.step := l4_four c v 392 8 _ rfl (by omega) num.2.2.1 fun j hj => get 2 j _ (by omega) hj rfl
  have a4 : (Drive.l4 (seen c v) 396).toNat = S.order := l4_four c v 396 12 _ rfl (by omega) num.2.2.2.1 fun j hj => get 3 j _ (by omega) hj rfl
  have a5 : (Drive.l4 (seen c v) 400).toNat = S.room := l4_four c v 400 16 _ rfl (by omega) num.2.2.2.2 fun j hj => get 4 j _ (by omega) hj rfl
  have a6 : (Drive.l4 (seen c v) 404).toNat = devs.length := l4_four c v 404 20 _ rfl (by omega) (by omega) fun j hj => get 5 j _ (by omega) hj rfl
  have a7 : rd (seen c v) 408 = S.w.toUInt64 := by rw [rd_view c v 408 24 rfl, ← hv, B.screen]; rfl
  have a8 : rd (seen c v) 409 = S.h.toUInt64 := by rw [rd_view c v 409 25 rfl, ← hv, B.screen]; rfl
  unfold Drive.screen at hr; dsimp only at hr
  rw [a7, a8] at hr
  generalize Drive.l4 (seen c v) 384 = px at *; generalize Drive.l4 (seen c v) 388 = ph at *; generalize Drive.l4 (seen c v) 392 = pw at *
  generalize Drive.l4 (seen c v) 396 = pf at *; generalize Drive.l4 (seen c v) 400 = pb at *; generalize Drive.l4 (seen c v) 404 = pn at *
  have wt := S.w.toNat_lt; have ht := S.h.toNat_lt
  have w4 : (pw * 4).toNat = 4 * S.step := by rw [UInt64.toNat_mul, a3, show UInt64.toNat 4 = 4 from rfl]; omega
  have p4 : (px * 4).toNat = 4 * S.wide := by rw [UInt64.toNat_mul, a1, show UInt64.toNat 4 = 4 from rfl]; omega
  have z8 : ∀ b : UInt8, (b.toUInt64 == 0) = decide (b.toNat = 0) := fun b => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt8.toNat_toUInt64]; rfl
  by_cases su : ¬Suits S
  · left; split at hr
    · exact ⟨halts _ hr, su⟩
    rename_i q
    simp only [Bool.or_eq_true, not_or, z8, decide_eq_true_eq, lt64, w4, p4, UInt64.toNat_div, a1, a2, a3, a4, a5, UInt8.toNat_toUInt64, UInt64.reduceToNat] at q
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩ := q
    refine absurd ⟨by omega, by omega, by omega, ⟨Nat.le_of_not_lt fun z => b6 ?_, by omega⟩, by omega, by omega⟩ su
    rw [UInt64.toNat_mul, w4, a2, Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_not_lt b5) (Nat.le_of_not_lt b4)) (by decide))]; exact z
  have su : Suits S := Classical.not_not.1 su
  right
  have b1 := su.letter.1; have b2 := su.letter.2; have b3 := su.order; obtain ⟨b4, b5⟩ := su.lines; obtain ⟨b6, b7⟩ := su.room; have b8 := su.cols; have b9 := su.rows
  rw [if_neg (by
    simp only [Bool.or_eq_true, not_or, z8, decide_eq_true_eq, lt64, w4, p4, UInt64.toNat_div, a1, a2, a3, a4, a5, UInt8.toNat_toUInt64, UInt64.reduceToNat]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩, by omega⟩, by omega⟩, by omega⟩
    rw [UInt64.toNat_mul, w4, a2, Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul b5 b4) (by decide))]; exact Nat.not_lt.2 b6)] at hr
  have dw : S.wide / S.w.toNat * S.w.toNat ≤ S.wide := Nat.div_mul_le_self _ _
  have dh : S.high / S.h.toNat * S.h.toNat ≤ S.high := Nat.div_mul_le_self _ _
  have dw2 : S.wide / S.w.toNat ≤ S.wide := Nat.div_le_self _ _
  have dh2 : S.high / S.h.toNat ≤ S.high := Nat.div_le_self _ _
  have t8 : ∀ m : Nat, m < 256 → m.toUInt8.toNat = m := fun m h => by simp [Nat.toUInt8]; omega
  have Lc : S.look.c.toNat = min (S.wide / S.w.toNat - 2) 253 := t8 _ (by unfold Screen.colsOf; omega)
  have Lr : S.look.r.toNat = min (min (S.high / S.h.toNat) 255) (30000 / (S.look.c.toNat + 2)) := by rw [Lc]; exact t8 _ (by unfold Screen.rowsOf; omega)
  have r1 : 117 ≤ 30000 / (S.look.c.toNat + 2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have r2 : S.look.r.toNat * (S.look.c.toNat + 2) ≤ 30000 := Nat.le_trans (Nat.mul_le_mul_right _ (show _ ≤ 30000 / (S.look.c.toNat + 2) by omega)) (Nat.div_mul_le_self _ _)
  have cn : (Drive.least (seen c v) (px / S.w.toUInt64 - 2) 253).toNat = S.look.c.toNat := by
    have d : (px / S.w.toUInt64).toNat = S.wide / S.w.toNat := by rw [UInt64.toNat_div, a1, UInt8.toNat_toUInt64]
    rw [least_nat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [d]; show 2 ≤ _; omega)), d, Lc]; rfl
  have ce : Drive.least (seen c v) (px / S.w.toUInt64 - 2) 253 = S.look.c.toUInt64 := UInt64.toNat_inj.1 (by rw [cn, UInt8.toNat_toUInt64])
  have c2 : (S.look.c.toUInt64 + 2).toNat = S.look.c.toNat + 2 := by rw [UInt64.toNat_add, UInt8.toNat_toUInt64, show UInt64.toNat 2 = 2 from rfl]; omega
  have re : Drive.least (seen c v) (Drive.least (seen c v) (ph / S.h.toUInt64) 255) (30000 / (S.look.c.toUInt64 + 2)) = S.look.r.toUInt64 := UInt64.toNat_inj.1 (by
    rw [least_nat, least_nat, UInt64.toNat_div, UInt64.toNat_div, c2, a2, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, Lr, show UInt64.toNat 30000 = 30000 by simp only [UInt64.reduceToNat], show UInt64.toNat 255 = 255 from rfl])
  rw [ce, re] at hr
  have lc := S.look.c.toNat_lt; have lr := S.look.r.toNat_lt
  have mm : S.look.r.toNat * (S.look.c.toNat + 2) ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have sz : (10 + S.look.r.toUInt64 * (S.look.c.toUInt64 + 2) * 2).toNat = 10 + S.look.r.toNat * (S.look.c.toNat + 2) * 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, c2, UInt8.toNat_toUInt64, show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 10 = 10 from rfl]; omega
  have K : S.look.Ok := by
    have rowe : S.look.r.toNat * S.look.row = S.look.r.toNat * (S.look.c.toNat + 2) * 2 := by unfold Look.row Look.cells; rw [Nat.mul_left_comm, Nat.mul_comm]
    refine ⟨by omega, by show 0 < S.w.toNat; omega, by show 0 < S.h.toNat; omega, B.font'.1, B.font'.2, ?_, ?_, ?_, by rw [rowe]; omega⟩
    · show (S.look.c.toNat + 2) * S.w.toNat * 4 ≤ 4 * S.step
      have := Nat.mul_le_mul_right S.w.toNat (show S.look.c.toNat + 2 ≤ S.wide / S.w.toNat by omega); omega
    · show 4 * S.step ≤ 65536; omega
    · show S.look.r.toNat * S.h.toNat ≤ S.high
      have := Nat.mul_le_mul_right S.h.toNat (show S.look.r.toNat ≤ S.high / S.h.toNat by omega); omega
  refine ⟨K, by omega, by omega, ?_⟩
  generalize hz : 10 + S.look.r.toUInt64 * (S.look.c.toUInt64 + 2) * 2 = z at hr sz
  rw [dev_app, wipe_app, sTA_eq, ce_0, ce_b, ce_b, ce_b, ce_b, ce_b, ce_b, ce_b, ce_b, pk_b, List.append_assoc] at hr
  simp only [List.cons_append, nil_app'] at hr
  have wl := word_len
  have lS : low 0x1400000 = ST := rfl
  generalize hW : S.look.c.toUInt64 + S.look.r.toUInt64 * 256 + 83886080 = V at hr
  have we : word V = [S.look.c, S.look.r, 0, 5, 0, 0, 0, 0] := by
    rw [head_word S.look.c.toNat S.look.r.toNat 0 5 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) V (by
      rw [← hW]; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega)]
    simp [Nat.toUInt8]
  obtain ⟨H1, m, hm, g⟩ := run_more (d := s.drawn) R.short (.ce 42 pn) [.ce 36 (1 - pf), .ce 35 (pw * 4), .ce 34 S.h.toUInt64, .ce 33 S.w.toUInt64, .ce 31 1, .ce 7 z, .ce 6 S.look.r.toUInt64, .ce 5 S.look.c.toUInt64, .pk 0x1400000 V] H
    ⟨⟨by show UInt64.toNat 42 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 36 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 35 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 34 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 33 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 31 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 7 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 6 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 5 < 48; decide, trivial⟩, ⟨.inl (by rw [lS]; decide), by show low 0x1400000 + 8 ≤ _; decide⟩, trivial⟩ hr
  generalize hw : write (write (write (write (write (write (write (write (write (write s.mem (CELLS + 336) (word pn)) (CELLS + 288) (word (1 - pf))) (CELLS + 280) (word (pw * 4))) (CELLS + 272) (word S.h.toUInt64)) (CELLS + 264) (word S.w.toUInt64)) (CELLS + 248) (word 1)) (CELLS + 56) (word z)) (CELLS + 48) (word S.look.r.toUInt64)) (CELLS + 40) (word S.look.c.toUInt64)) ST (word V) = w2
  generalize hc : set (set (set (set (set (set (set (set (set c 42 pn) 36 (1 - pf)) 35 (pw * 4)) 34 S.h.toUInt64) 33 S.w.toUInt64) 31 1) 7 z) 6 S.look.r.toUInt64) 5 S.look.c.toUInt64 = c2
  have ef : effect O (s.mem, c) [.ce 42 pn, .ce 36 (1 - pf), .ce 35 (pw * 4), .ce 34 S.h.toUInt64, .ce 33 S.w.toUInt64, .ce 31 1, .ce 7 z, .ce 6 S.look.r.toUInt64, .ce 5 S.look.c.toUInt64, .pk 0x1400000 V] = (w2, c2) := by rw [← hw, ← hc]; rfl
  rw [ef] at H1 g; dsimp only at H1 g
  have g : Comes O m ⟨w2, s.drawn⟩ (Drive.wipe 1024 (seen c v) 0 ph (pw * 4) [] ++ Drive.dev (seen c v) 0 pn z []) out := g
  have X : ∀ i, INFO + 26 ≤ i → i < ST ∨ ST + 8 ≤ i → w2 i = w0 i := fun i i1 i2 => by
    simp only [INFO] at i1
    rw [← hw, write_off _ _ _ _ (by rw [wl]; omega)]
    repeat rw [write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega)]
    exact W i (by omega) (.inr (by simp only [CELLS]; omega)) (by simp only [INFO]; omega) (by simp only [INFO]; omega)
  have Z : ∀ i, INFO + 65536 ≤ i → i < size → i < FONT ∨ FONT + 65536 ≤ i → i < ST ∨ ST + 8 ≤ i → w2 i = 0 := fun i i1 i2 i3 i4 => (X i (Nat.le_trans (Nat.add_le_add_left (by decide) _) i1) i4).trans (B.zero i i2 (.inr i1) i3)
  have hh0 : ph.toNat ≤ UInt64.toNat 0 + 64 * 1024 := by have : UInt64.toNat 0 = 0 := rfl; omega
  obtain ⟨m2, hm2, d, d1, d2⟩ := wipe_ok (s := ⟨w2, s.drawn⟩) R.short ph (pw * 4) (by rw [B.shown.1, B.shown.2]; omega) (by omega) (by omega) 1024 0 H1 (Nat.zero_le _) hh0 (fun i i1 i2 => Z i (by simp only [CACHE, INFO] at *; omega) (by simp only [CACHE, size] at *; omega) (.inr (by simp only [CACHE, FONT] at *; omega)) (.inr (by simp only [CACHE, ST] at *; omega))) (fun Y X h => absurd h (Nat.not_lt_zero _)) g
  have sl : (Step.start S.look.c S.look.r).length = z.toNat := by rw [sz]; simp [Step.start]; rw [Nat.mul_assoc, show (S.look.c.toNat + 2) * 2 = 2 * S.look.c.toNat + 4 by omega]; omega
  have c2e : ∀ j, j ∉ [42, 36, 35, 34, 33, 31, 7, 6, 5, 4] → c2 j = 0 := fun j hj => by
    rw [← hc]; repeat rw [set_other _ _ _ _ fun z => hj (by rw [z]; decide)]
    exact c0 j fun z => hj (by rw [z]; decide)
  have u0 : upTo O devs 0 = [] := rfl
  have w42 : pn = c2 42 := by rw [← hc]; simp [set]
  refine ⟨m2, by omega, ⟨w2, d⟩, c2, seen c v, z, fun Y X y1 x1 => d1 Y X (by rw [a2]; exact y1) (by rw [w4]; exact x1), H1, ⟨?_, ?_, ?_, c2e 9 (by decide), ?_, ?_, ?_, ?_, c2e 37 (by decide), ?_, ?_, fun i i1 _ i3 => X i i1 i3, ?_, ?_, ?_, fun i i1 i2 => Z i (by simp only [MAP, INFO] at *; omega) (by simp only [MAP, size] at *; omega) (.inl (by simp only [MAP, FONT] at *; omega)) (.inl (by simp only [MAP, ST] at *; omega))⟩, ?_, by rw [← w42]; exact d2⟩
  · rw [← hc]; exact set_same ..
  · rw [← hc]; simp [set]
  · rw [sl, ← hc]; simp [set]
  · rw [u0, ← hc]; simp [set]
  · rw [← hc]; simp [set]
  · rw [← hc]; simp [set]
  · have : c2 36 = 1 - pf := by rw [← hc]; simp [set]
    rw [this]; show 1 - pf = if decide (S.order = 0) = true then 1 else 0
    rcases (by omega : S.order = 0 ∨ S.order = 1) with q | q
    · rw [show pf = 0 from UInt64.toNat_inj.1 (by rw [a4, q]; rfl), q]; rfl
    · rw [show pf = 1 from UInt64.toNat_inj.1 (by rw [a4, q]; rfl), q]; rfl
  · rw [c2e 39 (by decide), u0]; rfl
  · rw [← w42]; exact a6
  · rw [sl, show z.toNat = 8 + (z.toNat - 8) by omega, slice_append, show slice w2 ST 8 = word V by rw [← hw]; have := slice_write (write (write (write (write (write (write (write (write (write s.mem (CELLS + 336) (word pn)) (CELLS + 288) (word (1 - pf))) (CELLS + 280) (word (pw * 4))) (CELLS + 272) (word S.h.toUInt64)) (CELLS + 264) (word S.w.toUInt64)) (CELLS + 248) (word 1)) (CELLS + 56) (word z)) (CELLS + 48) (word S.look.r.toUInt64)) (CELLS + 40) (word S.look.c.toUInt64)) ST (word V); rwa [wl] at this,
      zero_slice fun i i1 i2 => Z i (by simp only [ST, INFO] at *; omega) (by simp only [ST, size] at *; omega) (.inr (by simp only [ST, FONT] at *; omega)) (.inr i1), we, sz]
    show _ = [S.look.c, S.look.r, 0, 5, 0, 0, 0, 0, 0, 0] ++ List.replicate _ 0
    rw [show 10 + S.look.r.toNat * (S.look.c.toNat + 2) * 2 - 8 = 2 + S.look.r.toNat * (2 * S.look.c.toNat + 4) by rw [Nat.mul_assoc, show (S.look.c.toNat + 2) * 2 = 2 * S.look.c.toNat + 4 by omega]; omega, ← List.replicate_append_replicate]; rfl
  · rw [u0, zero_slice fun i i1 i2 => Z i (by simp only [HED, INFO] at *; omega) (by simp only [HED, size] at *; simp at i2; omega) (.inl (by simp only [HED, FONT] at *; simp at i2; omega)) (.inl (by simp only [HED, ST] at *; simp at i2; omega))]; rfl
  · intro j hj; rw [u0] at hj; simp at hj
  · rw [← hc]; simp [set]
end Base
