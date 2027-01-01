-- SPDX-License-Identifier: GPL-2.0-only
import Pressed
/-! # Record 9: the base calls around.S rightly
around.S gets the context's place, the real place of the page tables and the way back; afterwards the base takes out of the page tables what the processor has marked in them. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
/-! ## The marks of the processor: bits 5 and 6 of an entry, used and written -/
theorem mask_word (x : UInt64) (i : Nat) (hi : i < 8) : (word (x &&& 0xFFFFFFFFFFFFFF9F)).getD i 0 = (word x).getD i 0 &&& (if i = 0 then 0x9F else 0xFF) := by
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  apply UInt8.toBitVec_inj.1
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [word, four]
  all_goals (rw [BitVec.ushiftRight_and_distrib, BitVec.setWidth_and]; rfl)
theorem ff (b : UInt8) : b &&& 0xFF = b := by
  apply UInt8.toBitVec_inj.1; exact BitVec.and_allOnes
/-- nano's page tables have neither mark -/
theorem ent_clean (p : Box.Places) (g : p.Good) (i : Nat) : (Box.ent p i / 32) % 4 = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g.aligned
  unfold Box.ent; repeat' split
  all_goals omega
/-- so taking the marks out of them changes nothing -/
theorem tables_clean (p : Box.Places) (h : p.Small) (g : p.Good) (i : Nat) (hi : i < 16384) : (Box.m p.write).getD i 0 &&& kept i = (Box.m p.write).getD i 0 := by
  unfold kept; by_cases z : i % 8 = 0
  · have b := (Box.blocks 8 (fun i => Box.le8 (Box.ent p i)) 2048 (fun _ => rfl)).2 (i / 8) 0 (by omega) (by decide)
    rw [if_pos z, (Box.tables_eq p h).1 g, show i = i / 8 * 8 + 0 by omega, b]
    have all : ∀ (n : Nat), n < 256 → (n / 32) % 4 = 0 → UInt8.ofNat n &&& 0x9F = UInt8.ofNat n := by decide +kernel
    have e := all (Box.ent p (i / 8) % 256) (Nat.mod_lt _ (by decide)) (by have := ent_clean p g (i / 8); omega)
    have q : UInt8.ofNat (Box.ent p (i / 8) % 256) = UInt8.ofNat (Box.ent p (i / 8)) := UInt8.toNat_inj.1 (by simp)
    rw [q] at e; exact e
  · rw [if_neg z]; exact ff _
/-! ## The code -/
def enterCode : List Ins := [.num 0 Code.OWN, .cmp 8 0, .jcc atLeast Code.stop, .cmp 1 0, .jcc atLeast Code.stop, .num 0 Code.W, .add 8 0, .mov 2 1, .add 2 0, .ld 0 11 16, .add 2 0, .mov 1 8, .st 11 184 2, .ld 14 11 112, .adr 15 224]
def code224 : List Ins := List.flatten [Code.vars, [.ld 3 11 184, .ld 0 11 16, .sub 3 0, .mov 2 3, .num 0 16384, .add 2 0, .num 1 0xFFFFFFFFFFFFFF9F, .lab 225]]
def code225 : List Ins := [.ld 0 3 0, .and 0 1, .st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 225, .jmp Code.loop]
theorem at_enter : behind Code.enter = enterCode ++ (.jr 14 :: (.lab 224 :: behind 224)) := by decide +kernel
theorem at_224 : behind 224 = code224 ++ behind 225 := by decide +kernel
theorem at_225 : behind 225 = code225 ++ (behind 225).drop code225.length := by decide +kernel
variable [P : Progs] [F : Firm] [S : Scope] [Z : Hist] {T : List Ins → Cpu → Prop}
/-- the marks go: 8 bytes at a time -/
theorem clean_ok {n x : Nat} {c : Cpu} (h1 : c.reg 1 = 0xFFFFFFFFFFFFFF9F) (h3 : (c.reg 3).toNat = x) (h2 : (c.reg 2).toNat = x + 8 * (n + 1)) (lo : Code.REC ≤ x) (hi : x + 8 * (n + 1) ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (a : Nat), (a < x ∨ x + 8 * (n + 1) ≤ a) → c'.mem a = c.mem a) → (∀ (i : Nat), i < 8 * (n + 1) → c'.mem (x + i) = c.mem (x + i) &&& kept i) → Leads T (behind Code.loop) c') : Leads T (behind 225) c := by
  -- the first entry
  have one : ∀ (i : Nat), i < 8 → (word (ld8 c.mem x &&& 0xFFFFFFFFFFFFFF9F)).getD i 0 = c.mem (x + i) &&& kept i := fun i hi => by
    rw [mask_word _ _ hi, word_ld, slice_get _ _ _ _ hi]; unfold kept
    by_cases z : i = 0
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
  induction n generalizing x c with
  | zero =>
    rw [at_225]; apply does; unfold code225; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 8 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    walk [h1, h3, g]
    exact ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, q _ (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) fun i hi => (write_in _ _ _ _ (by rw [word_len]; omega)).trans (one i (by omega))⟩, by omega⟩, by omega⟩
  | succ n ih =>
    rw [at_225]; apply does; unfold code225; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 8 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    walk [h1, h3, g]
    refine ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 8) (by exact h1) (by exact p) (by show (c.reg 2).toNat = _; omega) (by nums; omega) (by nums; omega) ?_ ?_⟩, by omega⟩, by omega⟩
    · intro c' o k; refine q c' (fun a ha => (o a (by omega)).trans (write_off _ _ _ _ (by rw [word_len]; omega))) fun i hi => ?_
      by_cases z : i < 8
      · exact (o _ (by omega)).trans ((write_in _ _ _ _ (by rw [word_len]; exact z)).trans (one i z))
      · have e := k (i - 8) (by omega); rw [show x + 8 + (i - 8) = x + i by omega, show kept (i - 8) = kept i by unfold kept; rw [show (i - 8) % 8 = i % 8 by omega]] at e
        exact e.trans (by congr 1; exact write_off _ _ _ _ (by rw [word_len]; omega))
    · intro i hi; rw [mask_word _ _ hi, word_ld, slice_get _ _ _ _ hi]; unfold kept
      by_cases z : i = 0
      · rw [if_pos z, if_pos (by omega)]
      · rw [if_neg z, if_neg (by omega)]
/-- what comes of record 9: the machine stops, because there is no record, or the memory of `sys` is as `ring` says, and nothing else has changed -/
def Rang (r : List UInt8) (p : Nat) (m : Mem) (d d' : Disks) (l : List Ins) (c : Cpu) : Prop := ((l = behind Code.stop) ∧ (d' = d) ∧ (Home c.mem) ∧ (r.length < 16)) ∨
  ((l = behind Code.loop) ∧ (At (r.drop 16) (p + 16) c) ∧ (Home c.mem) ∧ (d' = d) ∧ (F.ring (nat4 r 0) (nat4 r 4) (view m) (view c.mem)))
/-- the base stands before the jump into around.S: the questions are in the registers; `c`: how it was when the record had been read -/
def Poised (r : List UInt8) (p : Nat) (m : Mem) (l : List Ins) (c2 : Cpu) : Prop := ∃ (c : Cpu), (Got r p m c) ∧ (Home c.mem) ∧ (l = .jr 14 :: (.lab 224 :: behind 224)) ∧ (c2.reg 14 = F.boss) ∧ (c2.reg 15 = place 224) ∧ (c2.reg 1 = UInt64.ofNat (Code.W + nat4 r 0)) ∧ (c2.reg 2 = UInt64.ofNat (Code.W + nat4 r 4) + F.add) ∧ (∀ (a : Nat), (a < Code.V + 184 ∨ Code.V + 192 ≤ a) → c2.mem a = c.mem a) ∧ (ld8 c2.mem (Code.V + 184) = c2.reg 2)
theorem Poised.view {r : List UInt8} {p : Nat} {m : Mem} {l : List Ins} {c2 : Cpu} (h : Poised r p m l c2) : view c2.mem = view m := by
  obtain ⟨c, g, _, _, _, _, _, _, m2, _⟩ := h; rw [← g.mem]; funext i; exact m2 _ (by nums; omega)
theorem poise_ok {r : List UInt8} {p : Nat} {m : Mem} {c : Cpu} (h : Got r p m c) (H : Home c.mem) (ha : nat4 r 0 + 1024 ≤ Code.OWN) (hb : nat4 r 4 + 16384 ≤ Code.OWN) : Leads (Poised r p m) (behind Code.enter) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have ad := H.add; have bo := H.boss; nums at ad bo; have a := h.a; have b := h.b; have ow : Code.OWN = 33554432 := rfl; rw [ow] at ha hb
  have l1 : ¬ (33554432 : UInt64) ≤ c.reg 8 := fun g => by have := UInt64.le_iff_toNat_le.1 g; rw [a] at this; simp only [UInt64.reduceToNat] at this; omega
  have l2 : ¬ (33554432 : UInt64) ≤ c.reg 1 := fun g => by have := UInt64.le_iff_toNat_le.1 g; rw [b] at this; simp only [UInt64.reduceToNat] at this; omega
  have w : ∀ (x : UInt64) (n : Nat), x.toNat = n → n < 33554432 → x + 2382364672 = UInt64.ofNat (Code.W + n) := fun x n e hn => UInt64.toNat_inj.1 (by nums; rw [UInt64.toNat_add, e, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega)
  have e1 := w _ _ a (by omega); have e2 := w _ _ b (by omega)
  refine Leads.mono (T := fun l c2 => (l = .jr 14 :: (.lab 224 :: behind 224)) ∧ (c2.reg 14 = F.boss) ∧ (c2.reg 15 = place 224) ∧ (c2.reg 1 = UInt64.ofNat (Code.W + nat4 r 0)) ∧ (c2.reg 2 = UInt64.ofNat (Code.W + nat4 r 4) + F.add) ∧ (∀ (a : Nat), (a < Code.V + 184 ∨ Code.V + 192 ≤ a) → c2.mem a = c.mem a) ∧ (ld8 c2.mem (Code.V + 184) = c2.reg 2)) ?_ fun l c2 q => ⟨c, h, H, q⟩
  rw [at_enter]; apply does; unfold enterCode Code.OWN
  walk [ba, l1, l2, ad, bo, e1, e2]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, fun a ha => write_off _ _ _ _ (by rw [word_len]; omega), ld_same _ _ _⟩
/-- from there on: `free`: in what `ring` leaves, the page tables have no marks -/
theorem ringed_ok {r : List UInt8} {p : Nat} {m : Mem} {d : Disks} {l : List Ins} {c2 : Cpu} (q : Poised r p m l c2) (ha : nat4 r 0 + 1024 ≤ Code.OWN) (hb : nat4 r 4 + 16384 ≤ Code.OWN)
    (free : ∀ (m9 : Sys.Mem), F.ring (nat4 r 0) (nat4 r 4) (view m) m9 → ∀ (i : Nat), i < 16384 → m9 (nat4 r 4 + i) &&& kept i = m9 (nat4 r 4 + i)) : Flow (Rang r p m d) d l c2 := by
  obtain ⟨c, h, H, rfl, g14, g15, g1, g2, m2, n2⟩ := q
  have ad := H.add; nums at ad; have ow : Code.OWN = 33554432 := rfl; rw [ow] at ha hb
  have v2 : view c2.mem = view m := by rw [← h.mem]; funext i; exact m2 _ (by nums; omega)
  refine .ring (nat4 r 0) (nat4 r 4) g14 g15 (by decide +kernel) g1 g2 (by rw [ow]; exact ha) (by rw [ow]; exact hb) fun c3 m9 B => ?_
  have R := B.ring; rw [v2] at R
  have ad3 : ld8 c3.mem 2159018000 = F.add := by rw [← ad]; exact ld_congr fun a h1 h2 => (B.below a (by nums; omega)).trans (m2 a (by nums; omega))
  have n3 : ld8 c3.mem 2159018168 = UInt64.ofNat (Code.W + nat4 r 4) + F.add := by rw [← g2, ← n2]; exact ld_congr fun a h1 h2 => B.below a (by nums at h1 h2 ⊢; omega)
  have x3 : (2382364672 + UInt64.ofNat (nat4 r 4)).toNat = Code.W + nat4 r 4 := by nums; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  refine .code (U := Rang r p m d d) ?_ fun _ _ h => .now h
  rw [at_224]; apply does; unfold code224; walk [ad3, n3]
  refine clean_ok (n := 2047) (x := Code.W + nat4 r 4) rfl ?_ ?_ (by nums; omega) (by nums; omega) fun c4 o k => ?_
  · exact x3
  · exact add_nat x3 16384 (by nums; simp only [UInt64.reduceToNat]; omega)
  dsimp only at o k
  have fr : ∀ (a : Nat), a < Code.W → (a < Code.V + 184 ∨ Code.V + 192 ≤ a) → c4.mem a = c.mem a := fun a h1 h2 => (o a (by omega)).trans ((B.below a h1).trans (m2 a h2))
  have e9 : view c4.mem = m9 := by
    funext i; by_cases z : i < nat4 r 4 ∨ nat4 r 4 + 16384 ≤ i
    · exact (o (Code.W + i) (by omega)).trans (B.rest i z)
    · have e := k (i - nat4 r 4) (by omega); have q := B.marks (i - nat4 r 4) (by omega); have f := free m9 R (i - nat4 r 4) (by omega)
      rw [show nat4 r 4 + (i - nat4 r 4) = i by omega] at q f; rw [show Code.W + nat4 r 4 + (i - nat4 r 4) = Code.W + i by omega] at e
      exact e.trans (q.trans f)
  refine .now (.inr ⟨rfl, h.at'.spared fun a ha => fr a ?_ ?_, H.keep fun a ha => fr a ?_ ?_, rfl, by rw [e9]; exact R⟩)
  · unfold Spared at ha; nums at ha ⊢; omega
  · unfold Spared at ha; nums at ha ⊢; omega
  · nums at ha ⊢; rw [num_DEV] at ha; omega
  · nums at ha ⊢; rw [num_DEV] at ha; omega
/-- **record 9**: `free`: in what `ring` leaves, the page tables have no marks -/
theorem enter_ok {r : List UInt8} {p : Nat} {m : Mem} {d : Disks} {c : Cpu} (h : Got r p m c) (H : Home c.mem) (ha : nat4 r 0 + 1024 ≤ Code.OWN) (hb : nat4 r 4 + 16384 ≤ Code.OWN)
    (free : ∀ (m9 : Sys.Mem), F.ring (nat4 r 0) (nat4 r 4) (view m) m9 → ∀ (i : Nat), i < 16384 → m9 (nat4 r 4 + i) &&& kept i = m9 (nat4 r 4 + i)) : Flow (Rang r p m d) d (behind Code.enter) c :=
  .code (poise_ok h H ha hb) fun _ _ q => ringed_ok q ha hb free
/-- **from the head of the loop on** -/
theorem does_ring {r : List UInt8} {p : Nat} {d : Disks} {c : Cpu} (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 9) (ha : nat4 r 0 + 1024 ≤ Code.OWN) (hb : nat4 r 4 + 16384 ≤ Code.OWN)
    (free : ∀ (m9 : Sys.Mem), F.ring (nat4 r 0) (nat4 r 4) (view c.mem) m9 → ∀ (i : Nat), i < 16384 → m9 (nat4 r 4 + i) &&& kept i = m9 (nat4 r 4 + i)) : Flow (Rang r p c.mem d) d (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.enter) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 9 Code.enter (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩⟩)) ?_
  intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
  · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, sh⟩)
  · exact enter_ok g (H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)) ha hb free
omit Z in
theorem Flow.mono {T T' : [Hist] → Disks → List Ins → Cpu → Prop} [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow T d l c) (w : ∀ [Hist] (d : Disks) (l : List Ins) (c : Cpu), T d l c → T' d l c) : Flow T' d l c := by
  induction h with
  | now h => exact .now (w _ _ _ h)
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | far a b _ ih => exact .far a b ih
  | ring a b g g' p r1 r2 s1 s2 _ ih => exact .ring a b g g' p r1 r2 s1 s2 ih
omit Z in
theorem Flows.mono {T T' : Disks → List Ins → Cpu → Prop} {d : Disks} {l : List Ins} {c : Cpu} (h : Flows T d l c) (w : ∀ (d : Disks) (l : List Ins) (c : Cpu), T d l c → T' d l c) : Flows T' d l c := by
  induction h with
  | now h => exact .now (w _ _ _ h)
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | far a b _ ih => exact .far a b ih
  | ring a b g g' p r1 r2 s1 s2 _ ih => exact .ring a b g g' p r1 r2 s1 s2 ih
end Sand
