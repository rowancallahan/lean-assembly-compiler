-- SPDX-License-Identifier: GPL-2.0-only
import Going
/-! # What a list of records does, as a function: so a phase of `drive` is a calculation -/
namespace Base
inductive Act where
  | cp (a b n : UInt64) | pk (a v : UInt64) | ce (i v : UInt64) | prog (p n : UInt64) | load (d s n : UInt64) | draw (z a y n : UInt64)
def Act.bytes : Act → List UInt8
  | .cp a b n => rcd 1 a b n | .pk a v => rcd 2 a v (v >>> 32) | .ce i v => cel i v | .prog p n => rcd 3 p n 0 | .load d s n => rcd 4 d s n | .draw z a y n => rcd (6 + 256 * z) a y n
/-- what the base does, on memory and cells -/
def Act.on (O : Outside) (w : Mem × Cells) : Act → Mem × Cells
  | .cp a b n => (write w.1 (low b) (slice w.1 (low a) (low n)), w.2)
  | .pk a v => (write w.1 (low a) (word v), w.2)
  | .ce i v => (write w.1 (CELLS + 8 * i.toNat) (word v), set w.2 i.toNat v)
  | .prog p n => let r := O.program (low p) (slice w.1 0 (low n)); (after w.1 r, ran w.2 r)
  | .load d s n => match O.fetch (low d) (low s) (low n) with
    | none => (write w.1 (CELLS + 16) (word (w.2 2 + 1)), set w.2 2 (w.2 2 + 1))
    | some l => (write w.1 SEC l, w.2)
  | .draw .. => w
def Act.drawn (w : Mem × Cells) : Act → List (Nat × Nat × List UInt8)
  | .draw z a y n => [(z.toNat, low y, slice w.1 (low a) (low n * z.toNat))] | _ => []
/-- what must be so before it: the cells are not touched but by `ce`, and numbers are not too big; the device is there, and a drawing lies on the screen; and `Act.was` -/
def Act.fine (O : Outside) (w : Mem × Cells) : Act → Prop
  | .cp _ b n => CELLS + 384 ≤ low b ∨ low b + low n ≤ CELLS
  | .pk a _ => CELLS + 384 ≤ low a ∨ low a + 8 ≤ CELLS
  | .ce i _ => i.toNat < 48 | .prog p _ => low p ≠ 15 ∧ low p < MANY
  | .load d s n => (∀ l, O.fetch (low d) (low s) (low n) = some l → l.length = low n) ∧ low d < O.devs
  | .draw z _ y n => z.toNat < 16777216 ∧ z.toNat ≤ O.wide ∧ low y + low n ≤ O.high
/-- so that the base does it and does not stop: all lies inside of the memory, nothing is copied onto itself, and no input is too long -/
def Act.was : Act → Prop
  | .cp a b n => (low a + low n ≤ size ∧ low b + low n ≤ size) ∧ (low a + low n ≤ low b ∨ low b + low n ≤ low a) | .pk a _ => low a + 8 ≤ size | .ce .. => True | .prog _ n => low n ≤ 1048576 | .load _ _ n => low n ≤ 65536
  | .draw z a _ n => low a + low n * z.toNat ≤ size
def effect (O : Outside) (w : Mem × Cells) : List Act → Mem × Cells | [] => w | a :: l => effect O (a.on O w) l
def drew (O : Outside) (w : Mem × Cells) : List Act → List (Nat × Nat × List UInt8) | [] => [] | a :: l => drew O (a.on O w) l ++ a.drawn w
def allFine (O : Outside) (w : Mem × Cells) : List Act → Prop | [] => True | a :: l => (a.fine O w ∧ a.was) ∧ allFine O (a.on O w) l
def bytes (l : List Act) : List UInt8 := l.flatMap Act.bytes
theorem run_act {O n w c d r out} (hS : Short O) (a : Act) (h : Holds w c) (hf : a.fine O (w, c)) (hw : a.was) (hr : Comes O n ⟨w, d⟩ (a.bytes ++ r) out) :
    Holds (a.on O (w, c)).1 (a.on O (w, c)).2 ∧ ∃ k < n, Comes O k ⟨(a.on O (w, c)).1, a.drawn (w, c) ++ d⟩ r out := by
  cases a with
  | cp a b n' => exact ⟨h.other _ _ (by rw [slice_len]; exact hf), n - 1, by omega, run_cp hw.1.1 hw.1.2 hw.2 hr⟩
  | pk a v => exact ⟨h.other _ _ (by rw [word_len]; exact hf), n - 1, by omega, run_pk hw hr⟩
  | ce i v =>
    have hr : Comes O n ⟨w, d⟩ (cel i v ++ r) out := hr
    unfold cel at hr
    have hf : i.toNat < 48 := hf
    have hr := run_pk (by rw [cells_at i hf]; simp only [CELLS, size]; omega) hr
    rw [cells_at i hf] at hr
    exact ⟨h.set i.toNat v, n - 1, by omega, hr⟩
  | prog p n' => exact ⟨(after_holds h (O.program (low p) (slice w 0 (low n'))) (fun l q => hS _ _ _ q)).1, n - 1, by omega, run_run hf.1 hf.2 hw hr⟩
  | load d' s n' =>
    obtain ⟨n1, n2, n3, n4⟩ := rcd_nat 4 d' s n'
    have hw : n'.toNat % 4294967296 ≤ 65536 := hw
    have st : ∀ k, obeys O (k + 1) ⟨w, d⟩ (Act.bytes (.load d' s n') ++ r) = _ := fun k => by
      rw [obeys, show Act.bytes (.load d' s n') = rcd 4 d' s n' from rfl, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n3, n4, if_neg (by rw [rcd_len]; decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos ⟨hw, hf.2⟩]
    cases p : O.fetch (low d') (low s) (low n') with
    | none =>
      have e : cell w 2 ((nat8 (slice w (CELLS + 16) 8) + 1) % 2 ^ 64) = write w (CELLS + 16) (word (c 2 + 1)) := by
        have h2 := h 2 (by decide); rw [show CELLS + 8 * 2 = CELLS + 16 from rfl] at h2
        rw [h2, word_nat, cell_eq _ _ _ (Nat.mod_lt _ (by decide))]; congr 2
        apply UInt64.toNat_inj.1; rw [UInt64.toNat_add]; simp
      simp only [Act.on, p]; refine ⟨h.set 2 _, n - 1, by omega, hr.next fun k => ?_⟩
      rw [st, p]; dsimp only; rw [e]; rfl
    | some l =>
      simp only [Act.on, p]
      refine ⟨h.other _ _ (.inl (by simp [SEC, CELLS])), n - 1, by omega, hr.next fun k => ?_⟩
      rw [st, p]; rfl
  | draw z a y n' =>
    obtain ⟨n1, n2, n3, n4⟩ := rcd_nat (6 + 256 * z) a y n'
    obtain ⟨hf, hz, hy⟩ : z.toNat < 16777216 ∧ z.toNat ≤ O.wide ∧ y.toNat % 4294967296 + n'.toNat % 4294967296 ≤ O.high := hf
    have hw : a.toNat % 4294967296 + n'.toNat % 4294967296 * z.toNat ≤ size := hw
    have e : (6 + 256 * z).toNat % 4294967296 = 6 + 256 * z.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
    refine ⟨h, n - 1, by omega, hr.next fun k => ?_⟩
    rw [obeys, show Act.bytes (.draw z a y n') = rcd (6 + 256 * z) a y n' from rfl, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n3, n4, e, if_neg (by rw [rcd_len]; decide), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show (6 + 256 * z.toNat) / 256 = z.toNat by omega, show (6 + 256 * z.toNat) % 256 = 6 by omega, if_pos ⟨rfl, hw, hz, hy⟩]; rfl
theorem run_acts {O out r} (hS : Short O) (l : List Act) : ∀ {n w c d}, Holds w c → allFine O (w, c) l → Comes O n ⟨w, d⟩ (bytes l ++ r) out →
    Holds (effect O (w, c) l).1 (effect O (w, c) l).2 ∧ ∃ k ≤ n, Comes O k ⟨(effect O (w, c) l).1, drew O (w, c) l ++ d⟩ r out := by
  induction l with
  | nil => intro n w c d h _ hr; exact ⟨h, n, by omega, hr⟩
  | cons a l ih =>
    intro n w c d h hf hr
    obtain ⟨h1, k, hk, hr⟩ := run_act hS a h hf.1.1 hf.1.2 (by rw [bytes, List.flatMap_cons, List.append_assoc] at hr; exact hr)
    obtain ⟨h2, k2, hk2, hr⟩ := ih h1 hf.2 hr
    exact ⟨h2, k2, by omega, by rw [effect, drew, List.append_assoc]; exact hr⟩
end Base
