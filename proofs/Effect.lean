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
/-- what must be so before it: the cells are not touched but by `ce`, and numbers are not too big -/
def Act.fine (O : Outside) (w : Mem × Cells) : Act → Prop
  | .cp _ b n => CELLS + 384 ≤ low b ∨ low b + low n ≤ CELLS
  | .pk a _ => CELLS + 384 ≤ low a ∨ low a + 8 ≤ CELLS
  | .ce i _ => i.toNat < 48 | .prog p _ => low p ≠ 15
  | .load d s n => ∀ l, O.fetch (low d) (low s) (low n) = some l → l.length = low n
  | .draw z .. => z.toNat < 16777216
/-- what must have been so, because the base did it -/
def Act.was : Act → Prop
  | .cp a b n => low a + low n ≤ size ∧ low b + low n ≤ size | .pk a _ => low a + 8 ≤ size | .ce .. => True | .prog _ n => low n ≤ 1048576 | .load _ _ n => low n ≤ 65536
  | .draw z a _ n => low a + low n * z.toNat ≤ size
def effect (O : Outside) (w : Mem × Cells) : List Act → Mem × Cells | [] => w | a :: l => effect O (a.on O w) l
def drew (O : Outside) (w : Mem × Cells) : List Act → List (Nat × Nat × List UInt8) | [] => [] | a :: l => drew O (a.on O w) l ++ a.drawn w
def allFine (O : Outside) (w : Mem × Cells) : List Act → Prop | [] => True | a :: l => a.fine O w ∧ (a.was → allFine O (a.on O w) l)
def bytes (l : List Act) : List UInt8 := l.flatMap Act.bytes
theorem obeys_fuel {O n s r out} (h : obeys O n s r = some out) : 0 < n := by cases n with | zero => simp [obeys] at h | succ n => omega
theorem run_act {O n w c d r out} (hS : Short O) (a : Act) (h : Holds w c) (hf : a.fine O (w, c)) (hr : obeys O n ⟨w, d⟩ (a.bytes ++ r) = some out) :
    a.was ∧ Holds (a.on O (w, c)).1 (a.on O (w, c)).2 ∧ ∃ k < n, obeys O k ⟨(a.on O (w, c)).1, a.drawn (w, c) ++ d⟩ r = some out := by
  cases a with
  | cp a b n =>
    obtain ⟨k, rfl, h1, h2, hr⟩ := run_cp hr
    exact ⟨⟨h1, h2⟩, h.other _ _ (by rw [slice_len]; exact hf), k, by omega, hr⟩
  | pk a v =>
    obtain ⟨k, rfl, h1, hr⟩ := run_pk hr
    exact ⟨h1, h.other _ _ (by rw [word_len]; exact hf), k, by omega, hr⟩
  | ce i v =>
    have hr : obeys O n ⟨w, d⟩ (cel i v ++ r) = some out := hr
    unfold cel at hr
    obtain ⟨k, rfl, h1, hr⟩ := run_pk hr
    rw [cells_at i hf] at hr
    exact ⟨trivial, h.set i.toNat v, k, by omega, hr⟩
  | prog p n =>
    obtain ⟨k, rfl, h1, hr⟩ := run_run hf hr
    exact ⟨h1, (after_holds h (O.program (low p) (slice w 0 (low n))) (fun l q => hS _ _ _ q)).1, k, by omega, hr⟩
  | load d' s n' =>
    cases n with
    | zero => simp [obeys] at hr
    | succ k =>
      obtain ⟨n1, n2, n3, n4⟩ := rcd_nat 4 d' s n'
      rw [obeys, show Act.bytes (.load d' s n') = rcd 4 d' s n' from rfl, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n3, n4, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)] at hr
      by_cases q : n'.toNat % 4294967296 ≤ 65536
      · rw [if_pos q] at hr; refine ⟨q, ?_⟩
        cases p : O.fetch (low d') (low s) (low n') with
        | none =>
          rw [p] at hr
          have e : cell w 2 ((nat8 (slice w (CELLS + 16) 8) + 1) % 2 ^ 64) = write w (CELLS + 16) (word (c 2 + 1)) := by
            have h2 := h 2 (by decide); rw [show CELLS + 8 * 2 = CELLS + 16 from rfl] at h2
            rw [h2, word_nat, cell_eq _ _ _ (Nat.mod_lt _ (by decide))]; congr 2
            apply UInt64.toNat_inj.1; rw [UInt64.toNat_add]; simp
          simp only [Act.on, p]; refine ⟨h.set 2 _, k, by omega, ?_⟩; dsimp only at hr; rw [e] at hr; exact hr
        | some l =>
          rw [p] at hr; simp only [Act.on, p]
          exact ⟨h.other _ _ (.inl (by simp [SEC, CELLS])), k, by omega, hr⟩
      · rw [if_neg q] at hr; simp at hr
  | draw z a y n' =>
    cases n with
    | zero => simp [obeys] at hr
    | succ k =>
      obtain ⟨n1, n2, n3, n4⟩ := rcd_nat (6 + 256 * z) a y n'
      have hf : z.toNat < 16777216 := hf
      have e : (6 + 256 * z).toNat % 4294967296 = 6 + 256 * z.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
      rw [obeys, show Act.bytes (.draw z a y n') = rcd (6 + 256 * z) a y n' from rfl, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n3, n4, e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show (6 + 256 * z.toNat) / 256 = z.toNat by omega, show (6 + 256 * z.toNat) % 256 = 6 by omega] at hr
      by_cases q : a.toNat % 4294967296 + n'.toNat % 4294967296 * z.toNat ≤ size
      · rw [if_pos ⟨rfl, q⟩] at hr; exact ⟨q, h, k, by omega, hr⟩
      · rw [if_neg (fun z => q z.2)] at hr; simp at hr
theorem run_acts {O out r} (hS : Short O) (l : List Act) : ∀ {n w c d}, Holds w c → allFine O (w, c) l → obeys O n ⟨w, d⟩ (bytes l ++ r) = some out →
    Holds (effect O (w, c) l).1 (effect O (w, c) l).2 ∧ ∃ k ≤ n, obeys O k ⟨(effect O (w, c) l).1, drew O (w, c) l ++ d⟩ r = some out := by
  induction l with
  | nil => intro n w c d h _ hr; exact ⟨h, n, Nat.le_refl _, hr⟩
  | cons a l ih =>
    intro n w c d h hf hr
    obtain ⟨w1, h1, k, hk, hr⟩ := run_act hS a h hf.1 (by rw [bytes, List.flatMap_cons, List.append_assoc] at hr; exact hr)
    obtain ⟨h2, k2, hk2, hr⟩ := ih h1 (hf.2 w1) hr
    exact ⟨h2, k2, by omega, by rw [effect, drew, List.append_assoc]; exact hr⟩
end Base
