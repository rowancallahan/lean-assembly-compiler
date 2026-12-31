-- SPDX-License-Identifier: GPL-2.0-only
import CarryRecord
/-! # rounds.lean: the content, and all records of a round -/
namespace Carry
open Code Base Asm Files
open Fat (le)
variable {E : Env} {data : List UInt8} {op : Nat} {T : List Order → Prop} {Good : List Order → Prop} {Q : World → Prop}
def oldCode : List Ins := [.cmpi 10 513, .jcc atLeast Rounds.broken, .mov 11 8, .mov 8 9, .mov 9 11, .num 6 Rounds.ONE, .num 2 1, .adr 13 26, .jmp Rounds.ask]
def fillCode : List Ins := [.num 7 Rounds.ONE, .add 7 10, .num 1 512, .sub 1 10, .ld 2 3 16, .num 6 Rounds.NEW, .add 6 11, .lab 27]
theorem at_fresh : behind Rounds.fresh = [.mov 11 9, .num 10 0, .jmp Rounds.fill] ++ (behind Rounds.fresh).drop 3 := by decide +kernel
theorem at_both : behind Rounds.both = oldCode ++ (behind Rounds.both).drop oldCode.length := by decide +kernel
theorem at_26 : behind 26 = [.mov 8 9, .num 11 0, .lab Rounds.fill] ++ behind Rounds.fill := by decide +kernel
theorem at_fill : behind Rounds.fill = fillCode ++ behind 27 := by decide +kernel
theorem at_29 : behind 29 = [.num 6 Rounds.ONE, .num 2 2, .adr 13 25, .jmp Rounds.ask] ++ (behind 29).drop 4 := by decide +kernel
theorem some_len (data : List UInt8) (i n : Nat) : (some' data i n).length = n := by simp [some']
theorem some_get (data : List UInt8) (i n j : Nat) (h : j < n) : (some' data i n).getD j 0 = data.getD (i + j) 0 := by simp [some', List.getD_eq_getElem?_getD, h]
/-- the block at `ONE`: what is there in front of `m`, then the content from `i` on; it is written to block `s` -/
theorem fill_ok {c p b q o k m i s} (A : Spot' E data op c p b q) (h8 : (c.reg 8).toNat = s) (h10 : (c.reg 10).toNat = m) (h11 : (c.reg 11).toNat = i) (m1 : m ≤ 512) (i1 : i < 2 ^ 33) (now : Good o)
    (g : Good (o ++ [.write s (slice c.mem 2187329536 m ++ some' data i (512 - m))])) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', Spot' E data op c' p b q → Leads E Good Q ⟨behind Rounds.record, c', o ++ [.write s (slice c.mem 2187329536 m ++ some' data i (512 - m))], false, k⟩) : Leads E Good Q ⟨behind Rounds.fill, c, o, false, k⟩ := by
  have hl := A.home.long; have hr := A.home.room; have hi := A.hi; have q2 := A.q2
  rw [at_fill]; apply does; unfold fillCode; steps [A.r3, hl]
  refine fill_loop (data := data) (op := op) (512 - m) (y := 2187329536 + m) (i := i) (by exact A.home) (by simp; omega) (by simpa using h11) (by omega) ?_ ?_ ?_ (by omega) (by omega) fun c' s' mm => ?_
  · show (2188378112 + c.reg 11).toNat = _; rw [UInt64.toNat_add, h11]; simp only [UInt64.reduceToNat]; omega
  · show (2187329536 + c.reg 10).toNat = _; rw [UInt64.toNat_add, h10]; simp only [UInt64.reduceToNat]; omega
  · show (512 - c.reg 10).toNat = _; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h10]; exact m1), h10]; rfl
  simp only at mm
  have H : Home E data op c'.mem := by rw [mm]; exact A.home.write (.inl ⟨by omega, by rw [some_len]; omega⟩)
  have r : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 11 → c'.reg j = c.reg j := fun j a b d e f g => by rw [s' j a b e f g]; simp [a, b, d, e, f, g]
  have sl : slice c'.mem 2187329536 512 = slice c.mem 2187329536 m ++ some' data i (512 - m) := by
    have w := slice_write c.mem (2187329536 + m) (some' data i (512 - m)); rw [some_len] at w
    conv => lhs; rw [show 512 = m + (512 - m) by omega]
    rw [slice_append, mm, w, slice_other _ _ _ _ _ (by omega)]
  rw [at_29]; apply does; steps []
  refine ⟨by decide +kernel, ask_ok (b := s) (a := 2187329536) (L := 25) (by exact H) (by simpa using (r 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.r3) (by simpa using (congrArg UInt64.toNat (r 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h8) (by simp) ⟨by omega, by omega⟩ (by omega) (by simp) (by decide +kernel)
    (.inr ⟨by simp, by simp only; rw [sl]; exact g, fun c'' s2 m2 _ => ?_⟩) now q'⟩
  simp only at m2 ⊢; rw [sl]
  have r2 : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 11 → j ≠ 13 → j ≠ 15 → c''.reg j = c.reg j := fun j a b d e f g h l => by rw [s2 j a b f l]; simp only [d, e, h, reduceIte]; exact r j a b d e f g
  refine mark_ok (p := p) (b := b) (q := q) ⟨by rw [m2]; exact H, (r2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.r3, by rw [r2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact A.r5,
    by rw [r2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact A.r14, by rw [r2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact A.r12, A.lo, A.hi, ?_, A.q1, A.q2⟩ fun c3 A3 _ => go c3 A3
  rw [m2, mm, slice_other _ _ _ _ _ (by omega)]; exact A.here
/-! ## 3: a block of the content -/
theorem fresh_ok {c p b q o k} (h : Nums E data op c p b q) (g : Good (o ++ [.write (le b 0 4) (cutTo 512 (data.drop (le b 4 4)))])) (now : Good o) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', Spot' E data op c' (p + 16) (b.drop 16) q → Leads E Good Q ⟨behind Rounds.record, c', o ++ [.write (le b 0 4) (cutTo 512 (data.drop (le b 4 4)))], false, k⟩) : Leads E Good Q ⟨behind Rounds.fresh, c, o, false, k⟩ := by
  have A := h.at'
  have b9 : le b 4 4 < 2 ^ 32 := by rw [le_nat4]; exact nat4_lt _ _
  have e : ∀ m : Mem, slice m 2187329536 0 ++ some' data (le b 4 4) (512 - 0) = cutTo 512 (data.drop (le b 4 4)) := fun m => by
    refine same_bytes (k := 512) (by simp [slice, some_len]) (cutTo_len _ _) fun j hj => ?_
    rw [show slice m 2187329536 0 = [] by simp [slice], List.nil_append, some_get _ _ _ _ (by omega), cutTo_get _ _ _ hj, get_drop]
  rw [at_fresh]; apply does; steps []
  refine ⟨by decide +kernel, fill_ok (p := p + 16) (b := b.drop 16) (q := q) (m := 0) (i := le b 4 4) (s := le b 0 4) ⟨A.home, by simpa using A.r3, by simpa using A.r5, by simpa using A.r14, by simpa using A.r12, A.lo, A.hi, A.here, A.q1, A.q2⟩ (by simpa using h.a) (by simp) (by simpa using h.n9) (by omega) (by omega) now ?_ q' fun c' A' => ?_⟩
  · rw [e]; exact g
  · rw [e]; exact go c' A'
/-! ## 6: old bytes, then the content -/
theorem both_ok {c p b q o k} (h : Nums E data op c p b q) (g : Good (o ++ [.write (le b 0 4) (cutTo 512 ((done E.disk o (le b 4 4)).take (le b 8 4) ++ data))])) (now : Good o) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', Spot' E data op c' (p + 16) (b.drop 16) q → Leads E Good Q ⟨behind Rounds.record, c', o ++ [.write (le b 0 4) (cutTo 512 ((done E.disk o (le b 4 4)).take (le b 8 4) ++ data))], false, k⟩) : Leads E Good Q ⟨behind Rounds.both, c, o, false, k⟩ := by
  have A := h.at'; have hi := A.hi; have q1 := A.q1; have q2 := A.q2
  rw [at_both]; apply does; unfold oldCode; steps [UInt64.le_iff_toNat_le, h.n10]
  refine ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact A.home) (by simpa using A.r3) fun w e r l _ => q' w e (.inl r) l⟩, fun lt => ⟨by decide +kernel, ?_⟩⟩
  have m1 : le b 8 4 ≤ 512 := by omega
  refine ask_ok (b := le b 4 4) (a := 2187329536) (L := 26) (by exact A.home) (by simpa using A.r3) (by simpa using h.n9) (by simp) ⟨by omega, by omega⟩ (by omega) (by simp) (by decide +kernel) (.inl ⟨by simp, fun c' s B R _ => ?_⟩) now q'
  simp only at B
  have r : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 11 → j ≠ 13 → j ≠ 15 → c'.reg j = c.reg j := fun j a b d e f g h i l m => by rw [s j a b f m]; simp [a, b, d, e, f, g, h, i, l, m]
  have r9 : c'.reg 9 = c.reg 8 := by rw [s 9 (by decide) (by decide) (by decide) (by decide)]; simp
  have e : slice c'.mem 2187329536 (le b 8 4) ++ some' data 0 (512 - le b 8 4) = cutTo 512 ((done E.disk o (le b 4 4)).take (le b 8 4) ++ data) := by
    rw [← R, slice_take _ _ _ _ m1]
    refine same_bytes (k := 512) (by simp [slice, some_len]; omega) (cutTo_len _ _) fun j hj => ?_
    rw [cutTo_get _ _ _ hj, get_app, get_app, slice_len]; split
    · rfl
    · rw [some_get _ _ _ _ (by omega), Nat.zero_add]
  rw [at_26]; apply does; steps []
  refine fill_ok (p := p + 16) (b := b.drop 16) (q := q) (m := le b 8 4) (i := 0) (s := le b 0 4) ⟨A.home.move fun i hi => B i (by unfold Steady at hi; omega), by simpa using (r 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.r3,
    by simpa [r 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using A.r5, by simpa [r 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using A.r14,
    by simpa [r 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using A.r12, A.lo, A.hi, by simp only; rw [slice_congr fun i _ _ => B i (by omega)]; exact A.here, A.q1, A.q2⟩ (by simpa [r9] using h.a) (by simpa [r 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h.n10) (by simp) m1 (by omega) now ?_ q' fun c'' A' => ?_
  · simp only; rw [e]; exact g
  · simp only; rw [e]; exact go c'' A'
/-! ## 4: flush -/
def flushCode : List Ins := [.num 2 5, .mov 0 2, .adr 15 30, .ld 1 3 80, .jr 1]
theorem at_flush : behind Rounds.flush = flushCode ++ (behind Rounds.flush).drop flushCode.length := by decide +kernel
theorem at_30 : behind 30 = [.cmpi 0 0, .jcc equal Rounds.record, .jmp Rounds.no] ++ (behind 30).drop 3 := by decide +kernel
theorem flush_ok {c p b q o k} (A : Spot' E data op c p b q) (g : Good (o ++ [.flush])) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', Spot' E data op c' p b q → Leads E Good Q ⟨behind Rounds.record, c', o ++ [.flush], false, k⟩) : Leads E Good Q ⟨behind Rounds.flush, c, o, false, k⟩ := by
  have a3 := A.home.gate
  rw [at_flush]; apply does; unfold flushCode; steps [A.r3, a3]
  refine .ask (n := 30) (a := .flush) (by simp) (by simp) (by decide +kernel) (.flush (by simp)) g fun c' R => ?_
  have m := R.other (by simp)
  have A' : ∀ z, Spot' E data op { c' with cmp := z } p b q := fun z => ⟨by rw [m]; exact A.home, by simpa [R.regs 3 (by decide)] using A.r3, by simpa [R.regs 5 (by decide)] using A.r5, by simpa [R.regs 14 (by decide)] using A.r14, by simpa [R.regs 12 (by decide)] using A.r12, A.lo, A.hi, by simp only; rw [m]; exact A.here, A.q1, A.q2⟩
  rw [at_30]; apply does; steps []
  refine ⟨fun z => ⟨by decide +kernel, ?_⟩, fun z => ⟨by decide +kernel, no_ok (by exact (A' none).home) (by exact (A' none).r3) fun w e r l _ => q' w e (.inr r) (by rw [l, if_neg z])⟩⟩
  simp only [z, reduceIte, decide_true, Bool.not_true, Ask.orders]; exact go _ (A' _)
/-! ## 5: the end of all rounds -/
theorem at_over : behind Rounds.over = [.cmpi 8 7, .jcc below Rounds.ended, .lab Rounds.broken] ++ behind Rounds.broken := by decide +kernel
theorem over_ok {c p b q o f k} (h : Nums E data op c p b q) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ (w.cpu.reg 8).toNat = le b 0 4) → w.log = o → w.failed = f → Q w) : Leads E Good Q ⟨behind Rounds.over, c, o, f, k⟩ := by
  have A := h.at'
  rw [at_over]; apply does; steps []
  exact ⟨fun _ => ⟨by decide +kernel, ended_ok (by exact A.home) (by exact A.r3) fun w e r l fl => q' w e (.inr (by rw [r]; exact h.a)) l fl⟩, fun _ => broken_ok (by exact A.home) (by exact A.r3) fun w e r l fl => q' w e (.inl r) l fl⟩
/-! ## All records -/
theorem Fine.ahead {T : List Order → Prop} {L os : List Order} {e : After} (h : L ++ os ≠ [] → e = .over 0 ∧ T (L ++ os)) : Fine T L := by
  by_cases z : L = []
  · exact .inl z
  · exact .inr ⟨_, (h (by simp [z])).2, List.prefix_append ..⟩
/-- **the records `b`, after the orders `L`.** `act` says what comes of them; if there is any order, all of them are right ones (`T`), and then it is over. Without orders, the content of a file may come of them, a right one (`R`), and then it goes on at 48 -/
theorem records {R : List UInt8 → Prop} (tg : ∀ L, Fine T L → Good L) (tq : ∀ w, Last E T w → Q w) {inp : List UInt8} {k : Nat} (cont : ∀ x c', R x → Again E x op c' → Leads E Good Q ⟨behind 48, c', [], false, k⟩) (m : Nat) : ∀ {data b c p q L l1 os1 e1}, Spot' E data op c p b q → b.length ≤ m → act (done E.disk L) data m b = (l1, os1, e1) → (L ++ os1 ≠ [] → e1 = .over 0 ∧ T (L ++ os1)) → (L ++ os1 = [] → e1 = .over 0 → T []) → (∀ x, e1 = .got x → R x) → e1 ≠ .lost →
    (L = [] → slice c.mem 2185232384 (q - 2185232384) = inp) →
    (L ++ os1 = [] → e1 = .more → ∀ c' q', Home E data op c'.mem → c'.reg 3 = 2196766720 → (c'.reg 12).toNat = q' → 2185232384 ≤ q' → q' ≤ 2186280960 → slice c'.mem 2185232384 (q' - 2185232384) = inp ++ l1.flatMap E.disk → Leads E Good Q ⟨behind Rounds.round, c', [], false, k⟩) →
    Leads E Good Q ⟨behind Rounds.record, c, L, false, k⟩ := by
  induction m generalizing inp with
  | zero =>
    intro data b c p q L l1 os1 e1 A lb h ok un _ _ i next
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases h; simp only [List.append_nil] at ok un next
    have L0 : L = [] := by apply Classical.byContradiction; intro z; cases (ok z).1
    subst L0
    exact record_ok A (fun _ z => next rfl trivial _ q (by exact A.home) (by exact A.r3) (by exact A.r12) A.q1 A.q2 (by simpa using i rfl)) (fun w e r l _ => tq w (.big e (.inl r) l (.inl rfl))) fun c' ln => by simp at ln
  | succ m ih =>
    intro data b c p q L l1 os1 e1 A lb h ok un gx ls i next
    have now : Fine T L := .ahead ok
    have bad : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = L → Q w := fun w e r l => tq w <| .big e (r.elim .inl fun r => .inr (.inr r)) l now
    refine record_ok A (fun e z => ?_) (fun w e r l _ => bad w e (.inl r) l) fun c' ln mm N n which => ?_
    · subst e; cases h; simp only [List.append_nil] at ok un next
      have L0 : L = [] := by apply Classical.byContradiction; intro z; cases (ok z).1
      subst L0; exact next rfl trivial _ q (by exact A.home) (by exact A.r3) (by exact A.r12) A.q1 A.q2 (by simpa using i rfl)
    have ne : b ≠ [] := by rintro rfl; simp at ln
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ne
    generalize hb : x :: t = b at *
    have un' : act (done E.disk L) data (m + 1) b = match record (done E.disk L) data b with
        | none => ([], [], .broken)
        | some (.stop r, _) => ([], [], .over r)
        | some (.got z, _) => if z ≤ data.length then ([], [], .got (data.take z)) else ([], [], .broken)
        | some (.load s, t) => if data.length + 512 ≤ 2097152 then (let (l, os, e) := act (done E.disk L) (data ++ done E.disk L s) m t; (l, os, if e = .more then .lost else e)) else ([], [], .broken)
        | some (.read s, t) => let (l, os, e) := act (done E.disk L) data m t; (s :: l, os, e)
        | some (.order o, t) => let (l, os, e) := act (done (done E.disk L) [o]) data m t; (l, o :: os, e) := by rw [← hb]; rfl
    rw [un'] at h
    -- behind an order
    have order : ∀ (o : Order) (t : List UInt8), t.length ≤ m → record (done E.disk L) data b = some (.order o, t) → Good (L ++ [o]) ∧ ∀ c' p', Spot' E data op c' p' t q → Leads E Good Q ⟨behind Rounds.record, c', L ++ [o], false, k⟩ := by
      intro o t lt rc; rw [rc] at h; dsimp only at h
      generalize h2 : act (done (done E.disk L) [o]) data m t = r at h; obtain ⟨l2, os2, e2⟩ := r; cases h
      rw [← done_append] at h2
      have ok' : (L ++ [o]) ++ os2 ≠ [] → e2 = .over 0 ∧ T ((L ++ [o]) ++ os2) := fun _ => by have := ok (by simp); simpa using this
      exact ⟨tg _ (.ahead ok'), fun c' p' A' => ih (inp := []) A' lt h2 ok' (fun z => by simp at z) gx ls (fun z => by simp at z) fun z => by simp at z⟩
    have lt : (b.drop 16).length ≤ m := by rw [List.length_drop]; omega
    have sh : ¬ b.length < 16 := by omega
    rcases which with ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩ | ⟨rfl, w⟩
    · -- read
      have rc : record (done E.disk L) data b = some (.read (le b 0 4), b.drop 16) := by simp only [record, if_neg sh, w]
      rw [rc] at h; dsimp only at h
      generalize h2 : act (done E.disk L) data m (b.drop 16) = r at h; obtain ⟨l2, os2, e2⟩ := r; cases h
      refine read_ok N (tg _ now) bad fun c'' A' s => ?_
      refine ih (inp := slice c''.mem 2185232384 (q + 512 - 2185232384)) A' lt h2 ok un gx ls (fun _ => rfl) fun z e c3 q3 g1 g2 g3 g4 g5 g6 => next z e c3 q3 g1 g2 g3 g4 g5 ?_
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 z
      rw [g6, s, mm, i rfl]; simp [done]
    · -- write
      have rc : 512 ≤ (b.drop 16).length → record (done E.disk L) data b = some (.order (.write (le b 0 4) ((b.drop 16).take 512)), (b.drop 16).drop 512) := fun g => by
        simp only [record, if_neg sh, w, if_neg (show ¬ (b.drop 16).length < 512 by omega)]
      exact write_ok N (fun g => (order _ _ (by rw [List.length_drop]; omega) (rc g)).1) (tg _ now) bad fun c'' g A' => (order _ _ (by rw [List.length_drop]; omega) (rc g)).2 _ _ A'
    · -- content
      have O := order _ _ lt (show record (done E.disk L) data b = some (.order (.write (le b 0 4) (cutTo 512 (data.drop (le b 4 4)))), b.drop 16) by simp only [record, if_neg sh, w])
      exact fresh_ok N O.1 (tg _ now) bad fun c'' A' => O.2 _ _ A'
    · -- flush
      have O := order _ _ lt (show record (done E.disk L) data b = some (.order .flush, b.drop 16) by simp only [record, if_neg sh, w])
      exact flush_ok N.at' O.1 bad fun c'' A' => O.2 _ _ A'
    · -- the end
      have rc : record (done E.disk L) data b = some (.stop (le b 0 4), b.drop 16) := by simp only [record, if_neg sh, w]
      rw [rc] at h; cases h; simp only [List.append_nil] at ok un
      refine over_ok N fun w e r l fl => ?_
      rcases r with r | r
      · exact bad w e (.inl r) l
      refine tq w ⟨e, fun z => ?_, fun z _ => ?_, l ▸ now⟩
      · rw [z] at r; have r : le b 0 4 = 0 := r.symm
        rw [r] at ok un; rw [l]; refine ⟨?_, fl⟩; by_cases q : L = []
        · rw [q]; exact un q rfl
        · exact (ok q).2
      · rw [l]; refine ⟨?_, fl⟩; apply Classical.byContradiction; intro q
        have := (ok q).1; injection this with this; exact z (UInt64.toNat_inj.1 (by rw [r, this]; rfl))
    · -- old bytes and content
      have O := order _ _ lt (show record (done E.disk L) data b = some (.order (.write (le b 0 4) (cutTo 512 ((done E.disk L (le b 4 4)).take (le b 8 4) ++ data))), b.drop 16) by simp only [record, if_neg sh, w])
      exact both_ok N O.1 (tg _ now) bad fun c'' A' => O.2 _ _ A'
    · -- a block behind the content
      have rc : record (done E.disk L) data b = some (.load (le b 0 4), b.drop 16) := by simp only [record, if_neg sh, w]
      rw [rc] at h; dsimp only at h
      refine load_ok N (tg _ now) bad fun c'' lt' A' => ?_
      rw [if_pos lt'] at h
      generalize h2 : act (done E.disk L) (data ++ done E.disk L (le b 0 4)) m (b.drop 16) = r at h; obtain ⟨l2, os2, e2⟩ := r; cases h
      have nm : e2 ≠ .more := fun z => ls (by rw [if_pos z])
      simp only [if_neg nm] at ok un gx ls
      exact ih (inp := slice c''.mem 2185232384 (q - 2185232384)) A' lt h2 ok un gx ls (fun _ => rfl) fun _ z => absurd z nm
    · -- the content is a file
      have rc : record (done E.disk L) data b = some (.got (le b 0 4), b.drop 16) := by simp only [record, if_neg sh, w]
      rw [rc] at h; dsimp only at h
      refine got_ok N (fun w e r l => bad w e (.inl r) l) fun c'' z A' => ?_
      rw [if_pos z] at h; cases h
      have L0 : L = [] := by apply Classical.byContradiction; intro z; have := (ok (by simpa using z)).1; cases this
      subst L0; exact cont _ _ (gx _ rfl) A'
end Carry
