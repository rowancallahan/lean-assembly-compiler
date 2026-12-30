-- SPDX-License-Identifier: GPL-2.0-only
import Carry
/-! # rounds.lean: the end, a request, one block of the content -/
namespace Carry
open Code Base Asm Files
variable {E : Env} {Good : List Order → Prop} {Q : World → Prop}
/-- the numbers that the first piece has put at `V`, the content, and the typed words. They stay, but for `read`, which puts more behind the content -/
structure Home (E : Env) (data : List UInt8) (op : Nat) (m : Mem) : Prop where
  first : ld8 m 2196766720 = UInt64.ofNat E.first
  count : ld8 m 2196766728 = UInt64.ofNat E.count
  long : ld8 m 2196766736 = UInt64.ofNat data.length
  gate : ld8 m 2196766800 = E.gate
  nano : ld8 m 2196766808 = E.nano
  stop : ld8 m 2196766816 = E.stop
  op : ld8 m 2196766824 = UInt64.ofNat op
  new : ∀ i < data.length, m (2188378112 + i) = data.getD i 0
  much : ld8 m 2196766768 = UInt64.ofNat E.said.length
  said : slice m 2164260864 E.said.length = E.said
  fit : E.said.length + 1 < 2 ^ 20
  room : data.length ≤ 2097152
  all : E.count < 2 ^ 63
/-- where these lie; the content has `z` bytes -/
def Steady (z i : Nat) : Prop := (2188378112 ≤ i ∧ i < 2188378112 + z) ∨ (2196766720 ≤ i ∧ i < 2196766744) ∨ (2196766768 ≤ i ∧ i < 2196766776) ∨ (2196766800 ≤ i ∧ i < 2196766832) ∨ (2164260864 ≤ i ∧ i < 2166358016)
theorem Home.move {data op m m'} (h : Home E data op m) (e : ∀ i, Steady data.length i → m' i = m i) : Home E data op m' := by
  have g : ∀ b x, ld8 m b = x → (∀ i, b ≤ i → i < b + 8 → Steady data.length i) → ld8 m' b = x := fun b x h s => by rw [← h]; exact ld_congr fun i i1 i2 => e i (s i i1 i2)
  have r := h.room; have ft := h.fit
  exact ⟨g _ _ h.first fun i _ _ => .inr (.inl (by omega)), g _ _ h.count fun i _ _ => .inr (.inl (by omega)), g _ _ h.long fun i _ _ => .inr (.inl (by omega)), g _ _ h.gate fun i _ _ => .inr (.inr (.inr (.inl (by omega)))), g _ _ h.nano fun i _ _ => .inr (.inr (.inr (.inl (by omega)))),
    g _ _ h.stop fun i _ _ => .inr (.inr (.inr (.inl (by omega)))), g _ _ h.op fun i _ _ => .inr (.inr (.inr (.inl (by omega)))), fun i hi => by rw [e _ (.inl (by omega))]; exact h.new i hi,
    g _ _ h.much fun i _ _ => .inr (.inr (.inl (by omega))), by rw [slice_congr fun i _ _ => e i (.inr (.inr (.inr (.inr (by omega)))))]; exact h.said, ft, r, h.all⟩
theorem Home.write {data op m a l} (h : Home E data op m) (d : (2166358016 ≤ a ∧ a + l.length ≤ 2188378112) ∨ (2190475264 ≤ a ∧ a + l.length ≤ 2196766720) ∨ (2196766776 ≤ a ∧ a + l.length ≤ 2196766800)) : Home E data op (Base.write m a l) :=
  h.move fun i hi => write_off _ _ _ _ (by have := h.room; unfold Steady at hi; omega)
/-! ## The end -/
/-- it goes to the address of the end -/
def Ended (E : Env) (w : World) : Prop := ∃ r l, w.code = .jr r :: l ∧ w.cpu.reg r = E.stop
def endCode : List Ins := [.ld 1 3 96, .jr 1]
theorem at_ended : behind Rounds.ended = endCode ++ (behind Rounds.ended).drop endCode.length := by decide +kernel
theorem ended_ok {data op c o f k} (h : Home E data op c.mem) (h3 : c.reg 3 = 2196766720) (q : ∀ w, Ended E w → w.cpu.reg 8 = c.reg 8 → w.log = o → w.failed = f → Q w) : Leads E Good Q ⟨behind Rounds.ended, c, o, f, k⟩ := by
  have a := h.stop
  rw [at_ended]; apply does; unfold endCode; steps [h3, a]
  exact .here (q _ ⟨1, _, rfl, by simp⟩ (by simp) rfl rfl)
/-- the four ways to it -/
def brokenCode : List Ins := [.num 8 7, .jmp Rounds.ended]
def longCode : List Ins := [.num 8 8, .jmp Rounds.ended]
theorem at_broken : behind Rounds.broken = brokenCode ++ (behind Rounds.broken).drop brokenCode.length := by decide +kernel
theorem at_long : behind Rounds.long = longCode ++ (behind Rounds.long).drop longCode.length := by decide +kernel
theorem at_no : behind Rounds.no = [.num 8 9, .lab Rounds.ended] ++ behind Rounds.ended := by decide +kernel
theorem broken_ok {data op c o f k} (h : Home E data op c.mem) (h3 : c.reg 3 = 2196766720) (q : ∀ w, Ended E w → w.cpu.reg 8 = 7 → w.log = o → w.failed = f → Q w) : Leads E Good Q ⟨behind Rounds.broken, c, o, f, k⟩ := by
  rw [at_broken]; apply does; unfold brokenCode; steps []
  exact ⟨by decide +kernel, ended_ok h h3 q⟩
theorem long_ok {data op c o f k} (h : Home E data op c.mem) (h3 : c.reg 3 = 2196766720) (q : ∀ w, Ended E w → w.cpu.reg 8 = 8 → w.log = o → w.failed = f → Q w) : Leads E Good Q ⟨behind Rounds.long, c, o, f, k⟩ := by
  rw [at_long]; apply does; unfold longCode; steps []
  exact ⟨by decide +kernel, ended_ok h h3 q⟩
theorem no_ok {data op c o f k} (h : Home E data op c.mem) (h3 : c.reg 3 = 2196766720) (q : ∀ w, Ended E w → w.cpu.reg 8 = 9 → w.log = o → w.failed = f → Q w) : Leads E Good Q ⟨behind Rounds.no, c, o, f, k⟩ := by
  rw [at_no]; apply does; steps []
  exact ended_ok h h3 q
/-! ## A request for a block -/
def askCode : List Ins := [.ld 1 3 8, .cmp 8 1, .jcc atLeast Rounds.broken, .ld 7 3 0, .add 7 8, .mov 0 2, .adr 15 31, .ld 1 3 80, .jr 1]
theorem at_ask : behind Rounds.ask = askCode ++ (behind Rounds.ask).drop askCode.length := by decide +kernel
theorem at_31 : behind 31 = [.cmpi 0 0, .jcc unequal Rounds.no, .jr 13] ++ (behind 31).drop 3 := by decide +kernel
/-- registers 0, 1, 7 and 15 may differ -/
def Same (c c' : Cpu) : Prop := ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 7 → i ≠ 15 → c'.reg i = c.reg i
/-- block `b`, to or from `a`; then on at `L` -/
theorem ask_ok {data op c o k b a L} (h : Home E data op c.mem) (h3 : c.reg 3 = 2196766720) (h8 : (c.reg 8).toNat = b) (h6 : (c.reg 6).toNat = a) (ha : can a 512) (free : a + 512 ≤ 2188378112 ∨ (2188378112 + data.length ≤ a ∧ a + 512 ≤ 2190475264)) (h13 : c.reg 13 = place L) (hL : isPlace L)
    (kind : (c.reg 2 = 1 ∧ (∀ c', Same c c' → But c.mem c'.mem a 512 → slice c'.mem a 512 = done E.disk o b → b < E.count → Leads E Good Q ⟨behind L, c', o, false, k⟩)) ∨
      (c.reg 2 = 2 ∧ Good (o ++ [.write b (slice c.mem a 512)]) ∧ ∀ c', Same c c' → c'.mem = c.mem → b < E.count → Leads E Good Q ⟨behind L, c', o ++ [.write b (slice c.mem a 512)], false, k⟩))
    (now : Good o) (q : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w) : Leads E Good Q ⟨behind Rounds.ask, c, o, false, k⟩ := by
  have a1 := h.count; have a2 := h.first; have a3 := h.gate; have al := h.all
  have cn : (UInt64.ofNat E.count).toNat = E.count := by simp; omega
  rw [at_ask]; apply does; unfold askCode; steps [h3, a1, a2, a3]
  refine ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact h) (by simpa using h3) fun w e r l _ => q w e (.inl r) l⟩, fun lt => ?_⟩
  have lt : b < E.count := by rw [UInt64.lt_iff_toNat_lt, h8, cn] at lt; exact lt
  have e7 : UInt64.ofNat E.first + c.reg 8 = UInt64.ofNat (E.first + b) := by rw [ofNat_nat _ _ h8, UInt64.ofNat_add]
  have e6 := ofNat_nat _ _ h6
  -- behind the answer
  have back : ∀ (c1 c' : Cpu) (a' : Ask), (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 7 → i ≠ 15 → c1.reg i = c.reg i) → c1.mem = c.mem → Reply E o c1 a' c' → Home E data op c'.mem → (c'.reg 0 = 0 → ∀ z, Leads E Good Q ⟨behind L, { c' with cmp := z }, o ++ a'.orders, false, k⟩) →
      Leads E Good Q ⟨behind 31, c', if c'.reg 0 = 0 then o ++ a'.orders else o, c'.reg 0 ≠ 0, k⟩ := by
    intro c1 c' a' s1 _ R H go
    have r3 : c'.reg 3 = 2196766720 := by rw [R.regs 3 (by decide), s1 3 (by decide) (by decide) (by decide) (by decide), h3]
    have r13 : c'.reg 13 = place L := by rw [R.regs 13 (by decide), s1 13 (by decide) (by decide) (by decide) (by decide), h13]
    rw [at_31]; apply does; steps []
    refine ⟨fun z => ?_, fun z => ⟨by decide +kernel, no_ok (by exact H) (by exact r3) fun w e r l _ => q w e (.inr r) (by rw [l, if_neg z])⟩⟩
    simp only [z, reduceIte, decide_true, Bool.not_true]
    exact .back r13 hL (go z _)
  rcases kind with ⟨h2, go⟩ | ⟨h2, g, go⟩
  · refine .ask (n := 31) (a := .read b) (by simp) (by simp) (by decide +kernel) (.read (a := a) (by simp [h2]) lt (by simpa using e7) (by simpa using e6) ha) (by simpa [Ask.orders] using now) fun c' R => ?_
    have rd := R.read b rfl; simp only [Nat.reduceEqDiff, reduceIte, h6] at rd
    refine back _ c' _ (by intro i a b c d; simp [a, b, c, d]) (by rfl) R (h.move fun i hi => rd.1 i (by have := h.room; unfold can at ha; unfold Steady at hi; omega)) fun z y => ?_
    simp only [Ask.orders, List.append_nil]
    exact go _ (fun i a b c d => by rw [show ({ c' with cmp := y } : Cpu).reg i = c'.reg i from rfl, R.regs i a]; simp [a, b, c, d]) rd.1 (rd.2 z) lt
  · refine .ask (n := 31) (a := .write b (slice c.mem a 512)) (by simp) (by simp) (by decide +kernel) (.write (a := a) (by simp [h2]) lt (by simpa using e7) (by simpa using e6) ha) g fun c' R => ?_
    have m := R.other (by simp)
    refine back _ c' _ (by intro i a b c d; simp [a, b, c, d]) (by rfl) R (by rw [m]; exact h) fun z y => ?_
    exact go _ (fun i a b c d => by rw [show ({ c' with cmp := y } : Cpu).reg i = c'.reg i from rfl, R.regs i a]; simp [a, b, c, d]) m lt
/-! ## `fill`: from the content, and zeros behind its end -/
def loopCode : List Ins := [.cmpi 1 0, .jcc equal 29, .num 0 0, .cmp 11 2, .jcc atLeast 28]
def byteCode : List Ins := [.stb 7 0 0, .lea 6 6 1, .lea 7 7 1, .lea 11 11 1, .lea 1 1 Rounds.minus1, .jmp 27]
theorem at_27 : behind 27 = loopCode ++ ([.ldb 0 6 0, .lab 28] ++ behind 28) := by decide +kernel
theorem at_28 : behind 28 = byteCode ++ (behind 28).drop byteCode.length := by decide +kernel
/-- registers 0, 1, 6, 7 and 11 may differ -/
def Most (c c' : Cpu) : Prop := ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → i ≠ 11 → c'.reg i = c.reg i
def some' (data : List UInt8) (i n : Nat) : List UInt8 := (List.range n).map fun t => data.getD (i + t) 0
theorem fill_loop {data op o f k} (n : Nat) : ∀ {c y i}, Home E data op c.mem → (c.reg 2).toNat = data.length → (c.reg 11).toNat = i → i + n < 2 ^ 63 → (c.reg 6).toNat = 2188378112 + i → (c.reg 7).toNat = y → (c.reg 1).toNat = n → 2187329536 ≤ y → y + n ≤ 2187330048 →
    (∀ c', Most c c' → c'.mem = write c.mem y (some' data i n) → Leads E Good Q ⟨behind 29, c', o, f, k⟩) → Leads E Good Q ⟨behind 27, c, o, f, k⟩ := by
  induction n with
  | zero =>
    intro c y i h h2 h11 hi h6 h7 h1 _ _ go
    have e : c.reg 1 = 0 := UInt64.toNat_inj.1 h1
    rw [at_27]; apply does; unfold loopCode; steps [e]
    exact ⟨by decide +kernel, go _ (fun _ _ _ _ _ _ => rfl) (by show c.mem = _; simp [some', write_nil])⟩
  | succ n ih =>
    intro c y i h h2 h11 hi h6 h7 h1 y1 y2 go
    have e : c.reg 1 ≠ 0 := fun e => by rw [e] at h1; simp at h1
    -- the byte `z` is stored, and the loop goes on
    have store : ∀ (c1 : Cpu), (∀ j, j ≠ 0 → c1.reg j = c.reg j) → c1.mem = c.mem → (c1.reg 0).toUInt8 = data.getD i 0 → Leads E Good Q ⟨behind 28, c1, o, f, k⟩ := by
      intro c1 s m z
      have w1 : 2181038080 ≤ y := by omega
      have w2 : y ≤ 2197815295 := by omega
      rw [at_28]; apply does; unfold byteCode; steps [s, h7, w1, w2, m]
      refine ⟨by decide +kernel, ih (y := y + 1) (i := i + 1) ?_ (by simpa [s] using h2) (add_nat h11 1 (by simp; omega)) (by omega) (add_nat h6 1 (by simp; omega)) (add_nat h7 1 (by simp; omega)) ?_ (by omega) (by omega) ?_⟩
      · exact h.write (.inl ⟨by omega, by simp; omega⟩)
      · show (c.reg 1 + 18446744073709551615).toNat = n; rw [UInt64.toNat_add, h1]; simp only [UInt64.reduceToNat]; omega
      · intro c' l m'; refine go c' (fun j a b c' d e => by rw [l j a b c' d e]; simp [a, b, c', d, e, s]) ?_
        rw [m']; simp only
        rw [z, show y + 1 = y + [data.getD i 0].length from rfl, write_append]; congr 1
        unfold some'; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.add_zero, List.singleton_append, List.cons.injEq, true_and]
        exact List.map_congr_left fun t _ => by simp only [Function.comp]; congr 1; omega
    rw [at_27]; apply does; unfold loopCode; steps [e, UInt64.le_iff_toNat_le, h2, h11]
    refine ⟨fun ge => ⟨by decide +kernel, store _ (fun j a => by simp [a]) rfl ?_⟩, fun lt => ?_⟩
    · simp only [reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ge]; rfl
    · have r := h.room
      have r1 : 2188378112 + i ≤ 2197815295 := by omega
      have r2 : 2181038080 ≤ 2188378112 + i := by omega
      refine does (l := [.ldb 0 6 0, .lab 28]) (rest := behind 28) ?_; steps [h6, r1, r2]
      refine store _ (fun j a => by simp [a]) rfl ?_
      simp only [reduceIte]; rw [h.new i (by omega)]; simp
end Carry
