-- SPDX-License-Identifier: GPL-2.0-only
import Ready
import Wait
/-! # The end of the start: the firmware makes a timer and lets it tick -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
def s119 : List Ins := List.flatten [vars, [.ld 2 11 40]]
def s120 : List Ins := List.flatten [vars, [.ld 2 11 0x258]]
def s121 : List Ins := List.flatten [vars, [.ld 0 11 0x218, .st 11 280 0, .ld 0 11 64, .st 11 256 0], Code.real 10 (V + 264), [.num 1 0x80000000, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 80), .adr 15 122, .ld 14 11 32, .jr 14]]
def s122 : List Ins := List.flatten [vars, Code.good, [.ld 1 11 264, .num 2 1, .num 8 5000000, .ld 0 11 (0x1000 + 88), .adr 15 123, .ld 14 11 32, .jr 14]]
def s123 : List Ins := List.flatten [vars, Code.good, [.jmp loop]]
theorem at_119 : behind 119 = s119 ++ (peekC 120 (V + 0x200) 104 ++ ([.lab 120] ++ behind 120)) := by decide +kernel
theorem at_120 : behind 120 = s120 ++ (peekC 121 (V + 0x200) 32 ++ ([.lab 121] ++ behind 121)) := by decide +kernel
theorem at_121 : behind 121 = s121 ++ (behind 121).drop s121.length := by decide +kernel
theorem at_122 : behind 122 = s122 ++ (behind 122).drop s122.length := by decide +kernel
theorem at_123 : behind 123 = s123 ++ (behind 123).drop s123.length := by decide +kernel
/-- the start writes nowhere else from here on -/
def Same (m m' : Mem) : Prop := ∀ i, i < V + 256 ∨ V + 616 ≤ i → m' i = m i
theorem Same.ld {m m'} (h : Same m m') (a : Nat) (q : a + 8 ≤ V + 256 ∨ V + 616 ≤ a) : ld8 m' a = ld8 m a := ld_congr fun i i1 i2 => h i (by omega)
theorem Same.slice {m m'} (h : Same m m') (a n : Nat) (q : a + n ≤ V + 256 ∨ V + 616 ≤ a) : slice m' a n = slice m a n := slice_congr fun i i1 i2 => h i (by omega)
theorem Same.home {m m'} (h : Same m m') (H : Home0 F P m) : Home0 F P m' := by
  have g : ∀ a x, ld8 m a = x → a + 8 ≤ V + 256 ∨ V + 616 ≤ a → ld8 m' a = x := fun a x e q => by rw [h.ld a q, e]
  have d : ∀ i j, V + 616 ≤ DEV + 32 * i + j := fun i j => by nums; omega
  exact ⟨⟨g _ _ H.voice.add (by decide), g _ _ H.voice.gate (by decide), g _ _ H.voice.say (by decide), g _ _ H.voice.me (by decide)⟩, g _ _ H.copy (by decide), g _ _ H.keys (by decide), g _ _ H.event (by decide), g _ _ H.board (by decide),
    g _ _ H.screen (by decide), g _ _ H.wide (by decide), g _ _ H.high (by decide), g _ _ H.devs (by decide), g _ _ H.waits (by decide),
    fun i hi => ⟨g _ _ (H.dev i hi).1 (.inr (d i 0)), by rw [g _ _ rfl (.inr (d i 8))]; exact (H.dev i hi).2.1, g _ _ (H.dev i hi).2.2 (.inr (d i 16))⟩, fun k hk => g _ _ (H.table k hk) (.inl (by nums; omega)), H.few⟩
theorem Same.full {font m m'} (h : Same m m') (H : Full F P font m) (small : font.length ≤ 1048576) : Full F P font m' := by
  have few := H.home.few
  refine ⟨h.home H.home, fun x a b c => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (.inl (by simp only [Base.size] at a; nums; omega))]; exact H.zero x a b c
  · rw [h.slice _ _ (.inl (by simp only [INFO]; nums; omega))]; exact H.rows j hj
  · rw [h.slice _ _ (.inl (by decide))]; exact H.screen
  · rw [h.slice _ _ (.inl (by simp only [FONT]; nums; omega))]; exact H.font
  · rw [h.ld _ (by decide)]; exact H.system
  · rw [h.ld _ (by decide)]; exact H.make
  · rw [h.ld _ (by decide)]; exact H.every
theorem Same.trans {a b c} (h : Same a b) (g : Same b c) : Same a c := fun i q => (g i q).trans (h i q)
theorem Same.write (m : Mem) (a : Nat) (l : List UInt8) (h : V + 256 ≤ a ∧ a + l.length ≤ V + 616) : Same m (write m a l) := fun i q => write_off _ _ _ _ (by omega)
theorem Same.but {m m' : Mem} {a n : Nat} (b : But m m' a n) (h : V + 256 ≤ a ∧ a + n ≤ V + 616) : Same m m' := fun i q => b i (by omega)
/-- **the clock is started**; it stops only if the firmware is not `able`. Then the loop has all that it needs, and everything else is as it was -/
theorem clock_ok (A : F.Apart) {font c s t} (H : Full F P font c.mem) (small : font.length ≤ 1048576) (hs : ¬F.able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, t⟩)
    (k : ∀ c', Full F P font c'.mem → Home F P c'.mem → Same c.mem c'.mem → Leads F P Good Q ⟨behind loop, c', s, t⟩) : Leads F P Good Q ⟨behind 119, c, s, t⟩ := by
  have fx : ∀ x, x ∈ [(F.system, 104), (F.runtime, 32)] → F.Fixed x.1 x.2 := fun x h => .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)
  have b := H.system; nums at b
  rw [at_119]; apply does; unfold s119; walk [b]
  refine peek_ok A rfl rfl (by decide +kernel) H.home.voice.add H.home.copy H.home.voice.gate (fx (F.system, 104) (by simp)) (by decide) fun c1 m1 => ?_
  have S1 : Same c.mem c1.mem := by rw [m1]; exact Same.write _ _ _ (by rw [rd_len]; decide)
  have H1 := S1.full H small
  have t1 : slice c1.mem (V + 512) 104 = F.rd F.system 104 := by rw [m1]; have := slice_write c.mem (V + 512) (F.rd F.system 104); rwa [rd_len] at this
  have d1 : ld8 c1.mem 2200961624 = F.runtime := ld_look t1 88 (by decide)
  rw [at_120]; apply does; unfold s120; walk [d1]
  refine peek_ok A rfl rfl (by decide +kernel) H1.home.voice.add H1.home.copy H1.home.voice.gate (fx (F.runtime, 32) (by simp)) (by decide) fun c2 m2 => ?_
  have S2 : Same c1.mem c2.mem := by rw [m2]; exact Same.write _ _ _ (by rw [rd_len]; decide)
  have H2 := S2.full H1 small
  have t2 : slice c2.mem (V + 512) 32 = F.rd F.runtime 32 := by rw [m2]; have := slice_write c1.mem (V + 512) (F.rd F.runtime 32); rwa [rd_len] at this
  have d2 : ld8 c2.mem 2200961560 = F.time := ld_look t2 24 (by decide)
  have h16 := H2.home.voice.add; have h32 := H2.home.voice.gate; have h64 := H2.home.event; have hm := H2.make
  nums at h16 h32 h64 hm
  rw [at_121]; apply does; unfold s121; walk [d2, h16, h32, h64, hm]
  generalize hm3 : write (write c2.mem 2200961304 (word F.time)) 2200961280 (word (F.w8 (F.input + 16))) = m3
  have S3 : Same c2.mem m3 := by rw [← hm3]; exact (Same.write _ _ _ (by rw [word_len]; decide)).trans (Same.write _ _ _ (by rw [word_len]; decide))
  have e1 : ld8 m3 (V + 256) = F.w8 (F.input + 16) := by rw [← hm3]; exact ld_same ..
  have e2 : ld8 m3 (V + 280) = F.time := by rw [← hm3]; nums; rw [ld_other' _ _ _ _ (by omega)]; exact ld_same ..
  generalize hc : (Cpu.mk _ _ _) = c3
  have r0 : c3.reg 0 = F.fn 80 := by rw [← hc]; rfl
  have r10 : c3.reg 10 = F.real (V + 264) := by rw [← hc]; show (2200961288 : UInt64) + F.add = _; unfold Firm.real; nums; rfl
  have rm : c3.mem = m3 := by rw [← hc]
  have q : Asks F c3 := .make (V + 264) r0 (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) r10 (by decide)
  have no : F.fn 80 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 122 (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by decide +kernel) (by rw [r0]; exact no) q fun c4 s4 R0 => ?_
  obtain ⟨m, e, w⟩ := R0.make (V + 264) r0 (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) r10 (by decide)
  have able4 : F.able → c4.reg 0 = 0 := fun a => R0.ticks a q (.inl r0)
  subst e; rw [rm] at m
  have S4 : Same c2.mem c4.mem := S3.trans (Same.but m (by decide))
  have H4 := S4.full H2 small
  have f1 : ld8 c4.mem (V + 256) = F.w8 (F.input + 16) := (ld_but m (by decide)).trans e1
  have f2 : ld8 c4.mem (V + 280) = F.time := (ld_but m (by decide)).trans e2
  have g32 := H4.home.voice.gate; have ge := H4.every; nums at g32 ge
  rw [at_122]; apply does; unfold s122; walk [g32, ge]
  refine ⟨fun z => ?_, fun ne => ⟨by decide +kernel, hs (fun a => ne (able4 a)) _ H4.home.voice⟩⟩
  have w := w z
  have no : F.fn 88 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  generalize hc : (Cpu.mk _ _ _) = c5
  have r0 : c5.reg 0 = F.fn 88 := by rw [← hc]; rfl
  have r1 : c5.reg 1 = F.timer := by rw [← hc]; exact w
  have q : Asks F c5 := .every r0 r1 (by rw [← hc]; rfl) (by rw [← hc]; rfl)
  refine call 123 (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by decide +kernel) (by rw [r0]; exact no) q fun c6 s6 R0 => ?_
  obtain ⟨m6, e⟩ := R0.every r0 r1 (by rw [← hc]; rfl) (by rw [← hc]; rfl)
  have able6 : F.able → c6.reg 0 = 0 := fun a => R0.ticks a q (.inr (.inl r0))
  subst e; have m6 : c6.mem = c4.mem := by rw [m6, ← hc]
  rw [at_123]; apply does; unfold s123; walk []
  refine ⟨fun z => ⟨by decide +kernel, ?_⟩, fun ne => ⟨by decide +kernel, hs (fun a => ne (able6 a)) _ (by rw [m6]; exact H4.home.voice)⟩⟩
  exact k _ (by dsimp only; rw [m6]; exact H4) (by dsimp only; rw [m6]; exact ⟨H4.home, f1, w, f2⟩) (by dsimp only; rw [m6]; exact (S1.trans S2).trans S4)
end Asm
