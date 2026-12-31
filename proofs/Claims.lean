-- SPDX-License-Identifier: GPL-2.0-only
import CanFail
import Loading
/-! # The promises of the `machine_` theorems, said of any machine
As code/Claims86.lean for Kraken. The parameter here is what a machine does with ONE record: `W T d l c`: from the disks `d` and the processor `c` at `l` it comes to a place of which `T` holds, whatever the firmware and the processes do. Ours is `Flows` (`Pair` for two machines side by side). For each promise: ours keeps it, and a machine that does everything right, but for record `j`, where it spoils a block, does not: for every `j` within the round, `j = 0` being the first one. -/
set_option autoImplicit false
namespace Sand
open Base Asm
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- a set of places, and what a machine does with one record -/
abbrev Goal := Disks → List Ins → Cpu → Prop
abbrev One := Goal → Goal
/-- `Safe`, `Till`, `Each` of March.lean, with the machine as parameter -/
def SafeOf (W : One) (I : Disks → Prop) : Nat → Goal
  | 0, d, _, _ => I d
  | n + 1, d, l, c => (I d) ∧ (W (fun d' l' c' => ((Over l' c') ∧ (I d')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ (SafeOf W I n d' l' c'))) d l c)
def TillOf (W : One) (s : Sys.State) (I : Disks → Prop) : Nat → Goal
  | 0, d, _, _ => I d
  | n + 1, d, l, c => (I d) ∧ (W (fun d' l' c' => ((Over l' c') ∧ (I d')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ ((I d') ∧ (Prompt s d' c') ∨ (TillOf W s I n d' l' c')))) d l c)
theorem safe_of {I : Disks → Prop} : ∀ (n : Nat), SafeOf Flows I n = Safe I n := fun n => by
  induction n with
  | zero => rfl
  | succ n ih => funext d l c; unfold SafeOf Safe; rw [ih]
theorem till_of {s : Sys.State} {I : Disks → Prop} : ∀ (n : Nat), TillOf Flows s I n = Till s I n := fun n => by
  induction n with
  | zero => rfl
  | succ n ih => funext d l c; unfold TillOf Till; rw [ih]
/-! ## Bad machines -/
/-- block `q` of disk `e` is another one, all else as before -/
def spoil (e q : Nat) (d : Disks) : Disks := fun e' q' => if e' = e ∧ q' = q then 0 :: d e q else d e' q'
theorem spoil_there (e q : Nat) (d : Disks) : spoil e q d e q ≠ d e q := by
  unfold spoil; rw [if_pos ⟨rfl, rfl⟩]; exact fun h => by have := congrArg List.length h; simp at this
/-- each record is done, in whatever way, and no block changes; but with the record that lies at `a` it spoils block `q` of disk `e` -/
def spoils (a : Nat) (e q : Nat) : One := fun T d _ c => ∀ (c' : Cpu), Later c c' → T (if ld8 c.mem Code.V = UInt64.ofNat a then spoil e q d else d) (behind Code.loop) c'
/-- such a machine has always a next state: the one in which only the number of the next record is another one -/
theorem later_some {c : Cpu} {r : List UInt8} {p : Nat} (A : At r p c) (l : 16 ≤ r.length) : ∃ (c' : Cpu), (Later c c') ∧ (At (r.drop 16) (p + 16) c') := by
  have hi := A.hi; have lo := A.lo; have rn : Code.REC < 2 ^ 32 := by decide +kernel
  have rv : Code.REC + 2097152 ≤ Code.V := by decide +kernel
  let c' : Cpu := { c with mem := write c.mem Code.V (word (UInt64.ofNat (p + 16))) }
  have off : ∀ (a : Nat), (a < Code.V ∨ Code.V + 8 ≤ a) → c'.mem a = c.mem a := fun a h => by show write _ _ _ a = _; unfold write; rw [if_neg (by rw [word_len]; omega)]
  have A' : At (r.drop 16) (p + 16) c' := by
    refine ⟨ld_same _ _ _, ?_, Nat.le_trans lo (Nat.le_add_right _ _), by rw [List.length_drop]; omega, ?_, fun k hk => ?_⟩
    · rw [show ld8 c'.mem (Code.V + 216) = ld8 c.mem (Code.V + 216) from ld_other' c.mem Code.V (Code.V + 216) _ (.inr (Nat.add_le_add_left (by decide) _)), A.stop, List.length_drop, show p + 16 + (r.length - 16) = p + r.length by omega]
    · have e : slice c.mem p r.length = slice c.mem p 16 ++ slice c.mem (p + 16) (r.length - 16) := by
        apply List.ext_getElem (by simp [slice]; omega); intro i h1 h2
        simp only [slice, List.getElem_append, List.getElem_map, List.getElem_range, List.length_map, List.length_range]; split
        · rfl
        · congr 1; omega
      rw [A.recs] at e; rw [List.length_drop, slice_congr fun i h1 h2 => off i (.inl (by omega))]
      have := congrArg (List.drop 16) e; rw [List.drop_left' (slice_len _ _ _)] at this; exact this.symm
    · show ld8 (write _ _ _) _ = _; rw [ld_other' _ _ _ _ (by nums; omega)]; exact A.tab k hk
  refine ⟨c', ⟨fun e => ?_, r, _, p, _, A, A', .inl (by rw [List.length_drop]; omega)⟩, A'⟩
  have a := A.ptr; have a' := A'.ptr; rw [e, a] at a'
  have := congrArg UInt64.toNat a'; simp only [UInt64.toNat_ofNat'] at this; omega
theorem ptr_nat {c : Cpu} {r : List UInt8} {p a : Nat} (A : At r p c) (ha : a < 2 ^ 64) (e : ld8 c.mem Code.V = UInt64.ofNat a) : p = a := by
  have := A.hi; have rn : Code.REC < 2 ^ 32 := by decide +kernel
  rw [A.ptr] at e; have := congrArg UInt64.toNat e; simp only [UInt64.toNat_ofNat'] at this; omega
/-- **with record `j`, counted from here, it spoils the block; before that all is right.** So what follows is false of it -/
theorem spoils_safe {I : Disks → Prop} {d : Disks} {e q : Nat} (no : ¬ I (spoil e q d)) (j : Nat) : ∀ {c : Cpu} {r : List UInt8} {p : Nat}, At r p c → 16 * (j + 1) ≤ r.length → ¬ SafeOf (spoils (p + 16 * j) e q) I (j + 1) d (behind Code.loop) c := by
  have rn : Code.REC < 2 ^ 32 := by decide +kernel
  induction j with
  | zero =>
    intro c r p A l h; rw [show p + 16 * 0 = p from rfl] at h; obtain ⟨c', L, _⟩ := later_some A (by omega); have g := h.2 c' L
    rw [if_pos A.ptr] at g; exact g.elim (fun g => not_over _ g.1) fun g => no g.2.2
  | succ j ih =>
    intro c r p A l h; obtain ⟨c', L, A'⟩ := later_some A (by omega); have g := h.2 c' L; have hi := A.hi
    rw [if_neg fun x => by have := ptr_nat A (by omega) x; omega] at g
    rw [show p + 16 * (j + 1) = p + 16 + 16 * j by omega] at g
    exact g.elim (fun g => not_over _ g.1) fun g => ih A' (by rw [List.length_drop]; omega) g.2.2
theorem spoils_till {s : Sys.State} {I : Disks → Prop} {d : Disks} {e q : Nat} (no : ¬ I (spoil e q d)) (j : Nat) : ∀ {c : Cpu} {r : List UInt8} {p : Nat}, At r p c → 16 * (j + 1) ≤ r.length → ¬ TillOf (spoils (p + 16 * j) e q) s I (j + 1) d (behind Code.loop) c := by
  have rn : Code.REC < 2 ^ 32 := by decide +kernel
  induction j with
  | zero =>
    intro c r p A l h; rw [show p + 16 * 0 = p from rfl] at h; obtain ⟨c', L, _⟩ := later_some A (by omega); have g := h.2 c' L
    rw [if_pos A.ptr] at g; exact g.elim (fun g => not_over _ g.1) fun g => g.2.2.elim (fun g => no g.1) no
  | succ j ih =>
    intro c r p A l h; obtain ⟨c', L, A'⟩ := later_some A (by omega); have g := h.2 c' L; have hi := A.hi; have lo := A.lo
    rw [if_neg fun x => by have := ptr_nat A (by omega) x; omega] at g
    rw [show p + 16 * (j + 1) = p + 16 + 16 * j by omega] at g
    refine g.elim (fun g => not_over _ g.1) fun g => g.2.2.elim (fun ⟨_, t, H, _⟩ => ?_) fun g => ih A' (by rw [List.length_drop]; omega) g
    have := ptr_nat A' (by omega) H.at'.ptr; omega
section
variable {s t u b : Sys.State} {d e : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} {k : Sandbox.Rights} {w : List UInt8} {ws : List (List UInt8)}
/-! ## `machine_never` and `machine_always` -/
/-- from each head of the loop on, after each of `n` records: only blocks have changed that the disk itself allows. (`machine_never` says besides that the machine comes to its loop, or stops before) -/
def ClaimNever (W : One) : Prop := ∀ (s : Sys.State) (d : Disks) (c : Cpu), Sys.Start s → Between s d c → ∀ (n : Nat), SafeOf W (Kept s.disk) n d (behind Code.loop) c
theorem never_ours (box : Boxed F) : ClaimNever Flows := fun _ d c b h n => by rw [safe_of]; exact safe_between b box n d c h
theorem no_zero {b0 b1 : List UInt8} : ¬ Sys.Allowed b0 b1 0 := fun h => by have := h.1.2.2; have := h.2.2; unfold Sys.behind at this; omega
theorem kept_spoil (k : Kept s.disk d) (e : Nat) : ¬ Kept s.disk (spoil e 0 d) := fun h => spoil_there e 0 d (((h e 0).resolve_right no_zero).trans ((k e 0).resolve_right no_zero).symm)
/-- it spoils block 0 with record `j` -/
theorem never_bad (b : Sys.Start s) (H : Head s d c t o r p) (j e : Nat) (l : 16 * (j + 1) ≤ r.length) : ¬ ClaimNever (spoils (p + 16 * j) e 0) := fun h =>
  spoils_safe (kept_spoil (Between.kept b ⟨t, o, r, p, H⟩) e) j H.at' l (h s d c b ⟨t, o, r, p, H⟩ (j + 1))
/-! ## `machine_typed` and `machine_typed9` -/
/-- from the round on in which the typed rights are given, up to the next prompt: only blocks have changed that they allow -/
def ClaimTyped (W : One) : Prop := ∀ (s t u : Sys.State) (d : Disks) (c : Cpu) (o r : List UInt8) (p : Nat), Sys.Start s → Sys.Rounds s t → Sys.phase t = 17 → Sys.Through t u → Sys.phase u ≠ 3 → Head s d c u o r p →
  ∀ (n : Nat), TillOf W s (Within s.disk (Sys.typed t.next) t.disk) n d (behind Code.loop) c
theorem typed_ours (box : Boxed F) : ClaimTyped Flows := fun _ _ _ _ _ _ _ _ b r f h f3 H n => by rw [till_of]; exact till_part b box r f n _ _ _ _ _ _ h f3 H
theorem within_spoil {b0 d0 : Disks} {q : Nat} (h : Within b0 k d0 d) (no : ¬ Sandbox.may k.write q) (e : Nat) : ¬ Within b0 k d0 (spoil e q d) := fun g => spoil_there e q d (((g e q).resolve_right fun x => no x.2).trans ((h e q).resolve_right fun x => no x.2).symm)
/-- it spoils a block with record `j` that the typed rights do not allow -/
theorem typed_bad (b : Sys.Start s) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (f3 : Sys.phase u ≠ 3) (H : Head s d c u o r p) (j e q : Nat) (l : 16 * (j + 1) ≤ r.length) (no : ¬ Sandbox.may (Sys.typed t.next).write q) : ¬ ClaimTyped (spoils (p + 16 * j) e q) := fun g =>
  spoils_till (within_spoil (within_part b rt f h H) no e) j H.at' l (g s t u d c o r p b rt f h f3 H (j + 1))
/-! ## `machine_blind` and `machine_blind_line` -/
abbrev Goal2 := Disks → Disks → List Ins → Cpu → Prop
def KinOf (W : Goal2 → Goal2) (s : Sys.State) (K : Sandbox.Rights) (i : Nat) : Nat → Goal2
  | 0, d, e, _, _ => Agree K i d e
  | n + 1, d, e, l, c => (Agree K i d e) ∧ (W (fun d' e' l' c' => ((Over l' c') ∧ (Agree K i d' e')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ (((Agree K i d' e') ∧ (Prompt s d' c')) ∨ (KinOf W s K i n d' e' l' c')))) d e l c)
theorem kin_of {K : Sandbox.Rights} {i : Nat} : ∀ (n : Nat), KinOf Pair s K i n = Kin s K i n := fun n => by
  induction n with
  | zero => rfl
  | succ n ih => funext d e l c; unfold KinOf Kin; rw [ih]
/-- block `q` of disk `i` is copied to block `q1` -/
def copied (i q q1 : Nat) (d : Disks) : Disks := fun e b => if e = i ∧ b = q1 then d i q else d e b
/-- two machines, which do each record in the same way; but with the record at `a` both copy block `q` to `q1`: so what stands in `q` can be read in `q1` from then on -/
def tells (a i q q1 : Nat) : Goal2 → Goal2 := fun T d e _ c => ∀ (c' : Cpu), Later c c' → T (if ld8 c.mem Code.V = UInt64.ofNat a then copied i q q1 d else d) (if ld8 c.mem Code.V = UInt64.ofNat a then copied i q q1 e else e) (behind Code.loop) c'
theorem tells_kin {K : Sandbox.Rights} {i q q1 : Nat} (yes : Sandbox.may K.read q1) (ne : d (i % 4294967296) q ≠ e (i % 4294967296) q) (j : Nat) : ∀ {c : Cpu} {r : List UInt8} {p : Nat}, At r p c → 16 * (j + 1) ≤ r.length → ¬ KinOf (tells (p + 16 * j) (i % 4294967296) q q1) s K i (j + 1) d e (behind Code.loop) c := by
  have rn : Code.REC < 2 ^ 32 := by decide +kernel
  have no : ¬ Agree K i (copied (i % 4294967296) q q1 d) (copied (i % 4294967296) q q1 e) := fun h => ne (by have := h q1 yes; unfold copied at this; rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩] at this; exact this)
  induction j with
  | zero =>
    intro c r p A l h; rw [show p + 16 * 0 = p from rfl] at h; obtain ⟨c', L, _⟩ := later_some A (by omega); have g := h.2 c' L
    rw [if_pos A.ptr, if_pos A.ptr] at g; exact g.elim (fun g => not_over _ g.1) fun g => g.2.2.elim (fun g => no g.1) no
  | succ j ih =>
    intro c r p A l h; obtain ⟨c', L, A'⟩ := later_some A (by omega); have g := h.2 c' L; have hi := A.hi; have lo := A.lo
    have nb : ¬ ld8 c.mem Code.V = UInt64.ofNat (p + 16 * (j + 1)) := fun x => by have := ptr_nat A (by omega) x; omega
    rw [if_neg nb, if_neg nb] at g; rw [show p + 16 * (j + 1) = p + 16 + 16 * j by omega] at g
    refine g.elim (fun g => not_over _ g.1) fun g => g.2.2.elim (fun ⟨_, t, H, _⟩ => ?_) fun g => ih A' (by rw [List.length_drop]; omega) g
    have := ptr_nat A' (by omega) H.at'.ptr; omega
/-- while a program runs -/
def ClaimBlind (W : Goal2 → Goal2) : Prop := ∀ (s t u : Sys.State) (d e : Disks) (c : Cpu) (o r : List UInt8) (p : Nat), Sys.Start s → Sys.Rounds s t → Sys.phase t = 17 → Sys.Through t u → Sys.running (Sys.phase u) → Head s d c u o r p →
  Agree (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) d e → ∀ (n : Nat), KinOf W s (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) n d e (behind Code.loop) c
theorem blind_ours (box : Boxed F) : ClaimBlind Pair := fun _ _ _ _ _ _ _ _ _ b rt f h run H a n => by rw [kin_of]; exact machine_blind b box rt f h run H a n
/-- with record `j` it copies a block that may not be read, and that is not the same on the two disks, to one that may be read -/
theorem blind_bad (b : Sys.Start s) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (run : Sys.running (Sys.phase u)) (H : Head s d c u o r p) (a : Agree (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) d e) (j q q1 : Nat) (l : 16 * (j + 1) ≤ r.length)
    (yes : Sandbox.may (Sys.typed t.next).read q1) (ne : d (Sys.n8 t.mem (Sys.CEL + 72) % 4294967296) q ≠ e (Sys.n8 t.mem (Sys.CEL + 72) % 4294967296) q) : ¬ ClaimBlind (tells (p + 16 * j) (Sys.n8 t.mem (Sys.CEL + 72) % 4294967296) q q1) := fun g =>
  tells_kin yes ne j H.at' l (g s t u d e c o r p b rt f h run H a (j + 1))
/-- from Enter on -/
def ClaimBlindLine (W : Goal2 → Goal2) : Prop := ∀ (b s u : Sys.State) (k : Sandbox.Rights) (w : List UInt8) (ws : List (List UInt8)) (d e : Disks) (c : Cpu) (o r : List UInt8) (p : Nat), Sys.Entered b s k w ws → Sys.Command s u → (u = s ∨ Sys.phase u ≠ 3) → Head b d c u o r p →
  Agree (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) d e → ∀ (n : Nat), KinOf W b (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) n d e (behind Code.loop) c
theorem blind_line_ours (box : Boxed F) : ClaimBlindLine Pair := fun _ _ _ _ _ _ _ _ _ _ _ _ T h f H a n => by rw [kin_of]; exact machine_blind_line T box h f H a n
theorem blind_line_bad (T : Sys.Entered b s k w ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b d c u o r p) (a : Agree (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) d e) (j q q1 : Nat) (l : 16 * (j + 1) ≤ r.length)
    (yes : Sandbox.may (Sys.shared s k).read q1) (ne : d (Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) q ≠ e (Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) q) : ¬ ClaimBlindLine (tells (p + 16 * j) (Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) q q1) := fun g =>
  tells_kin yes ne j H.at' l (g b s u k w ws d e c o r p T h f H a (j + 1))
/-! ## `command_writes` -/
/-- `M b d c u`: a machine that started in `b` can stand at the head of its loop in round `u`, with the disks `d` and the processor `c` -/
def ClaimWrites (M : Sys.State → Disks → Cpu → Sys.State → Prop) : Prop := ∀ (b s u : Sys.State) (k : Sandbox.Rights) (w : List UInt8) (ws : List (List UInt8)) (d : Disks) (c : Cpu), Sys.Entered b s k w ws → Sys.Command s u → (u = s ∨ Sys.phase u ≠ 3) → M b d c u →
  (¬ Sys.running (Sys.phase u) → d = s.disk) ∧ (Within b.disk k s.disk d)
def stood (b : Sys.State) (d : Disks) (c : Cpu) (u : Sys.State) : Prop := ∃ (o r : List UInt8) (p : Nat), Head b d c u o r p
theorem writes_ours : ClaimWrites (fun b d c u => stood b d c u) := fun _ _ _ _ _ _ _ _ T h f ⟨_, _, _, H⟩ => command_writes T h f H
/-- in round `u0` it has spoilt a block, in all others all is right. `u0 = s`: at once when Enter is pressed; any other round of the command: later -/
theorem writes_bad (T : Sys.Entered b s k w ws) {u0 : Sys.State} (h : Sys.Command s u0) (f : u0 = s ∨ Sys.phase u0 ≠ 3) (H : Head b d c u0 o r p) (e q : Nat) (no : ¬ Sandbox.may k.write q) : ¬ ClaimWrites (fun b d c u => ∃ (d0 : Disks), (stood b d0 c u) ∧ ((u = u0 ∧ d = spoil e q d0) ∨ (u ≠ u0 ∧ d = d0))) := fun g =>
  within_spoil (command_writes T h f H).2 no e (g b s u0 k w ws (spoil e q d) c T h f ⟨d, ⟨o, r, p, H⟩, .inl ⟨rfl, rfl⟩⟩).2
/-! ## `never_cut` -/
/-- `R i t t'`: what round `i` of the system may do. After any number of rounds the power is cut in the middle of the next one: each block is as at the start, or the disk itself allows to write it -/
def ClaimCut (R : Nat → Sys.State → Sys.State → Prop) : Prop := ∀ (s : Sys.State), Sys.Start s → ∀ (n : Nat) (z : Nat → Sys.State), z 0 = s → (∀ (i : Nat), i < n → R i (z i) (z (i + 1))) → ∀ (u : Sys.State), Sys.Dark s.mem (Sys.Sent s) (z n) u → Kept s.disk u.disk
theorem cut_ours : ClaimCut (fun _ => Sys.Round) := fun s b n z z0 h u dk e q => by
  have r : ∀ (i : Nat), i ≤ n → Sys.Rounds s (z i) := fun i => by
    induction i with
    | zero => exact fun _ => by rw [z0]; exact .none _
    | succ i ih => exact fun hi => .more (ih (by omega)) (h i (by omega))
  exact Sys.never_cut (r n (Nat.le_refl _)) b dk e q
/-- **our own system, but in round `j` it spoils block 0**, whichever round it is. `z`: a run of ours of `j` rounds; Reached.lean has one of 25 -/
theorem cut_bad (b : Sys.Start s) (j e : Nat) {z : Nat → Sys.State} (z0 : z 0 = s) (run : ∀ (i : Nat), i < j → Sys.Round (z i) (z (i + 1))) : ¬ ClaimCut (fun i t t' => if i = j then t' = { t with disk := spoil e 0 t.disk } else Sys.Round t t') := fun g => by
  have good : Kept s.disk (z j).disk := cut_ours s b j z z0 run (z j) (Sys.dark_part ⟨[], _, (List.nil_append _).symm, rfl, .nil _⟩)
  let z' : Nat → Sys.State := fun i => if i ≤ j then z i else { z j with disk := spoil e 0 (z j).disk }
  refine kept_spoil good e (g s b (j + 1) z' (by dsimp only [z']; rw [if_pos (Nat.zero_le _)]; exact z0) (fun i hi => ?_) { z j with disk := spoil e 0 (z j).disk } ?_)
  · dsimp only [z']; by_cases h : i = j
    · subst h; rw [if_pos rfl, if_neg (by omega), if_pos (Nat.le_refl _)]
    · rw [if_neg h, if_pos (by omega), if_pos (by omega)]; exact run i (by omega)
  · dsimp only [z']; rw [if_neg (by omega)]; exact Sys.dark_part ⟨[], _, (List.nil_append _).symm, rfl, .nil _⟩
end
end Sand
