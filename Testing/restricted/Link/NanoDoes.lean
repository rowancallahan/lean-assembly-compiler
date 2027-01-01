/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `NanoDoes image`, proved. nano's compiler proof (`NanoMain.code_ok`) is run on the kernel's
machine (`Link.kMachine`), for the tree that the bytes of `decide` are made of. -/
import Link.Target
import Link.GapA
import Link.Meaning
import Link.Room
import Link.Runs

set_option maxRecDepth 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Restricted.Kernel Proven.Top
open Proven (xval getX)
open Templates NanoMain ParSpec JT BoxCert.PC
open CallProbe (J)
open Restricted.Kernel (pc reg)
open Box (Setup Range encode pairs)

/-! ## facts about the tree -/

theorem lin : LinearK all := ⟨[[0], [0], [1, 0], [0, 0, 0], [2, 0, 0, 0], [0, 0], [0, 0, 0, 0, 0], [0]],
  by decide +kernel, by decide +kernel⟩

theorem db : ∀ d ∈ all, Templates.DB d := by
  simp only [all, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Templates.DB, Templates.NB, Templates.NBL, d0, b0, d1, b1, d2, b2, d3, b3, d4, z4, BoxCert.PC.s4,
      d5, b5, d6, b6, d7, b7] <;> decide +kernel

theorem m_length (x : List UInt8) : (_root_.m x).length = 24 := by
  unfold _root_.m blk _root_.out p8 _root_.put
  simp only []
  repeat' split
  all_goals simp

theorem sem_ok (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (hm : max 16 (Msp all x) ≤ 2 ^ 24) :
    SemF κC all x = .ok (_root_.m x) := by
  have nc := not_full gen_p lin (x := x) hx (wb := 2 ^ 31) (wl := 2 ^ 24) (by decide) (Nat.le_refl _)
    (by decide) hm
  have r := sem_m x (by omega)
  rw [parsed_sem parses] at nc ⊢
  revert nc r
  generalize Sem κC all x = v
  intro nc h
  unfold Cert.Ref at h
  rcases h with h | h
  · exact absurd h nc
  · exact h

/-! ## the code -/

def code : List UInt8 := (bytes4 decideWords).map UInt8.ofBitVec

theorem code_length : code.length = 4976 := by
  rw [code, List.length_map, bytes4_length, decide_at.2.2]

theorem bytes4_inj : ∀ a b : List (BitVec 32), bytes4 a = bytes4 b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: a, w :: b, h => by
    simp only [bytes4, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, ht⟩ := h
    have e : v = w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have get : ∀ k, v.extractLsb' k 8 = w.extractLsb' k 8 → ∀ j < 8,
          v.getLsbD (k + j) = w.getLsbD (k + j) := fun k e j hj => by
        have := congrArg (·.getLsbD j) e
        simpa [BitVec.getLsbD_extractLsb', hj] using this
      have : i = 8 * (i / 8) + i % 8 := by omega
      rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3) with c | c | c | c <;>
        rw [this, c]
      · exact get 0 h0 _ (by omega)
      · exact get 8 h1 _ (by omega)
      · exact get 16 h2 _ (by omega)
      · exact get 24 h3 _ (by omega)
    rw [e, bytes4_inj a b ht]

theorem tbytes_word : ∀ C : List J, tbytes kTarget C = (bytes4 (C.map word)).map UInt8.ofBitVec
  | [] => rfl
  | j :: C => by
    have ih := tbytes_word C
    unfold tbytes at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_append, ih, List.map_cons, bytes4]
    rfl

theorem words_known : decideWords.all (fun w => decWords.contains w) = true := by decide +kernel

/-- the J programs that nano's proof runs are `decide`'s words -/
theorem is_decide (W : List J) (small : W.length < 2 ^ 18) (jok : ∀ j ∈ W, SimW.JOK j)
    (h : _root_.C.g41 [] Link.ast = _root_.C.g40 16777216 [] (W.map CallProbe.encG) 0 []) : W.map word = decideWords := by
  have e := gen_bytes
  have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
  rw [h, z, SimW.g40_bytes [] _ (by rw [List.length_map]; omega) 16777216 0 []
    (by rw [List.length_map]; omega) (by omega), List.nil_append, List.drop_zero, le4_bytes4] at e
  have w := bytes4_inj _ _ e
  have x := Templates.words_encJX (fun j hj => (jok j hj).1)
  rw [← w]
  have := congrArg (List.map (BitVec.ofNat 32)) x
  simpa [List.map_map, Function.comp_def, word] using this.symm

def img : Img := ⟨code, CallProbe.LinkLay.lin 0, fun _ => True, fun _ _ => False⟩

theorem has_code : HasCode (fun _ => none) all fun W => kTarget.toG.valid W img := by
  have ne : _root_.C.g41 [] (serialize all) ≠ [] := by
    intro e
    have h := gen_bytes
    rw [show Link.ast = serialize all from rfl, e] at h
    have := congrArg List.length h
    rw [List.map_nil, List.length_nil, bytes4_length, decide_at.2.2] at this
    omega
  have len : (serialize all).length < 2 ^ 31 := by decide +kernel
  obtain ⟨Ks, hO, hK⟩ := lin
  refine HasCode.mono (Q := fun Cj => _root_.C.g41 [] (serialize all) = _root_.C.g40 16777216 [] (Cj.map CallProbe.encG) 0 [])
    (fun s0 x a b d => gen_mainN [] gen_p Ks hO hK len ne db s0 x a b d) fun W small jok h => ?_
  have e := is_decide W small jok h
  have valid : ∀ j ∈ W, word j ∈ decWords := fun j hj => by
    have : word j ∈ decideWords := e ▸ List.mem_map_of_mem hj
    have := List.all_eq_true.1 words_known _ this
    simpa using this
  refine ⟨?_, valid⟩
  show img = ⟨tbytes kTarget W, CallProbe.LinkLay.lin 0, fun _ => True, fun _ _ => False⟩
  rw [tbytes_word, e]
  rfl

/-! ## a run of the machine is a run of the kernel -/

def Path (q f : Q) : Prop :=
  ∃ k, Steps k q.s f.s ∧
    (∀ j t, j ≤ k → Steps j q.s t → (j = k → t = f.s) ∧ Keeps q.s t ∧ (j < k →
      (∃ c, t.regs.get? .PC = some c ∧ q.lo ≤ c.toNat ∧ c.toNat < q.hi) ∧
      t.regs.get? .cur_privilege = some .Machine ∧
      ∃ t', (∀ n w, try_step n w t = .ok false t') ∧ Moves t t' ∧ Steps 1 t t' ∧ Known t)) ∧
    f = { q with s := f.s } ∧ Keeps q.s f.s ∧ f.s.mem[q.ra]? = q.s.mem[q.ra]? ∧
    (∀ a, 2 ^ 64 ≤ a → f.s.mem[a]? = q.s.mem[a]?)

theorem path : ∀ q f : kMachine.State, Runs kMachine q f → Path q f := by
  intro q f h
  unfold Path
  induction h with
  | @stop q =>
    change Q at q
    refine ⟨0, .nil _, fun j t hj st => ?_, rfl, Keeps.refl _, rfl, fun _ _ => rfl⟩
    have : j = 0 := by omega
    subst this; cases st
    exact ⟨fun _ => rfl, Keeps.refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | @step q q1 f one _ ih =>
    change Q at q q1 f
    obtain ⟨e1, inside, machine, next, keeps, atRa, high_, moves, known⟩ := of_qStep (show qStep q = some q1 from one)
    obtain ⟨k, steps, before, e2, keeps2, atRa2, high2⟩ := ih
    have lo : q1.lo = q.lo := by rw [e1]
    have hi : q1.hi = q.hi := by rw [e1]
    have ra : q1.ra = q.ra := by rw [e1]
    have first : StepTo q.s q1.s := ⟨0, false, false, next 0 false⟩
    refine ⟨k + 1, .cons first steps, fun j t hj st => ?_, ?_, keeps.trans keeps2,
      (ra ▸ atRa2).trans atRa, fun a ha => (high2 a ha).trans (high_ a ha)⟩
    · cases st with
      | nil =>
        exact ⟨fun h => by omega, Keeps.refl _, fun _ => ⟨inside, machine, _, next, moves, .cons first (.nil _), known⟩⟩
      | @cons j _ u _ one' rest =>
        have same : u = q1.s := by
          obtain ⟨n, w, b, h⟩ := one'
          rw [next n w] at h; cases h; rfl
        subst same
        have := before j t (by omega) rest
        rw [lo, hi] at this
        exact ⟨fun h => this.1 (by omega), keeps.trans this.2.1, fun h => this.2.2 (by omega)⟩
    · rw [e2, e1]

/-! ## `NanoDoes` -/

theorem reg_obs (q : Q) (c : Conf q.s) (j : Fin 32) (h : j ≠ 0) :
    (kMachine.observe q).register j.val = UInt64.ofBitVec (Kernel.reg q.s j) :=
  (obs_reg_low q j.val).trans ((obs_reg (cfg_low c) j h).trans (congrArg UInt64.ofBitVec (low_x q.s j)))

theorem pc_obs (s : St) (c : BitVec 64) (h : s.regs.get? .PC = some c) :
    (riscvObserve s).programCounter = UInt64.ofBitVec c := by
  simp [riscvObserve, h]

theorem read_list (o : MachineState) : ∀ (l : List UInt8) (a : UInt64),
    (∀ k (h : k < l.length), o.memory (a + k.toUInt64) = some l[k]) → readMemory o a l.length = some l := by
  intro l a h
  unfold readMemory
  have : ∀ (n : Nat) (f : Nat → Option UInt8) (l : List UInt8), l.length = n →
      (∀ k (h : k < l.length), f k = some l[k]) → (List.range n).mapM f = some l := by
    intro n
    induction n with
    | zero => intro f l hl _; rw [List.length_eq_zero_iff.1 hl]; rfl
    | succ n ih =>
      intro f l hl hf
      obtain ⟨y, l', rfl⟩ : ∃ y l', l = y :: l' := by
        cases l with
        | nil => simp at hl
        | cons y l' => exact ⟨y, l', rfl⟩
      rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
      have h0 := hf 0 (by simp)
      have hr := ih (f ∘ Nat.succ) l' (by simpa using hl) fun k hk =>
        hf (k + 1) (by simp; omega)
      rw [h0, hr]; rfl
  exact this _ _ _ rfl h

theorem mem_of_read (o : MachineState) (l : List UInt8) (a : UInt64) (h : readMemory o a l.length = some l)
    (k : Nat) (hk : k < l.length) : o.memory (a + k.toUInt64) = some l[k] := by
  have x := mapM_get (List.range l.length) l h k (by simpa using hk)
  rw [List.getElem?_eq_getElem hk] at x
  simpa using x
where mapM_get {f : Nat → Option UInt8} : ∀ (as : List Nat) (l : List UInt8), as.mapM f = some l →
    ∀ k (h : k < as.length), f as[k] = l[k]?
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, l, e, k, h => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, z, hz, e⟩ := e
    cases e
    cases k with
    | zero => exact hy
    | succ k => exact mapM_get as z hz k (by simpa using h)

/-- the byte of the loaded system at `at_decide + k` -/
theorem code_at (k : Nat) (hk : k < 4976) :
    textBytes[528 + k]? = (bytes4 decideWords)[k]? := by
  have e : bytes4 decideWords = (textBytes.drop 528).take 4976 := by decide +kernel
  rw [e, List.getElem?_take_of_lt hk, List.getElem?_drop]

theorem places : image.inbuf = 0x80100000#64 ∧ image.work = 0x81000000#64 ∧ image.workTop = 0x82000000#64 ∧
    image.outbuf = 0x801001e0#64 ∧ image.decide = 0x80000210#64 ∧
    image.decideEnd.toNat = 0x80000210 + 4976 := by decide +kernel

theorem encode_length (u : Setup) (p : List UInt64) (hp : p.length = 50) (hu : u.read.length + u.write.length ≤ 2) :
    (encode u p).length ≤ 472 := by
  have w : ∀ l : List UInt64, (Box.words l).length = 8 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [Box.words, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
                     rw [ih]; simp [Box.le8]; omega
  have pr : ∀ l : List Range, (pairs l).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons,
                       List.length_nil] at ih ⊢; omega
  unfold Box.encode
  rw [w]
  simp only [List.length_append, List.length_cons, List.length_nil, pr, hp]
  omega

theorem top_eq (n : Nat) (h : n = 0x1000000) :
    UInt64.ofBitVec 0x82000000#64 = (0x81000000 : UInt64) + n.toUInt64 := by
  subst h
  apply UInt64.toNat_inj.1
  simp
  rfl

theorem image_code : image.code = textBytes.mapIdx fun i b => (0x80000000 + i, b) := by
  simp only [image]

attribute [local irreducible] textBytes image decideWords bytes4 in
set_option maxHeartbeats 2000000 in
theorem nanoRuns : NanoRuns image := by
  intro s u p hp hu mach pwork pout hra raLo raHi pmp paddr loaded atPc r10 r11 r12 r13 r2 aligned input
  obtain ⟨ein, ew, et, eo, ed, ede⟩ := places
  have raIn : (Kernel.reg s 1).toNat < 0x80100000 := by rw [ein] at hra; exact hra
  have raCode : (Kernel.reg s 1).toNat + 4 ≤ 0x80000210 := by rw [ed] at raHi; exact raHi
  have xlen : (encode u p).length ≤ 472 := encode_length u p hp hu
  have conf : Conf s := by
    obtain ⟨c, hc, h0⟩ := pmp
    refine ⟨mach, ?_, paddr, _, atPc⟩
    rw [hc]
    congr 1
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_replicate]
    have := h0 i hi
    rwa [getElem!_pos c i hi] at this
  let q : Q := ⟨s, image.decide.toNat, image.decideEnd.toNat, (Kernel.reg s 1).toNat,
    s.mem[(Kernel.reg s 1).toNat]?⟩
  let ra : UInt64 := UInt64.ofBitVec (Kernel.reg s 1)
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = 0x1000000 := ⟨_, rfl⟩
  let call : Call := ⟨ra, 0x80100000, (encode u p).length, 0x81000000, n, 0x801001e0, 64⟩
  have ran : ra.toNat = (Kernel.reg s 1).toNat := rfl
  have pcq : (kMachine.observe q).programCounter = 0x80000210 := by
    refine (pc_obs s image.decide atPc).trans ?_
    rw [ed]; rfl
  have mem : ∀ (a : UInt64) (b : BitVec 8), a.toNat ≠ (Kernel.reg s 1).toNat → s.mem[a.toNat]? = some b →
      (kMachine.observe q).memory a = some (UInt8.ofBitVec b) := fun a b ne h => by
    show (if a.toNat = (Kernel.reg s 1).toNat then none else (s.mem[a.toNat]?).map _) = _
    rw [if_neg ne, h]; rfl
  have add : ∀ (a : UInt64) (k : Nat), a.toNat + k < 2 ^ 64 → (a + k.toUInt64).toNat = a.toNat + k :=
    fun a k h => by rw [UInt64.toNat_add]; simp; omega
  have present : ∀ (a : UInt64) (len : Nat), (Kernel.reg s 1).toNat < a.toNat → a.toNat + len < 2 ^ 64 →
      (∀ i, a.toNat ≤ i → i < a.toNat + len → (s.mem[i]?).isSome = true) →
      Proven.Top.Present (kMachine.observe q) a len := fun a len above top h k hk => by
    have e := add a k (by omega)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h (a.toNat + k) (by omega) (by omega))
    rw [mem (a + k.toUInt64) b (by omega) (by rw [e]; exact hb)]; rfl
  have loadedCode : ∀ k (h : k < code.length), s.mem[0x80000210 + k]? = some (code[k]).toBitVec := fun k h => by
    have hk : k < 4976 := code_length ▸ h
    have hl : 528 + k < textBytes.length := by
      have := code_at k hk
      rw [List.getElem?_eq_getElem (l := bytes4 decideWords) (by simpa [code] using h)] at this
      exact (List.getElem?_eq_some_iff.1 this).1
    have mm : (0x80000000 + (528 + k), textBytes[528 + k]) ∈ image.code := by
      rw [image_code]
      exact List.mem_iff_getElem?.2 ⟨528 + k, by rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hl]; rfl⟩
    have := loaded _ mm
    rw [show 0x80000210 + k = 0x80000000 + (528 + k) by omega, this]
    have e := code_at k hk
    rw [List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem (l := bytes4 decideWords) (by simpa [code] using h)] at e
    simp only [code, List.getElem_map]
    exact e
  have codeLoaded : readMemory (kMachine.observe q) 0x80000210 code.length = some code := by
    refine read_list _ _ _ fun k hk => ?_
    have hk' : k < 4976 := code_length ▸ hk
    have e := add 0x80000210 k (by simp; omega)
    have e' : (0x80000210 : UInt64).toNat = 0x80000210 := rfl
    rw [mem _ (code[k]).toBitVec (by omega) (by rw [e, e']; exact loadedCode k hk)]
  have inputLoaded : readMemory (kMachine.observe q) 0x80100000 (encode u p).length = some (encode u p) := by
    refine read_list _ _ _ fun k hk => ?_
    have e := add 0x80100000 k (by simp; omega)
    have e' : (0x80100000 : UInt64).toNat = 0x80100000 := rfl
    have h := input k hk
    rw [ein] at h
    rw [mem _ ((encode u p)[k]).toBitVec (by omega) (by rw [e, e']; exact h)]
  have R : ∀ (j : Fin 32), j ≠ 0 → (kMachine.observe q).register j.val = UInt64.ofBitVec (Kernel.reg s j) :=
    reg_obs q conf
  have sc : StartCorrect kMachine q call code (encode u p) := by
    refine
      { configured := conf
        codeLoaded := by rw [pcq]; exact codeLoaded
        inputLoaded := inputLoaded
        inputLength := rfl
        inputSmall := by unfold maxInput; omega
        returnRegister := R 1 (by decide)
        inputRegister := (R 10 (by decide)).trans (by rw [r10, ein]; rfl)
        lengthRegister := (R 11 (by decide)).trans (by
          apply UInt64.toNat_inj.1
          show (Kernel.reg s 11).toNat = _
          rw [r11]; simp; omega)
        workRegister := (R 12 (by decide)).trans (by rw [r12, ew]; rfl)
        workTopRegister := (R 2 (by decide)).trans ((congrArg UInt64.ofBitVec (r2.trans et)).trans (top_eq n hn))
        outputRegister := (R 13 (by decide)).trans (by rw [r13, eo]; rfl)
        codeAligned := by rw [pcq]; rfl
        returnAligned := aligned
        workAligned := by show (0x81000000 : UInt64).toNat % 8 = 0; rfl
        returnOutsideCode := by
          rw [pcq]; exact .inl (by show (Kernel.reg s 1).toNat + 4 ≤ 0x80000210; exact raCode)
        returnInRam := ⟨raLo, by show (Kernel.reg s 1).toNat + 4 ≤ 0x100000000; omega⟩
        returnAbsent := by
          show (if ra.toNat = (Kernel.reg s 1).toNat then none else _) = none
          rw [if_pos ran]
        inRam := by
          rw [pcq, code_length]
          intro block h
          simp only [Call.blocks, call, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;>
            refine ⟨?_, ?_⟩ <;> simp [kMachine] <;> omega
        disjoint := by
          rw [pcq, code_length]
          simp [Call.blocks, call, Apart]
          omega
        outputPresent := by
          refine present 0x801001e0 64 (by simp; omega) (by simp) fun i h1 h2 => ?_
          rw [eo] at pout
          exact pout i h1 h2
        workPresent := by
          refine present 0x81000000 n (by simp; omega) (by simp; omega) fun i h1 h2 => ?_
          rw [ew, et] at pwork
          have : (0x81000000 : UInt64).toNat = 0x81000000 := rfl
          have e1 : (0x81000000#64 : BitVec 64).toNat = 0x81000000 := rfl
          have e2 : (0x82000000#64 : BitVec 64).toNat = 0x82000000 := rfl
          exact pwork i (by omega) (by omega) }
  have ld : kTarget.loader q call code (encode u p) := by
    refine ⟨?_, ?_, ran.symm, rfl⟩
    · show image.decide.toNat = (kMachine.observe q).programCounter.toNat
      rw [pcq, ed]; rfl
    · show image.decideEnd.toNat = image.decide.toNat + code.length
      rw [ede, ed, code_length]; rfl
  have m1 : max 16 (Msp all (encode u p)) ≤ 2 ^ 24 := by
    have := msp (encode u p) (by omega)
    omega
  have sem := sem_ok (encode u p) (by omega) m1
  have ylen := m_length (encode u p)
  obtain ⟨f, run, fpc, status, out_, olen, frame, kept, fconf⟩ :=
    code_ok (T := kTarget.toG) (laws_toG kLaws) (by show 2 ^ 31 ≤ 0x80000000; omega) (I := img) has_code
      gen_p (OvOK.none gen_p lin) (s := q) (call := call) sc ld sem (by show (_root_.m (encode u p)).length ≤ 64; omega)
      (by change max 16 (Msp all (encode u p)) ≤ n; omega)
  obtain ⟨k, steps, before, fq, keeps, atRa, high_⟩ := path _ _ run
  have fra : f.ra = (Kernel.reg s 1).toNat := by rw [fq]
  have F : ∀ (j : Fin 32), j ≠ 0 → (kMachine.observe f).register j.val = UInt64.ofBitVec (Kernel.reg f.s j) :=
    reg_obs f fconf
  have xeq : ∀ (j : Fin 32), j ≠ 0 → (kMachine.observe f).register j.val = (kMachine.observe q).register j.val →
      Kernel.reg f.s j = Kernel.reg s j := fun j h e => by
    rw [F j h, R j h] at e
    exact UInt64.ofBitVec.inj e
  have a0 : Kernel.reg f.s 10 = 0 := by
    have : UInt64.ofBitVec (Kernel.reg f.s 10) = 0 := by
      rw [← F 10 (by decide)]
      refine status.trans ?_
      rw [if_neg (by intro e; rw [e] at ylen; cases ylen)]
    exact UInt64.ofBitVec.inj this
  have a1 : Kernel.reg f.s 11 = 24 := by
    have : UInt64.ofBitVec (Kernel.reg f.s 11) = 24 := by
      rw [← F 11 (by decide)]
      refine olen.trans ?_
      rw [ylen]; rfl
    exact UInt64.ofBitVec.inj this
  have back : Kernel.pc f.s = some (Kernel.reg s 1) := by
    obtain ⟨v, hv⟩ := fconf.pc
    have := (pc_obs f.s v hv).symm.trans fpc
    show f.s.regs.get? .PC = _
    rw [hv]; exact congrArg some (UInt64.ofBitVec.inj this)
  have output : Holds f.s image.outbuf.toNat (_root_.m (encode u p)) := by
    intro i hi
    have := mem_of_read _ _ _ out_ i hi
    have hi' : i < 24 := ylen ▸ hi
    have e := add 0x801001e0 i (by simp; omega)
    have e' : (0x801001e0 : UInt64).toNat = 0x801001e0 := rfl
    change (if (0x801001e0 + i.toUInt64 : UInt64).toNat = f.ra then none
      else (f.s.mem[(0x801001e0 + i.toUInt64 : UInt64).toNat]?).map _) = _ at this
    rw [e, e', fra, if_neg (by omega)] at this
    obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 this
    rw [eo]
    show f.s.mem[0x801001e0 + i]? = _
    rw [hb, ← eb]
  have same : SameOutside s f.s [(image.outbuf.toNat, image.outbuf.toNat + 64), (image.work.toNat, image.workTop.toNat)] := by
    intro a ha
    have o := ha (image.outbuf.toNat, image.outbuf.toNat + 64) (.head _)
    have w := ha (image.work.toNat, image.workTop.toNat) (.tail _ (.head _))
    have eo' : image.outbuf.toNat = 0x801001e0 := by rw [eo]; rfl
    have ew' : image.work.toNat = 0x81000000 := by rw [ew]; rfl
    have et' : image.workTop.toNat = 0x82000000 := by rw [et]; rfl
    rw [eo'] at o
    rw [ew', et'] at w
    simp only at o w
    by_cases big : 2 ^ 64 ≤ a
    · exact high_ a big
    by_cases isRa : a = (Kernel.reg s 1).toNat
    · rw [isRa]; exact atRa
    have e : (UInt64.ofNat a).toNat = a := by simp; omega
    have := frame (UInt64.ofNat a)
      (by unfold Proven.Top.Outside; rw [e, ylen]; show a < 0x801001e0 ∨ 0x801001e0 + 24 ≤ a; omega)
      (by unfold Proven.Top.Outside; rw [e]; show a < 0x81000000 ∨ 0x81000000 + n ≤ a; omega)
    change (if (UInt64.ofNat a).toNat = f.ra then none else (f.s.mem[(UInt64.ofNat a).toNat]?).map _) =
      (if (UInt64.ofNat a).toNat = (Kernel.reg s 1).toNat then none else (s.mem[(UInt64.ofNat a).toNat]?).map _) at this
    rw [e, fra, if_neg isRa, if_neg isRa] at this
    exact Option.map_injective (fun a b h => UInt8.ofBitVec.inj h) this
  refine ⟨k, f.s, steps, before, ?_, a0, a1, output, same⟩
  refine ⟨back, fun j hj => ?_, keeps.csr, keeps.there, keeps.bytes⟩
  have j0 : j ≠ 0 := by
    intro e; subst e; revert hj; decide
  have mem_ : j.val ∈ riscvMapping.kept := by
    revert hj; revert j; decide
  exact xeq j j0 (kept j.val mem_)

theorem nanoDoes : NanoDoes image := by
  intro s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨k, f, steps, before, rest⟩ :=
    nanoRuns s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  refine ⟨k, f, steps, fun j t hj st => ?_, rest⟩
  obtain ⟨last, -, go⟩ := before j t hj st
  refine ⟨last, fun h => ?_⟩
  obtain ⟨inside, machine, t', next, -⟩ := go h
  exact ⟨inside, machine, t', next⟩

end Link
