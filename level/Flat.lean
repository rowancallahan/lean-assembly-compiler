-- SPDX-License-Identifier: GPL-2.0-only
import Known
import Around
/-! # Ring 0 on Kraken: the flat memory and the page tables agree
Our own code is proved on Kraken, whose memory is flat. In the machine of Level.lean every address goes through the page tables. **`flat_step`, the heart of it:** if Kraken makes a step in the window `W`, a flat memory that has the bytes at these addresses and nothing else, and the page tables lead each address of the window to itself and no other address into it, then our machine in ring 0 makes the same step; afterwards they agree again, and nothing outside of the window has changed. So what is proved of our code on the flat memory holds in the machine. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Processor Keeps Choice Fetch resolve kraken Way.read Way.write Way.exec)
/-! ## Ring 0 -/
/-- ring 0 may read each byte that is mapped (SMAP is off), may write where the page allows it (WP is on), may run what is not marked (SMEP is off). (3A, 5.6.1) -/
def kernel (T : Nat → Option Page) (a : Nat) : Option Page := (T a).map fun p => { p with user := true }
/-- **one instruction of ring 0 that Kraken knows**, in our machine. `none`: a fault -/
noncomputable def step0 (fetch : Fetch) (c : Choice × Bool) (s : State MachineData) : Option (State MachineData) :=
  let T := kernel (translate s.mem s.rights.cr3)
  (kraken fetch (fun w a => ∃ p, (T a = some p) ∧ (match w with | .read => True | .write => p.write = true | .exec => p.exec = true)) c (shape.get s.at'.rip (s.at'.flags &&& free) s.at'.rsp s.others) (seen T s.mem)).map fun (w, d) =>
    let r := shape.put (s.at'.flags &&& free) w; ⟨⟨r.1, s.at'.cs, (s.at'.flags &&& held 0x3FFFFF) ||| (r.2.1 &&& free), r.2.2.1, s.at'.ss⟩, r.2.2.2, s.rights, after T s.mem d, s.segs⟩
/-! ## The window -/
/-- the flat memory that Kraken is given: the bytes at the addresses `W`, and nothing else -/
def bytesOf (W : Nat → Bool) (m : Mem) (a : Nat) : Option UInt8 := if W a then some (m a) else none
noncomputable def window (W : Nat → Bool) (m : Mem) : DataMem := memOf (bytesOf W m)
theorem window_at (W : Nat → Bool) (m : Mem) (x : BitVec 64) : (window W m)[x]? = bytesOf W m x.toNat := (mem_of _).choose_spec x
/-- one step of Kraken in the window: every byte that it reads, writes or runs lies there -/
noncomputable def flat (W : Nat → Bool) (fetch : Fetch) (c : Choice × Bool) (k : (MachineData × Int64) × DataMem) : Option ((MachineData × Int64) × DataMem) := kraken fetch (fun _ a => W a = true) c k.1 k.2
/-- the page tables lead each address of the window to itself, writable and to be run; and no other address leads there -/
structure Ident (T : Nat → Option Page) (W : Nat → Bool) : Prop where
  here : ∀ (a : Nat), W a = true → ∃ p, (T a = some p) ∧ (p.place = a) ∧ (p.write = true) ∧ (p.exec = true)
  alone : ∀ (a : Nat) (p : Page), T a = some p → W p.place = true → a = p.place
  high : ∀ (a : Nat), W a = true → a < 2 ^ 64
/-- Kraken's state and our machine say the same: registers, flags, next instruction, and the bytes of the window -/
def Agree (W : Nat → Bool) (k : (MachineData × Int64) × DataMem) (s : State MachineData) : Prop := (k.1 = shape.get s.at'.rip (s.at'.flags &&& free) s.at'.rsp s.others) ∧ (k.2 = window W s.mem)
/-- what a step of our own code leaves alone: the ring, the stack segment, all flags but the seven that Kraken knows (so IF, IOPL, TF, NT, AC, ID), the registers of `Rights`, ds es fs gs, and all memory outside of the window -/
structure Kept (W : Nat → Bool) (s t : State MachineData) : Prop where
  cs : t.at'.cs = s.at'.cs
  ss : t.at'.ss = s.at'.ss
  flags : t.at'.flags &&& 0x3E7300 = s.at'.flags &&& 0x3E7300
  rights : t.rights = s.rights
  segs : t.segs = s.segs
  mem : ∀ (q : Nat), W q = false → t.mem q = s.mem q
/-- what the code is does not change if there is more memory around it -/
def Steady (fetch : Fetch) : Prop := ∀ (d e : DataMem) (pc : Int64) (r : Labels × Instr × Int64), (∀ (x : BitVec 64) (b : UInt8), d[x]? = some b → e[x]? = some b) → fetch d pc = some r → fetch e pc = some r
/-! ## Proofs -/
theorem mem_ext {d e : DataMem} (h : ∀ (x : BitVec 64), d[x]? = e[x]?) : d = e := Std.ExtHashMap.ext_getElem? h
/-- Kraken as a processor: with a larger memory, and with more allowed, it does the same -/
theorem kraken_twin {fetch : Fetch} (st : Steady fetch) {ok ok' : Box.X64.Way → Nat → Prop} (le : ∀ (w : Box.X64.Way) (a : Nat), ok w a → ok' w a) {c : Choice × Bool} {w w' : MachineData × Int64} {d d' e : DataMem}
    (sub : ∀ (x : BitVec 64) (b : UInt8), d[x]? = some b → e[x]? = some b) (h : kraken fetch ok c w d = some (w', d')) :
    ∃ e', (kraken fetch ok' c w e = some (w', e')) ∧ (Twin (fun x => (d[x]?).isSome = true) e d' e') ∧ (w'.1.dmem = ∅) := by
  have T : Twin (fun x => (d[x]?).isSome = true) e d e := ⟨fun x => by cases q : d[x]? with | none => rfl | some b => rw [sub x b q]; rfl, fun x k => k⟩
  unfold kraken at h ⊢; split at h
  · cases h
  · rename_i l i n f; rw [st _ _ _ _ sub f]; dsimp only at h ⊢
    have run : ∀ (i : Instr) (r : (MachineData × Int64) × DataMem), ((resolve ok c.1 (@Instr.interp l i { w.1 with dmem := d } ⟨w.2, w.2 + n⟩ (fun t => .done ⟨t, w.2 + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t => (({ t.data with dmem := ∅ }, t.pc), t.data.dmem)) = some r →
        ∃ e', (((resolve ok' c.1 (@Instr.interp l i { w.1 with dmem := e } ⟨w.2, w.2 + n⟩ (fun t => .done ⟨t, w.2 + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t => (({ t.data with dmem := ∅ }, t.pc), t.data.dmem)) = some (r.1, e')) ∧ (Twin (fun x => (d[x]?).isSome = true) e r.2 e') ∧ (r.1.1.dmem = ∅) := by
      intro i r h; obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨e', h2, h3⟩ := resolve_both le (@instr_both l i _ _ _ { w.1 with dmem := d } ⟨w.2, w.2 + n⟩ (w.2 + n) T) h1
      exact ⟨e', by rw [h2]; rfl, h3, rfl⟩
    split at h
    · rename_i r; rw [if_pos r]; split at h
      · cases h
      · rename_i a i' o; split at h
        · cases h
        · rename_i z; rw [if_neg z]; obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
          obtain ⟨e', g1, g2, g3⟩ := run _ _ h1; exact ⟨e', by rw [g1]; rfl, g2, g3⟩
    · rename_i r; rw [if_neg r]; exact run _ _ h
/-- registers put into our machine and taken out again are the same -/
theorem get_put (w : MachineData × Int64) (h : w.1.dmem = ∅) (f : Nat) : let r := shape.put (f &&& free) w; shape.get r.1 (((f &&& held 0x3FFFFF) ||| (r.2.1 &&& free)) &&& free) r.2.2.1 r.2.2.2 = w := by
  obtain ⟨⟨regs, zmms, ⟨cf, pf, af, zf, sf, of⟩, df, dmem⟩, pc⟩ := w; dsimp only at h; subst h; dsimp only [shape]
  have t : ∀ (i K : Nat), Nat.testBit 0x244100 i = false → Nat.testBit (held 0x3FFFFF) i = false → Nat.testBit free i = true → bit i (((f &&& held 0x3FFFFF) ||| ((((f &&& free) &&& 0x244100) ||| K) &&& free)) &&& free) = Nat.testBit K i := fun i K h1 h2 h3 => by
    unfold bit; rw [← Nat.testBit_eq_decide_div_mod_eq]; simp [Nat.testBit_and, Nat.testBit_or, h1, h2, h3]
  have b := fun (i : Nat) (h1 : Nat.testBit 0x244100 i = false) (h2 : Nat.testBit (held 0x3FFFFF) i = false) (h3 : Nat.testBit free i = true) => t i (flag 0 cf + flag 2 pf + flag 4 af + flag 6 zf + flag 7 sf + flag 11 of + flag 10 df) h1 h2 h3
  rw [b 0 (by decide) (by decide) (by decide), b 2 (by decide) (by decide) (by decide), b 4 (by decide) (by decide) (by decide), b 6 (by decide) (by decide) (by decide), b 7 (by decide) (by decide) (by decide), b 11 (by decide) (by decide) (by decide), b 10 (by decide) (by decide) (by decide)]
  have b : let K := flag 0 cf + flag 2 pf + flag 4 af + flag 6 zf + flag 7 sf + flag 11 of + flag 10 df; (K.testBit 0 = cf) ∧ (K.testBit 2 = pf) ∧ (K.testBit 4 = af) ∧ (K.testBit 6 = zf) ∧ (K.testBit 7 = sf) ∧ (K.testBit 11 = of) ∧ (K.testBit 10 = df) := by clear b t; revert cf pf af zf sf of df; decide
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := b; rw [b0, b1, b2, b3, b4, b5, b6]
  have p1 : UInt64.ofNat regs.rsp.toNat = regs.rsp := UInt64.ofNat_toNat
  have p2 : Int64.ofNat pc.toUInt64.toNat = pc := by apply Int64.toBitVec_inj.1; rw [Int64.toBitVec_ofNat']; exact BitVec.ofNat_toNat _ _ |>.trans (by simp)
  rw [p1, p2]
/-- the flags that Kraken does not know stay -/
theorem flags_same (f K : Nat) (h : K &&& 0x3E7300 = 0) : ((f &&& held 0x3FFFFF) ||| ((((f &&& free) &&& 0x244100) ||| K) &&& free)) &&& 0x3E7300 = f &&& 0x3E7300 := by
  apply Nat.eq_of_testBit_eq; intro i; have h := congrArg (Nat.testBit · i) h; simp only [Nat.testBit_and, Nat.zero_testBit] at h
  simp only [Nat.testBit_and, Nat.testBit_or]
  by_cases l : i < 22
  · have : ∀ (i : Nat), i < 22 → (Nat.testBit 0x3E7300 i = (Nat.testBit (held 0x3FFFFF) i || Nat.testBit 0x244100 i)) ∧ (Nat.testBit 0x244100 i = true → Nat.testBit free i = true) := by decide
    obtain ⟨u1, u2⟩ := this i l; rw [u1] at h ⊢; revert h u2
    cases Nat.testBit f i <;> cases Nat.testBit K i <;> cases Nat.testBit (held 0x3FFFFF) i <;> cases Nat.testBit 0x244100 i <;> cases Nat.testBit free i <;> decide
  · rw [show Nat.testBit 0x3E7300 i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x3E7300 < 2 ^ 22) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem known_flags (w : MachineData) : (flag 0 w.status.cf + flag 2 w.status.pf + flag 4 w.status.af + flag 6 w.status.zf + flag 7 w.status.sf + flag 11 w.status.of + flag 10 w.df) &&& 0x3E7300 = 0 := by
  obtain ⟨_, _, ⟨cf, pf, af, zf, sf, of⟩, df, _⟩ := w; dsimp only; revert cf pf af zf sf of df; decide
/-- **the flat memory and the page tables agree**: one step -/
theorem flat_step {W : Nat → Bool} {fetch : Fetch} (st : Steady fetch) {c : Choice × Bool} {k k' : (MachineData × Int64) × DataMem} {s : State MachineData} (I : Ident (translate s.mem s.rights.cr3) W) (A : Agree W k s) (h : flat W fetch c k = some k') :
    ∃ t, (step0 fetch c s = some t) ∧ (Agree W k' t) ∧ (Kept W s t) := by
  obtain ⟨w, d⟩ := k; obtain ⟨w', d'⟩ := k'; obtain ⟨rfl, rfl⟩ := A; have h : kraken fetch _ c _ (window W s.mem) = some (w', d') := h
  generalize hT : translate s.mem s.rights.cr3 = T at I
  have big : ∀ (x : BitVec 64) (p : Page), T x.toNat = some p → (seen (kernel T) s.mem)[x]? = some (s.mem p.place) := fun x p e => by rw [seen_at]; unfold sees kernel; rw [e]; rfl
  have sub : ∀ (x : BitVec 64) (b : UInt8), (window W s.mem)[x]? = some b → (seen (kernel T) s.mem)[x]? = some b := fun x b e => by
    rw [window_at] at e; unfold bytesOf at e; split at e
    · rename_i r; obtain ⟨p, h1, h2, _⟩ := I.here _ r; rw [big x p h1, h2]; exact e
    · cases e
  obtain ⟨e', h1, h2, h3⟩ := kraken_twin (ok' := fun w a => ∃ p, (kernel T a = some p) ∧ (match w with | .read => True | .write => p.write = true | .exec => p.exec = true)) st
    (fun w a r => by obtain ⟨p, g1, _, g3, g4⟩ := I.here a r; refine ⟨{ p with user := true }, by unfold kernel; rw [g1]; rfl, ?_⟩; cases w; exacts [trivial, g3, g4]) sub h
  have out : ∀ (x : BitVec 64), W x.toNat = false → d'[x]? = none := fun x r => by
    rw [Box.X64.kraken_keeps fetch _ _ _ _ _ _ h x (by rw [r]; decide), window_at]; unfold bytesOf; rw [r]; rfl
  have some' : ∀ (x : BitVec 64), W x.toNat = true → ∃ b, d'[x]? = some b := fun x r => Option.isSome_iff_exists.1 (h2.keys x (by rw [window_at]; unfold bytesOf; rw [if_pos r]; rfl))
  have inM : ∀ (x : BitVec 64), W x.toNat = true → d'[x]? = some (after (kernel T) s.mem e' x.toNat) := fun x r => by
    obtain ⟨b, hb⟩ := some' x r; obtain ⟨p, g1, g2, _⟩ := I.here _ r
    have ex : ∃ (b : UInt8) (y : BitVec 64) (p : Page), (kernel T y.toNat = some p) ∧ (p.user = true) ∧ (p.place = x.toNat) ∧ (e'[y]? = some b) := ⟨b, x, { p with user := true }, by unfold kernel; rw [g1]; rfl, rfl, g2, h2.sub x b hb⟩
    unfold after; rw [dif_pos ex]; obtain ⟨y, q, q1, _, q3, q4⟩ := ex.choose_spec
    obtain ⟨q0, z1, rfl⟩ := Option.map_eq_some_iff.1 q1; have q3 : q0.place = x.toNat := q3
    have yx : y = x := BitVec.eq_of_toNat_eq ((I.alone _ _ z1 (by rw [q3]; exact r)).trans q3)
    rw [yx, h2.sub x b hb] at q4; rw [hb, q4]
  have outM : ∀ (q : Nat), W q = false → after (kernel T) s.mem e' q = s.mem q := fun q r => by
    unfold after; split
    · rename_i ex; obtain ⟨y, p, q1, _, q3, q4⟩ := ex.choose_spec; obtain ⟨p0, z1, rfl⟩ := Option.map_eq_some_iff.1 q1; have q3 : p0.place = q := q3
      have ny : W y.toNat = false := by
        cases z : W y.toNat with | false => rfl | true => obtain ⟨p1, g1, g2, _⟩ := I.here _ z; cases z1.symm.trans g1; rw [← q3, g2, z] at r; cases r
      rw [h2.same, out y ny, Option.none_or, big y p0 z1, q3] at q4; exact (Option.some.inj q4).symm
    · rfl
  unfold step0; dsimp only; rw [hT, h1]
  refine ⟨_, rfl, ⟨(get_put w' h3 s.at'.flags).symm, mem_ext fun x => ?_⟩, rfl, rfl, flags_same _ _ (known_flags _), rfl, rfl, outM⟩
  rw [window_at]; unfold bytesOf; split
  · rename_i r; exact inM x r
  · rename_i r; exact out x (by simpa using r)
/-- any number of steps; `c`: what each of them gets from outside -/
noncomputable def flats (W : Nat → Bool) (fetch : Fetch) (c : Nat → Choice × Bool) : Nat → (MachineData × Int64) × DataMem → Option ((MachineData × Int64) × DataMem)
  | 0, k => some k
  | n + 1, k => (flats W fetch c n k).bind (flat W fetch (c n))
noncomputable def steps0 (fetch : Fetch) (c : Nat → Choice × Bool) : Nat → State MachineData → Option (State MachineData)
  | 0, s => some s
  | n + 1, s => (steps0 fetch c n s).bind (step0 fetch (c n))
/-- **and any number of steps**, if the page tables do not lie in the window -/
theorem flat_steps {W : Nat → Bool} {fetch : Fetch} (st : Steady fetch) {c : Nat → Choice × Bool} {k : (MachineData × Int64) × DataMem} {s : State MachineData} (I : Ident (translate s.mem s.rights.cr3) W) (A : Agree W k s)
    (tab : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = s.mem q) → translate m s.rights.cr3 = translate s.mem s.rights.cr3) : ∀ {n : Nat} {k' : (MachineData × Int64) × DataMem}, flats W fetch c n k = some k' →
    ∃ t, (steps0 fetch c n s = some t) ∧ (Agree W k' t) ∧ (Kept W s t) := by
  intro n; induction n with
  | zero => intro k' h; cases h; exact ⟨s, rfl, A, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro k' h; obtain ⟨k1, h1, h2⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨t, g1, g2, g3⟩ := ih h1
    obtain ⟨u, u1, u2, u3⟩ := flat_step st (by rw [g3.rights, tab _ g3.mem]; exact I) g2 h2
    exact ⟨u, by unfold steps0; rw [g1]; exact u1, u2, u3.cs.trans g3.cs, u3.ss.trans g3.ss, u3.flags.trans g3.flags, u3.rights.trans g3.rights, u3.segs.trans g3.segs, fun q r => (u3.mem q r).trans (g3.mem q r)⟩
end Level
