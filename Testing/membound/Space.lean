/- Testing/membound/Space: `memoryNeeded` of four small programs, for EVERY input up to `maxInput`.
The programs are given as texts; their syntax trees are checked against the texts in the kernel. -/
import Push
import Nano.Tests.MainCert
import Nano.Tests.MainWitness
import Nano.Main.ParCapBnd

set_option autoImplicit false

namespace MemBound
open Templates CallProbe NanoMain ParSpec

/-! ## from the run of main to `spaceC` -/

/-- if `u` usable bytes never run out of room, `memoryNeeded` is at most `u + 31` -/
theorem space_le {x : List UInt8} {p : List DefA} (hg : gOf x = some p) (inp : List UInt8) (u : Nat) (hu : u ≤ 2 ^ 31)
    (h : ∀ (T : Buf) (hb : Nat), hb % 8 = 0 → 2 ^ 31 ≤ hb → hb + u ≤ 2 ^ 32 →
      ∃ r, RSV (fun _ => none) p inp T hb u = .ok r) : spaceC x inp ≤ u + 31 := by
  have good : GoodU (fun _ => none) p inp u := by
    intro T hb h8 h31 h32 e
    obtain ⟨r, hr⟩ := h T hb h8 h31 h32
    rw [hr] at e; cases e
  have := lfind_le (GoodU (fun _ => none) p inp) (2 ^ 32) 0 u (Nat.zero_le _) (by omega) good
  unfold spaceC; rw [hg]; simp only [Msp]; unfold MspV thr; omega

/-- a text that the ownership stage leaves as it is: Gen gets the parsed program -/
theorem gOf_plain {x : List UInt8} {ts : List UInt64} {p : List DefA} (hx : x.length < 2 ^ 31) (hl : C.s10 x = ts)
    (hd : DsSpec.ds ts = some ts) (hts : ts ≠ []) (hp : progEq (refParse ts) p = true) (hn : NumSpec.numOkP p = true)
    (hlen : ts.length < 2 ^ 24) (ho : C.o41 (serialize p) = serialize p) (_hL : LinearK p) : gOf x = some p := by
  have hp' : ParsesProgram ts p := progEq_eq hp
  have hpo := pOf_eq ⟨ts, LexSpec.s10_sound x hx ts hl hts, hd⟩ hp' hn
  obtain ⟨hb, hDB⟩ := parsed_bnd hp' hlen
  have hs := ParSerLen.ser_lt hp' hlen
  unfold gOf; rw [hpo]
  exact gP_eq ho (stage_eq hp' hb hDB hs ho fun d hd => ⟨hDB d hd, parsed_wa hp' hb hs d hd⟩)

/-! ## small steps of the heap semantics -/

theorem leaf_ok {V : Env → UInt64} {env : Env} {sp : Nat} {H : Hp} (h : H.top + 8 ≤ sp) :
    leafF V env sp H = .ok ([V env], H) := by unfold leafF; rw [ite_eq_left h]

theorem loc_ok {k : Nat} {env : Env} {sp : Nat} {H : Hp} (h : H.top + 8 ≤ sp) :
    localF k 1 env sp H = .ok ([env k], H) := by
  unfold localF pairF
  rw [leaf_ok h]; rfl

theorem pair_ok {wa : Nat} {SA SB : SemWX} {env : Env} {sp : Nat} {H H1 H2 : Hp} {a b : List UInt64}
    (h1 : SA env sp H = .ok (a, H1)) (h2 : SB env (sp - 8 * wa) H1 = .ok (b, H2)) :
    pairF wa SA SB env sp H = .ok (a ++ b, H2) := by
  unfold pairF; rw [h1]; simp only [Except.bind]; rw [h2]

theorem fin2_ok {SP : SemWX} {F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} {env : Env} {sp : Nat}
    {H H1 H2 : Hp} {a b c : UInt64} (h1 : SP env sp H = .ok ([a, b], H1)) (h2 : F a b (sp - 16) H1 = .ok (c, H2)) :
    fin2F SP F env sp H = .ok ([c], H2) := by
  unfold fin2F; rw [h1]; simp only [Except.bind]; rw [h2]; rfl

theorem fin1_ok {SP : SemWX} {F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} {env : Env} {sp : Nat}
    {H H1 H2 : Hp} {a c : UInt64} (h1 : SP env sp H = .ok ([a], H1)) (h2 : F a (sp - 8) H1 = .ok (c, H2)) :
    fin1F SP F env sp H = .ok ([c], H2) := by
  unfold fin1F; rw [h1]; simp only [Except.bind]; rw [h2]; rfl

theorem call_ok {pa : Nat} {SA : SemWX} {Sd : SemDX} {env : Env} {sp : Nat} {H H1 : Hp} {a : List UInt64}
    {r : List UInt64 × Hp} (h1 : SA env sp H = .ok (a, H1)) (h2 : Sd a (sp - 8 * pa) H1 = .ok r) :
    callF pa SA Sd env sp H = .ok r := by
  unfold callF; rw [h1]; simp only [Except.bind]; rw [h2]

theorem def_ok {p nl : Nat} {Sb : SemWX} {args : List UInt64} {sp : Nat} {H : Hp} {r : List UInt64 × Hp}
    (h : H.top + 16 + 8 * (nl - p) + 2000 ≤ sp) (hb : Sb (argEnv p args) (sp - 16 - 8 * (nl - p)) H = .ok r) :
    defSF p nl Sb args sp H = .ok r := by
  unfold defSF; rw [ite_eq_left h]; exact hb

/-- a new list -/
theorem bnew_ok {hb : Nat} {env : Env} {sp : Nat} {H H' : Hp} {a : UInt64}
    (h : takeF hb iniSize sp H = .ok (a, H')) : oneF (fun _ => takeF hb iniSize) env sp H = .ok ([a], H') := by
  show (takeF hb iniSize sp H).map _ = _
  rw [h]; rfl

theorem start_top (hb : Nat) : (startH hb).top = hb + 224 := rfl

/-! ## a fuel loop that keeps something true -/

/-- if every round with `I k` succeeds and reaches `I (k + 1)` for at most `N` rounds, and the last round (fuel 0)
succeeds, the loop succeeds -/
theorem loop_ok {p sp : Nat} {SZ SS : SemTX} (I : Nat → Env → Hp → Prop) (N : Nat) (Q : List UInt64 → Hp → Prop)
    (stop : ∀ env H, I N env H → ∃ vs H', SZ env sp H = .ok (.inl vs, H') ∧ Q vs H')
    (step : ∀ k env H, k < N → I k env H → ∃ st H', SS (decE env) sp H = .ok (.inr st, H') ∧
      I (k + 1) (setW (decE env) 1 (p - 1) st) H') :
    ∀ n k env H, I k env H → env 0 = UInt64.ofNat n → n < 2 ^ 64 → k + n = N →
      (∀ st, (setW (decE env) 1 (p - 1) st) 0 = env 0 - 1) →
      ∃ vs H', loopGoF p SZ SS sp n env H = .ok (vs, H') ∧ Q vs H' := by
  intro n
  induction n with
  | zero =>
    intro k env H hI h0 _ hk _
    have kN : k = N := by omega
    subst kN
    obtain ⟨vs, H', e, q⟩ := stop env H hI
    refine ⟨vs, H', ?_, q⟩
    unfold loopGoF
    rw [ite_eq_left (by rw [h0]; rfl), e]; rfl
  | succ n ih =>
    intro k env H hI h0 hn hk _
    have ne : env 0 ≠ 0 := by
      rw [h0]; intro e
      have := congrArg UInt64.toNat e
      rw [toNat_of hn] at this; simp at this
    obtain ⟨st, H', e, hI'⟩ := step k env H (by omega) hI
    have z : ∀ (env : Env) (st : List UInt64), (setW (decE env) 1 (p - 1) st) 0 = env 0 - 1 := by
      intro env st; unfold setW decE; rw [ite_eq_right (by omega)]; rfl
    have h0' : (setW (decE env) 1 (p - 1) st) 0 = UInt64.ofNat n := by
      rw [z, h0]
      apply UInt64.toNat_inj.1
      have one : (1 : UInt64) ≤ UInt64.ofNat (n + 1) := by
        rw [UInt64.le_iff_toNat_le, toNat_of hn]; show 1 ≤ n + 1; omega
      rw [UInt64.toNat_sub_of_le _ _ one, toNat_of hn, toNat_of (by omega)]; rfl
    obtain ⟨vs, H'', e2, q⟩ := ih (k + 1) _ H' hI' h0' (by omega) (by omega) (fun st => z _ st)
    refine ⟨vs, H'', ?_, q⟩
    unfold loopGoF
    rw [ite_eq_right ne]
    simp only [e, Except.bind]
    exact e2

/-! ## the programs -/

def copyText : List UInt8 := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []".toUTF8.toList

def upperText : List UInt8 := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (if 96 < rd x i then if rd x i < 123 then rd x i - 32 else rd x i else rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []".toUTF8.toList

def sumText : List UInt8 := "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\ndef m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)".toUTF8.toList

/-- the body of `m` in `copy` and `upper`: `f (len' x) 0 []` -/
def mainList : Nd := .call 0 [.prim 1 [], .const 0, .prim 5 []]

def copyVal : Nd := .prim 2 [.loc 1 1]

def upperVal : Nd :=
  .ite 2 (.const 96) (.prim 2 [.loc 1 1])
    (.ite 2 (.prim 2 [.loc 1 1]) (.const 123) (.bin 2 (.prim 2 [.loc 1 1]) (.const 32)) (.prim 2 [.loc 1 1]))
    (.prim 2 [.loc 1 1])

/-- a loop that pushes one value per round -/
def pushProg (val : Nd) : List DefA :=
  [{ id := 0, npw := 3, nslots := 3, kind := 1, nres := 1,
     body := .loop (.loc 2 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]])) },
   { id := 1, npw := 0, nslots := 0, kind := 0, nres := 1, body := mainList }]

def sumProg : List DefA :=
  [{ id := 0, npw := 3, nslots := 3, kind := 1, nres := 1,
     body := .loop (.loc 2 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])])) },
   { id := 1, npw := 0, nslots := 0, kind := 0, nres := 1,
     body := .prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]] }]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem copy_gOf : gOf copyText = some (pushProg copyVal) :=
  gOf_plain (ts := C.s10 copyText) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨[[0, 0, 1], []], by decide +kernel, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem upper_gOf : gOf upperText = some (pushProg upperVal) :=
  gOf_plain (ts := C.s10 upperText) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨[[0, 0, 1], []], by decide +kernel, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum_gOf : gOf sumText = some sumProg :=
  gOf_plain (ts := C.s10 sumText) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨[[0, 0, 0], []], by decide +kernel, by decide⟩

/-! ## the value pushed: it takes no memory -/

/-- evaluating `val` with 200 bytes of stack above the heap gives one word and leaves the heap as it is -/
def Pure (val : Nd) : Prop :=
  ∀ (K : SC) (fs : Nat → SemDX) (env : Env) (sp : Nat) (H : Hp), H.top + 200 ≤ sp →
    wd K val = 1 ∧ ∃ v, svF K fs val env sp H = .ok ([v], H)

theorem rd_ok (K : SC) (fs : Nat → SemDX) (env : Env) (sp : Nat) (H : Hp) (h : H.top + 16 ≤ sp) :
    ∃ v, svF K fs (.prim 2 [.loc 1 1]) env sp H = .ok ([v], H) := by
  have a : svLF K fs [.loc 1 1] env sp H = .ok ([env 1], H) := by
    simp only [svLF, svF, wd]
    exact pair_ok (loc_ok (by omega)) (b := []) rfl
  have e : svF K fs (.prim 2 [.loc 1 1]) = fin1F (svLF K fs [.loc 1 1]) (fun a sp H => ofO .stuck (primF1 K 2 a sp H)) := by
    simp only [svF, primSF]
    rfl
  rw [e]
  exact ⟨_, fin1_ok a (by simp only [primF1, ite_true, rdF1, ofO]; rfl)⟩

theorem copy_pure : Pure copyVal := fun K fs env sp H h => ⟨by unfold copyVal; rw [wd], rd_ok K fs env sp H (by omega)⟩

theorem if_ok (cmp : Nat) (SP ST SE : SemWX) (env : Env) (sp : Nat) (H : Hp) (a b : UInt64)
    (hp : SP env sp H = .ok ([a, b], H)) (ht : ∃ v, ST env sp H = .ok ([v], H)) (he : ∃ v, SE env sp H = .ok ([v], H)) :
    ∃ v, ifF cmp SP ST SE env sp H = .ok ([v], H) := by
  unfold ifF; rw [hp]; simp only [Except.bind]
  split
  · exact ht
  · exact he

theorem upper_pure : Pure upperVal := by
  intro K fs env sp H h
  refine ⟨by unfold upperVal; rw [wd, wd, wd], ?_⟩
  have rd := fun sp (h : H.top + 16 ≤ sp) => rd_ok K fs env sp H h
  have const : ∀ (v : UInt64) sp, H.top + 8 ≤ sp → svF K fs (.const v) env sp H = .ok ([v], H) := by
    intro v sp h; simp only [svF]; exact leaf_ok h
  have right : ∀ (v : UInt64) sp, rightF (.const v) (svF K fs (.const v)) env sp H = .ok ([v], H) := by
    intro v sp; rfl
  have w : ∀ v : Nd, v = .prim 2 [.loc 1 1] → wd K v = 1 := by intro v e; subst e; rfl
  -- 96 < rd x i
  obtain ⟨c, hc⟩ := rd (sp - 8 * 1) (by omega)
  have cond1 : pairF 1 (svF K fs (.const 96)) (rightF (.prim 2 [.loc 1 1]) (svF K fs (.prim 2 [.loc 1 1]))) env sp H
      = .ok ([96, c], H) := by
    refine pair_ok (const 96 sp (by omega)) (b := [c]) ?_
    rw [rightF_none rfl]; exact hc
  -- rd x i < 123
  obtain ⟨d, hd⟩ := rd sp (by omega)
  have cond2 : pairF 1 (svF K fs (.prim 2 [.loc 1 1])) (rightF (.const 123) (svF K fs (.const 123))) env sp H
      = .ok ([d, 123], H) :=
    pair_ok hd (b := [123]) (right 123 _)
  -- rd x i - 32
  have sub : ∃ v, svF K fs (.bin 2 (.prim 2 [.loc 1 1]) (.const 32)) env sp H = .ok ([v], H) := by
    rw [svF]
    exact ⟨_, fin2_ok (pair_ok hd (b := [32]) (right 32 _)) (by simp only [aluF2, ofO]; rfl)⟩
  have inner : ∃ v, svF K fs (.ite 2 (.prim 2 [.loc 1 1]) (.const 123) (.bin 2 (.prim 2 [.loc 1 1]) (.const 32))
      (.prim 2 [.loc 1 1])) env sp H = .ok ([v], H) := by
    rw [svF]
    exact if_ok _ _ _ _ _ _ _ d 123 cond2 sub (rd sp (by omega))
  unfold upperVal
  rw [svF]
  exact if_ok _ _ _ _ _ _ _ 96 c cond1 inner (rd sp (by omega))

/-! ## `copy` and `upper` -/

def pushStep (val : Nd) : Nd := .cont (.pair [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]])

theorem push_loop (val : Nd) (hv : Pure val) (K : SC) (fs : Nat → SemDX) (hb N sp : Nat) (hK : K.hb = hb)
    (h8 : hb % 8 = 0) (hN : N ≤ 2 ^ 20) (hsp : hb + 2520 + 40 * N ≤ sp) (big : sp < 2 ^ 62) (env : Env) (H : Hp)
    (a : UInt64) (g : Grows hb H a 0 0) (e0 : env 0 = UInt64.ofNat N) (e2 : env 2 = a) :
    ∃ vs H', loopGoF 3 (stF K fs (.loc 2 1)) (stF K fs (pushStep val)) sp N env H = .ok (vs, H') ∧
      ∃ a i, Grows hb H' a N i := by
  have top : ∀ {H a k i}, Grows hb H a k i → H.top ≤ hb + 288 + 40 * k := by
    intro H a k i g; rw [g.top]; exact topAt_le g.small
  exact loop_ok (p := 3) (sp := sp) (SZ := stF K fs (.loc 2 1)) (SS := stF K fs (pushStep val))
    (fun k env H => k ≤ N ∧ ∃ a i, Grows hb H a k i ∧ env 2 = a) N (fun _ H => ∃ a i, Grows hb H a N i)
    (by
      intro env H ⟨_, a, i, g, _⟩
      have := top g
      refine ⟨[env 2], H, ?_, a, i, g⟩
      simp only [stF, svF, exitF]
      rw [loc_ok (by omega)]; rfl)
    (by
      intro k env H hk ⟨_, a, i, g, ha⟩
      have ht := top g
      have hbin : svF K fs (.bin 1 (.loc 1 1) (.const 1)) (decE env) sp H
          = .ok ([binR 1 (decE env 1) 1], H) := by
        rw [svF]
        refine fin2_ok (pair_ok (a := [decE env 1]) (b := [1]) (H1 := H) ?_ rfl) rfl
        rw [svF]; exact loc_ok (by omega)
      obtain ⟨w, v, hval⟩ := hv K fs (decE env) (sp - 8 * 1 - 8 * 1) H (by omega)
      obtain ⟨a', H', i', hpush, g'⟩ := push (sp := sp - 8 * 1 - 16) g h8 (by omega) (by omega) (by omega) v
      have hprim : svF K fs (.prim 4 [.loc 2 1, val]) (decE env) (sp - 8 * 1) H = .ok ([a'], H') := by
        have args : svLF K fs [.loc 2 1, val] (decE env) (sp - 8 * 1) H = .ok ([a, v], H) := by
          rw [svLF, svLF, svLF, w, show wd K (.loc 2 1) = 1 from by rw [wd]]
          refine pair_ok (a := [a]) (b := [v]) (H1 := H) ?_ (pair_ok (b := []) hval rfl)
          rw [svF, loc_ok (by omega)]
          exact congrArg (fun z => Except.ok ([z], H)) ha
        have e : svF K fs (.prim 4 [.loc 2 1, val]) = fin2F (svLF K fs [.loc 2 1, val]) (primF2F K 4) := by
          rw [svF]; rfl
        rw [e]
        refine fin2_ok args ?_
        show bpushFF K.hb a v _ H = _
        rw [hK]; exact hpush
      refine ⟨[binR 1 (decE env 1) 1, a'], H', ?_, by omega, a', i', g', rfl⟩
      have pairs : svLF K fs [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]] (decE env) sp H
          = .ok ([binR 1 (decE env 1) 1, a'], H') := by
        rw [svLF, svLF, svLF, show wd K (.bin 1 (.loc 1 1) (.const 1)) = 1 from by rw [wd],
          show wd K (.prim 4 [.loc 2 1, val]) = 1 from by rw [wd]]
        exact pair_ok (a := [_]) (b := [a']) hbin (pair_ok (b := []) hprim rfl)
      rw [pushStep, stF, svF]
      unfold contF; rw [pairs]; rfl)
    N 0 env H ⟨by omega, a, 0, g, e2⟩ e0 (by omega) (by omega)
    (fun st => by unfold setW decE; rw [ite_eq_right (by omega)]; rfl)

theorem push_run (val : Nd) (hv : Pure val) (inp : List UInt8) (hin : inp.length ≤ 2 ^ 20) (T : Buf) (hb : Nat)
    (h8 : hb % 8 = 0) (h32 : hb + (2600 + 40 * inp.length) ≤ 2 ^ 32) :
    ∃ r, RSV (fun _ => none) (pushProg val) inp T hb (2600 + 40 * inp.length) = .ok r := by
  unfold RSV
  let P := pcOf κC hb (UInt64.ofNat inp.length) (inpW inp) T (fun _ => none)
  let sp := hb + (2600 + 40 * inp.length)
  have big : sp < 2 ^ 62 := by omega
  show ∃ r, semAtF P (pushProg val) 1 [] sp (startH hb) = .ok r
  rw [semAtF_eq P _ rfl, show depthUD (dA (pushProg val) 1) [] = 0 from rfl, semAtDF]
  obtain ⟨a, H0, new, g0⟩ := take_new (sp := sp - 16 - 8 * 1 - 8 * 1) h8 (by omega) (by omega)
  have callee : ∃ r, semAtF P (pushProg val) 0 [UInt64.ofNat inp.length, 0, a] (sp - 16 - 8 * 3) H0 = .ok r := by
    have hlen : (UInt64.ofNat inp.length).toNat = inp.length := toNat_of (by omega)
    rw [semAtF_eq P _ rfl, show depthUD (dA (pushProg val) 0) [UInt64.ofNat inp.length, 0, a]
      = inp.length + 1 from by show (UInt64.ofNat inp.length).toNat + 1 = _; rw [hlen], semAtDF]
    have htop : H0.top = hb + 272 := by rw [g0.top]; unfold topAt; omega
    have body : (dA (pushProg val) 0).body = .loop (.loc 2 1) (pushStep val) := rfl
    have np : (dA (pushProg val) 0).npw = 3 := rfl
    have ns : (dA (pushProg val) 0).nslots = 3 := rfl
    rw [body, np, ns, svF]
    have loop := push_loop val hv (scW P (pushProg val) 0 (fun n => if _h : n < 0 then semAt P (pushProg val) n
      else dflt) (semAtD P (pushProg val) 0 inp.length))
      (fun n => if _h : n < 0 then semAtF P (pushProg val) n else if n = 0 then
        semAtDF P (pushProg val) 0 inp.length else dfltF) hb inp.length (sp - 16 - 8 * 3 - 16 - 8 * (3 - 3)) rfl h8 hin
      (by omega) (by omega) (argEnv 3 [UInt64.ofNat inp.length, 0, a]) H0 a g0 rfl rfl
    obtain ⟨vs, H', e, -⟩ := loop
    refine ⟨(vs, H'), def_ok (by omega) ?_⟩
    show loopGoF 3 _ _ _ (argEnv 3 [UInt64.ofNat inp.length, 0, a] 0).toNat _ H0 = _
    rw [show argEnv 3 [UInt64.ofNat inp.length, 0, a] 0 = UInt64.ofNat inp.length from rfl, hlen]
    exact e
  obtain ⟨r, hr⟩ := callee
  have body : (dA (pushProg val) 1).body = .call 0 [.prim 1 [], .const 0, .prim 5 []] := rfl
  have np : (dA (pushProg val) 1).npw = 0 := rfl
  have ns : (dA (pushProg val) 1).nslots = 0 := rfl
  rw [body, np, ns, svF]
  refine ⟨r, def_ok (by rw [start_top]; omega) ?_⟩
  refine call_ok (a := [UInt64.ofNat inp.length, 0, a]) (H1 := H0) ?_ hr
  rw [svLF, svLF, svLF, svLF, show ∀ K : SC, wd K (.prim 1 []) = 1 from fun K => by rw [wd],
    show ∀ K : SC, wd K (.const 0) = 1 from fun K => by rw [wd], show ∀ K : SC, wd K (.prim 5 []) = 1 from fun K => by rw [wd]]
  refine pair_ok (a := [UInt64.ofNat inp.length]) (b := [0, a]) (H1 := startH hb) ?_
    (pair_ok (a := [0]) (b := [a]) (H1 := startH hb) ?_ (pair_ok (a := [a]) (b := []) (H1 := H0) ?_ rfl))
  · rw [svF]; unfold primSF; rw [ite_eq_left (.inl rfl)]; refine leaf_ok ?_; rw [start_top]; omega
  · rw [svF]; refine leaf_ok ?_; rw [start_top]; omega
  · rw [svF]; unfold primSF; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact bnew_ok new

/-! ## `sum`: the loop keeps only numbers -/

def sumStep : Nd := .cont (.pair [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])])

theorem sum_loop (K : SC) (fs : Nat → SemDX) (sp : Nat) (H : Hp) (hsp : H.top + 200 ≤ sp) (N : Nat) (hN : N < 2 ^ 64)
    (env : Env) (e0 : env 0 = UInt64.ofNat N) :
    ∃ v, loopGoF 3 (stF K fs (.loc 2 1)) (stF K fs sumStep) sp N env H = .ok ([v], H) := by
  obtain ⟨vs, H', e, q⟩ := loop_ok (p := 3) (sp := sp) (SZ := stF K fs (.loc 2 1)) (SS := stF K fs sumStep)
    (fun _ _ H' => H' = H) N (fun vs H' => H' = H ∧ ∃ v, vs = [v])
    (by
      intro env H' h
      subst h
      refine ⟨[env 2], H', ?_, rfl, _, rfl⟩
      simp only [stF, svF, exitF]
      rw [loc_ok (by omega)]; rfl)
    (by
      intro k env H' _ h
      subst h
      have hbin : svF K fs (.bin 1 (.loc 1 1) (.const 1)) (decE env) sp H'
          = .ok ([binR 1 (decE env 1) 1], H') := by
        rw [svF]
        refine fin2_ok (pair_ok (a := [decE env 1]) (b := [1]) (H1 := H') ?_ rfl) rfl
        rw [svF]; exact loc_ok (by omega)
      obtain ⟨v, hrd⟩ := rd_ok K fs (decE env) (sp - 8 * 1 - 8 * 1) H' (by omega)
      have hadd : svF K fs (.bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])) (decE env) (sp - 8 * 1) H'
          = .ok ([binR 1 (decE env 2) v], H') := by
        rw [svF]
        refine fin2_ok (pair_ok (a := [decE env 2]) (b := [v]) (H1 := H') ?_ ?_) rfl
        · rw [svF]; exact loc_ok (by omega)
        · rw [rightF_none rfl]; exact hrd
      refine ⟨[binR 1 (decE env 1) 1, binR 1 (decE env 2) v], H', ?_, rfl⟩
      have pairs : svLF K fs [.bin 1 (.loc 1 1) (.const 1), .bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])] (decE env) sp H'
          = .ok ([binR 1 (decE env 1) 1, binR 1 (decE env 2) v], H') := by
        rw [svLF, svLF, svLF, show wd K (.bin 1 (.loc 1 1) (.const 1)) = 1 from by rw [wd],
          show wd K (.bin 1 (.loc 2 1) (.prim 2 [.loc 1 1])) = 1 from by rw [wd]]
        exact pair_ok (a := [_]) (b := [_]) hbin (pair_ok (a := [_]) (b := []) hadd rfl)
      rw [sumStep, stF, svF]
      unfold contF; rw [pairs]; rfl)
    N 0 env H rfl e0 hN (by omega) (fun st => by unfold setW decE; rw [ite_eq_right (by omega)]; rfl)
  obtain ⟨rfl, v, rfl⟩ := q
  exact ⟨v, e⟩

theorem sum_run (inp : List UInt8) (hin : inp.length ≤ 2 ^ 20) (T : Buf) (hb : Nat) (h8 : hb % 8 = 0)
    (h32 : hb + 2600 ≤ 2 ^ 32) : ∃ r, RSV (fun _ => none) sumProg inp T hb 2600 = .ok r := by
  unfold RSV
  let P := pcOf κC hb (UInt64.ofNat inp.length) (inpW inp) T (fun _ => none)
  let sp := hb + 2600
  have big : sp < 2 ^ 62 := by omega
  show ∃ r, semAtF P sumProg 1 [] sp (startH hb) = .ok r
  rw [semAtF_eq P _ rfl, show depthUD (dA sumProg 1) [] = 0 from rfl, semAtDF]
  obtain ⟨a, H0, new, g0⟩ := take_new (sp := sp - 16 - 8 * (0 - 0)) h8 (by omega) (by omega)
  have htop : H0.top = hb + 272 := by rw [g0.top]; unfold topAt; omega
  have callee : ∃ v, semAtF P sumProg 0 [UInt64.ofNat inp.length, 0, 0] (sp - 16 - 8 * 1 - 8 * 3) H0 = .ok ([v], H0) := by
    have hlen : (UInt64.ofNat inp.length).toNat = inp.length := toNat_of (by omega)
    rw [semAtF_eq P _ rfl, show depthUD (dA sumProg 0) [UInt64.ofNat inp.length, 0, 0]
      = inp.length + 1 from by show (UInt64.ofNat inp.length).toNat + 1 = _; rw [hlen], semAtDF]
    have body : (dA sumProg 0).body = .loop (.loc 2 1) sumStep := rfl
    have np : (dA sumProg 0).npw = 3 := rfl
    have ns : (dA sumProg 0).nslots = 3 := rfl
    rw [body, np, ns, svF]
    have loop := sum_loop (scW P sumProg 0 (fun n => if _h : n < 0 then semAt P sumProg n else dflt)
      (semAtD P sumProg 0 inp.length))
      (fun n => if _h : n < 0 then semAtF P sumProg n else if n = 0 then semAtDF P sumProg 0 inp.length else dfltF)
      (sp - 16 - 8 * 1 - 8 * 3 - 16 - 8 * (3 - 3)) H0 (by omega) inp.length (by omega)
      (argEnv 3 [UInt64.ofNat inp.length, 0, 0]) rfl
    obtain ⟨v, e⟩ := loop
    refine ⟨v, def_ok (by omega) ?_⟩
    show loopGoF 3 _ _ _ (argEnv 3 [UInt64.ofNat inp.length, 0, 0] 0).toNat _ H0 = _
    rw [show argEnv 3 [UInt64.ofNat inp.length, 0, 0] 0 = UInt64.ofNat inp.length from rfl, hlen]
    exact e
  obtain ⟨v, hv⟩ := callee
  obtain ⟨a', H', i', hpush, -⟩ := push (sp := sp - 16 - 8 * (0 - 0) - 16) g0 h8 (by omega) (by omega) (by omega) v
  have body : (dA sumProg 1).body = .prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]] := rfl
  have np : (dA sumProg 1).npw = 0 := rfl
  have ns : (dA sumProg 1).nslots = 0 := rfl
  rw [body, np, ns]
  refine ⟨([a'], H'), def_ok (by rw [start_top]; omega) ?_⟩
  have main : ∀ (K : SC) (fs : Nat → SemDX), K.hb = hb → K.npwOf 0 = 3 → K.nresOf 0 = 1 → K.c29 = UInt64.ofNat inp.length →
      fs 0 = semAtF P sumProg 0 →
      svF K fs (.prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]]) (argEnv 0 []) (sp - 16 - 8 * (0 - 0))
        (startH hb) = .ok ([a'], H') := by
    intro K fs hK npw nres c29 hfs
    have e : svF K fs (.prim 4 [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]])
        = fin2F (svLF K fs [.prim 5 [], .call 0 [.prim 1 [], .const 0, .const 0]]) (primF2F K 4) := by
      rw [svF]; rfl
    rw [e]
    refine fin2_ok (a := a) (b := v) (H1 := H0) ?_ (by show bpushFF K.hb a v _ H0 = _; rw [hK]; exact hpush)
    rw [svLF, svLF, svLF, show wd K (.prim 5 []) = 1 from by rw [wd],
      show wd K (.call 0 [.prim 1 [], .const 0, .const 0]) = 1 from by rw [wd]; exact nres]
    refine pair_ok (a := [a]) (b := [v]) (H1 := H0) ?_ (pair_ok (a := [v]) (b := []) (H1 := H0) ?_ rfl)
    · rw [svF]; unfold primSF; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact bnew_ok (by rw [hK]; exact new)
    · rw [svF, npw, hfs]
      refine call_ok (a := [UInt64.ofNat inp.length, 0, 0]) (H1 := H0) ?_ hv
      rw [svLF, svLF, svLF, svLF, show wd K (.prim 1 []) = 1 from by rw [wd],
        show wd K (.const 0) = 1 from by rw [wd]]
      refine pair_ok (a := [_]) (b := [0, 0]) (H1 := H0) ?_
        (pair_ok (a := [0]) (b := [0]) (H1 := H0) ?_ (pair_ok (a := [0]) (b := []) (H1 := H0) ?_ rfl))
      · rw [svF]; unfold primSF; rw [ite_eq_left (.inl rfl), ← c29]; refine leaf_ok ?_; omega
      · rw [svF]; refine leaf_ok ?_; omega
      · rw [svF]; refine leaf_ok ?_; omega
  exact main _ _ rfl rfl rfl rfl rfl

/-! ## `ex1` (Nano/Tests/MainWitness.lean, `x2`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ex1_gOf : gOf Witness.x2 = some Ex1.P :=
  gOf_plain (ts := C.s10 Witness.x2) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨[[0, 0], []], by decide +kernel, by decide⟩

theorem ex1_run (inp : List UInt8) (T : Buf) (hb : Nat) (h8 : hb % 8 = 0)
    (h32 : hb + 2600 ≤ 2 ^ 32) : ∃ r, RSV (fun _ => none) Ex1.P inp T hb 2600 = .ok r := by
  unfold RSV
  let P := pcOf κC hb (UInt64.ofNat inp.length) (inpW inp) T (fun _ => none)
  let sp := hb + 2600
  have big : sp < 2 ^ 62 := by omega
  show ∃ r, semAtF P Ex1.P 1 [] sp (startH hb) = .ok r
  rw [semAtF_eq P _ rfl, show depthUD (dA Ex1.P 1) [] = 0 from rfl, semAtDF]
  obtain ⟨a, H0, new, g0⟩ := take_new (sp := sp - 16 - 8 * (0 - 0)) h8 (by omega) (by omega)
  have htop : H0.top = hb + 272 := by rw [g0.top]; unfold topAt; omega
  have callee : ∀ x : UInt64, ∃ v, semAtF P Ex1.P 0 [x, 2] (sp - 16 - 8 * 1 - 8 * 2) H0 = .ok ([v], H0) := by
    intro x
    rw [semAtF_eq P _ rfl, show depthUD (dA Ex1.P 0) [x, 2] = 0 from rfl, semAtDF]
    have body : (dA Ex1.P 0).body = .bin 1 (.loc 0 1) (.bin 3 (.loc 1 1) (.const 3)) := rfl
    have np : (dA Ex1.P 0).npw = 2 := rfl
    have ns : (dA Ex1.P 0).nslots = 2 := rfl
    rw [body, np, ns, svF]
    refine ⟨binR 1 x (binR 3 2 3), def_ok (by omega) (fin2_ok (a := x) (b := binR 3 2 3) (H1 := H0) (pair_ok (a := [x]) (b := [binR 3 2 3]) (H1 := H0) ?_ ?_) rfl)⟩
    · rw [svF]; exact loc_ok (by omega)
    · rw [rightF_none rfl, svF]
      refine fin2_ok (a := 2) (b := 3) (H1 := H0) (pair_ok (a := [2]) (b := [3]) (H1 := H0) ?_ rfl) rfl
      rw [svF]; exact loc_ok (by omega)
  obtain ⟨v, hv⟩ := callee (if (0 : UInt64).toNat < (UInt64.ofNat inp.length).toNat then inpW inp (0 : UInt64).toNat else 0)
  obtain ⟨a', H', i', hpush, -⟩ := push (sp := sp - 16 - 8 * (0 - 0) - 16) g0 h8 (by omega) (by omega) (by omega) v
  have body : (dA Ex1.P 1).body = .prim 4 [.prim 5 [], .call 0 [.prim 2 [.const 0], .const 2]] := rfl
  have np : (dA Ex1.P 1).npw = 0 := rfl
  have ns : (dA Ex1.P 1).nslots = 0 := rfl
  rw [body, np, ns]
  refine ⟨([a'], H'), def_ok (by rw [start_top]; omega) ?_⟩
  have main : ∀ (K : SC) (fs : Nat → SemDX), K.hb = hb → K.npwOf 0 = 2 → K.nresOf 0 = 1 → K.c29 = UInt64.ofNat inp.length →
      K.inp = inpW inp → fs 0 = semAtF P Ex1.P 0 →
      svF K fs (.prim 4 [.prim 5 [], .call 0 [.prim 2 [.const 0], .const 2]]) (argEnv 0 []) (sp - 16 - 8 * (0 - 0))
        (startH hb) = .ok ([a'], H') := by
    intro K fs hK npw nres c29 hinp hfs
    have e : svF K fs (.prim 4 [.prim 5 [], .call 0 [.prim 2 [.const 0], .const 2]])
        = fin2F (svLF K fs [.prim 5 [], .call 0 [.prim 2 [.const 0], .const 2]]) (primF2F K 4) := by
      rw [svF]; rfl
    rw [e]
    refine fin2_ok (a := a) (b := v) (H1 := H0) ?_ (by show bpushFF K.hb a v _ H0 = _; rw [hK]; exact hpush)
    rw [svLF, svLF, svLF, show wd K (.prim 5 []) = 1 from by rw [wd],
      show wd K (.call 0 [.prim 2 [.const 0], .const 2]) = 1 from by rw [wd]; exact nres]
    refine pair_ok (a := [a]) (b := [v]) (H1 := H0) ?_ (pair_ok (a := [v]) (b := []) (H1 := H0) ?_ rfl)
    · rw [svF]; unfold primSF; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact bnew_ok (by rw [hK]; exact new)
    · rw [svF, npw, hfs]
      refine call_ok (a := [if (0 : UInt64).toNat < (UInt64.ofNat inp.length).toNat then inpW inp (0 : UInt64).toNat else 0, 2])
        (H1 := H0) ?_ hv
      rw [svLF, svLF, svLF, show wd K (.prim 2 [.const 0]) = 1 from by rw [wd],
        show wd K (.const 2) = 1 from by rw [wd]]
      refine pair_ok (a := [_]) (b := [2]) (H1 := H0) ?_ (pair_ok (a := [2]) (b := []) (H1 := H0) ?_ rfl)
      · have rd : svF K fs (.prim 2 [.const 0]) = fin1F (svLF K fs [.const 0]) (fun a sp H => ofO .stuck (primF1 K 2 a sp H)) := by
          rw [svF]; rfl
        rw [rd]
        refine fin1_ok (a := 0) (H1 := H0) ?_ (by simp only [primF1, ite_true, rdF1, ofO, c29, hinp])
        rw [svLF, svLF, show wd K (.const 0) = 1 from by rw [wd]]
        refine pair_ok (a := [0]) (b := []) (H1 := H0) ?_ rfl
        rw [svF]; refine leaf_ok ?_; omega
      · rw [svF]; refine leaf_ok ?_; omega
  exact main _ _ rfl rfl rfl rfl rfl rfl

/-! ## the four bounds -/

theorem ex1_space (inp : List UInt8) : spaceC Witness.x2 inp ≤ 2631 :=
  space_le ex1_gOf inp 2600 (by omega) fun T hb h8 _ h32 => ex1_run inp T hb h8 h32

theorem sum_space (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC sumText inp ≤ 2631 :=
  space_le sum_gOf inp 2600 (by omega) fun T hb h8 _ h32 => sum_run inp h T hb h8 h32

theorem copy_space (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC copyText inp ≤ 2631 + 40 * inp.length := by
  have h' : inp.length ≤ 2 ^ 20 := h
  have := space_le copy_gOf inp (2600 + 40 * inp.length) (by omega)
    fun T hb h8 _ h32 => push_run copyVal copy_pure inp h' T hb h8 h32
  omega

theorem upper_space (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC upperText inp ≤ 2631 + 40 * inp.length := by
  have h' : inp.length ≤ 2 ^ 20 := h
  have := space_le upper_gOf inp (2600 + 40 * inp.length) (by omega)
    fun T hb h8 _ h32 => push_run upperVal upper_pure inp h' T hb h8 h32
  omega

/-! ## the same in round numbers, which a change of the code generator's constants need not move -/

/-- the bound of the clause: 64 KiB and 64 bytes for each input byte -/
def room (n : Nat) : Nat := 65536 + 64 * n

theorem ex1_room (inp : List UInt8) : spaceC Witness.x2 inp ≤ room inp.length :=
  Nat.le_trans (ex1_space inp) (by unfold room; omega)
theorem sum_room (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC sumText inp ≤ room inp.length :=
  Nat.le_trans (sum_space inp h) (by unfold room; omega)
theorem copy_room (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC copyText inp ≤ room inp.length :=
  Nat.le_trans (copy_space inp h) (by unfold room; omega)
theorem upper_room (inp : List UInt8) (h : inp.length ≤ Proven.Top.maxInput) : spaceC upperText inp ≤ room inp.length :=
  Nat.le_trans (upper_space inp h) (by unfold room; omega)

#print axioms ex1_space
#print axioms sum_space
#print axioms copy_space
#print axioms upper_space

end MemBound
