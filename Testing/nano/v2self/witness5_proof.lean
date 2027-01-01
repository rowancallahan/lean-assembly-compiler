/-
witness5_proof.lean — an attempt at a CompileServes-style proof for the witness5 example
(Testing/nano/v2self/examples/witness5.lean), on the keep_round1_optionbuild branch.

STATUS (see the subagent's final report for full detail):
  * Acceptance at the REFERENCE front-end level (lexer/desugarer/parser/numeral-check,
    i.e. everything `pOf` needs) is PROVEN: `pOf witness5Text = some p5Ref`, and p5Ref is
    shown equal to the explicit literal AST `p5` (`p5Ref_eq_p5`), which in turn equals
    the readable `[d0,d1,d2,d3,d4]` form `p5Defs` used by entry_sem/apply_sem below
    (`p5Defs_eq_p5`).
  * Two Sem-level building-block lemmas for the compiled AST are PROVEN in closed form:
    `entry_sem` (def 1, the `entry` helper) and `apply_sem` (def 2, the `apply` helper).
  * The loop induction for `scan` (def 3) and the final top-level `m` (def 4) composition
    theorem, which would complete the "right answer" (item 3) obligation end-to-end, are
    NOT done (see report). No `sorry` appears anywhere in this file; only what is fully
    proved is stated.
  * Real-compiler acceptance (`compileC`/`mC`, item 1) and a concrete memory bound
    (item 2) are NOT attempted here: both require replaying the real array/heap-based
    parser `C.y16`, which is kernel-intractable without the sparse-parser encoding that
    Testing/membound built for the other four programs (out of scope for this file).
-/
import Nano.Main.Compile
import Nano.Expr.Chk
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec
import Nano.Main.Sem
open ParSpec NanoMain

-- ===== A hand-built DecidableEq instance for Nd (none exists in the codebase: Nd is a
-- nested inductive, so `deriving` fails) =====
mutual
def eqNd : Nd → Nd → Bool
  | .const a, .const b => a == b
  | .loc s w, .loc s' w' => s == s' && w == w'
  | .bin o a b, .bin o' a' b' => o == o' && eqNd a a' && eqNd b b'
  | .ite c a b t e, .ite c' a' b' t' e' => c == c' && eqNd a a' && eqNd b b' && eqNd t t' && eqNd e e'
  | .letE s w v b, .letE s' w' v' b' => s == s' && w == w' && eqNd v v' && eqNd b b'
  | .pair cs, .pair cs' => eqNdL cs cs'
  | .call i as, .call i' as' => i == i' && eqNdL as as'
  | .prim p as, .prim p' as' => p == p' && eqNdL as as'
  | .loop z s, .loop z' s' => eqNd z z' && eqNd s s'
  | .cont e, .cont e' => eqNd e e'
  | _, _ => false
def eqNdL : List Nd → List Nd → Bool
  | [], [] => true
  | a :: as, b :: bs => eqNd a b && eqNdL as bs
  | _, _ => false
end

mutual
theorem eqNd_sound : ∀ a b : Nd, eqNd a b = true → a = b
  | .const a, .const b, h => by simp only [eqNd, beq_iff_eq] at h; rw [h]
  | .loc s w, .loc s' w', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .bin o a1 a2, .bin o' a1' a2', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1,h2⟩,h3⟩ := h
      rw [h1, eqNd_sound a1 a1' h2, eqNd_sound a2 a2' h3]
  | .ite c a1 a2 a3 a4, .ite c' a1' a2' a3' a4', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
      rw [h1, eqNd_sound a1 a1' h2, eqNd_sound a2 a2' h3, eqNd_sound a3 a3' h4, eqNd_sound a4 a4' h5]
  | .letE s w v bb, .letE s' w' v' bb', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1,h2⟩,h3⟩ := h
      rw [h1.1, h1.2, eqNd_sound v v' h2, eqNd_sound bb bb' h3]
  | .pair cs, .pair cs', h => by
      simp only [eqNd] at h
      rw [eqNdL_sound cs cs' h]
  | .call i as, .call i' as', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1,h2⟩ := h
      rw [h1, eqNdL_sound as as' h2]
  | .prim p as, .prim p' as', h => by
      simp only [eqNd, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1,h2⟩ := h
      rw [h1, eqNdL_sound as as' h2]
  | .loop z s, .loop z' s', h => by
      simp only [eqNd, Bool.and_eq_true] at h
      obtain ⟨h1,h2⟩ := h
      rw [eqNd_sound z z' h1, eqNd_sound s s' h2]
  | .cont e, .cont e', h => by
      simp only [eqNd] at h
      rw [eqNd_sound e e' h]
  | .const _, .loc _ _, h | .const _, .bin _ _ _, h | .const _, .ite _ _ _ _ _, h | .const _, .letE _ _ _ _, h
  | .const _, .pair _, h | .const _, .call _ _, h | .const _, .prim _ _, h | .const _, .loop _ _, h | .const _, .cont _, h
  | .loc _ _, .const _, h | .loc _ _, .bin _ _ _, h | .loc _ _, .ite _ _ _ _ _, h | .loc _ _, .letE _ _ _ _, h
  | .loc _ _, .pair _, h | .loc _ _, .call _ _, h | .loc _ _, .prim _ _, h | .loc _ _, .loop _ _, h | .loc _ _, .cont _, h
  | .bin _ _ _, .const _, h | .bin _ _ _, .loc _ _, h | .bin _ _ _, .ite _ _ _ _ _, h | .bin _ _ _, .letE _ _ _ _, h
  | .bin _ _ _, .pair _, h | .bin _ _ _, .call _ _, h | .bin _ _ _, .prim _ _, h | .bin _ _ _, .loop _ _, h | .bin _ _ _, .cont _, h
  | .ite _ _ _ _ _, .const _, h | .ite _ _ _ _ _, .loc _ _, h | .ite _ _ _ _ _, .bin _ _ _, h | .ite _ _ _ _ _, .letE _ _ _ _, h
  | .ite _ _ _ _ _, .pair _, h | .ite _ _ _ _ _, .call _ _, h | .ite _ _ _ _ _, .prim _ _, h | .ite _ _ _ _ _, .loop _ _, h | .ite _ _ _ _ _, .cont _, h
  | .letE _ _ _ _, .const _, h | .letE _ _ _ _, .loc _ _, h | .letE _ _ _ _, .bin _ _ _, h | .letE _ _ _ _, .ite _ _ _ _ _, h
  | .letE _ _ _ _, .pair _, h | .letE _ _ _ _, .call _ _, h | .letE _ _ _ _, .prim _ _, h | .letE _ _ _ _, .loop _ _, h | .letE _ _ _ _, .cont _, h
  | .pair _, .const _, h | .pair _, .loc _ _, h | .pair _, .bin _ _ _, h | .pair _, .ite _ _ _ _ _, h | .pair _, .letE _ _ _ _, h
  | .pair _, .call _ _, h | .pair _, .prim _ _, h | .pair _, .loop _ _, h | .pair _, .cont _, h
  | .call _ _, .const _, h | .call _ _, .loc _ _, h | .call _ _, .bin _ _ _, h | .call _ _, .ite _ _ _ _ _, h | .call _ _, .letE _ _ _ _, h
  | .call _ _, .pair _, h | .call _ _, .prim _ _, h | .call _ _, .loop _ _, h | .call _ _, .cont _, h
  | .prim _ _, .const _, h | .prim _ _, .loc _ _, h | .prim _ _, .bin _ _ _, h | .prim _ _, .ite _ _ _ _ _, h | .prim _ _, .letE _ _ _ _, h
  | .prim _ _, .pair _, h | .prim _ _, .call _ _, h | .prim _ _, .loop _ _, h | .prim _ _, .cont _, h
  | .loop _ _, .const _, h | .loop _ _, .loc _ _, h | .loop _ _, .bin _ _ _, h | .loop _ _, .ite _ _ _ _ _, h | .loop _ _, .letE _ _ _ _, h
  | .loop _ _, .pair _, h | .loop _ _, .call _ _, h | .loop _ _, .prim _ _, h | .loop _ _, .cont _, h
  | .cont _, .const _, h | .cont _, .loc _ _, h | .cont _, .bin _ _ _, h | .cont _, .ite _ _ _ _ _, h | .cont _, .letE _ _ _ _, h
  | .cont _, .pair _, h | .cont _, .call _ _, h | .cont _, .prim _ _, h | .cont _, .loop _ _, h =>
      by simp [eqNd] at h
theorem eqNdL_sound : ∀ as bs : List Nd, eqNdL as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqNdL] at h
  | _ :: _, [], h => by simp [eqNdL] at h
  | a :: as, b :: bs, h => by
      simp only [eqNdL, Bool.and_eq_true] at h
      rw [eqNd_sound a b h.1, eqNdL_sound as bs h.2]
end

#check @eqNd_sound

mutual
theorem eqNd_refl : ∀ a : Nd, eqNd a a = true
  | .const _ => by simp [eqNd]
  | .loc _ _ => by simp [eqNd]
  | .bin _ a b => by simp [eqNd, eqNd_refl a, eqNd_refl b]
  | .ite _ a b t e => by simp [eqNd, eqNd_refl a, eqNd_refl b, eqNd_refl t, eqNd_refl e]
  | .letE _ _ v b => by simp [eqNd, eqNd_refl v, eqNd_refl b]
  | .pair cs => by simp [eqNd, eqNdL_refl cs]
  | .call _ as => by simp [eqNd, eqNdL_refl as]
  | .prim _ as => by simp [eqNd, eqNdL_refl as]
  | .loop z s => by simp [eqNd, eqNd_refl z, eqNd_refl s]
  | .cont e => by simp [eqNd, eqNd_refl e]
theorem eqNdL_refl : ∀ as : List Nd, eqNdL as as = true
  | [] => rfl
  | a :: as => by simp [eqNdL, eqNd_refl a, eqNdL_refl as]
end

instance : DecidableEq Nd := fun a b =>
  if h : eqNd a b = true then isTrue (eqNd_sound a b h)
  else isFalse (fun e => h (by rw [e]; exact eqNd_refl b))

#synth DecidableEq Nd

-- ===== witness5's source text, and its acceptance at the reference front-end level =====
def witness5Text : List UInt8 :=
"inductive Op where
  | add
  | mul
structure Entry where
  key : UInt64
  val : UInt64
def entry (x : List UInt8) (i : UInt64) : Option Entry :=
  if i + 1 < len x then some ⟨rd x i, rd x (i + 1)⟩ else none
def apply (op : Op) (a v : UInt64) : UInt64 :=
  match op with
  | .add => a + v
  | .mul => a * v
def scan : Nat → List UInt8 → UInt64 → UInt64 → Op → Option UInt64 → Option UInt64
  | 0, x, i, key, op, acc => acc
  | n + 1, x, i, key, op, acc =>
    match entry x i with
    | none => acc
    | some e =>
      if e.key == key then
        match acc with
        | none => scan n x (i + 2) key op (some e.val)
        | some a => scan n x (i + 2) key op (some (apply op a e.val))
      else scan n x (i + 2) key op acc
def m (x : List UInt8) : List UInt8 :=
  match scan (len' x) x 2 (rd x 1) (if rd x 0 == 0 then Op.add else Op.mul) none with
  | none => put [] 255
  | some v => put [] v".toUTF8.toList

def ws5 : List UInt64 := [107, 14, 1, 79, 1, 112, 0, 106, 18, 14, 1, 97, 1, 100, 1, 100, 0, 18, 14, 1, 109, 1, 117, 1, 108, 0, 105, 14, 1, 69, 1, 110, 1, 116, 1, 114, 1, 121, 0, 106, 14, 1, 107, 1, 101, 1, 121, 0, 8, 3, 14, 1, 118, 1, 97, 1, 108, 0, 8, 3, 1, 14, 1, 101, 1, 110, 1, 116, 1, 114, 1, 121, 0, 6, 14, 1, 120, 0, 8, 37, 38, 7, 6, 14, 1, 105, 0, 8, 3, 7, 8, 14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0, 14, 1, 69, 1, 110, 1, 116, 1, 114, 1, 121, 0, 9, 32, 14, 1, 105, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 20, 41, 14, 1, 120, 0, 33, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 102, 40, 14, 1, 120, 0, 14, 1, 105, 0, 15, 40, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 103, 34, 14, 1, 110, 1, 111, 1, 110, 1, 101, 0, 1, 14, 1, 97, 1, 112, 1, 112, 1, 108, 1, 121, 0, 6, 14, 1, 111, 1, 112, 0, 8, 14, 1, 79, 1, 112, 0, 7, 6, 14, 1, 97, 0, 14, 1, 118, 0, 8, 3, 7, 8, 3, 9, 14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0, 14, 1, 111, 1, 112, 0, 14, 1, 119, 1, 105, 1, 116, 1, 104, 0, 18, 108, 14, 1, 97, 1, 100, 1, 100, 0, 19, 14, 1, 97, 0, 10, 14, 1, 118, 0, 18, 108, 14, 1, 109, 1, 117, 1, 108, 0, 19, 14, 1, 97, 0, 12, 14, 1, 118, 0, 1, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 8, 35, 17, 37, 38, 17, 3, 17, 3, 17, 14, 1, 79, 1, 112, 0, 17, 14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0, 3, 17, 14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0, 3, 18, 5, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 1, 120, 0, 15, 14, 1, 105, 0, 15, 14, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 111, 1, 112, 0, 15, 14, 1, 97, 1, 99, 1, 99, 0, 19, 14, 1, 97, 1, 99, 1, 99, 0, 18, 14, 1, 110, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 15, 14, 1, 120, 0, 15, 14, 1, 105, 0, 15, 14, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 111, 1, 112, 0, 15, 14, 1, 97, 1, 99, 1, 99, 0, 19, 14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0, 14, 1, 101, 1, 110, 1, 116, 1, 114, 1, 121, 0, 14, 1, 120, 0, 14, 1, 105, 0, 14, 1, 119, 1, 105, 1, 116, 1, 104, 0, 18, 14, 1, 110, 1, 111, 1, 110, 1, 101, 0, 19, 14, 1, 97, 1, 99, 1, 99, 0, 18, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 14, 1, 101, 0, 19, 32, 14, 1, 101, 0, 55, 14, 1, 107, 1, 101, 1, 121, 0, 23, 14, 1, 107, 1, 101, 1, 121, 0, 33, 14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0, 14, 1, 97, 1, 99, 1, 99, 0, 14, 1, 119, 1, 105, 1, 116, 1, 104, 0, 18, 14, 1, 110, 1, 111, 1, 110, 1, 101, 0, 19, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 6, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 14, 1, 101, 0, 55, 14, 1, 118, 1, 97, 1, 108, 0, 7, 18, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 14, 1, 97, 0, 19, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 6, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 6, 14, 1, 97, 1, 112, 1, 112, 1, 108, 1, 121, 0, 14, 1, 111, 1, 112, 0, 14, 1, 97, 0, 14, 1, 101, 0, 55, 14, 1, 118, 1, 97, 1, 108, 0, 7, 7, 34, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 14, 1, 97, 1, 99, 1, 99, 0, 1, 14, 1, 109, 0, 6, 14, 1, 120, 0, 8, 37, 38, 7, 8, 37, 38, 9, 14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 6, 39, 14, 1, 120, 0, 7, 14, 1, 120, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 6, 40, 14, 1, 120, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 6, 32, 40, 14, 1, 120, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 0, 0, 0, 0, 33, 14, 1, 79, 1, 112, 0, 55, 14, 1, 97, 1, 100, 1, 100, 0, 34, 14, 1, 79, 1, 112, 0, 55, 14, 1, 109, 1, 117, 1, 108, 0, 7, 14, 1, 110, 1, 111, 1, 110, 1, 101, 0, 14, 1, 119, 1, 105, 1, 116, 1, 104, 0, 18, 14, 1, 110, 1, 111, 1, 110, 1, 101, 0, 19, 42, 30, 31, 5, 255, 0, 0, 0, 0, 0, 0, 0, 18, 14, 1, 115, 1, 111, 1, 109, 1, 101, 0, 14, 1, 118, 0, 19, 42, 30, 31, 14, 1, 118, 0]
def ts5 : List UInt64 := [1, 14, 1, 64, 0, 6, 14, 1, 97, 0, 8, 3, 7, 8, 3, 9, 14, 1, 97, 0, 1, 14, 1, 101, 1, 110, 1, 116, 1, 114, 1, 121, 0, 6, 14, 1, 120, 0, 8, 37, 38, 7, 6, 14, 1, 105, 0, 8, 3, 7, 8, 6, 3, 16, 6, 3, 16, 3, 7, 7, 9, 32, 14, 1, 105, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 20, 41, 14, 1, 120, 0, 33, 6, 6, 14, 1, 64, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 6, 40, 14, 1, 120, 0, 14, 1, 105, 0, 15, 40, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 34, 6, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 6, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 1, 14, 1, 97, 1, 112, 1, 112, 1, 108, 1, 121, 0, 6, 14, 1, 111, 1, 112, 0, 8, 3, 7, 6, 14, 1, 97, 0, 14, 1, 118, 0, 8, 3, 7, 8, 3, 9, 2, 14, 1, 36, 0, 9, 14, 1, 111, 1, 112, 0, 13, 32, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 14, 1, 36, 0, 33, 14, 1, 97, 0, 10, 14, 1, 118, 0, 34, 14, 1, 97, 0, 12, 14, 1, 118, 0, 1, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 8, 35, 17, 37, 38, 17, 3, 17, 3, 17, 3, 17, 6, 3, 16, 3, 7, 17, 6, 3, 16, 3, 7, 18, 5, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 1, 120, 0, 15, 14, 1, 105, 0, 15, 14, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 111, 1, 112, 0, 15, 14, 1, 97, 1, 99, 1, 99, 0, 19, 2, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 9, 14, 1, 97, 1, 99, 1, 99, 0, 13, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 18, 14, 1, 110, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 15, 14, 1, 120, 0, 15, 14, 1, 105, 0, 15, 14, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 111, 1, 112, 0, 15, 14, 1, 97, 1, 99, 1, 99, 0, 19, 2, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 9, 14, 1, 97, 1, 99, 1, 99, 0, 13, 2, 14, 1, 36, 0, 9, 14, 1, 101, 1, 110, 1, 116, 1, 114, 1, 121, 0, 14, 1, 120, 0, 14, 1, 105, 0, 13, 2, 6, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 9, 14, 1, 36, 0, 13, 2, 6, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 1, 46, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 1, 46, 1, 118, 1, 97, 1, 108, 0, 7, 9, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 13, 32, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 33, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 34, 2, 14, 1, 101, 0, 9, 6, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 1, 46, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 1, 46, 1, 118, 1, 97, 1, 108, 0, 7, 13, 2, 6, 14, 1, 101, 1, 46, 1, 107, 1, 101, 1, 121, 0, 15, 14, 1, 101, 1, 46, 1, 118, 1, 97, 1, 108, 0, 7, 9, 14, 1, 101, 0, 13, 32, 14, 1, 101, 1, 46, 1, 107, 1, 101, 1, 121, 0, 23, 14, 1, 107, 1, 101, 1, 121, 0, 33, 2, 14, 1, 36, 0, 9, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 13, 2, 6, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 9, 14, 1, 36, 0, 13, 32, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 33, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 6, 6, 6, 14, 1, 64, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 14, 1, 101, 1, 46, 1, 118, 1, 97, 1, 108, 0, 7, 7, 34, 2, 14, 1, 97, 0, 9, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 13, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 6, 6, 6, 14, 1, 64, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 6, 14, 1, 97, 1, 112, 1, 112, 1, 108, 1, 121, 0, 14, 1, 111, 1, 112, 0, 14, 1, 97, 0, 14, 1, 101, 1, 46, 1, 118, 1, 97, 1, 108, 0, 7, 7, 7, 34, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 14, 1, 110, 0, 14, 1, 120, 0, 6, 14, 1, 105, 0, 10, 5, 2, 0, 0, 0, 0, 0, 0, 0, 7, 14, 1, 107, 1, 101, 1, 121, 0, 14, 1, 111, 1, 112, 0, 6, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 97, 1, 99, 1, 99, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 1, 14, 1, 109, 0, 6, 14, 1, 120, 0, 8, 37, 38, 7, 8, 37, 38, 9, 2, 14, 1, 36, 0, 9, 14, 1, 115, 1, 99, 1, 97, 1, 110, 0, 6, 39, 14, 1, 120, 0, 7, 14, 1, 120, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 6, 40, 14, 1, 120, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 6, 32, 40, 14, 1, 120, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 0, 0, 0, 0, 33, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 34, 6, 14, 1, 64, 0, 6, 5, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 6, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 15, 6, 14, 1, 64, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 13, 2, 6, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 15, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 7, 9, 14, 1, 36, 0, 13, 32, 5, 0, 0, 0, 0, 0, 0, 0, 0, 23, 14, 1, 36, 1, 46, 1, 37, 1, 111, 0, 33, 42, 30, 31, 5, 255, 0, 0, 0, 0, 0, 0, 0, 34, 2, 14, 1, 118, 0, 9, 14, 1, 36, 1, 46, 1, 115, 1, 111, 1, 109, 1, 101, 1, 64, 1, 49, 0, 13, 42, 30, 31, 14, 1, 118, 0]
def ser5 : List UInt64 := [2, 20, 0, 1, 1, 2, 1, 2, 0, 1, 21, 20, 1, 1, 1, 0, 3, 4, 2, 3, 1, 2, 0, 1, 1, 1, 9, 3, 6, 2, 8, 0, 1, 1, 1, 6, 2, 9, 2, 2, 0, 1, 9, 2, 3, 1, 2, 0, 1, 1, 1, 6, 2, 8, 0, 1, 1, 0, 6, 2, 8, 0, 1, 1, 0, 8, 0, 1, 1, 0, 21, 20, 2, 3, 4, 0, 1, 5, 3, 1, 2, 0, 1, 4, 1, 1, 0, 2, 3, 1, 3, 1, 2, 1, 1, 2, 2, 1, 3, 3, 2, 1, 1, 2, 2, 1, 21, 20, 3, 6, 27, 1, 2, 10, 5, 6, 2, 2, 4, 2, 6, 2, 2, 6, 1, 2, 7, 1, 5, 8, 2, 2, 4, 2, 5, 10, 3, 8, 1, 1, 2, 1, 1, 5, 13, 3, 2, 10, 3, 5, 16, 2, 2, 14, 2, 4, 1, 1, 0, 2, 13, 1, 6, 2, 2, 8, 1, 2, 9, 1, 5, 18, 2, 6, 2, 2, 16, 1, 2, 17, 1, 5, 20, 2, 2, 18, 2, 4, 1, 2, 20, 1, 2, 2, 1, 5, 22, 2, 6, 2, 2, 8, 1, 2, 9, 1, 5, 24, 2, 2, 22, 2, 4, 1, 1, 0, 2, 24, 1, 11, 6, 4, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 3, 1, 6, 2, 8, 0, 1, 1, 1, 2, 21, 1, 5, 26, 1, 2, 25, 1, 11, 6, 4, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 3, 1, 6, 2, 8, 0, 1, 1, 1, 8, 2, 3, 2, 3, 1, 2, 26, 1, 2, 21, 1, 11, 6, 4, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 3, 1, 6, 2, 2, 8, 1, 2, 9, 1, 21, 20, 4, 0, 5, 0, 1, 5, 0, 2, 8, 3, 5, 9, 1, 1, 2, 9, 2, 1, 1, 4, 1, 9, 2, 1, 0, 1, 0, 8, 0, 1, 1, 0, 8, 0, 1, 1, 1, 6, 2, 8, 0, 1, 1, 0, 8, 0, 1, 1, 0, 5, 2, 2, 2, 0, 2, 4, 1, 1, 0, 2, 2, 1, 9, 4, 9, 5, 1, 255, 5, 4, 1, 2, 3, 1, 9, 4, 9, 5, 2, 4, 1, 21]

set_option maxRecDepth 4000 in
theorem hlex : ExprSpec.lexN witness5Text = some ws5 := by decide +kernel
set_option maxRecDepth 4000 in
theorem hds : DsSpec.ds ws5 = some ts5 := by decide +kernel
set_option maxRecDepth 4000 in
theorem hpn : (refParse ts5).map (fun p => (serialize p, NumSpec.numOkP p)) = some (ser5, true) := by decide +kernel

theorem hpar_ex : ∃ p5, refParse ts5 = some p5 ∧ serialize p5 = ser5 ∧ NumSpec.numOkP p5 = true := by
  have := Option.map_eq_some_iff.1 hpn
  obtain ⟨p, hp, heq⟩ := this
  simp only [Prod.mk.injEq] at heq
  exact ⟨p, hp, heq.1, heq.2⟩

noncomputable def p5Ref : List DefA := hpar_ex.choose

theorem hp5Ref : refParse ts5 = some p5Ref ∧ serialize p5Ref = ser5 ∧ NumSpec.numOkP p5Ref = true := hpar_ex.choose_spec

theorem pOf5 : pOf witness5Text = some p5Ref :=
  pOf_eq ⟨ws5, ExprSpec.lexN_sound hlex, hds⟩ hp5Ref.1 hp5Ref.2.2




-- ===== the explicit literal AST witness5 compiles to, kernel-checked against the real
-- reference parser, and linked back to p5Ref above =====
deriving instance DecidableEq for DefA

def p5 : List DefA :=
  [
    ⟨0,1,1,2,1, .loc 0 1⟩,
    ⟨1,1,1,0,3, .ite 2 (.bin 1 (.loc 0 1) (.const 1)) (.prim 3 []) (.pair [.call 0 [.const 1], .pair [.prim 2 [.loc 0 1], .prim 2 [.bin 1 (.loc 0 1) (.const 1)]]]) (.pair [.call 0 [.const 0], .pair [.call 0 [.const 0], .call 0 [.const 0]]])⟩,
    ⟨2,3,4,0,1, .letE 3 1 (.loc 0 1) (.ite 1 (.const 0) (.loc 3 1) (.bin 1 (.loc 1 1) (.loc 2 1)) (.bin 3 (.loc 1 1) (.loc 2 1)))⟩,
    ⟨3,6,27,1,2, .loop (.letE 6 2 (.loc 4 2) (.pair [.loc 6 1, .loc 7 1])) (.letE 8 2 (.loc 4 2) (.letE 10 3 (.call 1 [.loc 1 1]) (.letE 13 3 (.loc 10 3) (.letE 16 2 (.loc 14 2) (.ite 1 (.const 0) (.loc 13 1) (.pair [.loc 8 1, .loc 9 1]) (.letE 18 2 (.pair [.loc 16 1, .loc 17 1]) (.letE 20 2 (.loc 18 2) (.ite 1 (.loc 20 1) (.loc 2 1) (.letE 22 2 (.pair [.loc 8 1, .loc 9 1]) (.letE 24 2 (.loc 22 2) (.ite 1 (.const 0) (.loc 24 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.call 0 [.const 1], .loc 21 1]])) (.letE 26 1 (.loc 25 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.call 0 [.const 1], .call 2 [.loc 3 1, .loc 26 1, .loc 21 1]]])))))) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.loc 8 1, .loc 9 1]]))))))))))⟩,
    ⟨4,0,5,0,1, .letE 0 2 (.call 3 [.prim 1 [], .const 2, .prim 2 [.const 1], .ite 1 (.prim 2 [.const 0]) (.const 0) (.call 0 [.const 0]) (.call 0 [.const 1]), .pair [.call 0 [.const 0], .call 0 [.const 0]]]) (.letE 2 2 (.loc 0 2) (.ite 1 (.const 0) (.loc 2 1) (.prim 4 [.prim 5 [], .const 255]) (.letE 4 1 (.loc 3 1) (.prim 4 [.prim 5 [], .loc 4 1]))))⟩
  ]


set_option maxRecDepth 8000 in
theorem refParse_ts5 : refParse ts5 = some p5 := by decide +kernel

theorem p5Ref_eq_p5 : p5Ref = p5 := by
  have h1 := hp5Ref.1
  have h2 := refParse_ts5
  rw [h1] at h2
  exact Option.some.inj h2

-- ===== Sem-level building-block lemmas on the literal AST (d0 = id helper, d1 = entry,
-- d2 = apply). `p5Defs` below lists the same five literal DefA terms, in the same order,
-- as `p5` above; `p5Defs_eq_p5` below makes that equality explicit by `rfl`. =====
def d0 : DefA := ⟨0,1,1,2,1, .loc 0 1⟩
def d1 : DefA := ⟨1,1,1,0,3, .ite 2 (.bin 1 (.loc 0 1) (.const 1)) (.prim 3 []) (.pair [.call 0 [.const 1], .pair [.prim 2 [.loc 0 1], .prim 2 [.bin 1 (.loc 0 1) (.const 1)]]]) (.pair [.call 0 [.const 0], .pair [.call 0 [.const 0], .call 0 [.const 0]]])⟩
def d2 : DefA := ⟨2,3,4,0,1, .letE 3 1 (.loc 0 1) (.ite 1 (.const 0) (.loc 3 1) (.bin 1 (.loc 1 1) (.loc 2 1)) (.bin 3 (.loc 1 1) (.loc 2 1)))⟩
def d3 : DefA := ⟨3,6,27,1,2, .loop (.letE 6 2 (.loc 4 2) (.pair [.loc 6 1, .loc 7 1])) (.letE 8 2 (.loc 4 2) (.letE 10 3 (.call 1 [.loc 1 1]) (.letE 13 3 (.loc 10 3) (.letE 16 2 (.loc 14 2) (.ite 1 (.const 0) (.loc 13 1) (.pair [.loc 8 1, .loc 9 1]) (.letE 18 2 (.pair [.loc 16 1, .loc 17 1]) (.letE 20 2 (.loc 18 2) (.ite 1 (.loc 20 1) (.loc 2 1) (.letE 22 2 (.pair [.loc 8 1, .loc 9 1]) (.letE 24 2 (.loc 22 2) (.ite 1 (.const 0) (.loc 24 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.call 0 [.const 1], .loc 21 1]])) (.letE 26 1 (.loc 25 1) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.call 0 [.const 1], .call 2 [.loc 3 1, .loc 26 1, .loc 21 1]]])))))) (.cont (.pair [.bin 1 (.loc 1 1) (.const 2), .loc 2 1, .loc 3 1, .pair [.loc 8 1, .loc 9 1]]))))))))))⟩
def d4 : DefA := ⟨4,0,5,0,1, .letE 0 2 (.call 3 [.prim 1 [], .const 2, .prim 2 [.const 1], .ite 1 (.prim 2 [.const 0]) (.const 0) (.call 0 [.const 0]) (.call 0 [.const 1]), .pair [.call 0 [.const 0], .call 0 [.const 0]]]) (.letE 2 2 (.loc 0 2) (.ite 1 (.const 0) (.loc 2 1) (.prim 4 [.prim 5 [], .const 255]) (.letE 4 1 (.loc 3 1) (.prim 4 [.prim 5 [], .loc 4 1]))))⟩

def p5Defs : List DefA := [d0,d1,d2,d3,d4]

theorem p5Defs_eq_p5 : p5Defs = p5 := rfl

def rdw (inp : List UInt8) (i : UInt64) : UInt64 := (inp.getD i.toNat 0).toUInt64

/-- def 0 is the trivial identity helper used to inject literal tags -/
theorem id0_sem (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (c : UInt64) :
    defMean inp κC ms d0 [.w c] = .ok [.w c] := by
  unfold defMean d0
  simp only [List.length_cons, List.length_nil]
  rw [if_pos (by decide)]
  simp [ev, evL, NanoMain.val, bind, Except.bind, pure, Except.pure]

theorem entry_sem (inp : List UInt8) (ms : List (List W → Except Stop (List W)))
    (hms0 : ms[0]? = some (fun ps => defMean inp κC [] d0 ps)) (i : UInt64) :
    defMean inp κC ms d1 [.w i] =
      .ok (if i + 1 < UInt64.ofNat inp.length then [.w 1, .w (rdw inp i), .w (rdw inp (i+1))] else [.w 0, .w 0, .w 0]) := by
  have hc2 : CmpTab.CmpOk 2 := by decide
  have hr1 : ev ⟨inp, κC, ms⟩ (.bin 1 (.loc 0 1) (.const 1) : Nd) [W.w i] = .ok (.inl [.w (i+1)]) := by
    simp [ev, evL, val, NanoMain.binop, OpTab.OpOk, bind, Except.bind, pure, Except.pure]
  have hr2 : ev ⟨inp, κC, ms⟩ (.prim 3 [] : Nd) [W.w i] = .ok (.inl [.w (UInt64.ofNat inp.length)]) := by
    simp [ev, evL, val, prim, bind, Except.bind, pure, Except.pure]
  unfold defMean d1
  simp only [List.length_cons, List.length_nil, List.replicate_zero, List.append_nil, Nat.sub_self]
  rw [if_pos (by decide), ev_ite_w hc2 hr1 hr2, CmpTab.sem_2]
  by_cases hcond : i + 1 < UInt64.ofNat inp.length
  · simp only [hcond, decide_true, ite_true]
    simp [ev, evL, NanoMain.val, NanoMain.binop, OpTab.OpOk, prim, bind, Except.bind, pure, Except.pure, rdw, hms0, defMean, d0]
  · simp only [hcond, decide_false, ite_false]
    simp [ev, evL, NanoMain.val, NanoMain.binop, OpTab.OpOk, prim, bind, Except.bind, pure, Except.pure, hms0, defMean, d0]

theorem apply_sem (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (op a v : UInt64) :
    defMean inp κC ms d2 [.w op, .w a, .w v] =
      .ok [.w (if op = 0 then a + v else a * v)] := by
  unfold defMean d2
  simp only [List.length_cons, List.length_nil]
  rw [if_pos (by decide)]
  simp [ev, evL, NanoMain.val, NanoMain.binop, OpTab.OpOk, CmpTab.CmpOk, CmpTab.sem, setSlots,
    bind, Except.bind, pure, Except.pure]
  by_cases hcond : op = 0
  · rw [if_pos hcond.symm, if_pos hcond]; rfl
  · rw [if_neg (Ne.symm hcond), if_neg hcond]; rfl

-- ===== final axiom audit =====
#print axioms pOf5
#print axioms p5Ref_eq_p5
#print axioms p5Defs_eq_p5
#print axioms refParse_ts5
#print axioms entry_sem
#print axioms apply_sem
