/- Nano/SelfHost/Bridge/Decode: from the words of a program back to its trees (`undo_ser`), for `compileWith`, which needs the tree that the ownership stage writes. -/
import Nano.SelfHost.Bridge.EraseWord
namespace NanoMain
open ParSpec Templates

/-- n things one after the other -/
def undoN {α : Type} (g : List UInt64 → Option (α × List UInt64)) : Nat → List UInt64 → Option (List α × List UInt64)
  | 0, r => some ([], r)
  | n + 1, r => (g r).bind fun (a, r) => (undoN g n r).map fun (l, r) => (a :: l, r)

def undoNd : Nat → List UInt64 → Option (Nd × List UInt64)
  | 0, _ => none
  | f + 1, 1 :: v :: r => some (.const v, r)
  | f + 1, 2 :: s :: w :: r => some (.loc s.toNat w.toNat, r)
  | f + 1, 3 :: op :: r => (undoNd f r).bind fun (a, r) => (undoNd f r).map fun (b, r) => (.bin op.toNat a b, r)
  | f + 1, 4 :: c :: r => (undoNd f r).bind fun (a, r) => (undoNd f r).bind fun (b, r) => (undoNd f r).bind fun (t, r) => (undoNd f r).map fun (e, r) => (.ite c.toNat a b t e, r)
  | f + 1, 5 :: s :: w :: r => (undoNd f r).bind fun (v, r) => (undoNd f r).map fun (b, r) => (.letE s.toNat w.toNat v b, r)
  | f + 1, 6 :: n :: r => (undoN (undoNd f) n.toNat r).map fun (cs, r) => (.pair cs, r)
  | f + 1, 8 :: i :: n :: r => (undoN (undoNd f) n.toNat r).map fun (as, r) => (.call i.toNat as, r)
  | f + 1, 9 :: p :: r => (undoN (undoNd f) (C.o11 p).toNat r).map fun (as, r) => (.prim p.toNat as, r)
  | f + 1, 10 :: r => (undoNd f r).bind fun (z, r) => (undoNd f r).map fun (s, r) => (.loop z s, r)
  | f + 1, 11 :: r => (undoNd f r).map fun (e, r) => (.cont e, r)
  | _, _ => none

def undoDefs : Nat → List UInt64 → Option (List DefA)
  | _, [] => some []
  | f + 1, 20 :: i :: p :: n :: k :: r :: w => (undoNd (f + 1) w).bind fun (e, w) =>
    match w with
    | 21 :: w => (undoDefs f w).map fun ds => ⟨i.toNat, p.toNat, n.toNat, k.toNat, r.toNat, e⟩ :: ds
    | _ => none
  | _, _ => none

/-- the program that the words stand for -/
def undo : List UInt64 → Option (List DefA)
  | 2 :: w => undoDefs w.length w
  | _ => none

theorem undoN_ser {g : List UInt64 → Option (Nd × List UInt64)} : ∀ (cs : List Nd) (r : List UInt64), (∀ c ∈ cs, ∀ r, g (c.ser ++ r) = some (c, r)) →
    undoN g cs.length (serL cs ++ r) = some (cs, r)
  | [], _, _ => rfl
  | c :: cs, r, h => by
    simp only [List.length_cons, undoN, serL, List.append_assoc]
    rw [h c List.mem_cons_self]; simp only [Option.bind_some]
    rw [undoN_ser cs r fun c' hc => h c' (List.mem_cons_of_mem _ hc)]; rfl

theorem serL_le : ∀ {cs : List Nd} {c : Nd}, c ∈ cs → c.ser.length ≤ (serL cs).length
  | [], _, h => absurd h List.not_mem_nil
  | c' :: cs, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [serL]
    · have := serL_le h; simp only [serL, List.length_append]; omega

theorem undoNd_ser : ∀ (f : Nat) (e : Nd), WA e → e.ser.length ≤ f → ∀ r, undoNd f (e.ser ++ r) = some (e, r)
  | 0, e, _, h, _ => by have : 0 < e.ser.length := by cases e <;> simp [Nd.ser]
                        omega
  | f + 1, e, hw, h, r => by
    have tn : ∀ {n : Nat}, n < 2 ^ 64 → n.toUInt64.toNat = n := fun h => by simp [Nat.toUInt64]; omega
    have hk := hw.kid
    cases e with
    | const v => rfl
    | loc s w => have := hw.hd; simp only [Nd.ser, List.cons_append, List.nil_append, undoNd, tn this.1, tn this.2]
    | bin op a b =>
      simp only [Nd.ser, List.length_cons, List.length_append] at h
      simp only [Nd.ser, List.cons_append, List.append_assoc, undoNd, tn hw.hd]
      rw [undoNd_ser f a (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f b (hk _ (by simp [NumP.kids])) (by omega)]; rfl
    | ite c a b t e =>
      simp only [Nd.ser, List.length_cons, List.length_append] at h
      simp only [Nd.ser, List.cons_append, List.append_assoc, undoNd, tn hw.hd]
      rw [undoNd_ser f a (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f b (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f t (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f e (hk _ (by simp [NumP.kids])) (by omega)]; rfl
    | letE s w v b =>
      simp only [Nd.ser, List.length_cons, List.length_append] at h
      have := hw.hd
      simp only [Nd.ser, List.cons_append, List.append_assoc, undoNd, tn (Nat.lt_trans this.1 (by decide)), tn (Nat.lt_trans this.2 (by decide))]
      rw [undoNd_ser f v (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f b (hk _ (by simp [NumP.kids])) (by omega)]; rfl
    | pair cs =>
      simp only [Nd.ser, List.length_cons] at h
      simp only [Nd.ser, List.cons_append, undoNd, tn (Nat.lt_trans hw.hd (by decide))]
      rw [undoN_ser cs r fun c hc => undoNd_ser f c (hk _ hc) (by have := serL_le hc; omega)]; rfl
    | call i as =>
      simp only [Nd.ser, List.length_cons] at h
      simp only [Nd.ser, List.cons_append, undoNd, tn hw.hd.1, tn (Nat.lt_trans hw.hd.2 (by decide))]
      rw [undoN_ser as r fun c hc => undoNd_ser f c (hk _ hc) (by have := serL_le hc; omega)]; rfl
    | prim p as =>
      simp only [Nd.ser, List.length_cons] at h
      have hd := hw.hd
      have e : (C.o11 p.toUInt64).toNat = as.length := hd.2.symm
      simp only [Nd.ser, List.cons_append, undoNd, tn hd.1, e]
      rw [undoN_ser as r fun c hc => undoNd_ser f c (hk _ hc) (by have := serL_le hc; omega)]; rfl
    | loop z s =>
      simp only [Nd.ser, List.length_cons, List.length_append] at h
      simp only [Nd.ser, List.cons_append, List.append_assoc, undoNd]
      rw [undoNd_ser f z (hk _ (by simp [NumP.kids])) (by omega)]; simp only [Option.bind_some]
      rw [undoNd_ser f s (hk _ (by simp [NumP.kids])) (by omega)]; rfl
    | cont e =>
      simp only [Nd.ser, List.length_cons] at h
      simp only [Nd.ser, List.cons_append, undoNd]
      rw [undoNd_ser f e (hk _ (by simp [NumP.kids])) (by omega)]; rfl

theorem undoDefs_ser : ∀ (f : Nat) (ds : List DefA), (∀ d ∈ ds, DB d ∧ WA d.body) → (ds.flatMap DefA.ser).length ≤ f → undoDefs f (ds.flatMap DefA.ser) = some ds
  | f, [], _, _ => by cases f <;> rfl
  | 0, d :: ds, _, h => by simp [DefA.ser] at h
  | f + 1, d :: ds, hw, h => by
    have tn : ∀ {n : Nat}, n < 2 ^ 32 → n.toUInt64.toNat = n := fun h => by simp [Nat.toUInt64]; omega
    obtain ⟨⟨a1, a2, a3, a4, a5, -⟩, wa⟩ := hw d List.mem_cons_self
    simp only [List.flatMap_cons, DefA.ser, List.length_append, List.length_cons, List.length_nil] at h
    simp only [List.flatMap_cons, DefA.ser, List.cons_append, List.nil_append, List.append_assoc, undoDefs]
    rw [undoNd_ser (f + 1) d.body wa (by omega)]
    simp only [Option.bind_some, tn a1, tn a2, tn a3, tn a4, tn a5]
    rw [undoDefs_ser f ds (fun d' h' => hw d' (List.mem_cons_of_mem _ h')) (by omega)]; rfl

theorem undo_ser {ds : List DefA} (h : ∀ d ∈ ds, DB d ∧ WA d.body) : undo (serialize ds) = some ds := undoDefs_ser _ ds h (Nat.le_refl _)
end NanoMain
