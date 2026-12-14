/- Bridge.Gen.BufPrelude: the buffer prims (Nano/Main/Prelude.lean) and `len'` as generator-written DEFS (no proofs
needed, so no exporter): `Buf := List UInt64`, `bnew`, `bsize`, `bget`, `bset`, `bpush`, `len'`.
`List.set` is not in the prelude stream's closure, so `bset` is its own `List.rec` definition with `List.set`'s
equations (`set [] _ _ = []`, `set (a::l) 0 v = v::l`, `set (a::l) (n+1) v = a :: set l n v`). For acceptance
tests (C's own program); the equations the bridge would read are not generated yet. -/
import Bridge.Gen.Gen

namespace Bridge.Gen
open ExprSpec

def u64X : X := .c "UInt64" []
def natX : X := .c "Nat" []
def lu64X : X := .app (.c "List" [0]) u64X
def bufX : X := .c "Buf" []
def lu8X : X := .app (.c "List" [0]) (.c "UInt8" [])
def toNatX (i : X) : X := .app (.c "UInt64.toNat" []) i
def nilU64 : X := .app (.c "List.nil" [0]) u64X
def consU64 (a l : X) : X := apps (.c "List.cons" [0]) [u64X, a, l]
def zeroU64 : X := apps (.c "OfNat.ofNat" [0]) [u64X, .nat 0, .app (.c "UInt64.instOfNat" []) (.nat 0)]

def bufDefs : List Defn :=
  [⟨"Buf", .c "Type" [], lu64X⟩,   -- `Type` is not an X constant: patched in `bufDecls`
   ⟨"bnew", bufX, nilU64⟩,
   ⟨"bsize", .pi bufX u64X, .lam bufX (.app (.c "Nat.toUInt64" []) (apps (.c "List.length" [0]) [u64X, .bv 0]))⟩,
   ⟨"bget", .pi bufX (.pi u64X u64X),
     .lam bufX (.lam u64X (apps (.c "List.getD" [0]) [u64X, .bv 1, toNatX (.bv 0), zeroU64]))⟩,
   -- λ b i v. List.rec (motive := λ _. Nat → List UInt64) (λ _. []) (λ a l ih k. Nat.casesOn k (v :: l) (λ k'. a :: ih k')) b i.toNat
   ⟨"bset", .pi bufX (.pi u64X (.pi u64X bufX)),
     .lam bufX (.lam u64X (.lam u64X
       (apps (.c "List.rec" [1, 0]) [u64X, .lam lu64X (.pi natX lu64X), .lam natX nilU64,
         .lam u64X (.lam lu64X (.lam (.pi natX lu64X) (.lam natX
           (apps (.c "Nat.casesOn" [1]) [.lam natX lu64X, .bv 0, consU64 (.bv 4) (.bv 2),
             .lam natX (consU64 (.bv 4) (.app (.bv 2) (.bv 0)))])))),
         .bv 2, toNatX (.bv 1)])))⟩,
   ⟨"bpush", .pi bufX (.pi u64X bufX),
     .lam bufX (.lam u64X (apps (.c "HAppend.hAppend" [0, 0, 0]) [lu64X, lu64X, lu64X,
       apps (.c "instHAppendOfAppend" [0]) [lu64X, .app (.c "List.instAppend" [0]) u64X], .bv 1,
       consU64 (.bv 0) nilU64]))⟩,
   ⟨"len'", .pi lu8X natX, .lam lu8X (apps (.c "List.length" [0]) [.c "UInt8" [], .bv 0])⟩]

/-- the records; `Buf`'s type is `Sort 1` -/
def bufDecls : List ConLeche.Declaration :=
  bufDefs.zipIdx.map fun (d, i) =>
    if d.name == "Buf" then .defnDecl ⟨Real.trName "Buf", [], .sort (.succ .zero)⟩ (Real.tr d.val) .abbrev
    else d.decl (900 + i)

end Bridge.Gen
