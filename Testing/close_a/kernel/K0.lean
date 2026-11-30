import ConLeche.Cached.Installed
open ConLeche
def okB : Except (CheckError × Nat) Env → Bool | .ok _ => true | .error _ => false
-- runtime value first
#eval okB (Cached.checkDecls .verified natOpPinSets #[])
set_option maxRecDepth 100000 in
theorem k0 : okB (Cached.checkDecls .verified natOpPinSets #[]) = true := by decide +kernel
