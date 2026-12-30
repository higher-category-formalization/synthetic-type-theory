import FlatParameters.RelativeLaw

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def pathPatch :=
  lam witnessedType fun u => lam patchType fun d =>
  pathArgs lam fun a b e m s v w r t f g l k h =>
    let q := two (six (six u a b e m s v) w r t f g l) k h
    six (six d a b e m s v) w r (equality a m f g) l k q

def pathPatchType := pathArgs all fun a b e m _ v w _ _ f g l k _ =>
  patch a b e m v w (equality a m f g) l k

def pathPatchInputs := arr witnessedType (arr patchType pathPatchType)

theorem pathPatchChecked : Every .empty (pathPatch 0) (pathPatchInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def patchPaths := evaluate (pathPatch 0) (witnessedOp 0) patchOp
theorem patchPathsTyped (Γ : Env) : Judges Γ patchPaths (pathPatchType 0) := by
  have h : Judges Γ (pathPatch 0) (pathPatchInputs 0) := pathPatchChecked.closed 0 Γ
  have t : Judges Γ (witnessedOp 0) (witnessedType 0) := witnessedReady.closed 0 Γ
  exact (h.app t).app (patchTyped Γ)

end RSTT.FlatParameters.Derivation.Relative
