import FlatParameters.EdgeFront

/-! A projection from the simplex and the identity of the interval. -/
namespace RSTT.FlatParameters.Derivation.FrontClient
open TT TT.Form Disjunction EdgeComposition
open Promotion.Geometry (edges)
def idI := lam I id
def row := lam TT.simplex fst
def fixed := Form.sum (edges I TT.simplex idI row) fun z => eq (fst z) lo

example (Γ : Env) :
    Judges Γ (six (fun _ => frontOp) I I TT.simplex idI row lo 0)
      (isEquiv fixed (Form.fiber TT.simplex row (app idI lo))
        (front I I TT.simplex idI row lo) 0) := by
  have i : Judges Γ (I 0) (.univ 0) := .basic .interval
  have s : Judges Γ (TT.simplex 0) (.univ 0) := closed (TT.checked 140 (by decide +kernel)) Γ
  have k : Judges Γ (idI 0) (arr I I 0) := closed (TT.checked 140 (by decide +kernel)) Γ
  have l : Judges Γ (row 0) (arr TT.simplex I 0) := closed (TT.checked 140 (by decide +kernel)) Γ
  exact ((((((frontTyped Γ).app i).app i).app s).app k).app l).app (.basic .lo)

end RSTT.FlatParameters.Derivation.FrontClient
