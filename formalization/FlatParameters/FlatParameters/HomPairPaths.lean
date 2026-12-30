import FlatParameters.HomPairCone

/-! Apply path recognition to the product code. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
namespace Paths
open Script

def decode (i : Nat) (x a b c d : Script) :=
  encodePath i (prod x x) (codes x a b) (value x a b) (base a b) (value x c d)
def pathType (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT x fun c => piT x fun d =>
  eqv (together x a b c d) (separate a b c d) (decode i x a b c d)
def pathBody (i : Nat) := lam (systemType i) fun system => lam (contractType i) fun k =>
  lam (U i) fun x => lam x fun a => lam x fun b => lam x fun c => lam x fun d =>
  let v := app (app (app k x) a) b
  let r := app (app (app (app system (prod x x)) (codes x a b)) (value x a b)) (base a b)
  app (app r v) (value x c d)
def pathArgs (i : Nat) := arr (systemType i) (arr (contractType i) (pathType i))
theorem pathChecked : Every .empty (pathBody 0).read (pathArgs 0).read :=
  verified (t:=pathBody 0) (a:=pathArgs 0) 90 (by unfold derivable; decide +kernel)

def pathOp := app (app (pathBody 0) systemProof) contract
theorem pathTyped (Γ : Env) (n : Nat) : Judges Γ (shift n pathOp.read) (pathType n).read :=
  ((pathChecked.app systemTyped).app contractChecked).closed n Γ

end Paths
end RSTT.FlatParameters.Derivation.HomEndpoints
