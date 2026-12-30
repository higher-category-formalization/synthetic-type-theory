import FlatParameters.RhoProjection

/-! Change the edge label by the specified path. Path induction acts on the endpoint and its proof simultaneously. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def pre (n : Nat) (l x y p t : Script) :=
  elim n l x (lam l fun z => lam (path x z) fun _ => arr (path z t) (path x t))
    (idF (path x t)) y p
def preSpec (n : Nat) (l x y p t : Script) :=
  eqv (path y t) (path x t) (pre n l x y p t)
def preType (n : Nat) := piT (U n) fun l => piT l fun x => piT l fun y =>
  piT (path x y) fun p => piT l (preSpec n l x y p)
def preBody (n : Nat) := lam (qinvType n) fun inv =>
  lam (U n) fun l => lam l fun x => lam l fun y =>
  lam (path x y) fun p => lam l fun t =>
  let d := path x t
  let r := lam d refl
  let init := bin (bin (bin inv d d) (idF d) (idF d)) r r
  elim n l x (lam l fun z => lam (path x z) fun q => preSpec n l x z q t) init y p
def preArgs (n : Nat) := arr (qinvType n) (preType n)
theorem preChecked : Every .empty (preBody 0).read (preArgs 0).read :=
  verified (t := preBody 0) (a := preArgs 0) 95 (by unfold derivable; decide +kernel)
def prepend (n : Nat) := Expr.two .app (shift n (preBody 0).read) (qinvRule n).read
theorem prependTyped0 (Γ : Env) : Judges Γ (prepend 0) (preType 0).read :=
  (preChecked.closed 0 Γ).app (qinv Γ 0)
theorem prependTyped1 (Γ : Env) : Judges Γ (prepend 1) (preType 1).read :=
  (preChecked.closed 1 Γ).app (qinv Γ 1)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
