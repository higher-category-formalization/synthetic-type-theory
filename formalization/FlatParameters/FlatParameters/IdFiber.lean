import FlatParameters.Singleton

/-! Split the displayed pair and apply the based path induction
from Singleton. Each input proof is transported by conversion only. -/
namespace RSTT.FlatParameters
open TT
namespace Canonical
variable {Γ : Env} {a b x y z p : Expr} {i j : Nat}
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

abbrev v := Expr.var
abbrev premise := Expr.two .ident (.two .app (idFn (v 4)) (v 0)) (v 2)

def proveAt (i : Nat) :=
  Expr.bind .lam (v 3) (.bind .lam premise (walk i (v 5) (v 1) (v 3) (v 0)))

theorem proofAtTyped (ha : Judges Γ (v 3) (.univ i)) (hy : Judges Γ (v 1) (v 3)) :
    Judges Γ (proveAt i) (splitType (v 3) premise (atFiber (v 3) (v 1))) := by
  have ha' : Judges (Γ.bind (v 3)) (v 4) (.univ i) := ha.wk _
  have t : Judges (Γ.bind (v 3)) (v 0) (v 4) := .here
  have hp : Judges (Γ.bind (v 3)) premise (.univ i) :=
    .ident ha' ((idTyped ha').applyFn t) (hy.wk _)
  let Δ := (Γ.bind (v 3)).bind premise
  have ha'' : Judges Δ (v 5) (.univ i) := ha'.wk _
  have x : Judges Δ (v 1) (v 5) := t.wk _
  have y : Judges Δ (v 3) (v 5) := (hy.wk (v 3)).wk _
  have p : Judges Δ (v 0) (.two .ident (v 1) (v 3)) :=
    (Judges.here (Γ:=Γ.bind (v 3)) (a:=premise)).conv (.ident ha'' x y)
      (.two .beta (.refl _))
  have l := walkTyped ha'' x y p
  have r := (atTyped ha'' y).applyFn (elementTyped ha'' y x p)
  exact .lam ha (.lam hp (l.conv r (atCompute _ _ _).symm))

def stretch (i : Nat) := Expr.two .split (.var 0) (proveAt i)

theorem stretchTyped (ha : Judges Γ (v 2) (.univ i)) (hy : Judges Γ (v 0) (v 2)) :
    Judges (Γ.bind (sing (v 2) (v 0))) (stretch i)
      (.two .ident (center (v 3) (v 1)) (v 0)) := by
  let Δ := Γ.bind (sing (v 2) (v 0))
  have x : Judges Δ (v 0) (sing (v 3) (v 1)) := .here
  have a : Judges Δ (v 3) (.univ i) := ha.wk _
  have y : Judges Δ (v 1) (v 3) := hy.wk _
  have r := Judges.split x (atTyped a y) (proofAtTyped a y)
  exact r.conv (.ident (singTyped a y) (elementTyped a y y (.refl y)) x) (atCompute _ _ _)

theorem identityTyped (ha : Judges Γ (v 1) (.univ i)) :
    Judges Γ (identityProof i (Form.free 0) 2)
      (invertible (v 1) (v 1) (idFn (v 1))) := by
  have a : Judges (Γ.bind (v 1)) (v 2) (.univ i) := ha.wk _
  have y : Judges (Γ.bind (v 1)) (v 0) (v 2) := .here
  have s := singTyped a y
  exact .lam ha (.pack (contractionTyped s) (elementTyped a y y (.refl y))
    (.lam s (stretchTyped a y)))

end Canonical
end RSTT.FlatParameters
