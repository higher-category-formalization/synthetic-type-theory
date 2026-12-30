import FlatParameters.InnerComparison

/-! The family classified by the actual closed code satisfies the
ordinary triangle test. This is the stage before Theorem 26. -/
namespace RSTT.FlatParameters.Triangle
open TT Products LICS.Mode
variable {Γ : Env} {x h : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def geometry (x h : Expr) := pairOf (inner x h) (Categories.coherent x h)
def dataOf (x h : Expr) := pairOf (Categories.pointRezk x h) (geometry x h)
def conditions (x h : Expr) := pairOf (Categories.pointSimp x h) (dataOf x h)

def upgrade (x h : Expr) :=
  let a := Categories.inner x h
  let b := Categories.coherent x h
  let r := Categories.pointRezk x h
  let s := Categories.pointSimp x h
  let e := product 1 a b (inner x h) b (comparison x h) (Equiv.identity 1 b)
  let d := product 1 r (Categories.diagrams x h) r (geometry x h) (Equiv.identity 1 r) e
  product 1 s (Categories.dataOf x h) s (dataOf x h) (Equiv.identity 1 s) d

section
variable (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
include hx hh

theorem geometryTyped : Judges Γ (geometry x h) (.univ 1) :=
  sameTyped (innerTyped hx hh) (Categories.coherentTyped hx hh)

theorem dataTyped : Judges Γ (dataOf x h) (.univ 1) :=
  sameTyped (Categories.pointRezkTyped hx hh) (geometryTyped hx hh)

theorem conditionsTyped : Judges Γ (conditions x h) (.univ 1) :=
  sameTyped (Categories.pointSimpTyped hx hh) (dataTyped hx hh)

theorem upgradeTyped :
    Judges Γ (upgrade x h) (equivType (Categories.four x h) (conditions x h)) := by
  have b := Categories.coherentTyped hx hh
  have r := Categories.pointRezkTyped hx hh
  have s := Categories.pointSimpTyped hx hh
  have e := productTyped (Categories.innerTyped hx hh) b (innerTyped hx hh) b
    (comparisonTyped hx hh) (Equiv.identityTyped b)
  have d := productTyped r (Categories.diagramsTyped hx hh) r (geometryTyped hx hh)
    (Equiv.identityTyped r) e
  exact productTyped s (Categories.dataTyped hx hh) s (dataTyped hx hh) (Equiv.identityTyped s) d

end

def classify (x h : Expr) :=
  let a := Categories.names x h
  let b := Categories.four x h
  let c := conditions x h
  Equiv.compose 1 1 (.one .flat a) (.one .flat b) (.one .flat c)
    (Categories.classify x h) (FlatEquiv.map 1 1 b c (upgrade x h))

theorem classifyTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (hh : Judges (Γ.lock flat) h (x.fn U)) :
    Judges Γ (classify x h)
      (equivType (.one .flat (Categories.names x h)) (.one .flat (conditions x h))) := by
  have b := Categories.fourTyped hx hh
  have c := conditionsTyped hx hh
  exact Equiv.composeTyped (.flat (Categories.namesTyped hx hh)) (.flat b) (.flat c)
    (Categories.classifyTyped hx hh) (FlatEquiv.mapTyped b c (upgradeTyped hx hh))

def decode := Expr.two .app (.one .fst (upgrade TT.cat TT.objects)) Categories.decodeConditions

theorem decoder (Γ : Env) : Judges Γ decode (conditions TT.cat TT.objects) :=
  (Judges.fst (upgradeTyped (Categories.categoryTyped Γ) (Categories.objectsTyped Γ))).applyFn
    (Categories.decoder Γ)

end RSTT.FlatParameters.Triangle
