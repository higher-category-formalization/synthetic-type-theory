import FlatParameters.SingleFamily

/-! A comparison at flat choices suffices. It need not already compare
ordinary elements of the lift space. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode Products
variable {Γ : Env} {a b u v : Expr}

def combine (a b u v : Expr) :=
  Test.pull 1 1 (.one .flat (pairOf a b)) (splitFlat 1 a b)
    (pairProof (.one .flat a) (.one .flat b) u v)

theorem combineTyped (ha : Judges (Γ.lock flat) a (.univ 1))
    (hb : Judges (Γ.lock flat) b (.univ 1))
    (hu : Judges Γ u (Test.prop (.one .flat a))) (hv : Judges Γ v (Test.prop (.one .flat b))) :
    Judges Γ (combine a b u v) (Test.prop (.one .flat (pairOf a b))) :=
  Test.pullTyped (.flat (sameTyped ha hb)) (sameTyped (.flat ha) (.flat hb))
    (splitFlatTyped ha hb) (pairProofTyped (.flat ha) (.flat hb) hu hv)

def last := coherent pairs family
def first := pointSimp pairs family
def second := pointRezk pairs family
def third := Triangle.inner pairs family
def allFour := Triangle.conditions pairs family

def complete (u : Expr) :=
  combine first (Triangle.dataOf pairs family) (Test.flatProof first (pointProof pairs family))
    (combine second (Triangle.geometry pairs family) (Test.flatProof second (rezkProof pairs family))
      (combine third last (Test.flatProof third (innerProof pairs family)) u))

theorem completeTyped (hu : Judges Γ u (Test.prop (.one .flat last))) :
    Judges Γ (complete u) (Test.prop (.one .flat allFour)) := by
  have x := pairsTyped (Γ.lock flat)
  have h := familyTyped (Γ.lock flat)
  have a := pointSimpTyped x h
  have b := pointRezkTyped x h
  have c := Triangle.innerTyped x h
  have v := combineTyped c (coherentTyped x h) (Test.flatProp c (innerUnique x h)) hu
  have w := combineTyped b (Triangle.geometryTyped x h) (Test.flatProp b (rezkUnique x h)) v
  exact combineTyped a (Triangle.dataTyped x h) (Test.flatProp a (pointUnique x h)) w

def reflect (u : Expr) :=
  let a := four pairs family
  let b := Triangle.conditions pairs family
  let f := FlatEquiv.map 1 1 a b (Triangle.upgrade pairs family)
  Test.pull 1 1 (.one .flat a) f (complete u)

theorem reflectTyped (hu : Judges Γ u (Test.prop (.one .flat last))) :
    Judges Γ (reflect u) (Test.prop (.one .flat (four pairs family))) := by
  have x := pairsTyped (Γ.lock flat)
  have h := familyTyped (Γ.lock flat)
  have a := fourTyped x h
  have b := Triangle.conditionsTyped x h
  exact Test.pullTyped (.flat a) (.flat b)
    (FlatEquiv.mapTyped a b (Triangle.upgradeTyped x h))
    (completeTyped hu)

def descend (u : Expr) :=
  Test.pull 1 1 (.one .flat (witnesses pairs family)) (fourProof pairs family) (reflect u)
def uniqueLabels (u : Expr) := Test.result 1 1 U fields (descend u)

theorem descendTyped (hu : Judges Γ u (Test.prop (.one .flat last))) :
    Judges Γ (descend u) (Test.test U fields) := by
  have x := pairsTyped (Γ.lock flat)
  have h := familyTyped (Γ.lock flat)
  exact Test.pullTyped (.flat (witnessesTyped x h)) (.flat (fourTyped x h))
    (fourCompared x h) (reflectTyped hu)

theorem labelsTyped (hu : Judges Γ u (Test.prop (.one .flat last))) :
    Judges Γ (uniqueLabels u) (Test.pointwise U fields) :=
  Test.resultTyped (.typeU 0) (fieldsTyped _) (descendTyped hu)

end RSTT.FlatParameters.SubtypeTest
