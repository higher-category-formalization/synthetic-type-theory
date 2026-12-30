import FlatParameters.FlatExtraction

/-! Necessity at flat parameters. This direction uses the actual
inhabitants of the first three tests, read from the first label. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode
variable {Γ : Env} {u : Expr}

def readAll (u : Expr) :=
  let a := four pairs family
  let e := fourProof pairs family
  let w := witnesses pairs family
  let f := FlatEquiv.map 1 1 a allFour (Triangle.upgrade pairs family)
  forward (.one .flat a) (.one .flat allFour) f
    (forward (.one .flat w) (.one .flat a) e
      (Test.flatProof w (Test.product 1 pairs fields family u)))

theorem readAllTyped (hu : Judges (Γ.lock flat) u subobject) :
    Judges Γ (readAll u) (Test.prop (.one .flat allFour)) := by
  have x := pairsTyped (Γ.lock flat)
  have h := familyTyped (Γ.lock flat)
  have p := fieldsTyped (Γ.lock flat)
  have v := hu.conv (Test.pointwiseTyped (.typeU 0) p) toRaw.symm
  have t := Test.productTyped x p h v
  have w := witnessesTyped x h
  have a := fourTyped x h
  have b := Triangle.conditionsTyped x h
  have z := forwardTyped (.flat w) (.flat a) (fourCompared x h) (Test.flatProp w t)
  exact forwardTyped (.flat a) (.flat b)
    (FlatEquiv.mapTyped a b (Triangle.upgradeTyped x h)) z

def necessity (u : Expr) :=
  let m := remove first (Triangle.dataOf pairs family) (.one .fst evidence) (readAll u)
  let n := remove second (Triangle.geometry pairs family) (.one .fst (.one .snd evidence)) m
  remove third last (.one .fst (.one .snd (.one .snd evidence))) n

theorem necessary (hu : Judges (Γ.lock flat) u subobject) : Judges Γ (necessity u) comparison := by
  have x := pairsTyped (Γ.lock flat)
  have h := familyTyped (Γ.lock flat)
  have m := removeTyped (pointSimpTyped x h) (Triangle.dataTyped x h)
    (simplicialFibers _) (readAllTyped hu)
  have n := removeTyped (pointRezkTyped x h) (Triangle.geometryTyped x h) (rezkFibers _) m
  exact removeTyped (Triangle.innerTyped x h) (coherentTyped x h) (innerFamily _) n

def converse := FlatPi.lam subobject (necessity (.var 0))

theorem converseTyped (Γ : Env) :
    Judges Γ converse (FlatPi.pi subobject comparison) := by
  refine FlatPi.lamTyped (subobjectTyped _) (comparisonTyped _) (necessary ?_)
  have h : Judges ((Γ.snoc flat subobject).lock flat) (.var 0) (subobject.wk 0) :=
    Judges.top (bottom _)
  rw [Expr.closed_wk _ 0 (subobjectTyped .empty).scope] at h
  exact h

end RSTT.FlatParameters.SubtypeTest
