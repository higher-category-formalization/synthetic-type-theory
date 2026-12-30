import FlatParameters.LoopApply
import FlatParameters.CoherentRealization

namespace RSTT.FlatParameters.Realization
open TT Form Derivation
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open LocalSelection
variable {Γ : Env} {x h r v b t : Expr}

/-! Propositionality of the type of coherent selections. The small
and large bases use different instances of internal function extensionality. -/
def smallProduct (x b t : Expr) :=
  Test.product 0 x (.bind .lam x b) (Canonical.idFn x) (.bind .lam x t)
theorem smallProductTyped (hx : Judges Γ x U)
    (hb : Judges (Γ.bind x) b U) (ht : Judges (Γ.bind x) t (Test.prop b)) :
    Judges Γ (smallProduct x b t) (Test.prop (.bind .pi x b)) := by
  have p : Judges Γ (.bind .lam x b) (x.fn U) := .lam hx hb
  have c := (Judges.lam hx ht).conv (Test.pointwiseTyped hx p)
    (.bind (.refl _) (Test.propCongr (Ext.familyBeta x b).symm))
  have d := Test.productTyped hx p (Canonical.idTyped hx) c
  refine d.conv (Test.propTyped (.pi hx hb)) (Test.propCongr (.bind (.refl _) ?_))
  exact Conv.trans (.two (.refl _) (Ext.familyBeta x (.var 0))) (Ext.familyBeta x b)

def localComparison (x h r v : Expr) := allLines inverseData x h r v
def proofSmall (x h r v : Expr) :=
  smallProduct x.power (Display.sectionBody Categories.lifts (powMap x h))
    (atInput x h (localComparison x h r v))

theorem localChoices (Γ : Env) : Judges Γ (choicesProp inverseData)
    (conditional fun a => LocalSelection.prop (TT.hasLocal a)) :=
  unique (inverseDataTyped Γ)

theorem lemma31 (hx : Judges Γ x U) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (proofSmall x h r v) (Test.prop (Categories.coherent x h)) := by
  have m := allLinesTyped (inverseDataTyped .empty) hx hh hr hv
  have f := powerAction hx hh
  have a := (f.wkFn x.power).applyFn .here
  have k := Display.sectionAt (Display.sectionWk m x.power) (Judges.here (a:=x.power))
  have c := (LocalSelection.atLine a).applyFn k
  exact smallProductTyped hx.power (Display.sectionBodyTyped (Categories.liftsTyped _) f) c

theorem lemma31Large (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (coherentProof x h (localComparison x h r v)) (Test.prop (Categories.coherent x h)) :=
  coherent (inverseDataTyped .empty) hx hh hr hv

def labels := comparisonProof inverseData
theorem labelsTyped (Γ : Env) : Judges Γ labels SubtypeTest.comparison :=
  comparison (inverseDataTyped .empty) Γ

def subtypeProof := SubtypeTest.byPaths (forPairs inverseData)
theorem lemma32 (Γ : Env) : Judges Γ subtypeProof (.bind .pi U (Test.prop TT.catTest)) :=
  subtype (inverseDataTyped .empty) Γ

end RSTT.FlatParameters.Realization
