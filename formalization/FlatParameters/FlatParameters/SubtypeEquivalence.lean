import FlatParameters.TwoPropositions

/-! LICS Lemma 32 is equivalent at flat parameters to uniqueness of
flat coherent lifts for the single family over pairs. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode
variable {Γ : Env}

def left := Expr.one .flat subobject
def right := Expr.one .flat comparison
def classifierProperty := Expr.bind .lam U (Test.prop (Display.eval fields))

def leftProof := Test.product 1 U classifierProperty (Canonical.idFn U)
  (.bind .lam U (uniqueProof (Display.eval fields)))
def rightProof := uniqueProof (.one .flat last)

theorem leftProofTyped (Γ : Env) : Judges Γ leftProof (Test.prop subobject) := by
  have t := Display.evalTyped (fieldsTyped Γ)
  have p : Judges Γ classifierProperty (U.fn (.univ 1)) :=
    .lam (.typeU 0) (Test.propTyped t)
  have c := (Judges.lam (.typeU 0) (uniqueProofTyped t)).conv
    (Test.pointwiseTyped (.typeU 0) p)
    (.bind (.refl _) (Test.propCongr (Ext.familyBeta _ _).symm))
  have d := Test.productTyped (.typeU 0) p (Canonical.idTyped (.typeU 0)) c
  refine d.conv (Test.propTyped (subobjectTyped Γ)) (Test.propCongr (.bind (.refl _) ?_))
  exact Conv.trans (.two (.refl _) (Ext.familyBeta U (.var 0)))
    ((Ext.familyBeta _ _).trans (Test.propCongr fieldConversion))

theorem rightProofTyped (Γ : Env) : Judges Γ rightProof (Test.prop comparison) :=
  uniqueProofTyped (.flat (coherentTyped (pairsTyped _) (familyTyped _)))

def toComparison := Expr.bind .lam left
  (.bind .letFlat (.var 0) (.one .introFlat (necessity (.var 0))))
def toSubtype := Expr.one .mapFlat abstractProof

theorem toComparisonTyped (Γ : Env) : Judges Γ toComparison (left.fn right) := by
  have h := subobjectTyped (Γ.lock flat)
  have t : Judges (Γ.bind left) (.var 0) left := by
    have q := Judges.here (Γ:=Γ) (a:=left)
    rw [Expr.closed_wk left 0 (Judges.flat (subobjectTyped (Env.empty.lock flat))).scope] at q
    exact q
  unfold Expr.fn
  have rwk : right.wk 0 = right :=
    Expr.closed_wk right 0 (Judges.flat (comparisonTyped (Env.empty.lock flat))).scope
  rw [rwk]
  refine .lam (.flat h) (flatRec (subobjectTyped _) (Judges.flat (comparisonTyped _)) ?_ t)
  rw [rwk]
  refine .introFlat (necessary ?_)
  have q : Judges ((((Γ.bind left).snoc flat subobject).lock flat).lock flat)
      (.var 0) (subobject.wk 0) := (Judges.top (bottom _)).again
  rw [Expr.closed_wk _ 0 (subobjectTyped .empty).scope] at q
  exact q

theorem toSubtypeTyped (Γ : Env) : Judges Γ toSubtype (right.fn left) :=
  .mapFlat (abstractTyped _)

def criterion := via left right toComparison toSubtype
  (Test.flatProof subobject leftProof) (Test.flatProof comparison rightProof)

theorem criterionTyped (Γ : Env) :
    Judges Γ criterion (equivType (.one .flat (.bind .pi U (Test.prop TT.catTest)))
      (.one .flat (Test.prop (.one .flat (Categories.coherent pairs family))))) :=
  viaTyped (.flat (subobjectTyped _)) (.flat (comparisonTyped _))
    (toComparisonTyped Γ) (toSubtypeTyped Γ)
    (Test.flatProp (subobjectTyped _) (leftProofTyped _))
    (Test.flatProp (comparisonTyped _) (rightProofTyped _))

end RSTT.FlatParameters.SubtypeTest
