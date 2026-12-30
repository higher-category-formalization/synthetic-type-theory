import FlatParameters.CategoryLabels
import FlatParameters.CompareRecord

/-! Transfer the four conditions on a name of a given family. At no
point do we assume coherent local lifts are a proposition. -/
namespace RSTT.FlatParameters.Categories
open TT Products Transpose LICS.Mode
variable {Γ : Env} {x h : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def pointSimp (x h : Expr) := Display.sections x simplicial h
def pointRezk (x h : Expr) := Display.sections x rezk h
def inner (x h : Expr) := tested 2 x square h
def coherent (x h : Expr) := tested 1 x lifts h
def diagrams (x h : Expr) := pairOf (inner x h) (coherent x h)
def dataOf (x h : Expr) := pairOf (pointRezk x h) (diagrams x h)
def four (x h : Expr) := pairOf (pointSimp x h) (dataOf x h)

def diagramProof (x h : Expr) :=
  compareRecord 1 1 x U onSquares onLines h (inner x h) (coherent x h)
    (Mixed.term 0 1 x U square h) (Mixed.term 0 0 x U lifts h)

def dataProof (x h : Expr) :=
  compareRecord 1 0 x U rezk lifting h (pointRezk x h) (diagrams x h)
    (Equiv.identity 1 (.one .flat (pointRezk x h))) (diagramProof x h)

def fourProof (x h : Expr) :=
  compareRecord 1 0 x U simplicial structureOf h (pointSimp x h) (dataOf x h)
    (Equiv.identity 1 (.one .flat (pointSimp x h))) (dataProof x h)

def classify (x h : Expr) :=
  Equiv.compose 1 1 (.one .flat (names x h)) (.one .flat (witnesses x h))
    (.one .flat (four x h))
    (FlatEquiv.map 1 1 (names x h) (witnesses x h) (comparison x h))
    (fourProof x h)

section
variable (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
include hx hh

theorem pointSimpTyped : Judges Γ (pointSimp x h) (.univ 1) :=
  Display.sectionsTyped hx (simplicialTyped _) hh

theorem pointRezkTyped : Judges Γ (pointRezk x h) (.univ 1) :=
  Display.sectionsTyped hx (rezkTyped _) hh

theorem innerTyped : Judges Γ (inner x h) (.univ 1) :=
  testedTyped 2 hx (squareTyped _) hh

theorem coherentTyped : Judges Γ (coherent x h) (.univ 1) :=
  testedTyped 1 hx (liftsTyped _) hh

theorem diagramsTyped : Judges Γ (diagrams x h) (.univ 1) :=
  sameTyped (innerTyped hx hh) (coherentTyped hx hh)

theorem dataTyped : Judges Γ (dataOf x h) (.univ 1) :=
  sameTyped (pointRezkTyped hx hh) (diagramsTyped hx hh)

theorem fourTyped : Judges Γ (four x h) (.univ 1) :=
  sameTyped (pointSimpTyped hx hh) (dataTyped hx hh)

end
section
variable (hx : Judges (Γ.lock flat) x (.univ 1)) (hh : Judges (Γ.lock flat) h (x.fn U))
include hx hh

theorem diagramsCompared :
    Judges Γ (diagramProof x h) (equivType (.one .flat (Display.sections x lifting h))
      (.one .flat (diagrams x h))) :=
  compareRecordTyped (.inl rfl) hx (.typeU 0) (onSquaresTyped _) (onLinesTyped _) hh
    (innerTyped hx hh) (coherentTyped hx hh)
    (Mixed.termTyped 1 hx (.typeU 0) (squareTyped _) hh)
    (Mixed.termTyped 0 hx (.typeU 0) (liftsTyped _) hh)

theorem dataCompared :
    Judges Γ (dataProof x h) (equivType (.one .flat (Display.sections x structureOf h))
      (.one .flat (dataOf x h))) :=
  compareRecordTyped (.inr rfl) hx (.typeU 0) (rezkTyped _) (liftingTyped _) hh
    (pointRezkTyped hx hh) (diagramsTyped hx hh)
    (Equiv.identityTyped (.flat (pointRezkTyped hx hh))) (diagramsCompared hx hh)

theorem fourCompared :
    Judges Γ (fourProof x h) (equivType (.one .flat (witnesses x h)) (.one .flat (four x h))) :=
  compareRecordTyped (.inr rfl) hx (.typeU 0) (simplicialTyped _) (structureTyped _) hh
    (pointSimpTyped hx hh) (dataTyped hx hh)
    (Equiv.identityTyped (.flat (pointSimpTyped hx hh))) (dataCompared hx hh)

theorem classifyTyped :
    Judges Γ (classify x h) (equivType (.one .flat (names x h)) (.one .flat (four x h))) :=
  Equiv.composeTyped (.flat (namesTyped hx hh)) (.flat (witnessesTyped hx hh))
    (.flat (fourTyped hx hh))
    (FlatEquiv.mapTyped (namesTyped hx hh) (witnessesTyped hx hh) (comparisonTyped hx hh))
    (fourCompared hx hh)

end
end RSTT.FlatParameters.Categories
