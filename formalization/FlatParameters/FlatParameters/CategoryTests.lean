import FlatParameters.RecordSections
import FlatParameters.Classification

/-! The four factors of the candidate for Cat, with their own universe
levels and the original coherent lift space. -/
namespace RSTT.FlatParameters.Categories
open TT Products Transpose LICS.Mode
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def U := Expr.univ 0
def sim := TT.simplicial (Form.free 0) 1
def complete := TT.rezk (Form.free 0) 1
def simplicial := Expr.bind .lam U sim
def rezk := Expr.bind .lam U complete
def square := Expr.bind .lam U.power.power TT.squareTest
def lifts := Expr.bind .lam U.power TT.localTest
def onSquares := iterated 2 U square
def onLines := iterated 1 U lifts
def lifting := record U onSquares onLines
def structureOf := record U rezk lifting
def fields := record U simplicial structureOf
def raw := pairOf sim (pairOf complete
  (pairOf (transpose U TT.arrowTest) (transpose U TT.localTest)))

theorem rawEq : TT.catTest = raw := rfl
theorem original : TT.cat = Expr.bind .sigma U raw := rfl

theorem simplicialTyped (Γ : Env) : Judges Γ simplicial (U.fn U) :=
  .lam (.typeU 0) (ofOld TT.simDef (Extends.empty.bind _))

theorem rezkTyped (Γ : Env) : Judges Γ rezk (U.fn U) :=
  .lam (.typeU 0) (ofOld (g:=[TT.base]) (TT.checked 130 rfl) (Extends.empty.bind _))

theorem squareTyped (Γ : Env) : Judges Γ square (U.power.power.fn U) :=
  closed TT.inner_typed Γ

theorem liftsTyped (Γ : Env) : Judges Γ lifts (U.power.fn U) :=
  closed TT.local_typed Γ

theorem onSquaresTyped (Γ : Env) : Judges Γ onSquares (U.fn (.univ 1)) :=
  Mixed.iterate 1 (.typeU 0) (squareTyped _)

theorem onLinesTyped (Γ : Env) : Judges Γ onLines (U.fn (.univ 1)) :=
  Mixed.iterate 0 (.typeU 0) (liftsTyped _)

theorem liftingTyped (Γ : Env) : Judges Γ lifting (U.fn (.univ 1)) :=
  recordTyped (.inl rfl) (.typeU 0) (onSquaresTyped _) (onLinesTyped _)

theorem structureTyped (Γ : Env) : Judges Γ structureOf (U.fn (.univ 1)) :=
  recordTyped (.inr rfl) (.typeU 0) (rezkTyped _) (liftingTyped _)

theorem fieldsTyped (Γ : Env) : Judges Γ fields (U.fn (.univ 1)) :=
  recordTyped (.inr rfl) (.typeU 0) (simplicialTyped _) (structureTyped _)

end RSTT.FlatParameters.Categories
