import FlatParameters.DiagonalCutEvaluation
import FlatParameters.MatchingSquare
import FlatParameters.MatchingPoint

/-! Compare the dependent diagonal test with the restriction to the equality face. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Matching (squareType identicalType iffT)
open RelativeGluing (orth slice)

def test (d : Frame) (h p : Form) := orth d.i d.source (Horn.thin d.i d.m h) p
def byFace (d : Frame) := orthogonal d.source (predicate d)
def compareType := params all fun d h => all (arr d.source (U 0)) fun p =>
  iffT (byFace d p) (test d h p)

def compareTerm := lam squareType fun sq => lam identicalType fun inv => lam evalType fun see =>
  params lam fun d h => lam (arr d.source (U 0)) fun p =>
    let x := flatAt d.source p
    let j := Horn.thin d.i d.m h
    let g := lam x (slice d.i j)
    let r := restr d.source (predicate d) p
    let k := six sq x x (marked d p) (rows d h p) (lam x id) (evalDiag d h p)
    let l := lam x fun f => refl (app g f)
    five k r g (app inv x) (app (alongFrame see d h) p) l
def compareArgs := arr squareType (arr identicalType (arr evalType compareType))
theorem compareChecked : Every .empty (compareTerm 0) (compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def compareOp := Expr.two .app (evaluate (compareTerm 0) Matching.squareOp Matching.idOp) evalOp
theorem compareTyped (Γ : Env) : Judges Γ compareOp (compareType 0) := by
  have k : Judges Γ (compareTerm 0) (compareArgs 0) := compareChecked.closed 0 Γ
  exact ((k.app (Matching.squareTyped Γ)).app (Matching.idTyped Γ)).app (evalTyped Γ)

end RSTT.FlatParameters.Derivation.DiagonalCut
