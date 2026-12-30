import FlatParameters.DiagonalCutBounds
import FlatParameters.DiagonalCutComparison

/-! Transport the dependent diagonal criterion through the first-coordinate zero cut. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open GluingHorn (symmetric)
open GluingHorn.LocalCut (endpoints)
def clipped (d : Frame) (k p : Form) :=
  lam d.source fun z => arr (eq (app k (fst z)) d.b) (app p z)
def result := params all fun d h => arr (symmetric d.i d.m) (arr (endpoints d.i d.e d.m)
  (all (arr d.i d.i) fun k => all (arr d.source (U 0)) fun p =>
    arr (simpleOn d.source d.i d.m p) (arr (test d h p) (test d h (clipped d k p)))))
def assemble := lam denseFace fun cut => lam compareType fun e =>
  params lam fun d h => lam (symmetric d.i d.m) fun c => lam (endpoints d.i d.e d.m) fun u =>
  lam (arr d.i d.i) fun k => lam (arr d.source (U 0)) fun p =>
  lam (simpleOn d.source d.i d.m p) fun s => lam (test d h p) fun t =>
    let b := alongFrame e d h
    let y := app (snd (app b p)) t
    let z := six (applyFrame cut d) c u k p s y
    app (fst (app b (adapted d k p))) z
def args := arr denseFace (arr compareType result)
theorem assembled : Every .empty (assemble 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def proof := evaluate (assemble 0) denseOp compareOp
theorem proofTyped (Γ : Env) : Judges Γ proof (result 0) := by
  have k : Judges Γ (assemble 0) (args 0) := assembled.closed 0 Γ
  exact (k.app (denseTyped Γ)).app (compareTyped Γ)

end RSTT.FlatParameters.Derivation.DiagonalCut
