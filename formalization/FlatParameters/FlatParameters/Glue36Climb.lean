import FlatParameters.Glue36Lines

/-! Transport from height zero along the meet with the given coordinate. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open MarkedRows.Variables (valid checkOpen)
namespace Origin
def descent :=
  ([moves i b e line 8,arr i (U 0) 7,Horn.upperBound i e j 6,Horn.lowerBound i b j 5,
    Relative.Lattice.comm i j 4,Relative.Lattice.op i 3,i 2,i 1,U 0 0] : List Expr).foldr
    (fun y u => Scope.bind u y) Scope.empty
theorem climbReady : Every descent.env (rise i b e j c l r line v 9)
    (all i (fun z => arr (app line b) (app line z)) 9) :=
  checkOpen (σ:=descent) (by unfold valid; decide +kernel)
end Origin

namespace Open
open Transpose (add)
def feedMeet := add (add (add (add (add (add basics (.basic .meet)) (.basic .meetComm))
  (.basic .botLe)) (.basic .leTop)) (curve 4)) (maps 4)

variable (Γ : Env) (n : Nat)
theorem climbTyped : Judges (point Γ n) (climb x a w u 4)
    (all I (fun j => arr lower (app curve j)) 4) := by
  let Δ := point Γ n
  have h : SubOK Origin.descent.env Δ feedMeet := by
    unfold Origin.descent feedMeet basics
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact movesReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact curveReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .leTop)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .botLe)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .meetComm)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .meet)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    intro i t ρ e
    cases e.1
  exact MarkedRows.fromOpen (σ:=Origin.descent) h Origin.climbReady

end Open

end RSTT.FlatParameters.Derivation.Glue36
