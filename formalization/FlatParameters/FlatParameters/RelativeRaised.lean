import FlatParameters.RelativeRise
import FlatParameters.RelativeCompareAxis

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def moved (left : Bool) := riseArgs all fun a b e m _ v w _ _ n u _ _ _ h i _ =>
  let f := rise a m n u h i
  let y := vertical a e m w h
  if left then knownL true a b m v f y else knownR true a e m w f y

theorem movedLType : Every .empty (moved true 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem movedRType : Every .empty (moved false 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem movedLBeta : Conv (moved true 0) (lowerMoveType 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  apply Conv.two _ .beta
  apply Conv.trans .beta
  apply Conv.trans .beta
  repeat' first
    | exact Conv.refl _
    | exact Conv.trans (.one .beta) .fst
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .fst)
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .snd)
    | apply Conv.two
    | apply Conv.pack
    | apply Conv.bind

theorem movedRBeta : Conv (moved false 0) (upperMoveType 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  apply Conv.two _ .beta
  apply Conv.trans .beta
  repeat' first
    | exact Conv.refl _
    | exact Conv.trans (.one .beta) .fst
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .fst)
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .snd)
    | apply Conv.two
    | apply Conv.pack
    | apply Conv.bind

def movedL := Expr.two .app (lowerMove 0) (Sorting.coordinatePath 0).read
def movedR := Expr.two .app (upperMove 0) (Sorting.coordinatePath 0).read

theorem movedLReady : Every .empty movedL (moved true 0) :=
  (lowerMoveChecked.app coordChecked).conv movedLType movedLBeta.symm
theorem movedRReady : Every .empty movedR (moved false 0) :=
  (upperMoveChecked.app coordChecked).conv movedRType movedRBeta.symm

end RSTT.FlatParameters.Derivation.Relative.Shift
