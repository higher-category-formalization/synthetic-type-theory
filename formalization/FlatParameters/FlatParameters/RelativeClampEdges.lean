import FlatParameters.RelativeClamp

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def clipBoundary (left : Bool) :=
  clipArgs all fun a b e m _ v w _ _ n _ _ _ _ f i _ =>
    let g := clipMap a m n f i
    let y := clipped a m f i
    if left then knownL false a b m v g y else knownR false a e m w g y

theorem leftBoundaryTyped : Every .empty (clipBoundary true 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem rightBoundaryTyped : Every .empty (clipBoundary false 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem clipLBeta : Conv (clipBoundary true 0) (firstType 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  apply Conv.two _ .beta
  apply Conv.trans .beta
  repeat' first
    | exact Conv.refl _
    | exact Conv.trans (.one .beta) .fst
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .fst)
    | apply Conv.two

theorem clipRBeta : Conv (clipBoundary false 0) (secondType 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  apply Conv.two _ .beta
  apply Conv.trans .beta
  apply Conv.trans .beta
  repeat' first
    | exact Conv.refl _
    | exact Conv.trans (.one .beta) .fst
    | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .fst)
    | apply Conv.two

theorem firstReady : Every .empty (firstEdge 0) (clipBoundary true 0) :=
  firstChecked.conv leftBoundaryTyped clipLBeta.symm
theorem secondReady : Every .empty (secondEdge 0) (clipBoundary false 0) :=
  secondChecked.conv rightBoundaryTyped clipRBeta.symm

end RSTT.FlatParameters.Derivation.Relative.Shift
