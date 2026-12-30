import FlatParameters.LocalTriangles

/-! Compare the two triangles with their required types. Only the
indicated head reductions are needed, even at a dependent pair. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def leftGoal := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (localType t a) fun h => piT (stage t a p) fun b =>
    arr (computes t a p b) (pointwise t a p (inv t a p h b))

theorem leftTarget : Every .empty leftGoal.read (U 1).read :=
  verified (t := leftGoal) (a := U 1) 90 (by unfold derivable; decide +kernel)

theorem pairsBeta : Conv pairsSpec.read leftGoal.read := by
  refine .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) ?_))))
  refine .bind (.bind (.refl _) (.bind (.refl _) (.two .beta (.refl _)))) ?_
  refine .bind (.refl _) (.bind (.refl _) (.trans ?_ (.symm .beta)))
  refine .two (.trans .beta (.trans ?_ (.symm .beta))) (.refl _)
  refine .one (.two (.two (.two (.refl _) ?_) (.one (.two (.refl _) ?_))) ?_)
  · exact .trans .beta (.bind (.refl _) (.symm (.trans
      (.one (.trans (.two .beta (.refl _)) .beta)) .fst)))
  · exact .trans .beta (.bind (.refl _) (.symm (.trans
      (.one (.trans (.two .beta (.refl _)) .beta)) .fst)))
  · exact .trans .beta (.bind (.refl _) (.symm (.trans
      (.one (.trans (.two .beta (.refl _)) .beta)) .snd)))

def leftProof := app pairsProof moveTerm

theorem leftTriangle : Every .empty leftProof.read leftGoal.read := by
  have w : Every .empty leftProof.read pairsSpec.read := pairsChecked.app moveChecked
  exact w.conv leftTarget pairsBeta

def repackedSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p =>
    let e := sig a (app p)
    piT (arr t e) fun w => piT (fiberT e (con t e) (repack t a p w)) fun z =>
      path (app (con t e) (fst z)) w

theorem repackedTarget : Every .empty repackedSpec.read (U 1).read :=
  verified (t := repackedSpec) (a := U 1) 90 (by unfold derivable; decide +kernel)

theorem repackedBeta : Conv rightSpec.read repackedSpec.read := by
  refine .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) ?_)))
  refine .bind (.bind (.refl _) (.two (.refl _) (.bind (.refl _) ?_))) (.refl _)
  exact .trans .beta (.pack (.refl _) (.symm .beta) (.symm .beta))

def repackedProof := bin rightTerm repTerm (app endoTerm extProof)

theorem repackedChecked : Every .empty repackedProof.read repackedSpec.read := by
  have w : Every .empty repackedProof.read rightSpec.read :=
    (rightChecked.app (repChecked.conv repGoal repBeta)).app (endoChecked.app funext)
  exact w.conv repackedTarget repackedBeta

def rawRight := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (localType t a) fun h => piT (stage t a p) fun b =>
    let e := sig a (app p)
    piT (arr t e) fun w => path (app (con t e) (fst (backAt t h b w))) w

def makeRight := lam repackedSpec fun finish =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (localType t a) fun h => lam (stage t a p) fun b =>
    let e := sig a (app p)
    lam (arr t e) fun w => bin (app (bin finish t a) p) w (backAt t h b w)

theorem makeChecked : Every .empty makeRight.read (arr repackedSpec rawRight).read :=
  verified (t := makeRight) (a := arr repackedSpec rawRight) 90 (by unfold derivable; decide +kernel)

def rightGoal := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (localType t a) fun h => piT (stage t a p) fun b =>
    let e := sig a (app p)
    triangles (arr t e) (con t e) (inv t a p h b)

theorem rightTarget : Every .empty rightGoal.read (U 1).read :=
  verified (t := rightGoal) (a := U 1) 90 (by unfold derivable; decide +kernel)

theorem rightBeta : Conv rawRight.read rightGoal.read := by
  refine .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) ?_))))
  exact .bind (.refl _) (.two (.two (.refl _) (.symm .beta)) (.refl _))

def rightProof := app makeRight repackedProof

theorem rightTriangle : Every .empty rightProof.read rightGoal.read := by
  have w : Every .empty rightProof.read rawRight.read := makeChecked.app repackedChecked
  exact w.conv rightTarget rightBeta

end RSTT.FlatParameters.Derivation.LocalFamilies
