import FlatParameters.LocalLaws

/-! Locality under dependent sum for a possibly empty test. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

def finishSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (localType t a) fun _ =>
  piT (stage t a p) fun b => arr (computes t a p b) (localType t (sig a (app p)))

def finishBody := lam byPairsGoal fun splitPair => lam leftGoal fun l =>
  lam rightGoal fun r => lam (qinvType 0) fun q =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (localType t a) fun h => lam (stage t a p) fun b => lam (computes t a p b) fun w =>
    let e := sig a (app p)
    let g := inv t a p h b
    let left := app (bin (bin splitPair t a) p g) (bin (bin (bin l t a) p h) b w)
    let right := app (bin (bin r t a) p h) b
    bin (bin (bin q e (arr t e)) (con t e) g) left right

def finishInputs :=
  arr byPairsGoal (arr leftGoal (arr rightGoal (arr (qinvType 0) finishSpec)))

theorem finishChecked : Every .empty finishBody.read finishInputs.read :=
  verified (t := finishBody) (a := finishInputs) 95 (by unfold derivable; decide +kernel)

def combine := lam stepSpec fun start => lam finishSpec fun finish =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (localType t a) fun h => lam (piT a fun x => localType t (app p x)) fun k =>
    let s := bin (bin start t a) p k
    bin (bin (bin finish t a) p h) (fst s) (snd s)

def sigmaInputs := arr stepSpec (arr finishSpec (sigmaSpec 0))

theorem sigmaChecked : Every .empty combine.read sigmaInputs.read :=
  verified (t := combine) (a := sigmaInputs) 95 (by unfold derivable; decide +kernel)

def finishProof := app (bin finishBody byPairs leftProof) rightProof

theorem finishTyped : Every .empty finishProof.read (arr (qinvType 0) finishSpec).read :=
  ((finishChecked.app splitChecked).app leftTriangle).app rightTriangle

def sigmaProof := evaluate (shift 0 combine.read) (shift 0 stageProof.read)
  (.two .app (shift 0 finishProof.read) (qinvRule 0).read)

theorem sigmaTyped (Γ : Env) : Judges Γ sigmaProof (sigmaSpec 0).read := by
  have e : Judges Γ (shift 0 combine.read)
      (stepSpec.read.fn (finishSpec.read.fn (sigmaSpec 0).read)) := sigmaChecked.closed 0 Γ
  have f : Judges Γ (shift 0 finishProof.read)
      ((qinvType 0).read.fn finishSpec.read) := finishTyped.closed 0 Γ
  exact (e.applyFn (stageTyped.closed 0 Γ)).applyFn (f.applyFn (qinv Γ 0))

end RSTT.FlatParameters.Derivation.LocalFamilies
