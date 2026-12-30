import FlatParameters.LocalSeed

/-! Extend points over constant first components to arbitrary ones by
path induction. The agreement at reflexivity is judgmental. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

def step := lam seedSpec fun prepare =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    let start := bin (bin prepare t a) p k
    let c := con t a
    let spec := lam (arr t a) fun f => piT (over t p f) (solution t a p f)
    let m := lam (arr t a) fun f => lam (fiberT a c f) fun z =>
      transport 0 (arr t a) spec (app c (fst z)) (app (fst start) (fst z)) f (snd z)
    pair (sig (stage t a p) (computes t a p)) m (snd start)

theorem stepChecked : Every .empty step.read (arr seedSpec stepSpec).read :=
  verified (t := step) (a := arr seedSpec stepSpec) 90 (by unfold derivable; decide +kernel)

def stageProof := app step seedProof
theorem stageTyped : Every .empty stageProof.read stepSpec.read :=
  stepChecked.app seedChecked

end RSTT.FlatParameters.Derivation.LocalFamilies
