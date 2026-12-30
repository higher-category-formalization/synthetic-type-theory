import FlatParameters.RelativeAxis

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem prepareLBeta : Conv (prepareRaw true 0) (prepareType true 0) := by
  iterate 14 apply Conv.bind (Conv.refl _)
  apply Conv.bind
  · apply Conv.trans _ Conv.beta.symm
    apply Conv.two Conv.beta
    apply Conv.symm
    apply Conv.trans .beta
    apply Conv.two (Conv.refl _)
    apply Conv.trans (.one (.one .beta))
    apply Conv.trans (.one .snd)
    exact .fst
  · apply Conv.bind _ (Conv.refl _)
    apply Conv.bind (Conv.refl _)
    apply Conv.trans _ Conv.beta.symm
    apply Conv.two Conv.beta
    apply Conv.symm
    apply Conv.trans .beta
    apply Conv.two (Conv.refl _)
    apply Conv.trans (.one (.one .beta))
    apply Conv.trans (.one .snd)
    exact .fst

theorem prepareRBeta : Conv (prepareRaw false 0) (prepareType false 0) := by
  iterate 14 apply Conv.bind (Conv.refl _)
  apply Conv.bind
  · apply Conv.trans _ Conv.beta.symm
    apply Conv.two Conv.beta
    apply Conv.symm
    apply Conv.trans .beta
    apply Conv.two (Conv.refl _)
    apply Conv.trans (.one .beta)
    exact .fst
  · apply Conv.bind _ (Conv.refl _)
    apply Conv.bind (Conv.refl _)
    apply Conv.trans _ Conv.beta.symm
    apply Conv.two Conv.beta
    apply Conv.symm
    apply Conv.trans .beta
    apply Conv.two (Conv.refl _)
    apply Conv.trans (.one .beta)
    exact .fst

theorem prepareLType : Every .empty (prepareType true 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem prepareRType : Every .empty (prepareType false 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

def preparedL := app (prepare true) normalized
def preparedR := app (prepare false) normalized

theorem preparedLReady : Every .empty (preparedL 0) (prepareType true 0) :=
  (prepareLeftChecked.app normalizedReady).conv prepareLType prepareLBeta

theorem preparedRReady : Every .empty (preparedR 0) (prepareType false 0) :=
  (prepareRightChecked.app normalizedReady).conv prepareRType prepareRBeta

end RSTT.FlatParameters.Derivation.Relative.Shift
