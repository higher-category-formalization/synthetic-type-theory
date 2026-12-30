import ModalFin
import FinTransfer
import ClassifyingDiagram
import RezkExamples
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT RSTT.Simplicial RSTT.Simplicial.Split

#print axioms RezkExamples.comparison
#print axioms RezkExamples.theorem1010
#print axioms RezkExamples.atParameter
#print axioms RezkExamples.ordinary
#print axioms RezkExamples.skeleton
#print axioms RezkExamples.allPointed
#print axioms RezkExamples.spaces
#print axioms RezkExamples.discrete
#print axioms RezkExamples.group
#print axioms RezkExamples.allArrows
#print axioms RezkExamples.groupoid
#print axioms RezkExamples.skeletalDistinction
#print axioms RezkExamples.fullDistinction
#print axioms RezkExamples.Witness.final_pass
#print axioms RezkExamples.Witness.along
#print axioms RezkExamples.Witness.noBack
#print axioms RezkExamples.Witness.reverse
#print axioms RezkExamples.Witness.noLifts
#print axioms RezkExamples.Witness.notGroup
#print axioms RezkExamples.Witness.notKan
#print axioms RezkExamples.spacesDistinction

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`ModalFin, `FinTransfer, `ClassifyingDiagram, `FiniteApplications, `RezkExamples]
  for r in roots do
    unless env.header.moduleNames.contains r do throwError "Missing module {r}"
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No declarations selected"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in RezkExamples."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RezkExamples.theorem1010,
      [``Classified.transfer, ``External.Native.presented, ``External.Real.forward,
       ``RezkComparison.Internal.backward]),
    (``RezkExamples.comparison,
      [``Classified.rezk_iff,
       ``External.Native.presented]),
    (``RezkExamples.spaces,
      [``Classified.rezk_iff,
       ``Classified.completeness,
       ``DirectedUniverse.Completeness.css]),
    (``RezkExamples.atParameter,
      [``RezkExamples.ofCSS,
       ``RezkExamples.comparison]),
    (``RezkExamples.skeleton,
      [``RezkExamples.ordinary,
       ``ClassifyingDiagram.complete,
       ``Classified.rezk_iff,
       ``External.Native.presented]),
    (``RezkExamples.allPointed,
      [``RezkExamples.ordinary,
       ``ClassifyingDiagram.complete,
       ``Classified.rezk_iff,
       ``External.Native.presented]),
    (``RezkExamples.discrete,
      [``Classified.discrete_iff,
       ``ClassifyingDiagram.FiniteApplication.criterion]),
    (``RezkExamples.group,
      [``Classified.group_iff,
       ``Classified.forward,
       ``Classified.backward,
       ``ClassifyingDiagram.FiniteApplication.criterion]),
    (``RezkExamples.allArrows,
      [``RezkExamples.inverses,
       ``Classified.all_arrows,
       ``Classified.edge_group,
       ``Classified.transfer,
       ``RezkExamples.ordinaryCSS]),
    (``RezkExamples.skeletalDistinction,
      [``ClassifyingDiagram.FiniteApplication.notGroupoid,
       ``RezkExamples.distinction,
       ``RezkExamples.allArrows,
       ``RezkExamples.discrete]),
    (``RezkExamples.fullDistinction,
      [``ClassifyingDiagram.FiniteApplication.allPointed,
       ``RezkExamples.distinction]),
    (``RezkExamples.Witness.reverse,
      [``Parameter.Pasting.Finite.Data.src_l12,
       ``Parameter.Pasting.Finite.Data.tgt_l12,
       ``Parameter.Pasting.Finite.edge_at]),
    (``RezkExamples.Witness.notGroup,
      [``RezkExamples.Witness.reverse,
       ``RezkExamples.Witness.noBack,
       ``RezkExamples.Witness.along,
       ``RezkExamples.Witness.final_pass,
       ``DirectedUniverse.Action.value,
       ``Classified.edge_group]),
    (``RezkExamples.Witness.notKan,
      [``RezkExamples.Witness.notGroup,
       ``Classified.forward,
       ``RezkComparison.Groupoidal.discrete]),
    (``RezkExamples.spacesDistinction,
      [``RezkExamples.spaces,
       ``Classified.forward,
       ``Classified.discrete_iff,
       ``RezkExamples.Witness.notGroup,
       ``RezkExamples.inverses])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
