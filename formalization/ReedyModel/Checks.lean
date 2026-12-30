import ReedyModel.Transfer
import ReedyModel

open Lean RSTT.Simplicial.Transfer.Reedy

#print axioms model
#print axioms comparisons
#print axioms leibniz_fibration
#print axioms leibniz_trivial
#print axioms leibniz_trivial_weight
#print axioms leibniz_fibrant
#print axioms homotopy_iff
#print axioms homotopy_left
#print axioms eliminate_path
#print axioms endpoints_trivial
#print axioms contract_trivial
#print axioms contraction_iff
#print axioms reedy_contraction

#print axioms compatible
#print axioms bisimplicialSlicePullback_isLeftAdjoint
#print axioms RSTT.Simplicial.Split.dependent_fib
#print axioms RSTT.Simplicial.Split.dependent_triv

#print axioms RSTT.Simplicial.Split.split
#print axioms RSTT.Simplicial.Split.choose_paths
#print axioms RSTT.Simplicial.Split.Valid.solution
#print axioms RSTT.Simplicial.Split.basedJ
#print axioms RSTT.Simplicial.Split.Paths.congruent
#print axioms RSTT.Simplicial.Split.Paths.curried_beta
#print axioms RSTT.Simplicial.Split.Paths.curried_pull
#print axioms RSTT.Simplicial.Split.TypeOver.extension_pull
#print axioms RSTT.Simplicial.Split.Paths.external_internal
#print axioms RSTT.Simplicial.Split.Paths.internal_external
#print axioms RSTT.Simplicial.Split.Paths.contraction_iff
#print axioms RSTT.Simplicial.Split.local_trivial
#print axioms RSTT.Simplicial.Split.universal_contraction
#print axioms RSTT.Simplicial.Split.axiom46
#print axioms RSTT.Simplicial.Split.axiom46_pull

#print axioms RSTT.Simplicial.Split.Fibers.pack_unpack
#print axioms RSTT.Simplicial.Split.Fibers.unpack_pack
#print axioms RSTT.Simplicial.Split.Fibers.factor
#print axioms RSTT.Simplicial.Split.pi_trivial
#print axioms RSTT.Simplicial.Split.sum_trivial
#print axioms RSTT.Simplicial.Split.contr_trivial
#print axioms RSTT.Simplicial.Split.Fibers.equiv_iff
#print axioms RSTT.Simplicial.Split.Fibers.witnesses
#print axioms RSTT.Simplicial.Split.Restriction.restrict_pull
#print axioms RSTT.Simplicial.Split.Restriction.open_test
#print axioms RSTT.Simplicial.Split.Restriction.transfer55

#print axioms RSTT.Simplicial.Split.Geometry.open55
#print axioms RSTT.Simplicial.Split.Geometry.segal55

#print axioms RSTT.Simplicial.Split.Geometry.Reader.Action.covers
#print axioms RSTT.Simplicial.Split.Geometry.Layout.conversion

#print axioms RSTT.Simplicial.Split.Parameter.Core.Constructors.stable
#print axioms RSTT.Simplicial.Split.Parameter.Core.classifiers
#print axioms RSTT.Simplicial.Split.Parameter.Core.segal55
#print axioms RSTT.Simplicial.Split.Parameter.Assignment.sections_pull
#print axioms RSTT.Simplicial.Split.Parameter.Covariance.left

#print axioms RSTT.Simplicial.Split.Parameter.Pasting.segalSpace
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.criterion
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.criterionAt
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.toRestriction
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.fromRestriction

#print axioms RSTT.Simplicial.Split.Geometry.Named.unique
#print axioms RSTT.Simplicial.Split.Geometry.Named.substitute
#print axioms RSTT.Simplicial.Split.Geometry.Graph.factor
#print axioms RSTT.Simplicial.Split.Geometry.Graph.coherent
#print axioms RSTT.Simplicial.Split.Geometry.Graph.extEq
#print axioms RSTT.Simplicial.Split.Geometry.Graph.boundaryEq
#print axioms RSTT.Simplicial.Split.Geometry.Graph.jBeta
#print axioms RSTT.Simplicial.Split.Geometry.Graph.jEq
#print axioms RSTT.Simplicial.Split.Geometry.Graph.equations
#print axioms RSTT.Simplicial.Split.Geometry.Graph.realization
#print axioms RSTT.Simplicial.Split.Geometry.Graph.recover
#print axioms RSTT.Simplicial.Split.Geometry.Graph.matchBoth
#print axioms RSTT.Simplicial.Split.Geometry.Graph.segal55

#print axioms RSTT.Simplicial.Split.Geometry.Hull.closed
#print axioms RSTT.Simplicial.Split.Geometry.Consistent.convert
#print axioms RSTT.Simplicial.Split.Geometry.Consistent.paste
#print axioms RSTT.Simplicial.Split.Geometry.Consistent.total
#print axioms RSTT.Simplicial.Split.Geometry.Saturated.criterion
#print axioms RSTT.Simplicial.Split.Geometry.Saturated.recover
#print axioms RSTT.Simplicial.Split.Geometry.Named.stable
#print axioms RSTT.Simplicial.Split.chosenPaths_valid
#print axioms RSTT.Simplicial.Split.chosenPaths_injective
#print axioms RSTT.Simplicial.Split.Geometry.Layout.monic
#print axioms RSTT.Simplicial.Split.Geometry.Core.sections
#print axioms RSTT.Simplicial.Split.Geometry.Core.unique
#print axioms RSTT.Simplicial.Split.Geometry.Core.equations
#print axioms RSTT.Simplicial.Split.Geometry.Core.realization
#print axioms RSTT.Simplicial.Split.Geometry.Core.recover
#print axioms RSTT.Simplicial.Split.Geometry.Core.sound
#print axioms RSTT.Simplicial.Split.Geometry.Core.substType
#print axioms RSTT.Simplicial.Split.Geometry.Core.substTerm
#print axioms RSTT.Simplicial.Split.Geometry.Core.represented
#print axioms RSTT.Simplicial.Split.Geometry.Core.keepsPaths
#print axioms RSTT.Simplicial.Split.Geometry.Core.typeEq
#print axioms RSTT.Simplicial.Split.Geometry.Core.termEq

#print axioms RSTT.Simplicial.Split.Parameter.Pasting.LocalProp.path
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.toPath
#print axioms RSTT.Simplicial.Split.Parameter.Pasting.fromPath

#print axioms RSTT.Simplicial.Split.Geometry.Core.matchBoth
#print axioms RSTT.Simplicial.Split.Geometry.Core.criterion

#print axioms RSTT.Simplicial.Split.Parameter.Strict.comparison
#print axioms RSTT.Simplicial.Split.Parameter.Strict.condition
#print axioms RSTT.Simplicial.Split.Parameter.Passage.reassemble
#print axioms RSTT.Simplicial.Split.Parameter.Passage.alongSpine
#print axioms RSTT.Simplicial.Split.Parameter.Passage.alongProjection
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Interpretation.natural
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Interpretation.seq_eval
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Interpretation.beta
#print axioms RSTT.Simplicial.Split.Parameter.Passage.coherent
#print axioms RSTT.Simplicial.Split.Parameter.Passage.transfer
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.expansion
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.Certificate.viaProof
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.Certificate.uniqueRight
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.Certificate.uniqueLeft
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.theorem55
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.Uniform.atType
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.Uniform.viaScheme
#print axioms RSTT.Simplicial.Split.Parameter.Passage.Source.transfer55
#print axioms RSTT.Simplicial.Split.Parameter.Covariance.pathAt
#print axioms RSTT.Simplicial.Split.Parameter.Covariance.atStage

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Split).isPrefixOf u || (`RSTT.Simplicial.Transfer.Reedy).isPrefixOf u then
      acc.push n
    else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} Reedy declarations."
