import ParameterTransfer.Scheme
import ParameterTransfer.CovarianceStages
import ParameterTransfer
import Lean

open Lean RSTT.Simplicial.Split.Parameter

#print axioms Profile.Laws.criterion
#print axioms Core.Canonical.cartesian
#print axioms Core.Constructors.stable
#print axioms Core.classifiers
#print axioms Core.open55
#print axioms Core.segal55
#print axioms Assignment.at_input
#print axioms Assignment.fiber_pull
#print axioms Assignment.sections_pull
#print axioms Open.Formula.read
#print axioms Open.AtObject.predicate_eq
#print axioms Open.AtObject.restriction_eq
#print axioms Open.AtObject.forward_code
#print axioms Open.AtObject.backward_code
#print axioms Open.AtObject.toRestriction_reads
#print axioms Open.AtObject.fromRestriction_reads
#print axioms Open.AtObject.viaSource
#print axioms Open.Reader.pair
#print axioms Open.Instance.product
#print axioms Open.Instance.segal55
#print axioms Lower.left
#print axioms Lift.generic
#print axioms Covariance.first
#print axioms Covariance.second
#print axioms Covariance.left
#print axioms Pasting.Spine.elbow_read
#print axioms Pasting.HornData.asHorn
#print axioms Pasting.TriangleData.asTriangle
#print axioms Pasting.compare
#print axioms Pasting.segalSpace
#print axioms Pasting.criterion
#print axioms Pasting.rightAt
#print axioms Pasting.leftAt
#print axioms Pasting.criterionAt
#print axioms Pasting.toRestriction
#print axioms Pasting.fromRestriction

#print axioms Pasting.LocalProp.path
#print axioms Pasting.toPath
#print axioms Pasting.fromPath
#print axioms Open.AtObject.forwardPath
#print axioms Open.AtObject.backwardPath

#print axioms Strict.comparison
#print axioms Strict.condition
#print axioms Passage.reassemble
#print axioms Passage.alongSpine
#print axioms Passage.alongProjection
#print axioms Passage.Interpretation.natural
#print axioms Passage.Interpretation.seq_eval
#print axioms Passage.Interpretation.beta
#print axioms Passage.coherent
#print axioms Passage.transfer
#print axioms Passage.Source.expansion
#print axioms Passage.Source.Certificate.viaProof
#print axioms Passage.Source.Certificate.uniqueRight
#print axioms Passage.Source.Certificate.uniqueLeft
#print axioms Passage.expansion
#print axioms Passage.Certificate.viaProof
#print axioms Open.checked
#print axioms Open.forward55
#print axioms Open.backward55
#print axioms Open.transfer55
#print axioms Open.agreesForward
#print axioms Open.agreesBackward

#print axioms Passage.Source.theorem55
#print axioms Passage.Source.Uniform.atType
#print axioms Passage.Source.Uniform.viaScheme
#print axioms Passage.Source.transfer55
#print axioms Covariance.pathAt
#print axioms Covariance.atStage

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Split.Parameter).isPrefixOf (privateToUserName n) then
      acc.push n
    else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No parameter transfer declarations found"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} parameter transfer declarations."
