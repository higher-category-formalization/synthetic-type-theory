import RezkComparison
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open RSTT.Simplicial.Transfer.Reedy

#print axioms Weight.iff_extension
#print axioms Weight.lift_iff
#print axioms a24
#print axioms a25
#print axioms Groupoidal.theorem1010
#print axioms Internal.rezkForm
#print axioms Internal.common
#print axioms Internal.Common.witness
#print axioms Internal.theorem102
#print axioms Internal.theorem103
#print axioms Internal.theorem104
#print axioms Internal.theorem107
#print axioms Internal.theorem108Edge
#print axioms Internal.theorem108
#print axioms Internal.theorem1011
#print axioms Internal.theorem1011Rezk
#print axioms Internal.Represented.result
#print axioms Internal.Represented.identify
#print axioms Internal.theorem109
#print axioms Internal.Shapes.theorem103
#print axioms Internal.Shapes.theorem104
#print axioms Internal.Shapes.theorem109
#print axioms Internal.idtoisoEquiv
#print axioms Internal.basedOfIdtoiso
#print axioms Internal.forward
#print axioms Internal.backward

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`RezkComparison).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No declarations selected"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in RezkComparison."

/- Traverse proof terms and definitions up to the interface of each imported library. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``a25, [``native_a21, ``finite_source, ``a24, ``Ambient.weight, ``Ambient.cotensor,
      ``corner_test, ``Weight.lift_iff, ``Weight.liftEdge, ``Weight.liftDiagram,
      ``Weight.extendEdge, ``Weight.iff_extension, ``Weight.biInvertible,
      ``hasLift_firstOuterHorn_of_invStruct, ``hasLift_lastOuterHorn_of_invStruct,
      ``quasicategoryIsofibrations_leibnizCotensor]),
    (``Groupoidal.theorem1010, [``Groupoidal.rowKan, ``Groupoidal.leftHorns, ``LeftHorns.left,
      ``initial_tests, ``Groupoidal.columnKan, ``Groupoidal.columnSimplex, ``Groupoidal.edgeTest,
      ``Groupoidal.edgeAmbient, ``Groupoidal.cancel, ``finite_source,
      ``kanComplex_iff_quasicategory_and_isGroupoid, ``leftFibrations_terminal_iff_kanComplex]),
    (``Internal.forward, [``Internal.completeOfDiscrete, ``Internal.generic,
      ``Internal.theorem102, ``Internal.common, ``Internal.agree,
      ``Internal.Common.preInverse, ``Internal.Common.postInverse, ``Triples.contract,
      ``RSTT.Simplicial.Segal.discreteSegal, ``RSTT.Ordinary.Contractible.extendPair]),
    (``Internal.backward, [``Internal.discrete, ``Triples.retract, ``Triples.restoreBeta,
      ``RSTT.Simplicial.Segal.discreteOfLocal]),
    (``Internal.theorem103, [``Internal.Common.atArgument, ``Internal.common,
      ``Internal.assembleBeta, ``Internal.componentExt, ``Internal.theorem102,
      ``RSTT.Simplicial.Segal.theorem63, ``RSTT.Simplicial.Segal.theorem65]),
    (``Internal.theorem104, [``Internal.giveIso, ``Internal.takeIso, ``Internal.pointForward,
      ``Internal.pointBackward, ``Internal.compDetect, ``Internal.matchSub, ``Internal.isoPath,
      ``RSTT.Simplicial.Segal.Functions.inverse]),
    (``Internal.theorem107, [``Internal.transportLawForm, ``Internal.transportRefl,
      ``Internal.pathArrowBeta, ``Internal.idtoisoBeta, ``RSTT.Ordinary.Witness.inductPath,
      ``RSTT.Simplicial.Segal.Covariant.unit, ``RSTT.Ordinary.Derivation.transportBeta]),
    (``Internal.theorem108, [``Internal.theorem108Edge, ``Internal.pathNaturalityForm,
      ``Internal.pathNaturalityRefl, ``RSTT.Ordinary.Witness.inductPath,
      ``RSTT.Ordinary.Derivation.apBeta, ``RSTT.Simplicial.Segal.mapIdentity,
      ``Internal.mapIsoBeta, ``Internal.Common.map, ``Internal.theorem102,
      ``RSTT.Ordinary.Total.pairPath]),
    (``Internal.Represented.result, [``Internal.Represented.evident,
      ``Internal.Represented.invert, ``Internal.theorem1011, ``Internal.Represented.atPair,
      ``Internal.Represented.cancel, ``RSTT.Simplicial.Segal.Yoneda.precompose,
      ``RSTT.Simplicial.Segal.Yoneda.evalBeta, ``RSTT.Simplicial.Segal.associativity,
      ``Internal.Common.witness]),
    (``Internal.Represented.identify, [``Internal.theorem1011Rezk, ``Internal.theorem1011,
      ``Internal.idtoisoEquiv, ``RSTT.Ordinary.Witness.preimage]),
    (``Internal.theorem109, [``Internal.arrowBasedContr, ``Internal.presentBased,
      ``Internal.collectBased, ``Internal.detectBased, ``Internal.bodyRetract, ``Internal.applyComplete,
      ``Internal.presentIso, ``Internal.collectIso, ``RSTT.Simplicial.Segal.segalArrow]),
    (``Internal.Shapes.theorem103, [``Internal.Shapes.atArgument, ``Internal.common,
      ``Internal.Shapes.assembleBeta, ``Internal.Shapes.componentExt, ``Internal.theorem102,
      ``RSTT.Simplicial.Segal.theorem63Shape, ``RSTT.Simplicial.Segal.theorem65Shape]),
    (``Internal.Shapes.theorem104, [``Internal.Shapes.giveIso, ``Internal.Shapes.takeIso,
      ``Internal.Shapes.pointForward, ``Internal.Shapes.pointBackward, ``Internal.Shapes.compDetect,
      ``Internal.Shapes.matchSub, ``Internal.isoPath, ``Internal.Shapes.ext]),
    (``Internal.Shapes.theorem109, [``Internal.Shapes.diagramBasedContr, ``Internal.Shapes.presentBased,
      ``Internal.Shapes.collectBased, ``Internal.Shapes.detectBased, ``Internal.bodyRetract,
      ``Internal.applyComplete, ``Internal.Shapes.presentIso, ``Internal.Shapes.collectIso,
      ``RSTT.Simplicial.Segal.segalShape]),
    (``Internal.idtoisoEquiv, [``RSTT.Ordinary.Total.pathMapEquiv]),
    (``Internal.basedOfIdtoiso, [``RSTT.Ordinary.Total.basedContr])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT.RezkComparison).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
