import SegalPilot
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.rows
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.component
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.inverse
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.represented
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.fixed
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.dependentInverse
#print axioms RSTT.Simplicial.Segal.Yoneda.Direct.atArrow

#print axioms RSTT.Simplicial.Segal.contravarianceForm
#print axioms RSTT.Simplicial.Segal.backAt
#print axioms RSTT.Simplicial.Segal.discreteMaps

#print axioms RSTT.Simplicial.Segal.Yoneda.Target.evaluationSquare
#print axioms RSTT.Simplicial.Segal.Yoneda.Target.yonedaSquare
#print axioms RSTT.Simplicial.Segal.Yoneda.evaluationAt
#print axioms RSTT.Simplicial.Segal.Yoneda.dependentInverse
#print axioms RSTT.Simplicial.Segal.Yoneda.theorem95
#print axioms RSTT.Simplicial.Segal.Yoneda.dependentYonEquiv
#print axioms RSTT.Simplicial.Segal.Yoneda.lemma98
#print axioms RSTT.Simplicial.Segal.Connection.edge
#print axioms RSTT.Simplicial.Segal.Connection.rowBeta
#print axioms RSTT.Simplicial.Segal.Yoneda.connectionFormula
#print axioms RSTT.Simplicial.Segal.Yoneda.represented
#print axioms RSTT.Simplicial.Segal.Yoneda.universalYon

#print axioms RSTT.Ordinary.Inverse.equiv
#print axioms RSTT.Simplicial.Segal.Functions.ext
#print axioms RSTT.Simplicial.Segal.InitialObject.theorem97
#print axioms RSTT.Simplicial.Segal.InitialFiber.toHom
#print axioms RSTT.Simplicial.Segal.InitialFiber.toFiber
#print axioms RSTT.Simplicial.Segal.Yoneda.theorem91
#print axioms RSTT.Simplicial.Segal.Yoneda.evaluationEquiv
#print axioms RSTT.Simplicial.Segal.Yoneda.yonEquiv
#print axioms RSTT.Simplicial.Segal.Yoneda.embedding
#print axioms RSTT.Simplicial.Segal.Yoneda.precompose

#print axioms RSTT.Simplicial.Segal.DependentTriangle.overTriangle
#print axioms RSTT.Simplicial.Segal.DependentTriangle.segal
#print axioms RSTT.Simplicial.Segal.DependentTriangle.Span.pairContr
#print axioms RSTT.Simplicial.Segal.DependentTriangle.Span.compose
#print axioms RSTT.Simplicial.Segal.DependentTriangle.transportTriangle
#print axioms RSTT.Simplicial.Segal.DependentTriangle.transportComposition

#print axioms RSTT.Simplicial.Segal.Representable.covariant
#print axioms RSTT.Simplicial.Segal.Representable.fromOver
#print axioms RSTT.Simplicial.Segal.Representable.toSegal
#print axioms RSTT.Simplicial.Segal.Representable.discreteHom
#print axioms RSTT.Simplicial.Segal.Representable.transport
#print axioms RSTT.Simplicial.Segal.Representable.atIdentity

#print axioms RSTT.Simplicial.Segal.Covariant.act
#print axioms RSTT.Simplicial.Segal.Covariant.trans
#print axioms RSTT.Simplicial.Segal.Covariant.encodeEquiv
#print axioms RSTT.Simplicial.Segal.Covariant.classifyEquiv
#print axioms RSTT.Simplicial.Segal.Covariant.unit
#print axioms RSTT.Simplicial.Segal.Covariant.sectionPath
#print axioms RSTT.Simplicial.Segal.Covariant.natural
#print axioms RSTT.Simplicial.Segal.discretePaths

#print axioms RSTT.Simplicial.Segal.StartSquare.forward
#print axioms RSTT.Simplicial.Segal.StartSquare.backward
#print axioms RSTT.Simplicial.Segal.StartSquare.pullbackAt
#print axioms RSTT.Simplicial.Segal.StartSquare.homotopyFiber
#print axioms RSTT.Simplicial.Segal.StartSquare.computes

#print axioms RSTT.Simplicial.Segal.covarianceForm
#print axioms RSTT.Simplicial.Segal.Covariant.pull
#print axioms RSTT.Simplicial.Segal.Covariant.total
#print axioms RSTT.Simplicial.Segal.covariantOfTotal
#print axioms RSTT.Simplicial.Segal.Covariant.fiberDiscrete

#print axioms RSTT.Ordinary.Total.basedContr
#print axioms RSTT.Simplicial.Segal.Along.iso
#print axioms RSTT.Simplicial.Segal.idtoarrBeta
#print axioms RSTT.Simplicial.Segal.outContr
#print axioms RSTT.Simplicial.Segal.discreteOfLocal
#print axioms RSTT.Simplicial.Segal.discretePi
#print axioms RSTT.Simplicial.Segal.discreteShape
#print axioms RSTT.Simplicial.Segal.Corner.retract
#print axioms RSTT.Simplicial.Segal.discreteSegal

#print axioms RSTT.Ordinary.Relative.Consequences.funext
#print axioms RSTT.Ordinary.Truncation.pull
#print axioms RSTT.Ordinary.Relative.truncationRule
#print axioms RSTT.Ordinary.Projection.retract
#print axioms RSTT.Ordinary.Projection.equivalence
#print axioms RSTT.Ordinary.Projection.strictEquiv
#print axioms RSTT.Simplicial.Segal.fillingEquiv
#print axioms RSTT.Simplicial.Segal.fillerIso
#print axioms RSTT.Simplicial.Segal.Side.recover
#print axioms RSTT.Simplicial.Segal.theorem55
#print axioms RSTT.Simplicial.Segal.leftUnit
#print axioms RSTT.Simplicial.Segal.rightUnit
#print axioms RSTT.Ordinary.Derivation.concatLeft
#print axioms RSTT.Ordinary.Derivation.apCongr
#print axioms RSTT.Simplicial.Segal.Composition.horizontalTyped
#print axioms RSTT.Simplicial.Segal.Composition.horizontalBeta
#print axioms RSTT.Simplicial.Segal.Composition.whiskerLeft
#print axioms RSTT.Simplicial.Segal.Composition.whiskerRight
#print axioms RSTT.Simplicial.Segal.Composition.interchange
#print axioms RSTT.Simplicial.Segal.TwoCell.pieces
#print axioms RSTT.Simplicial.Segal.TwoCell.sweepEdge
#print axioms RSTT.Simplicial.Segal.Triple.tetraTyped
#print axioms RSTT.Simplicial.Segal.Triple.tetraBeta
#print axioms RSTT.Simplicial.Segal.Triple.face0
#print axioms RSTT.Simplicial.Segal.Triple.face1
#print axioms RSTT.Simplicial.Segal.Triple.face2
#print axioms RSTT.Simplicial.Segal.Triple.face3
#print axioms RSTT.Simplicial.Segal.Triple.associate
#print axioms RSTT.Simplicial.Segal.associativity
#print axioms RSTT.Ordinary.ShapeExchange.iso
#print axioms RSTT.Simplicial.Segal.segalPi
#print axioms RSTT.Simplicial.Segal.segalShapeAt
#print axioms RSTT.Simplicial.Segal.theorem56Pi
#print axioms RSTT.Simplicial.Segal.theorem56Shape
#print axioms RSTT.Simplicial.Segal.triangleMapBeta
#print axioms RSTT.Simplicial.Segal.theorem510
#print axioms RSTT.Simplicial.Segal.theorem512
#print axioms RSTT.Simplicial.Segal.readCell
#print axioms RSTT.Simplicial.Segal.rule56Pi
#print axioms RSTT.Simplicial.Segal.rule56Shape
#print axioms RSTT.Ordinary.Derivation.cancelBack
#print axioms RSTT.Simplicial.Segal.Shell.hornSame
#print axioms RSTT.Simplicial.Segal.Shell.fullPatch
#print axioms RSTT.Simplicial.Segal.Triple.strictTetra
#print axioms RSTT.Simplicial.Segal.Shell.moveLower
#print axioms RSTT.Simplicial.Segal.Spine.Typed.reduceR
#print axioms RSTT.Simplicial.Segal.Spine.Typed.routeBase
#print axioms RSTT.Simplicial.Segal.Triple.cancel
#print axioms RSTT.Simplicial.Segal.Coherence.theorem516
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.horn
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.recursiveHorn
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.slices
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.productAt
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.productRule
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.pushoutLeft
#print axioms RSTT.Simplicial.Segal.InnerAnodyne.pushoutRight

open RSTT.Simplicial.Segal.Split
#print axioms pasting
#print axioms Output.agree
#print axioms rim
#print axioms diagonal
#print axioms boundaryBody
#print axioms equation
#print axioms retract
#print axioms omit1
#print axioms omit2
#print axioms RSTT.Ordinary.ComposeFiber.composeEquiv
#print axioms RSTT.Ordinary.Classify.beta
#print axioms RSTT.Simplicial.Segal.Shell.fourthIso
#print axioms RSTT.Simplicial.Segal.Coherence.theorem522
#print axioms RSTT.Ordinary.JudgmentalIso.isEquiv
#print axioms RSTT.Simplicial.Segal.onHom
#print axioms RSTT.Simplicial.Segal.onHomAt
#print axioms RSTT.Simplicial.Segal.onTrianglesBeta
#print axioms RSTT.Simplicial.Segal.onTriangles
#print axioms RSTT.Simplicial.Segal.mapIdentity
#print axioms RSTT.Simplicial.Segal.mapTriangle
#print axioms RSTT.Simplicial.Segal.theorem61
#print axioms RSTT.Simplicial.Segal.theorem63
#print axioms RSTT.Simplicial.Segal.theorem63Shape
#print axioms RSTT.Simplicial.Segal.componentsEquiv
#print axioms RSTT.Simplicial.Segal.shapeComponentsEquiv
#print axioms RSTT.Simplicial.Segal.Components.beta
#print axioms RSTT.Simplicial.Segal.ShapeComponents.beta
#print axioms RSTT.Simplicial.Segal.theorem65
#print axioms RSTT.Simplicial.Segal.theorem65Shape
#print axioms RSTT.Simplicial.Segal.componentIdentity
#print axioms RSTT.Simplicial.Segal.shapeComponentIdentity
#print axioms RSTT.Simplicial.Segal.segalArrow
#print axioms RSTT.Simplicial.Segal.segalDiagram
#print axioms RSTT.Simplicial.Segal.theorem66
#print axioms RSTT.Simplicial.Segal.Gray.edge
#print axioms RSTT.Simplicial.Segal.Gray.componentEq
#print axioms RSTT.Simplicial.Segal.Gray.atPoint
#print axioms RSTT.Simplicial.Segal.Gray.interchanger

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Segal.Split).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  for n in [``pasting, ``retract, ``omit1, ``omit2] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} declarations for the two 3-horns."
