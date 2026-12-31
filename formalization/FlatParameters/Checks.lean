import FlatParameters
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.FlatParameters

#print axioms Derivation.Edge38.readTyped
#print axioms Derivation.Edge38.recover
#print axioms Derivation.Edge38.invertibleUncurry
#print axioms Derivation.Edge38.forwardEq
#print axioms Derivation.Fiber38.typed
#print axioms Derivation.Fiber38.imageTyped
#print axioms Derivation.Fiber38.embedding
#print axioms Derivation.Fiber38.ofImage
#print axioms Derivation.Fiber38.ofImages
#print axioms Derivation.Preserved38.Frame.constantReady
#print axioms Derivation.Preserved38.Ends.eliminateTyped
#print axioms Derivation.Preserved38.Moving.typed
#print axioms Derivation.Preserved38.intervalTyped
#print axioms Derivation.Preserved38.compare
#print axioms Derivation.Preserved38.Universal.readData
#print axioms Derivation.Preserved38.Universal.keepsRead
#print axioms Derivation.Preserved38.images
#print axioms Derivation.Edge38.detect
#print axioms Derivation.Edge38.unique
#print axioms Derivation.Edge38.classified
#print axioms Derivation.Edge38.embedding
#print axioms Derivation.Directed38.stableByTransport
#print axioms Derivation.Directed38.dua
#print axioms Derivation.Directed38.corollary38

#print axioms Derivation.AdjustedTransport.Path.ready
#print axioms Derivation.AdjustedTransport.Open.typed
#print axioms Derivation.AdjustedTransport.Normal.reached
#print axioms Derivation.AdjustedTransport.Normal.comparison
#print axioms Derivation.AdjustedTransport.component
#print axioms Derivation.Triangle39.recovered
#print axioms Derivation.Triangle39.atZero
#print axioms Derivation.Triangle39.atOne
#print axioms Derivation.Triangle39.pullDiagonal
#print axioms Derivation.Triangle39.shiftTotal
#print axioms Derivation.TriangleAssembly.normalEq
#print axioms Derivation.TriangleAssembly.commutation
#print axioms Derivation.TriangleAssembly.glue₂
#print axioms Derivation.TriangleAssembly.lemma39
#print axioms Derivation.TriangleAssembly.fromDiagram

#print axioms Derivation.HomLocality.Grid.typed
#print axioms Derivation.HomLocality.Diagonal.typed
#print axioms Derivation.HomLocality.Edge.typed
#print axioms Derivation.HomLocality.Square.moveTyped
#print axioms Derivation.HomLocality.ofEnds
#print axioms Derivation.HomLocality.separateTyped
#print axioms Derivation.HomLocality.jointTyped
#print axioms Derivation.HomLocality.jointSmall
#print axioms Derivation.HomLocality.SmallRelation.checked
#print axioms Derivation.HomLocality.SmallRelation.embeddingChecked
#print axioms Derivation.HomLocality.catSmallPaths
#print axioms Derivation.Directed38.ofStable
#print axioms Derivation.Directed38.ofLocality
#print axioms Derivation.Directed38.byDescentOfStable
#print axioms Derivation.Directed38.stableOfSegal
#print axioms Derivation.Directed38.ofSegal
#print axioms Derivation.Directed38.byDescent

#print axioms Derivation.GlueSquares.families
#print axioms Derivation.GlueSquares.restriction
#print axioms Derivation.GlueSquares.preserves
#print axioms Derivation.GlueSquares.path

#print axioms Derivation.SquareTransport.Grid.ready
#print axioms Derivation.SquareTransport.Open.typed
#print axioms Derivation.SquareTransport.endpointTyped
#print axioms Derivation.SquareTransport.transport
#print axioms Derivation.SquareTransport.atPoint
#print axioms Derivation.SquareTransport.fromFour

#print axioms Derivation.HomEndpoints.Paths.pathTyped
#print axioms Derivation.HomEndpoints.General.compareTyped
#print axioms Derivation.HomEndpoints.comparisonTyped
#print axioms Derivation.Diagram38.Projection.separateHom

#print axioms Derivation.NamedArrows.overEnds
#print axioms Derivation.NamedArrows.compare
#print axioms Derivation.NamedArrows.atConstants
#print axioms Derivation.NamedArrows.boxed
#print axioms Derivation.NamedArrows.byDescent

#print axioms Derivation.IteratedGlue.reindex
#print axioms Derivation.IteratedGlue.pullFirst
#print axioms Derivation.IteratedGlue.compose
#print axioms Derivation.IteratedGlue.bridgeBeta
#print axioms Derivation.IteratedGlue.classified
#print axioms Derivation.IteratedGlue.restriction

#print axioms Derivation.SingletonMap.evTyped
#print axioms Derivation.SingletonMap.extendTyped
#print axioms Derivation.SingletonMap.sectionPathTyped
#print axioms Derivation.SingletonMap.evLeftTyped
#print axioms Derivation.SingletonMap.evRightTyped
#print axioms Derivation.SingletonMap.evEquiv
#print axioms Derivation.SingletonMap.comparisonTyped
#print axioms Derivation.SingletonMap.evaluationBeta

#print axioms Derivation.Diagram38.Projection.projected
#print axioms Derivation.Diagram38.Projection.pairConstEquiv
#print axioms Derivation.Diagram38.Projection.commutes
#print axioms Derivation.Diagram38.Projection.onConstants
#print axioms Derivation.Diagram38.Projection.hom

#print axioms Derivation.Diagram38.Change.moveTyped
#print axioms Derivation.Diagram38.Change.recordPath
#print axioms Derivation.Diagram38.Change.moveRefl
#print axioms Derivation.Diagram38.Change.recordRefl
#print axioms Derivation.Diagram38.Change.moveCongr
#print axioms Derivation.Diagram38.Change.sub_move

#print axioms Derivation.SingletonMap.Fiber.ready
#print axioms Derivation.SingletonMap.Lines.typed
#print axioms Derivation.SingletonMap.Base.deriveTyped
#print axioms Derivation.SingletonMap.specializedTyped
#print axioms Derivation.SingletonMap.stationaryTyped
#print axioms Derivation.SingletonMap.automatic
#print axioms Derivation.SingletonMap.interval
#print axioms Derivation.SingletonMap.named
#print axioms Derivation.SingletonMap.marked
#print axioms Derivation.SingletonMap.complete
#print axioms Derivation.SingletonMap.present

#print axioms Derivation.Diagram38.Fibers.ordinary
#print axioms Derivation.Diagram38.Fibers.triangle
#print axioms Derivation.Diagram38.Fibers.boxed
#print axioms Derivation.Diagram38.Fibers.commutes
#print axioms Derivation.Diagram38.Fibers.atEnds
#print axioms Derivation.Diagram38.Fibers.postTyped

#print axioms Derivation.Diagram38.Interval.contractTyped
#print axioms Derivation.Diagram38.Interval.lineEquivalenceTyped
#print axioms Derivation.Diagram38.Interval.projectEquiv
#print axioms Derivation.Diagram38.Interval.pointEquivalenceTyped
#print axioms Derivation.Diagram38.Interval.constantEquiv
#print axioms Derivation.Diagram38.Interval.evaluateSlice
#print axioms Derivation.Diagram38.Interval.projectSlice

#print axioms Derivation.ArrowIdentity.atName
#print axioms Derivation.ArrowIdentity.cylinder
#print axioms Derivation.ArrowIdentity.byDescent

#print axioms Derivation.Diagram38.testsOfName
#print axioms Derivation.Diagram38.vertical

#print axioms Derivation.Diagram38.Reverse.leftAt
#print axioms Derivation.Diagram38.Reverse.leftInverse
#print axioms Derivation.Diagram38.Reverse.byDescent

#print axioms Derivation.Diagram38.rebuildDecode
#print axioms Derivation.Diagram38.rebuildingTyped
#print axioms Derivation.Diagram38.sameRebuild
#print axioms Derivation.Diagram38.restoreAction
#print axioms Derivation.Diagram38.sameFromRecord
#print axioms Derivation.Diagram38.etaTyped
#print axioms Derivation.Diagram38.rebuildExpanded
#print axioms Derivation.Glue36.Applied.sameTarget
#print axioms Derivation.Glue36.Applied.independent

#print axioms Derivation.Diagram38.sameDecode
#print axioms Derivation.Diagram38.targetExt
#print axioms Derivation.Diagram38.fromName

#print axioms Derivation.Diagram38.Reverse.nameAt
#print axioms Derivation.Diagram38.Reverse.construct
#print axioms Derivation.Diagram38.Reverse.functorTyped
#print axioms Derivation.Diagram38.Reverse.returnAt
#print axioms Derivation.Diagram38.Reverse.byGluing

#print axioms Derivation.Diagram38.fromFamilyTyped
#print axioms Derivation.Diagram38.mapTyped
#print axioms Derivation.Diagram38.action
#print axioms Derivation.Diagram38.forwardTyped
#print axioms Derivation.Diagram38.forwardAction

#print axioms Derivation.Glue36.Applied.equivalence
#print axioms Derivation.Glue36.Applied.corollary37
#print axioms Derivation.Glue36.Applied.byDescent

#print axioms Derivation.Glue36.Reindex.ready
#print axioms Derivation.Glue36.Stretch.ready
#print axioms Derivation.Glue36.Motion.shiftTyped
#print axioms Derivation.Glue36.Motion.climbTyped
#print axioms Derivation.Glue36.Anchor.ready
#print axioms Derivation.Glue36.Agreement.ready
#print axioms Derivation.Glue36.Seam.ready
#print axioms Derivation.Glue36.Recover.ready
#print axioms Derivation.Glue36.Witness.ready
#print axioms Derivation.Glue36.MarkRow.ready
#print axioms Derivation.Glue36.Family.ready1
#print axioms Derivation.Glue36.Closing.finalTyped
#print axioms Derivation.Glue36.preservesTyped
#print axioms Derivation.Glue36.entireTyped0
#print axioms Derivation.Glue36.entireTyped1
#print axioms Derivation.Glue36.Applied.glueFromFour
#print axioms Derivation.Glue36.Applied.glueByDescent

#print axioms Derivation.Glue36.Initial.ready0
#print axioms Derivation.Glue36.Initial.ready1
#print axioms Derivation.Glue36.Motion.mapStage
#print axioms Derivation.Glue36.Motion.replaceTyped

#print axioms Derivation.Glue36.Applied.presents

#print axioms Derivation.MarkedNames.dataTyped
#print axioms Derivation.MarkedNames.packTyped
#print axioms Derivation.MarkedNames.preservesTyped
#print axioms Derivation.MarkedNames.uniqueTyped

#print axioms Derivation.Glue36.Applied.preservesTransport
#print axioms Derivation.Glue36.Applied.classifiedWithProjection
#print axioms Derivation.Glue36.Applied.classifiedFromFour

#print axioms Derivation.SmallNames.pullTyped
#print axioms Derivation.SmallNames.cutTyped
#print axioms Derivation.SmallNames.backTyped
#print axioms Derivation.SmallNames.classifyTyped

#print axioms Derivation.Glue36.Lines.operatorTyped
#print axioms Derivation.Glue36.Open.pairwiseTyped

#print axioms Derivation.Glue36.Open.baseTyped
#print axioms Derivation.Glue36.Open.alongOneTyped
#print axioms Derivation.Glue36.Applied.forGlue

#print axioms Derivation.FamilyPaths.byEndpoints
#print axioms Derivation.FamilyPaths.recover
#print axioms Derivation.FamilyPaths.flatEndpoints

#print axioms Derivation.Glue36.Passage.resultReady
#print axioms Derivation.Glue36.Open.ShiftTest.typed
#print axioms Derivation.Glue36.Open.Through.appliedTyped
#print axioms Derivation.Glue36.Open.throughTyped

#print axioms Derivation.LineInduction.everyCube
#print axioms Derivation.LineInduction.lemma34

#print axioms Derivation.Glue36.gluingTyped
#print axioms Derivation.Glue36.Open.atZero
#print axioms Derivation.Glue36.Open.atOne
#print axioms Derivation.Glue36.A4.casesTyped
#print axioms Derivation.Glue36.A4.pointwiseOfEnds

#print axioms Derivation.Transport35.Square.ready
#print axioms Derivation.Transport35.Combination.ready0
#print axioms Derivation.Transport35.sendTyped0
#print axioms Derivation.Transport35.chooseTyped0
#print axioms Derivation.Transport35.arbitraryTyped0
#print axioms Derivation.Transport35.transportTyped0
#print axioms Derivation.Transport35.Combination.ready1
#print axioms Derivation.Transport35.sendTyped1
#print axioms Derivation.Transport35.chooseTyped1
#print axioms Derivation.Transport35.arbitraryTyped1
#print axioms Derivation.Transport35.transportTyped1

#print axioms Derivation.EdgeComposition.lowerAtTyped
#print axioms Derivation.EdgeComposition.expansionTyped
#print axioms Derivation.EdgeComposition.tapeTyped
#print axioms Derivation.EdgeComposition.recognizeTyped
#print axioms Derivation.EdgeComposition.comparisonTyped
#print axioms Derivation.EdgeComposition.criteriaTyped
#print axioms Derivation.EdgeComposition.Outer.cocartTyped
#print axioms Derivation.EdgeComposition.Outer.representTyped
#print axioms Derivation.EdgeComposition.Outer.transferTyped
#print axioms Derivation.EdgeComposition.Outer.markedTyped
#print axioms Derivation.EdgeComposition.squaresTyped
#print axioms Derivation.EdgeComposition.compositionTyped0
#print axioms Derivation.EdgeComposition.compositionTyped1

#print axioms Derivation.PowerSplit.compatibleTyped
#print axioms Derivation.PowerSplit.square
#print axioms Derivation.PowerSplit.step

#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.promote0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.promote1

#print axioms Derivation.PowerTransfer.allDims
#print axioms Derivation.PowerTransfer.criterion

#print axioms Derivation.EdgeComposition.Front.eliminateReady
#print axioms Derivation.EdgeComposition.Front.wholeReady
#print axioms Derivation.EdgeComposition.frontTyped

#print axioms Derivation.TotalContraction.restrictPoints
#print axioms Derivation.TotalContraction.overPoints
#print axioms Derivation.TotalContraction.zeroTest

#print axioms Derivation.EdgeComposition.Inner.supportTyped
#print axioms Derivation.EdgeComposition.Inner.unionTyped
#print axioms Derivation.EdgeComposition.rightTyped

#print axioms Derivation.ProductLine.passageTyped
#print axioms Derivation.ProductLine.proofTyped

#print axioms Derivation.VerticalTransport.action
#print axioms Derivation.VerticalTransport.byDescent

#print axioms Derivation.VerticalTransport.extReady
#print axioms Derivation.VerticalTransport.corollary
#print axioms Derivation.VerticalTransport.atPoint

#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped1
#print axioms Derivation.Promotion.Rho.Outer.Cancel.termTyped

#print axioms Derivation.SectionProduct.markTyped
#print axioms Derivation.SectionProduct.productTyped
#print axioms Derivation.SectionProduct.lineTyped
#print axioms Derivation.SectionProduct.liftAllTyped
#print axioms Derivation.SectionProduct.sendAllTyped

#print axioms Derivation.MarkedRows.verticalTyped
#print axioms Derivation.MarkedRows.productTyped
#print axioms Derivation.MarkedRows.generalTyped
#print axioms Derivation.MarkedRows.diagramTyped
#print axioms Derivation.MarkedRows.edgeTyped
#print axioms Derivation.MarkedRows.lineLiftOfLocal
#print axioms Derivation.MarkedRows.linePreservesOfLocal
#print axioms Derivation.MarkedRows.classified
#print axioms Derivation.MarkedRows.classifiedByDescent
#print axioms Derivation.MarkedRows.onDecoder

#print axioms Derivation.MarkedRows.reindexFour
#print axioms Derivation.MarkedRows.pulledFour
#print axioms Derivation.MarkedRows.projectionMorphism

#print axioms Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.overTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.firstEdge0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped0
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.overTyped1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.firstEdge1
#print axioms Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped1

#print axioms Derivation.MarkedRows.coherentOpen
#print axioms Derivation.MarkedRows.preservesOpen
#print axioms Derivation.MarkedRows.projectTyped
#print axioms Derivation.MarkedRows.throughGraph

#print axioms ShortAction.naturalShortTyped
#print axioms ShortAction.naturalDiagTyped
#print axioms ShortAction.proofTyped

#print axioms Derivation.Promotion.Rho.Outer.anyTyped0
#print axioms Derivation.Promotion.Rho.Outer.splitTyped0
#print axioms Derivation.Promotion.Rho.Outer.regroupTyped0
#print axioms Derivation.Promotion.Rho.Outer.comparisonTyped0
#print axioms Derivation.Promotion.Rho.Outer.anyTyped1
#print axioms Derivation.Promotion.Rho.Outer.splitTyped1
#print axioms Derivation.Promotion.Rho.Outer.regroupTyped1
#print axioms Derivation.Promotion.Rho.Outer.comparisonTyped1

#print axioms Derivation.TotalReflection.smallTyped
#print axioms Derivation.TotalReflection.largeTyped
#print axioms Derivation.TotalReflection.flatSmall
#print axioms Derivation.TotalReflection.flatLarge

#print axioms Derivation.MarkedRows.underTyped
#print axioms Derivation.MarkedRows.simpleTyped

#print axioms Derivation.Arrow.apTyped
#print axioms Derivation.Arrow.combinedTyped
#print axioms Derivation.Arrow.flipTyped
#print axioms Derivation.Arrow.outTyped
#print axioms Derivation.Arrow.decoratedTyped
#print axioms Derivation.Arrow.linesTyped

#print axioms Derivation.MarkedRows.useGateReady
#print axioms Derivation.MarkedRows.gateTyped

#print axioms Derivation.DiagonalCut.straightReady
#print axioms Derivation.DiagonalCut.evalTyped
#print axioms Derivation.DiagonalCut.compareTyped
#print axioms Derivation.DiagonalCut.denseTyped
#print axioms Derivation.RelativeGluing.diagonalCutTyped

#print axioms Derivation.Matching.encodeTyped
#print axioms Derivation.Matching.pointTyped
#print axioms Derivation.Matching.frontTyped
#print axioms Derivation.Matching.diagramTyped
#print axioms Derivation.RelativeGluing.diagonalRuleTyped
#print axioms Derivation.RelativeGluing.localRuleTyped

#print axioms Derivation.Distribute.splitTyped
#print axioms Derivation.Distribute.lawTyped
#print axioms Derivation.Distribute.assocTyped
#print axioms Derivation.Distribute.swapTyped
#print axioms Derivation.Distribute.reverseTyped
#print axioms Derivation.MarkDistribution.sumTyped
#print axioms Derivation.MarkDistribution.powerTyped
#print axioms Derivation.MarkDistribution.fiberTyped
#print axioms Derivation.MarkDistribution.displayTyped

#print axioms Derivation.Slice.extendTyped
#print axioms TransportHorn.shortTyped
#print axioms TransportHorn.proofTyped

#print axioms Derivation.Promotion.Rho.Pullback.ready0
#print axioms Derivation.Promotion.Rho.Pullback.Standard.comparison0
#print axioms Derivation.Promotion.Rho.Pullback.Standard.preserves0
#print axioms Derivation.Promotion.Rho.Pullback.Standard.restrict0
#print axioms Derivation.Promotion.Rho.Pullback.ready1
#print axioms Derivation.Promotion.Rho.Pullback.Standard.comparison1
#print axioms Derivation.Promotion.Rho.Pullback.Standard.preserves1
#print axioms Derivation.Promotion.Rho.Pullback.Standard.restrict1

#print axioms Derivation.PairPaths.proofTyped0
#print axioms Derivation.PairPaths.proofTyped1
#print axioms Derivation.PairPaths.projectionTyped0
#print axioms Derivation.PairPaths.projectionTyped1

#print axioms Derivation.GlueLift.alignReady
#print axioms Derivation.GlueLift.accessTyped
#print axioms Derivation.GlueLift.encodeReady
#print axioms Derivation.GlueLift.chooseReady
#print axioms Derivation.GlueLift.selectionTyped
#print axioms Derivation.GlueLift.withTriangle
#print axioms Derivation.GlueLift.openSelection
#print axioms Derivation.GlueLift.decoderSelection

#print axioms Derivation.Slice.projectionTyped
#print axioms Derivation.FixedEdge.mapBeta
#print axioms Derivation.FixedEdge.fixedTyped
#print axioms Derivation.FixedEdge.localTyped

#print axioms Derivation.Factor.Start.initialTyped
#print axioms TransportStart.proofTyped
#print axioms TransportStart.Action.natural
#print axioms TransportStart.Action.resultTyped

#print axioms Derivation.ShortEdges.firstβAt
#print axioms Derivation.ShortEdges.togetherTyped
#print axioms Derivation.ShortEdges.recoverTyped
#print axioms Derivation.ShortEdges.leftTyped
#print axioms Derivation.ShortEdges.rightTyped
#print axioms Derivation.ShortEdges.proofTyped

#print axioms Derivation.RelativeGluing.relativeSumTyped
#print axioms Derivation.RelativeGluing.restrictions
#print axioms Derivation.RelativeGluing.localIdTyped
#print axioms Derivation.RelativeGluing.proved
#print axioms Derivation.RelativeGluing.fromTests
#print axioms Derivation.RelativeGluing.applyTo
#print axioms Derivation.RelativeGluing.fromFamilies
#print axioms Derivation.RelativeGluing.squareInner
#print axioms Derivation.ShortSeam.typed
#print axioms Derivation.ShortSeam.etaTyped

#print axioms Derivation.Promotion.Rho.Actual.splitReady0
#print axioms Derivation.Promotion.Rho.Actual.carryReady0
#print axioms Derivation.Promotion.Rho.Literal.restrict0
#print axioms Derivation.Promotion.Rho.Actual.splitReady1
#print axioms Derivation.Promotion.Rho.Actual.carryReady1
#print axioms Derivation.Promotion.Rho.Literal.restrict1

#print axioms Derivation.Factor.decoratedTyped
#print axioms Derivation.Factor.diagonalTyped
#print axioms TransportFactor.projectionBeta
#print axioms TransportFactor.proofTyped

#print axioms Derivation.PathRestriction.inductionReady
#print axioms Derivation.PathRestriction.coneTyped
#print axioms Derivation.PathRestriction.recognitionTyped
#print axioms Derivation.RelativeGluing.pathsTyped

#print axioms Derivation.Promotion.Rho.edgeReady0
#print axioms Derivation.Promotion.Rho.edgeReady1
#print axioms Derivation.Promotion.Rho.Faces.convertTyped
#print axioms Derivation.Promotion.Rho.Family.fibersTyped
#print axioms Derivation.Promotion.Rho.Family.pointwiseTyped
#print axioms Derivation.Promotion.Rho.smallBase
#print axioms Derivation.Promotion.Rho.largeBase

#print axioms Cocart.assignTyped
#print axioms Cocart.canonicalTyped
#print axioms Cocart.allBasesTyped

#print axioms Probes.Descent.fromTriangle
#print axioms Probes.Descent.allCubes
#print axioms Probes.Descent.gluing

#print axioms Probes.Clipped.atChain
#print axioms Probes.Clipped.descending
#print axioms Probes.Clipped.retraction

#print axioms Cocart.forFlatBasesTyped
#print axioms Cocart.decoder
#print axioms Cocart.classifyTyped

#print axioms Derivation.Promotion.DiagramTest.closedComparisonTyped
#print axioms Derivation.Promotion.DiagramTest.specialize

#print axioms Derivation.Promotion.Triangular.computationChecked
#print axioms Derivation.Promotion.Triangular.converted
#print axioms Derivation.Promotion.Triangular.codeTyped
#print axioms Derivation.Promotion.Triangular.fixedSquareTyped
#print axioms Derivation.Promotion.Triangular.retractTyped
#print axioms Derivation.Promotion.Triangular.fixedEdge

#print axioms Probes.Threshold.vertexDetection
#print axioms Probes.Threshold.gluingFromHigher

#print axioms Derivation.GlobalChoice.criterionTyped
#print axioms Derivation.GlobalChoice.enlargeTyped

#print axioms Derivation.Promotion.Squares.recoverTyped
#print axioms Derivation.Promotion.Squares.fibers
#print axioms Derivation.Promotion.Squares.fixedEdge

#print axioms Derivation.Promotion.Interpolation.Bottom.operatorTyped
#print axioms Derivation.Promotion.Interpolation.transportReady
#print axioms Derivation.Promotion.Interpolation.onSquareTyped
#print axioms Derivation.Promotion.Interpolation.Units.endpointTyped
#print axioms Derivation.Promotion.Interpolation.Square.rawTyped
#print axioms Derivation.Promotion.Interpolation.Square.goalProofTyped
#print axioms Derivation.Promotion.Interpolation.recoverTyped

#print axioms Derivation.Promotion.FixedHorn.fixedTyped
#print axioms Derivation.Promotion.FixedHorn.fibersTyped

#print axioms Probes.Comparison.gluingFromPositive
#print axioms Probes.Comparison.flatBounds

#print axioms Derivation.Promotion.Interpolation.pathTyped
#print axioms Derivation.Promotion.Interpolation.getChecked
#print axioms Derivation.Promotion.Interpolation.lastReady
#print axioms Derivation.Promotion.Interpolation.rowsReady
#print axioms Derivation.Promotion.Interpolation.diagonalReady

#print axioms Derivation.Promotion.Vertices.detectTyped
#print axioms Derivation.Promotion.Squares.Testing.vertices

#print axioms Derivation.Promotion.Squares.stationaryRowsTyped
#print axioms Derivation.Promotion.Squares.remaining
#print axioms Derivation.Promotion.Squares.fromRecovery

#print axioms Derivation.Promotion.Restricted.reflectReady
#print axioms Derivation.Promotion.Restricted.contractTyped
#print axioms Derivation.Promotion.Extension.intervalTyped
#print axioms Derivation.Promotion.Extension.markedTyped
#print axioms Derivation.Promotion.Extension.readyTyped
#print axioms Derivation.Promotion.Extension.squareRuleTyped

#print axioms Derivation.Promotion.Squares.diagonalTyped
#print axioms Derivation.Promotion.Squares.rimTyped
#print axioms Derivation.Promotion.Squares.localTyped

#print axioms Stationary.constantTyped
#print axioms Stationary.ruleTyped

#print axioms Derivation.Promotion.Diagonal.actualTyped
#print axioms Derivation.Promotion.Corners.assemblyTyped
#print axioms Derivation.Promotion.Corners.segmentsTyped
#print axioms Derivation.Promotion.Corners.Trace.actualTyped
#print axioms Derivation.Promotion.Corners.Trace.Rows.sideTyped
#print axioms Derivation.Promotion.Corners.Trace.onSquareTyped
#print axioms Derivation.Promotion.Corners.Trace.localSideTyped

#print axioms Directed.localPointInner

#print axioms Derivation.Promotion.Geometry.atBoundaryReady
#print axioms Derivation.Promotion.Geometry.unitReady
#print axioms Derivation.Promotion.startTyped
#print axioms Derivation.Promotion.boundTyped
#print axioms Derivation.Promotion.Input.selectTyped
#print axioms Derivation.Promotion.startLocalTyped
#print axioms Derivation.Promotion.boundLocalTyped

#print axioms Realization.inverseDataTyped
#print axioms Realization.localChoices
#print axioms Realization.lemma31
#print axioms Realization.lemma31Large
#print axioms Realization.lemma32
#print axioms Directed.byLinesTyped
#print axioms Directed.readsByLines

#print axioms Realization.assembledTyped
#print axioms Derivation.Trace.bridgeTyped
#print axioms Derivation.Trace.repTyped
#print axioms Derivation.Trace.moveTyped

#print axioms Derivation.GluingHorn.retractTyped
#print axioms Derivation.GluingHorn.replaceTyped
#print axioms Derivation.GluingHorn.displayTyped
#print axioms Derivation.GluingHorn.assembleTyped
#print axioms Directed.fromCodesTyped
#print axioms Directed.pointInner
#print axioms Directed.fromCoherentTyped
#print axioms Directed.readsFromCoherent

#print axioms Derivation.Compose.outputTyped
#print axioms Derivation.Compose.composeTyped
#print axioms Derivation.Principal.compositionTyped

#print axioms Derivation.Marked.liftTermTyped
#print axioms Derivation.Marked.agreementTyped
#print axioms Derivation.Marked.forgetTyped

#print axioms Derivation.AnchoredSections.collectChecked
#print axioms Derivation.AnchoredSections.rebuildChecked
#print axioms Derivation.AnchoredSections.retractTyped
#print axioms Derivation.AnchoredSections.recoverTyped
#print axioms Derivation.AnchoredSections.result
#print axioms Derivation.AnchoredSections.isEquiv

#print axioms Derivation.Limits.displayTotalTyped

#print axioms Derivation.CutComposition.cutChecked
#print axioms Derivation.CutComposition.matchChecked
#print axioms Derivation.CutComposition.indexReady
#print axioms Derivation.CutComposition.result

#print axioms Derivation.GluingHorn.normTyped
#print axioms Derivation.GluingHorn.completeTyped
#print axioms Derivation.GluingHorn.cutChoiceTyped
#print axioms Derivation.GluingHorn.cutTyped
#print axioms Derivation.GluingHorn.estimateTyped
#print axioms Derivation.GluingHorn.cutSquareTyped

#print axioms Derivation.Limits.literalTyped
#print axioms Derivation.Limits.termTyped
#print axioms Realization.atEveryTyped

#print axioms Derivation.Limits.pathsTyped
#print axioms Derivation.Limits.totalTyped
#print axioms Derivation.Limits.combineTyped

#print axioms Derivation.Relative.Shift.pointResult
#print axioms Derivation.Relative.Shift.segmentResult
#print axioms Derivation.Relative.Shift.clipResult
#print axioms Derivation.Relative.Shift.longResult
#print axioms Derivation.Relative.Shift.packedResult

#print axioms Derivation.Relative.restrictReady
#print axioms Derivation.Relative.coordinatesTyped
#print axioms Derivation.Relative.patchTyped
#print axioms Derivation.Relative.solveTyped

#print axioms Realization.graphTyped
#print axioms Realization.onGraphTyped
#print axioms Realization.liftsUnique
#print axioms Realization.codeSubtype
#print axioms Derivation.Segment.basedExtTyped

#print axioms Derivation.LocalFamilies.piTyped
#print axioms Derivation.LocalFamilies.sigmaTyped
#print axioms Derivation.LocalFamilies.glTyped
#print axioms Derivation.LocalFamilies.rezkClosure
#print axioms Derivation.LocalFamilies.simplicialClosure
#print axioms Directed.pointComplete
#print axioms Directed.pointSimplicial
#print axioms Directed.fromLiftsTyped
#print axioms Directed.readsFromLifts

#print axioms Derivation.Seam.operationTyped
#print axioms Derivation.Seam.fillTyped
#print axioms Derivation.Seam.extendTyped
#print axioms Derivation.Seam.cornerOf

#print axioms Realization.coherent
#print axioms Realization.subtype
#print axioms Realization.resultTyped
#print axioms Realization.unique
#print axioms Triangle.universalSegal
#print axioms Directed.readsDiagrams

#print axioms LocalSelection.vertTyped
#print axioms LocalSelection.vertBeta
#print axioms Derivation.Vertical.criterionTyped
#print axioms Derivation.Vertical.isEquivTyped

#print axioms Directed.unstraightenTyped
#print axioms Directed.sectionTyped
#print axioms Directed.phiTyped
#print axioms Directed.phiComputes
#print axioms Directed.programTyped
#print axioms Directed.fromTestsTyped
#print axioms Directed.readsFromTests
#print axioms Directed.sub_assemble

#print axioms Derivation.Horn.extendTyped
#print axioms Derivation.Horn.fillWithDiagonalTyped
#print axioms Derivation.Horn.fillTyped

#print axioms Derivation.Disjunction.eliminateTyped
#print axioms Derivation.Disjunction.introTyped

#print axioms Pointed.rezk
#print axioms Pointed.atStart
#print axioms Pointed.diagrams
#print axioms Derivation.PointedRezk.preservationTyped

#print axioms Derivation.Push.walkingNullity
#print axioms Derivation.Push.joinTermChecked

#print axioms Derivation.pushoutTyped
#print axioms Derivation.coproductTyped
#print axioms Derivation.truncationTyped
#print axioms Derivation.Push.inducedTyped
#print axioms Derivation.Push.computesTyped
#print axioms Derivation.Push.uniqueTyped
#print axioms Derivation.Other.sumOperation
#print axioms Derivation.Other.truncOperation

#print axioms SubtypeTest.criterionTyped
#print axioms SubtypeTest.evidenceTyped
#print axioms SubtypeTest.sufficient
#print axioms SubtypeTest.uniqueName
#print axioms SubtypeTest.conditionsUnique

#print axioms LocalSelection.localEdgeProp
#print axioms LocalSelection.forget
#print axioms LocalSelection.reattach
#print axioms LocalSelection.uniqueLifts
#print axioms LocalSelection.coherentProp

#print axioms Triangle.retractionTyped
#print axioms Triangle.universalTyped
#print axioms Triangle.comparisonTyped
#print axioms Triangle.sub_comparison
#print axioms Triangle.decoder
#print axioms Triangle.forFlatBasesTyped

#print axioms Categories.codeConversion
#print axioms Categories.classifyTyped
#print axioms Categories.decoder
#print axioms Categories.decoderInner
#print axioms Categories.decoderCoherent
#print axioms Categories.universalTyped

#print axioms Space.subtype
#print axioms Space.decoder
#print axioms Space.uniqueNameTyped
#print axioms Space.allNamesTyped
#print axioms Space.definition16
#print axioms Space.sub_classifyMap
#print axioms Space.universalFamily

#print axioms Canonical.typed
#print axioms Canonical.axiomTyped
#print axioms Canonical.univalence
#print axioms Canonical.betaMap
#print axioms Derivation.indEquivTyped
#print axioms Derivation.postTyped
#print axioms Derivation.weakFunext
#print axioms Derivation.funext
#print axioms Derivation.identitySystem
#print axioms Derivation.happlyEquivalence
#print axioms Derivation.happlyRefl
#print axioms Derivation.functionExtensionality
#print axioms Derivation.weakExtensionality
#print axioms Judges.j
#print axioms Conv.subst
#print axioms Judges.reverse
#print axioms Judges.concat
#print axioms reboxTyped
#print axioms matePathTyped
#print axioms modalNaturalTyped
#print axioms modalUnitTyped
#print axioms sub_modalNatural
#print axioms FlatFiber.forwardTyped
#print axioms FlatFiber.backTyped
#print axioms FlatFiber.forwardPack
#print axioms FlatFiber.backPack
#print axioms Equiv.composeTyped
#print axioms Image.onPathsTyped
#print axioms Over.totalTyped
#print axioms Equiv.symmTyped
#print axioms FlatEquiv.mapTyped
#print axioms Transpose.sectionsTyped
#print axioms Derivation.choiceTyped
#print axioms Derivation.sectionTyped
#print axioms Transpose.liftedTyped
#print axioms Transpose.intervalSections
#print axioms Transpose.comparisonTermTyped
#print axioms Mixed.extTyped
#print axioms Mixed.termTyped
#print axioms Mixed.sub_term
#print axioms Transpose.sub_comparison
#print axioms Test.resultTyped
#print axioms Test.pullTyped
#print axioms Test.productTyped
#print axioms Test.flatProp
#print axioms Test.predicateProp
#print axioms Test.valid
#print axioms Test.uniformTyped
#print axioms Test.sub_uniform
#print axioms Mixed.predicateProp
#print axioms Mixed.propTermTyped
#print axioms Mixed.sub_propTerm
#print axioms FlatPi.lamTyped
#print axioms FlatPi.appTyped
#print axioms FlatPi.beta
#print axioms HProp.strengthenTyped
#print axioms HProp.weakenTyped
#print axioms HProp.codeTyped
#print axioms HProp.lemma10
#print axioms HProp.commonLemma10
#print axioms HProp.nameBeta
#print axioms HProp.commonBeta
#print axioms HProp.specialize
#print axioms HProp.sub_small
#print axioms HProp.sub_abstractNames
#print axioms HProp.sub_lifted
#print axioms HProp.sub_abstractCommon
#print axioms Detection.uniquePowerTyped
#print axioms Detection.fullPowerTyped
#print axioms Detection.powerPointsTyped
#print axioms Detection.flatEquivTyped
#print axioms Detection.testsTyped
#print axioms Detection.detect
#print axioms Detection.reduction
#print axioms Detection.fromSeparation
#print axioms Detection.liftTestsTyped
#print axioms Walking.edgeTyped
#print axioms Walking.evaluateEdge
#print axioms Walking.lemma12Reduction
#print axioms Walking.afterSeparation
#print axioms Ext.bodyTyped
#print axioms Display.embedGetTyped
#print axioms Display.compareTyped
#print axioms Display.comparisonTyped
#print axioms Display.poweredComparison
#print axioms Domain.comparisonTyped
#print axioms FiberComparison.comparisonTyped
#print axioms Transpose.comparisonTyped
#print axioms pathRecTyped
#print axioms QuasiInverse.isEquivTyped
#print axioms FlatFiber.comparisonTyped
#print axioms repackPathTyped
#print axioms FlatFiber.leftLawTyped
#print axioms FlatFiber.rightLawTyped
#print axioms letFlatIntro
#print axioms axiom3Typed
#print axioms pathMapComputes
#print axioms unboxPath
#print axioms boxPathLaw
#print axioms preserve
#print axioms Judges.inst
#print axioms SubOK.comp
#print axioms newest_iff
#print axioms blocked
#print axioms axiom8Typed
#print axioms inverseTyped
#print axioms rightTriangle
#print axioms leftTriangle
#print axioms mateFlat
#print axioms transposeTyped
#print axioms transpose_inst

open Lean in
run_cmd do
  let env ← getEnv
  let mut audited : Nat := 0
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`FlatParameters).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    audited := audited + 1
  unless audited > 0 do throwError "Missing modules"
  let manifest := [
    (``Judges,[``Judges.var,``Judges.typeU,``Judges.basic,``Judges.pi,``Judges.sigma,``Judges.lam,
      ``Judges.app,``Judges.ap,``Judges.expand,``Judges.pack,``Judges.fst,``Judges.snd,``Judges.ident,
      ``Judges.refl,``Judges.piEta,``Judges.sum,``Judges.trunc,``Judges.pushout,``Judges.left,``Judges.right,
      ``Judges.flat,``Judges.introFlat,``Judges.out,``Judges.mapFlat,``Judges.reprT,``Judges.eps,``Judges.tiny,
      ``Judges.conv,``Judges.ind,``Judges.split,``Judges.letFlat,``Judges.flatId,``Judges.ua]),
    (``Valid,[``Valid.empty,``Valid.lock,``Valid.snoc]),
    (``Locked,[``Locked.flat,``Locked.box,``Locked.map,``Locked.repr,``Locked.eps,``Locked.first,``Locked.second,
      ``Locked.start,``Locked.finish])]
  for (n,ctors) in manifest do
    let some (.inductInfo i) := env.find? n | throwError "Missing {n}"
    unless i.ctors == ctors do throwError "Review {n} rules"
  logInfo m!"Audited {audited} declarations and {manifest.length} constructor lists."

-- Keep the additional dependency lists small enough for the Lean code generator.
private def lics38And39Tests : List (Lean.Name × List Lean.Name) := [
    (``Derivation.Edge38.readTyped, [``Derivation.Edge38.sendTyped,
      ``Derivation.Edge38.endpoint, ``Categories.decoderCoherent,
      ``Derivation.SquareTransport.chosenTyped, ``Derivation.Diagram38.recordTyped]),
    (``Derivation.Edge38.recover, [``Derivation.Diagram38.action,
      ``Derivation.Edge38.Extract.compute, ``Derivation.Edge38.Extract.raw,
      ``Derivation.Edge38.Extract.chosen, ``Derivation.Edge38.Extract.toSend,
      ``Derivation.Edge38.beta, ``powBeta]),
    (``Derivation.Edge38.invertibleUncurry, [``Derivation.Edge38.Cylinder.inverse,
      ``Derivation.Edge38.Cylinder.leftAt, ``Derivation.Edge38.Cylinder.rightAt,
      ``Derivation.Edge38.Cylinder.lineEta, ``Derivation.Edge38.lineBeta,
      ``QuasiInverse.isEquivTyped, ``Ext.bodyTyped, ``Judges.piEta, ``repackPathTyped]),
    (``Derivation.Edge38.forwardEq, [``Derivation.Edge38.forwardTyped,
      ``Derivation.Edge38.uncurryTyped, ``Derivation.Edge38.recover,
      ``Derivation.Edge38.lineEq, ``Derivation.Edge38.readTyped,
      ``Derivation.Diagram38.mapTyped, ``Judges.piEta, ``Ext.bodyTyped]),
    (``Derivation.Fiber38.ofImages, [``Derivation.Fiber38.embedding, ``Derivation.Fiber38.imageTyped,
      ``Derivation.Fiber38.criterionTyped, ``Derivation.Fiber38.extendTyped, ``Derivation.Fiber38.startTyped,
      ``Derivation.Fiber38.recoveryChecked, ``Derivation.Fiber38.endpointChecked, ``Derivation.Fiber38.casesTyped,
      ``Derivation.Fiber38.combineTyped, ``Derivation.Fiber38.typed, ``Derivation.FamilyPaths.objectEmbedding,
      ``Derivation.Edge38.sendTyped, ``Derivation.HomEndpoints.comparisonTyped,
      ``Derivation.HomLocality.Transfer.typed, ``Derivation.HomLocality.ofEnds]),
    (``Derivation.Preserved38.Frame.constantReady, [``Derivation.Preserved38.Frame.introReady,
      ``Derivation.Preserved38.Frame.proofChecked,
      ``Derivation.GluingHorn.feTyped]),
    (``Derivation.Preserved38.Ends.eliminateTyped, [``Derivation.HomLocality.Induct.stepTyped,
      ``Derivation.Preserved38.Ends.contractChecked,
      ``Derivation.Preserved38.Ends.checked0,
      ``Derivation.Preserved38.Ends.checked1]),
    (``Derivation.Preserved38.Moving.typed, [``Derivation.Preserved38.Moving.baseReady,
      ``Derivation.Preserved38.Frame.ready,
      ``Derivation.Preserved38.Ends.eliminateTyped,
      ``Derivation.Preserved38.Moving.proofChecked]),
    (``Derivation.Preserved38.intervalTyped, [``Derivation.Preserved38.Moving.typed,
      ``Derivation.Preserved38.Fiber.checked,
      ``Derivation.VerticalTransport.stableTyped,
      ``Derivation.GlueLift.decodeTyped]),
    (``Derivation.Preserved38.compare, [``Derivation.Preserved38.intervalTyped,
      ``Derivation.Preserved38.applyAction,
      ``Realization.inferTyped,
      ``Triangle.universalTyped,
      ``Categories.decoderRezk,
      ``Categories.decoderCoherent]),
    (``Derivation.Preserved38.Universal.readData, [``Derivation.Preserved38.Universal.move,
      ``Derivation.Edge38.pointwise,
      ``Derivation.Diagram38.dataOf,
      ``Derivation.Diagram38.mapTyped,
      ``Derivation.Edge38.uncurryTyped]),
    (``Derivation.Preserved38.Universal.keepsRead, [``Derivation.Preserved38.Universal.readData,
      ``Derivation.IteratedGlue.reindex,
      ``Derivation.IteratedGlue.preservesCongr,
      ``Derivation.Preserved38.Universal.lineConv,
      ``Derivation.Preserved38.Universal.sourceConv,
      ``Derivation.Preserved38.Universal.targetConv,
      ``Derivation.Fiber38.actionBeta]),
    (``Derivation.Preserved38.images, [``Derivation.Preserved38.Universal.keepsRead,
      ``Derivation.Fiber38.actionTyped,
      ``Derivation.Preserved38.compare,
      ``Derivation.Fiber38.mapChecked]),
    (``Derivation.Edge38.detect, [``Derivation.Edge38.Pairs.hChecked, ``Derivation.Edge38.Pairs.lChecked,
      ``Derivation.Edge38.Pairs.rChecked, ``Transpose.atParametersTyped, ``FlatEquiv.mapTyped,
      ``Test.applyProp, ``Judges.out, ``Conv.extract]),
    (``Derivation.Edge38.classified, [``Derivation.Edge38.firstTriangle, ``Derivation.Edge38.secondTriangle,
      ``Derivation.Edge38.invertibleUncurry, ``Derivation.Edge38.compareAt,
      ``Derivation.Edge38.unique, ``Derivation.MarkedNames.uniqueTyped,
      ``Derivation.Diagram38.Fibers.boxed, ``Test.flatProp]),
    (``Derivation.Edge38.embedding, [``Derivation.ArrowIdentity.cylinder,
      ``Derivation.Edge38.classified, ``Derivation.Edge38.detect, ``Derivation.Edge38.baseTyped]),
    (``Derivation.Directed38.stableByTransport, [``Derivation.Edge38.embedding,
      ``Derivation.Fiber38.ofImages, ``Derivation.Preserved38.images, ``Derivation.HomLocality.ofEnds]),
    (``Derivation.Directed38.corollary38, [``Derivation.Directed38.stableByTransport,
      ``Derivation.Directed38.dua, ``Derivation.Directed38.ofStable, ``Derivation.NamedArrows.boxed,
      ``Probes.Descent.locality]),
    (``Derivation.AdjustedTransport.Path.ready, [``Derivation.AdjustedTransport.Motion.checked,
      ``Derivation.AdjustedTransport.Pair.checked, ``Derivation.AdjustedTransport.Path.checked]),
    (``Derivation.AdjustedTransport.Open.typed, [``Derivation.AdjustedTransport.Path.ready,
      ``Derivation.AdjustedTransport.Open.low, ``Derivation.AdjustedTransport.Open.high,
      ``Derivation.AdjustedTransport.Open.Input.sorted, ``Derivation.Triangle39.shapeSet]),
    (``Derivation.AdjustedTransport.Normal.reached, [``Derivation.AdjustedTransport.Open.typed,
      ``Derivation.AdjustedTransport.Normal.actionTyped,
      ``Derivation.AdjustedTransport.Normal.comparisonOnSquare,
      ``Derivation.SquareTransport.fromFour, ``Derivation.Triangle39.overDiagonal,
      ``Derivation.Triangle39.topWitnessTyped, ``Derivation.Triangle39.wedgeTyped]),
    (``Derivation.AdjustedTransport.Normal.comparison, [``Derivation.AdjustedTransport.Normal.sourceNormal,
      ``Derivation.AdjustedTransport.Normal.left, ``Derivation.AdjustedTransport.Normal.right,
      ``Derivation.AdjustedTransport.Projection.raw, ``Derivation.IteratedGlue.bridgeBeta,
      ``Derivation.Triangle39.shiftBeta, ``Derivation.AdjustedTransport.Normal.morph]),
    (``Derivation.AdjustedTransport.component, [``Derivation.AdjustedTransport.Normal.reached,
      ``Derivation.AdjustedTransport.Normal.comparison, ``Derivation.AdjustedTransport.Normal.applyTo,
      ``Derivation.AdjustedTransport.Normal.valid, ``Derivation.TriangleAssembly.conditionAtTyped,
      ``Judges.replace]),
    (``Derivation.Triangle39.recovered, [``Derivation.Triangle39.recoveredAt,
      ``Derivation.Triangle39.returnedAt, ``Ext.bodyTyped]),
    (``Derivation.TriangleAssembly.commutation, [``Derivation.AdjustedTransport.component,
      ``Derivation.TriangleAssembly.byPoint, ``Derivation.SquareTransport.fromFour]),
    (``Derivation.TriangleAssembly.glue₂, [``Derivation.TriangleAssembly.commutation,
      ``Derivation.TriangleAssembly.reduction, ``Derivation.TriangleAssembly.normalFour,
      ``Derivation.Triangle39.recovered, ``Derivation.Triangle39.shiftTotal,
      ``Derivation.GlueSquares.restriction, ``Derivation.GlueSquares.preserves,
      ``Derivation.LineInduction.lemma34, ``Derivation.FamilyPaths.paths]),
    (``Derivation.TriangleAssembly.lemma39, [``Derivation.TriangleAssembly.glue₂,
      ``Probes.Descent.locality, ``Derivation.Glue36.Applied.choicesTyped]),
    (``Derivation.TriangleAssembly.fromDiagram, [``Derivation.TriangleAssembly.lemma39,
      ``Categories.decoder, ``Derivation.SmallNames.sendTyped]),
    (``Derivation.HomLocality.Grid.typed, [``Derivation.HomLocality.Grid.decoderReady,
      ``Derivation.HomLocality.Grid.giveTyped,
      ``Derivation.HomLocality.Grid.simpleChecked,
      ``Derivation.Relative.lineTyped]),
    (``Derivation.HomLocality.Diagonal.typed, [``Derivation.HomLocality.Grid.typed,
      ``Derivation.HomLocality.Induct.restrictTyped,
      ``Derivation.HomLocality.Diagonal.readTyped]),
    (``Derivation.HomLocality.Edge.typed, [``Derivation.HomLocality.Induct.stepTyped,
      ``Derivation.HomLocality.Difference.deduceTyped,
      ``Derivation.HomLocality.Edge.baseBeta,
      ``Derivation.HomLocality.Edge.beta]),
    (``Derivation.HomLocality.Square.moveTyped, [``Derivation.HomLocality.Diagonal.typed,
      ``Derivation.HomLocality.Difference.sameChecked,
      ``Derivation.HomLocality.Edge.typed,
      ``Derivation.HomLocality.Edge.repackChecked,
      ``Derivation.HomLocality.Square.compareChecked1Lower,
      ``Derivation.HomLocality.Square.compareChecked1Upper,
      ``Derivation.HomLocality.Square.crossTyped,
      ``Derivation.HomLocality.Square.pathChecked0,
      ``Derivation.HomLocality.Square.pathChecked1]),
    (``Derivation.HomLocality.ofEnds, [``Derivation.HomLocality.Nullity.checked0,
      ``Derivation.HomLocality.Nullity.checked1,
      ``Derivation.GlobalChoice.enlargeTyped,
      ``Derivation.qinv,
      ``Derivation.Relative.Lattice.meetHTyped]),
    (``Derivation.HomLocality.separateTyped, [``Derivation.HomLocality.Square.moveTyped,
      ``Derivation.HomLocality.Square.endsTyped,
      ``Derivation.HomLocality.ofEnds]),
    (``Derivation.HomLocality.jointTyped, [``Derivation.HomLocality.Square.endsTyped,
      ``Derivation.HomEndpoints.comparisonTyped,
      ``Derivation.HomLocality.Transfer.typed,
      ``Derivation.Factor.Start.injBodyTyped,
      ``Derivation.HomLocality.ofEnds]),
    (``Derivation.HomLocality.jointSmall, [``Derivation.HomLocality.Grid.trivialChecked,
      ``Derivation.HomLocality.jointTyped]),
    (``Derivation.HomLocality.catSmallPaths, [``Derivation.HomLocality.SmallRelation.checked,
      ``Derivation.HomLocality.SmallRelation.embeddingChecked, ``Derivation.Disjunction.undo,
      ``Derivation.FamilyPaths.objectEmbedding, ``Realization.labelsTyped, ``Canonical.mapTyped,
      ``Judges.ua]),
    (``Derivation.Directed38.byDescent, [``Derivation.Directed38.stableOfSegal,
      ``Derivation.HomLocality.catSmallPaths, ``Derivation.HomLocality.jointTyped,
      ``Derivation.Directed38.ofStable, ``Derivation.NamedArrows.byDescent,
      ``Derivation.TotalContraction.extract, ``Equiv.symmTyped, ``Equiv.composeTyped])]

open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Derivation.GlueSquares.families, [``Derivation.ArrowIdentity.bySquareChecked,
      ``Derivation.GlueSquares.atPoint, ``Derivation.TotalReflection.largeTyped,
      ``Derivation.Diagram38.sameRebuild]),
    (``Derivation.GlueSquares.restriction, [``Derivation.GlueSquares.families,
      ``Derivation.Glue36.Applied.equivalence, ``Derivation.GlueSquares.pullTotal,
      ``Derivation.IteratedGlue.reindex, ``Derivation.GlueSquares.destMoveTyped,
      ``Derivation.GlueSquares.sourceMoveTyped]),
    (``Derivation.GlueSquares.path, [``Derivation.GlueSquares.preserves,
      ``Derivation.FamilyPaths.paths]),
    (``Derivation.SquareTransport.Grid.ready, [``Derivation.SquareTransport.Grid.checked, ``Derivation.GluingHorn.feTyped]),
    (``Derivation.SquareTransport.Open.typed, [``Derivation.SquareTransport.Grid.ready, ``Derivation.SquareTransport.Faces.checked,
      ``Derivation.EdgeComposition.compositionTyped1, ``Realization.allLinesTyped, ``Derivation.GlueLift.identifyTyped]),
    (``Derivation.SquareTransport.endpointTyped, [``Display.sectionAt, ``Derivation.SquareTransport.chosenTyped]),
    (``Derivation.SquareTransport.transport, [``Derivation.SquareTransport.assigned, ``Derivation.SquareTransport.Open.typed]),
    (``Derivation.SquareTransport.atPoint, [``Derivation.SquareTransport.transport, ``Derivation.SquareTransport.sub_compare]),
    (``Derivation.SquareTransport.fromFour, [``Derivation.SquareTransport.transport, ``Triangle.promoteTyped]),
    (``Derivation.HomEndpoints.Paths.pathTyped, [``Derivation.HomEndpoints.Paths.contractChecked,
      ``Derivation.HomEndpoints.Paths.radialChecked,
      ``Derivation.HomEndpoints.Paths.casesChange,
      ``Derivation.PairPaths.collapseTyped,
      ``Derivation.systemTyped]),
    (``Derivation.HomEndpoints.General.compareTyped, [``Derivation.HomEndpoints.Paths.pathTyped,
      ``Derivation.HomEndpoints.Paths.bothTyped,
      ``Derivation.totalTyped]),
    (``Derivation.HomEndpoints.comparisonTyped, [``Derivation.HomEndpoints.General.compareTyped,
      ``Derivation.HomEndpoints.sameJoint,
      ``Derivation.HomEndpoints.eachSeparate]),
    (``Derivation.Diagram38.Projection.separateHom, [``Derivation.HomEndpoints.comparisonTyped,
      ``Derivation.Diagram38.Projection.jointCat,
      ``Derivation.Diagram38.Projection.hom,
      ``FlatEquiv.mapTyped]),
    (``Derivation.NamedArrows.overEnds, [``Derivation.NamedArrows.leftAt,
      ``Derivation.NamedArrows.rightAt, ``Derivation.NamedArrows.Triples.proveChecked,
      ``Derivation.Diagram38.Change.recordPath, ``Derivation.SingletonMap.named]),
    (``Derivation.NamedArrows.compare, [``Derivation.NamedArrows.overEnds,
      ``Derivation.Diagram38.Fibers.ordinary, ``Display.pointComparisonTyped]),
    (``Derivation.NamedArrows.atConstants, [``Derivation.NamedArrows.compare,
      ``Derivation.SingletonMap.comparisonTyped]),
    (``Derivation.NamedArrows.boxed, [``Derivation.NamedArrows.atConstants,
      ``Derivation.Diagram38.Projection.hom, ``Derivation.ArrowIdentity.cylinder]),
    (``Derivation.NamedArrows.byDescent, [``Derivation.NamedArrows.boxed,
      ``Probes.Descent.locality]),
    (``Derivation.IteratedGlue.reindex, [``Derivation.IteratedGlue.atLine, ``Derivation.IteratedGlue.pullMap,
      ``Derivation.IteratedGlue.expand, ``afterAssoc]),
    (``Derivation.IteratedGlue.pullFirst, [``Derivation.IteratedGlue.reindex, ``Derivation.IteratedGlue.firstMap]),
    (``Derivation.IteratedGlue.compose, [``Derivation.IteratedGlue.combineTyped, ``Derivation.IteratedGlue.onSection,
      ``Derivation.IteratedGlue.compSection, ``Derivation.IteratedGlue.compLine]),
    (``Derivation.IteratedGlue.bridgeBeta, [``Derivation.IteratedGlue.compBeta, ``Derivation.IteratedGlue.projectBeta]),
    (``Derivation.IteratedGlue.classified, [``Derivation.IteratedGlue.pullFirst, ``Derivation.IteratedGlue.compose,
      ``Derivation.MarkedRows.classified, ``Derivation.MarkedRows.pulledFour]),
    (``Derivation.IteratedGlue.restriction, [``Derivation.IteratedGlue.classified, ``Derivation.MarkedRows.reindexFour]),
    (``Derivation.SingletonMap.evTyped,[``Derivation.SingletonMap.mapSort,
      ``Derivation.RelativeGluing.mapping]),
    (``Derivation.SingletonMap.extendTyped,[``Derivation.SingletonMap.moveTyped,
      ``Judges.transport,
      ``Derivation.Diagram38.Interval.walkAt]),
    (``Derivation.SingletonMap.sectionPathTyped,[``Derivation.SingletonMap.motiveTyped,
      ``Derivation.SingletonMap.motiveBeta,
      ``Judges.j]),
    (``Derivation.SingletonMap.evLeftTyped,[``Derivation.SingletonMap.compareTyped,
      ``Derivation.SingletonMap.sectionPathTyped,
      ``Mixed.bodyTyped]),
    (``Derivation.SingletonMap.evRightTyped,[``Derivation.SingletonMap.evExtension,
      ``Derivation.SingletonMap.centerRefl]),
    (``Derivation.SingletonMap.evEquiv,[``Derivation.SingletonMap.evLeftTyped,
      ``Derivation.SingletonMap.evRightTyped,
      ``QuasiInverse.isEquivTyped]),
    (``Derivation.SingletonMap.comparisonTyped,[``Derivation.SingletonMap.evEquiv,
      ``Derivation.SingletonMap.fixedFunctions,
      ``Derivation.Diagram38.Projection.fixedTyped,
      ``Derivation.Diagram38.Interval.constantBeta]),
    (``Derivation.SingletonMap.evaluationBeta,[``Derivation.SingletonMap.evBeta]),
    (``Derivation.Diagram38.Projection.projected, [``Derivation.Diagram38.Projection.compose,
      ``Derivation.Diagram38.Projection.along,
      ``Derivation.Diagram38.Projection.agrees,
      ``Derivation.Diagram38.Projection.flatProjection,
      ``Derivation.Diagram38.Interval.lineLeftTyped]),
    (``Derivation.Diagram38.Projection.pairConstEquiv, [``Derivation.Diagram38.Projection.productAction,
      ``Products.productTyped,
      ``Derivation.Diagram38.Interval.constantEquiv]),
    (``Derivation.Diagram38.Projection.commutes, [``Derivation.Diagram38.Projection.endsOfFrame,
      ``Derivation.Diagram38.Projection.endsOfProject,
      ``Derivation.Diagram38.Fibers.mapEnds,
      ``Derivation.Diagram38.Interval.projectSlice]),
    (``Derivation.Diagram38.Projection.onConstants, [``Derivation.Diagram38.Projection.pairConstEquiv,
      ``Derivation.Diagram38.Fibers.postAlong]),
    (``Derivation.Diagram38.Projection.hom, [``Derivation.Diagram38.Projection.projected,
      ``Derivation.Diagram38.Projection.restrict,
      ``Derivation.Diagram38.Projection.onConstants,
      ``Derivation.Diagram38.Projection.commutes,
      ``Derivation.Diagram38.Fibers.boxed,
      ``FlatEquiv.mapTyped]),
    (``Derivation.Diagram38.Change.moveTyped, [``Derivation.Diagram38.Change.sameTyped, ``Judges.transport,
      ``Judges.reverse, ``Derivation.Diagram38.RTyped]),
    (``Derivation.Diagram38.Change.recordPath, [``Derivation.Diagram38.Change.resultTyped, ``Derivation.Diagram38.Change.inst_body]),
    (``Derivation.Diagram38.Change.moveRefl, [``Derivation.Diagram38.Change.alongRefl, ``reverseRefl]),
    (``Derivation.Diagram38.Change.recordRefl, [``Derivation.Diagram38.Change.resultRefl]),
    (``Derivation.Diagram38.Change.moveCongr, [``convSub, ``Derivation.Diagram38.Change.sub_result]),
    (``Derivation.Diagram38.Change.sub_move, [``transport_sub, ``reverse_sub, ``Derivation.Diagram38.sub_R]),
    (``Derivation.SingletonMap.Fiber.ready,[``Derivation.SingletonMap.Fiber.proofChecked,
      ``Derivation.GluingHorn.feTyped]),
    (``Derivation.SingletonMap.Lines.typed,[``Derivation.SingletonMap.Lines.proofChecked,
      ``Derivation.SingletonMap.Fiber.ready,
      ``Derivation.GlobalChoice.enlargeTyped]),
    (``Derivation.SingletonMap.Base.deriveTyped,[``Derivation.SingletonMap.Base.proofChecked]),
    (``Derivation.SingletonMap.specializedTyped,[``Derivation.SingletonMap.Lines.typed,
      ``Derivation.VerticalTransport.stableTyped,
      ``Stationary.constantTyped,
      ``Derivation.GlueLift.decodeTyped]),
    (``Derivation.SingletonMap.stationaryTyped,[``Derivation.SingletonMap.specializedTyped,
      ``Derivation.GlueLift.applyGraph,
      ``Realization.inferTyped]),
    (``Derivation.SingletonMap.automatic,[``Derivation.SingletonMap.stationaryTyped,
      ``Derivation.SingletonMap.Base.deriveTyped,
      ``Triangle.promoteTyped]),
    (``Derivation.SingletonMap.interval,[``Derivation.SingletonMap.automatic,
      ``Derivation.Diagram38.Interval.walkTyped]),
    (``Derivation.SingletonMap.named,[``Derivation.SingletonMap.interval,
      ``Derivation.Diagram38.testsOfName]),
    (``Derivation.SingletonMap.marked,[``Derivation.SingletonMap.named,
      ``Derivation.MarkedNames.packTyped]),
    (``Derivation.SingletonMap.complete,[``Derivation.SingletonMap.marked,
      ``Derivation.Diagram38.packTyped]),
    (``Derivation.SingletonMap.present,[``Derivation.SingletonMap.complete,
      ``Derivation.SingletonMap.etaNames,
      ``Derivation.FamilyPaths.alongTyped,
      ``Derivation.Diagram38.RBeta]),
    (``Derivation.Diagram38.Fibers.ordinary, [``FiberComparison.comparisonTyped, ``Equiv.identityTyped]),
    (``Derivation.Diagram38.Fibers.triangle, [``boxPath, ``Descent.onPoints]),
    (``Derivation.Diagram38.Fibers.boxed, [``Derivation.Diagram38.Fibers.ordinary, ``Derivation.Diagram38.Fibers.triangle,
      ``FlatFiber.comparisonTyped, ``Equiv.symmTyped, ``Equiv.composeTyped]),
    (``Derivation.Diagram38.Fibers.commutes, [``Derivation.Diagram38.Fibers.mapEnds, ``Derivation.Diagram38.Fibers.readAxis,
      ``Derivation.Diagram38.beta, ``Derivation.SmallNames.cut, ``Derivation.Diagram38.axisName]),
    (``Derivation.Diagram38.Fibers.atEnds, [``Derivation.Diagram38.Fibers.commutes, ``Derivation.Diagram38.Fibers.boxed,
      ``Derivation.Diagram38.mapTyped, ``Derivation.Diagram38.Fibers.pTyped, ``Derivation.Diagram38.Fibers.qTyped]),
    (``Derivation.Diagram38.Fibers.postTyped, [``Derivation.Diagram38.Fibers.postAlong, ``Equiv.identityTyped,
      ``FiberComparison.comparisonTyped]),
    (``Derivation.Diagram38.Interval.contractTyped, [``Derivation.Diagram38.Interval.walkTyped,
      ``Derivation.Diagram38.Interval.Core.moveTyped,
      ``Derivation.SmallNames.rootTyped]),
    (``Derivation.Diagram38.Interval.lineEquivalenceTyped, [``Derivation.Diagram38.Interval.restrictEquiv,
      ``Derivation.Diagram38.Interval.lineLeftTyped,
      ``Derivation.Diagram38.Interval.lineRightTyped,
      ``Derivation.Diagram38.Interval.Core.checked,
      ``Ext.bodyTyped,
      ``QuasiInverse.isEquivTyped]),
    (``Derivation.Diagram38.Interval.projectEquiv, [``Derivation.Diagram38.Interval.evaluateTyped,
      ``Derivation.Diagram38.Interval.projectTyped,
      ``Derivation.Diagram38.Interval.linePathTyped,
      ``Derivation.Diagram38.Interval.lineEta]),
    (``Derivation.Diagram38.Interval.pointEquivalenceTyped, [``Derivation.Diagram38.Interval.centerEquiv,
      ``Derivation.Diagram38.Interval.pointLeftTyped,
      ``Derivation.Diagram38.Interval.pointRightTyped,
      ``Derivation.Diagram38.Interval.walkAt,
      ``Ext.bodyTyped]),
    (``Derivation.Diagram38.Interval.constantEquiv, [``Derivation.Diagram38.Interval.atCenterTyped,
      ``Derivation.Diagram38.Interval.constantTyped,
      ``Derivation.Diagram38.Interval.pointPathTyped,
      ``Derivation.Diagram38.Interval.pointRefl]),
    (``Derivation.Diagram38.Interval.evaluateSlice, [``Derivation.Diagram38.Interval.evaluateBeta,
      ``Derivation.Diagram38.Interval.sliceBeta,
      ``Derivation.Diagram38.Interval.centerBeta]),
    (``Derivation.Diagram38.Interval.projectSlice, [``Derivation.Diagram38.Interval.axisBeta,
      ``Derivation.Diagram38.Interval.constantBeta,
      ``preBeta]),
    (``Derivation.ArrowIdentity.atName, [``Derivation.ArrowIdentity.readout,
      ``Derivation.ArrowIdentity.bySquareChecked, ``Derivation.Diagram38.fromName,
      ``Derivation.Diagram38.etaTyped, ``Derivation.Diagram38.vertical]),
    (``Derivation.ArrowIdentity.cylinder, [``Derivation.ArrowIdentity.atName,
      ``Derivation.Diagram38.Reverse.withRight, ``Derivation.LineInduction.lemma34]),
    (``Derivation.ArrowIdentity.byDescent, [``Derivation.ArrowIdentity.cylinder,
      ``Probes.Descent.locality]),
    (``Derivation.Diagram38.testsOfName, [``Derivation.SmallNames.sendTyped, ``Categories.decoder,
      ``Judges.transport, ``pathOfFiber]),
    (``Derivation.Diagram38.vertical, [``Derivation.Diagram38.testsOfName, ``Realization.inferTyped,
      ``Derivation.MarkedRows.classified, ``Derivation.Glue36.Applied.choicesTyped]),
    (``Derivation.Diagram38.Reverse.leftAt, [``Derivation.Glue36.Applied.equivalence,
      ``Derivation.Diagram38.restoreAction,
      ``Derivation.Diagram38.rebuildDecode,
      ``Derivation.Diagram38.action,
      ``Derivation.Diagram38.testsTyped,
      ``Derivation.Diagram38.witnessTyped]),
    (``Derivation.Diagram38.Reverse.leftInverse, [``Derivation.Diagram38.Reverse.leftAt,
      ``Derivation.Diagram38.Reverse.leftFresh,
      ``Derivation.Diagram38.Reverse.leftPoint,
      ``Derivation.Diagram38.Reverse.returnAt,
      ``Derivation.Diagram38.Reverse.extend,
      ``Derivation.Diagram38.forwardTyped]),
    (``Derivation.Diagram38.Reverse.byDescent, [``Probes.Descent.locality,
      ``Derivation.Diagram38.Reverse.leftFresh,
      ``Derivation.Diagram38.Reverse.withRight,
      ``Derivation.Diagram38.Reverse.byGluing,
      ``QuasiInverse.isEquivTyped]),
    (``Derivation.Diagram38.rebuildDecode,[``Derivation.Diagram38.sourceBeta,
      ``Derivation.Diagram38.destBeta,
      ``Derivation.Diagram38.arrowBeta,
      ``Derivation.Glue36.Applied.bundle_eq]),
    (``Derivation.Diagram38.rebuildingTyped,[``Derivation.Diagram38.rebuildTyped,
      ``Derivation.Diagram38.arrowTyped]),
    (``Derivation.Diagram38.sameRebuild,[``Derivation.Diagram38.rebuildingTyped,
      ``Derivation.Diagram38.rebuildBeta]),
    (``Derivation.Diagram38.restoreAction,[``Derivation.Diagram38.action,
      ``Derivation.Diagram38.rebuildCongr,
      ``Derivation.Diagram38.rebuildDecode]),
    (``Derivation.Diagram38.sameFromRecord,[``Derivation.Diagram38.sameRebuild,
      ``Derivation.Diagram38.rebuildDecode,
      ``Derivation.Glue36.Applied.targetTyped]),
    (``Derivation.Diagram38.etaTyped,[``Derivation.Diagram38.Expansion.singleChecked,
      ``Derivation.Diagram38.Expansion.checked,
      ``Derivation.functionExtensionality]),
    (``Derivation.Diagram38.rebuildExpanded,[``Derivation.Diagram38.etaTyped,
      ``Derivation.Diagram38.sameRebuild]),
    (``Derivation.Glue36.Applied.sameTarget,[``Derivation.Diagram38.sameDecode,
      ``Realization.lemma31Large,
      ``Derivation.Diagram38.sameFromPath,
      ``Derivation.Diagram38.sameFromRecord]),
    (``Derivation.Glue36.Applied.independent,[``Derivation.Glue36.Applied.sameTarget,
      ``Triangle.promoteTyped]),
    (``Derivation.Diagram38.sameDecode, [``Derivation.Diagram38.Change.initial, ``Derivation.Diagram38.Change.congr,
      ``Derivation.Diagram38.decodeTyped, ``Derivation.Diagram38.Change.motiveTyped, ``Realization.lemma31Large]),
    (``Derivation.Diagram38.targetExt, [``Derivation.Diagram38.Equality.unique, ``Derivation.MarkedNames.uniqueTyped,
      ``Derivation.LiftPath.checked, ``Derivation.Diagram38.Equality.lift]),
    (``Derivation.Diagram38.fromName, [``Derivation.Diagram38.sameDecodeOfFour, ``Derivation.Diagram38.testsTyped,
      ``Derivation.Diagram38.action, ``Derivation.Diagram38.targetExt]),
    (``Derivation.Diagram38.Reverse.nameAt, [``Derivation.Diagram38.Reverse.testsAt,
      ``Derivation.Diagram38.Reverse.inspectTyped,
      ``Derivation.MarkedRows.classified,
      ``Derivation.SmallNames.classifyTyped,
      ``Derivation.Diagram38.Reverse.labelTyped]),
    (``Derivation.Diagram38.Reverse.construct, [``Derivation.Diagram38.Reverse.nameAt,
      ``Derivation.Diagram38.Reverse.variableQ]),
    (``Derivation.Diagram38.Reverse.functorTyped, [``Descent.onPoints,
      ``Derivation.Diagram38.targetTyped]),
    (``Derivation.Diagram38.Reverse.returnAt, [``Derivation.Diagram38.Reverse.evaluateAt,
      ``Derivation.Diagram38.Reverse.beta,
      ``Derivation.FamilyPaths.flatCodes]),
    (``Derivation.Diagram38.Reverse.byGluing, [``Derivation.Diagram38.Reverse.construct,
      ``Derivation.Diagram38.Reverse.criterion,
      ``Derivation.Diagram38.Reverse.leftPoint,
      ``Derivation.Diagram38.Reverse.returnAt,
      ``Derivation.Diagram38.Reverse.rightPoint,
      ``Derivation.Diagram38.Reverse.betaTop,
      ``Derivation.Diagram38.Reverse.extend,
      ``QuasiInverse.isEquivTyped,
      ``Derivation.Diagram38.forwardTyped]),
    (``Derivation.Diagram38.fromFamilyTyped, [``Derivation.Diagram38.cutTyped, ``Derivation.SmallNames.cutTyped,
      ``Derivation.Transport35.onChosen, ``Derivation.MarkedNames.packTyped, ``Derivation.Diagram38.sourceBeta,
      ``Derivation.Diagram38.destBeta, ``Derivation.Diagram38.arrowBeta]),
    (``Derivation.Diagram38.forwardTyped, [``Derivation.Diagram38.mapTyped, ``Derivation.Diagram38.readTyped,
      ``Derivation.Diagram38.testsTyped, ``Derivation.Diagram38.witnessTyped, ``Derivation.Diagram38.nameTyped]),
    (``Derivation.Diagram38.forwardAction, [``Derivation.Diagram38.forwardBeta, ``Derivation.Diagram38.beta,
      ``Derivation.Diagram38.viewBeta, ``Derivation.Diagram38.sub_output]),
    (``Derivation.Glue36.Applied.equivalence, [``Derivation.Glue36.Applied.gluePreserves,
      ``Derivation.Glue36.Applied.forGlue, ``Derivation.LineInduction.lemma34,
      ``Derivation.FamilyPaths.paths]),
    (``Derivation.Glue36.Applied.byDescent, [``Derivation.Glue36.Applied.corollary37,
      ``Probes.Descent.locality]),
    (``Derivation.Glue36.Reindex.ready,[``Derivation.Glue36.Reindex.sameChecked,
      ``Derivation.Glue36.Reindex.simplified,
      ``Derivation.GluingHorn.feTyped]),
    (``Derivation.Glue36.Stretch.ready,[``Derivation.Glue36.Reindex.ready,
      ``Derivation.Glue36.Stretch.checked]),
    (``Derivation.Glue36.Motion.shiftTyped,[``Derivation.Glue36.Window.readyTyped,
      ``Derivation.Glue36.Segments.checked01,
      ``Derivation.Glue36.Slide.checked1,
      ``Derivation.Transport35.criterionTyped,
      ``Derivation.Transport35.Combination.ready0,
      ``Derivation.Glue36.Reindex.ready,
      ``Derivation.Relative.Lattice.joinBTyped]),
    (``Derivation.Glue36.Motion.climbTyped,[``Derivation.Glue36.Window.readyTyped,
      ``Derivation.Glue36.Segments.checked10,
      ``Derivation.Glue36.Slide.checked0,
      ``Derivation.Glue36.Stretch.ready]),
    (``Derivation.Glue36.Anchor.ready,[``Derivation.Glue36.Anchor.initial,
      ``Derivation.Glue36.Anchor.inductiveReady]),
    (``Derivation.Glue36.Agreement.ready,[``Derivation.Glue36.Anchor.ready,
      ``Derivation.Glue36.Agreement.readReady]),
    (``Derivation.Glue36.Seam.ready,[``Derivation.Glue36.Agreement.ready,
      ``Derivation.Glue36.Seam.proofChecked]),
    (``Derivation.Glue36.Recover.ready,[``Derivation.Glue36.Seam.ready,
      ``Derivation.Glue36.Slot.collectChecked,
      ``Derivation.Glue36.Slot.ready]),
    (``Derivation.Glue36.Witness.ready,[``Derivation.Glue36.Recover.ready,
      ``Derivation.Glue36.Restore.proofChecked]),
    (``Derivation.Glue36.MarkRow.ready,[``Derivation.Glue36.Visible.proofChecked,
      ``Derivation.Glue36.Witness.ready,
      ``Derivation.Glue36.RowCheck.checked]),
    (``Derivation.Glue36.Family.ready1,[``Derivation.Glue36.MarkRow.ready,
      ``Derivation.Glue36.Family.proofChecked1]),
    (``Derivation.Glue36.Closing.finalTyped,[``Derivation.Glue36.Family.ready0,
      ``Derivation.Glue36.Family.ready1,
      ``Derivation.Glue36.Open.pairwiseTyped,
      ``Derivation.Glue36.Motion.replaceTyped,
      ``Derivation.Glue36.Open.throughTyped,
      ``Derivation.Glue36.Motion.shiftTyped,
      ``Derivation.MarkedRows.edgeTyped,
      ``Derivation.Glue36.Open.Components.pairBeta]),
    (``Derivation.Glue36.preservesTyped,[``Derivation.Glue36.Closing.finalTyped,
      ``Derivation.Glue36.Closing.conditionSort,
      ``Derivation.Glue36.Family.localitySort]),
    (``Derivation.Glue36.entireTyped0,[``Derivation.Glue36.preservesTyped,
      ``Derivation.Transport35.close]),
    (``Derivation.Glue36.entireTyped1,[``Derivation.Glue36.preservesTyped,
      ``Derivation.Transport35.close]),
    (``Derivation.Glue36.Applied.glueFromFour,[``Derivation.Glue36.preservesTyped,
      ``Derivation.Glue36.Applied.presents,
      ``Derivation.Glue36.Applied.classifiedWithProjection,
      ``Derivation.Glue36.Motion.replaceTyped]),
    (``Derivation.Glue36.Applied.glueByDescent,[``Derivation.Glue36.Applied.glueFromFour,
      ``Probes.Descent.locality]),
    (``Derivation.Glue36.Initial.ready0, [``Derivation.Glue36.Initial.runChecked,
      ``Derivation.Glue36.Initial.choiceChecked,
      ``Derivation.Glue36.Initial.checked0]),
    (``Derivation.Glue36.Initial.ready1, [``Derivation.Glue36.Initial.runChecked,
      ``Derivation.Glue36.Initial.choiceChecked,
      ``Derivation.Glue36.Initial.checked1]),
    (``Derivation.Glue36.Motion.mapStage, [``Derivation.Glue36.Motion.atStageOK,
      ``Derivation.Transport35.Product.linesBeta]),
    (``Derivation.Glue36.Motion.replaceTyped, [``Derivation.Glue36.Motion.mapStage,
      ``Derivation.Glue36.Motion.assignedTyped,
      ``Derivation.Glue36.Motion.climbTyped,
      ``Derivation.Glue36.Motion.zeroTyped,
      ``Derivation.Glue36.Motion.comparisonTyped,
      ``Derivation.Glue36.Open.baseTyped,
      ``Realization.allLinesTyped,
      ``Realization.inverseDataTyped,
      ``Derivation.GlueLift.identifyTyped,
      ``Derivation.Glue36.Window.selectedTyped]),
    (``Derivation.Glue36.Applied.presents, [``Derivation.Glue36.Applied.assignStage, ``Derivation.Glue36.Applied.compose,
      ``Derivation.Glue36.Applied.subPreserves, ``Derivation.Glue36.Applied.classified]),
    (``Derivation.MarkedNames.dataTyped, [``Derivation.MarkedNames.preservesSort,
      ``Derivation.MarkedNames.Open.bodySort,
      ``Derivation.MarkedNames.Open.assign,
      ``Derivation.FamilyPaths.namesAt]),
    (``Derivation.MarkedNames.packTyped, [``Derivation.MarkedNames.preservesSort,
      ``Cocart.putTyped]),
    (``Derivation.MarkedNames.preservesTyped, [``Derivation.MarkedNames.Lines.termTyped,
      ``Derivation.MarkedNames.Lines.proof0,
      ``Derivation.MarkedNames.Lines.proof1,
      ``Derivation.Promotion.DiagramTest.localProp,
      ``LocalSelection.localEdgeProp,
      ``Mixed.extTyped,
      ``Derivation.GlueLift.applyGraph]),
    (``Derivation.MarkedNames.uniqueTyped, [``Derivation.MarkedNames.Product.combineTyped,
      ``Derivation.MarkedNames.Product.checked,
      ``SubtypeTest.pairProofTyped,
      ``Derivation.MarkedNames.preservesTyped,
      ``Derivation.FamilyPaths.uniqueTyped]),
    (``Derivation.Glue36.Applied.preservesTransport, [``Derivation.Glue36.Applied.assignStage,
      ``Derivation.Glue36.Applied.subPreserves, ``Derivation.Transport35.onChosen, ``Derivation.Transport35.sweepTyped]),
    (``Derivation.Glue36.Applied.classifiedWithProjection, [``Derivation.Glue36.Applied.preservesTransport,
      ``Derivation.Glue36.Applied.bundle_eq, ``Derivation.Glue36.Applied.axisFour, ``Derivation.MarkedRows.reindexFour,
      ``Derivation.MarkedRows.classified]),
    (``Derivation.Glue36.Applied.classifiedFromFour, [``Derivation.Glue36.Applied.classifiedWithProjection,
      ``Derivation.Glue36.Applied.choicesTyped]),
    (``Derivation.SmallNames.pullTyped, [``Derivation.SmallNames.sendTyped,
      ``Derivation.SmallNames.fourTyped,
      ``Cocart.restrictTyped,
      ``Derivation.SmallNames.wk_four]),
    (``Derivation.SmallNames.cutTyped, [``whiskerTyped,
      ``afterAssoc,
      ``pathOfFiber]),
    (``Derivation.SmallNames.backTyped, [``Derivation.SmallNames.recoverTyped,
      ``Derivation.SmallNames.cutTyped,
      ``Derivation.SmallNames.retract,
      ``Derivation.FamilyPaths.alongTyped,
      ``Derivation.SmallNames.insertTyped,
      ``Derivation.SmallNames.projectTyped]),
    (``Derivation.SmallNames.classifyTyped, [``Derivation.SmallNames.smallTyped,
      ``Derivation.SmallNames.largeTyped,
      ``Categories.classifyTyped,
      ``Derivation.SmallNames.pullTyped,
      ``Derivation.SmallNames.backTyped,
      ``Derivation.SmallNames.thickTyped,
      ``Judges.mapFlat]),
    (``Derivation.Glue36.Lines.operatorTyped, [``Derivation.Glue36.Lines.small, ``Derivation.Glue36.Lines.large,
      ``Derivation.GlobalChoice.enlargeTyped, ``Derivation.functionExtensionality]),
    (``Derivation.Glue36.Open.pairwiseTyped, [``Derivation.Glue36.Lines.operatorTyped,
      ``Derivation.Glue36.Lines.zero, ``Derivation.Glue36.Lines.one, ``Derivation.Glue36.Open.onPair,
      ``Derivation.Glue36.Open.ShiftTest.atTyped, ``Derivation.Glue36.Open.mapTyped]),
    (``Derivation.Glue36.Open.baseTyped, [``Derivation.Glue36.Open.Bottom.checked,
      ``Derivation.Glue36.Open.Boundary.stationary, ``Derivation.Glue36.Open.Boundary.segalReady,
      ``Derivation.Glue36.Open.Boundary.rezkReady, ``Stationary.ruleTyped]),
    (``Derivation.Glue36.Open.alongOneTyped, [``Derivation.Glue36.Open.Boundary.pathTyped,
      ``Derivation.Glue36.Open.atTopPath, ``Derivation.Glue36.Open.Boundary.unitTyped, ``Derivation.Glue36.Open.hiBeta]),
    (``Derivation.Glue36.Applied.forGlue, [``Derivation.Glue36.Open.alongZeroTyped, ``Derivation.Glue36.Open.alongOneTyped,
      ``Derivation.Glue36.A4.pointwiseOfEnds, ``Derivation.Glue36.Applied.assigned, ``Derivation.Glue36.Open.mapTyped]),
    (``Derivation.FamilyPaths.byEndpoints, [``Derivation.LineInduction.lemma34,
      ``Derivation.Glue36.A4.pointwiseOfEnds, ``Derivation.FamilyPaths.paths]),
    (``Derivation.FamilyPaths.recover, [``Derivation.FamilyPaths.align,
      ``Derivation.FamilyPaths.paths, ``Derivation.SmallPower.proofTyped,
      ``Realization.labelsTyped, ``Derivation.GlobalChoice.enlargeTyped]),
    (``Derivation.FamilyPaths.flatEndpoints, [``Derivation.FamilyPaths.byEndpoints,
      ``Derivation.FamilyPaths.flatCodes, ``Judges.flatId]),
    (``Derivation.Glue36.Passage.resultReady, [``Derivation.Glue36.Passage.pathChecked,
      ``Derivation.Glue36.Passage.bottomChecked,
      ``Derivation.Glue36.Passage.checked,
      ``Derivation.Glue36.Passage.directChecked]),
    (``Derivation.Glue36.Open.ShiftTest.typed, [``Derivation.Glue36.Open.ShiftTest.sentTyped,
      ``Derivation.Glue36.Open.shiftReady,
      ``Derivation.Promotion.DiagramTest.pTyped]),
    (``Derivation.Glue36.Open.Through.appliedTyped, [``Derivation.Glue36.Passage.resultReady,
      ``Derivation.Glue36.Open.Through.pickTyped,
      ``Derivation.Glue36.Open.Through.startBeta,
      ``Derivation.Glue36.Open.accordReady,
      ``Derivation.Glue36.Open.climbTyped]),
    (``Derivation.Glue36.Open.throughTyped, [``Derivation.Glue36.Open.Through.appliedTyped,
      ``Derivation.Glue36.Open.Through.preservationTyped,
      ``Derivation.Glue36.Open.Through.rawBeta,
      ``Derivation.Glue36.Open.Through.finishTyped,
      ``Derivation.Glue36.Open.ShiftTest.typed,
      ``Stationary.constantTyped,
      ``Triangle.fiberSegal,
      ``Display.sectionAt]),
    (``Derivation.LineInduction.lemma34, [``Derivation.LineInduction.fromTests,
      ``Derivation.LineInduction.forward, ``Derivation.TotalContraction.restrictPoints,
      ``Derivation.PowerTransfer.criterion]),
    (``Derivation.LineInduction.fromTests, [``Derivation.LineInduction.cutTyped,
      ``Derivation.LineInduction.assembleTyped0, ``Derivation.LineInduction.assembleTyped1]),
    (``Derivation.LineInduction.everyCube, [``Derivation.LineInduction.carryData,
      ``Derivation.LineInduction.newPoints, ``Derivation.ProductLine.passageTyped,
      ``ShortAction.proofTyped, ``Derivation.TotalContraction.overPoints,
      ``Derivation.PowerSplit.step]),
    (``Derivation.Glue36.gluingTyped, [``Derivation.Glue36.Origin.ready, ``Derivation.Glue36.Open.accordReady,
      ``Derivation.Glue36.Markings.checked, ``Derivation.Relative.Lattice.joinHTyped]),
    (``Derivation.Glue36.Open.atZero, [``Derivation.Glue36.Ends.projectionTyped, ``Derivation.Glue36.Open.loBeta,
      ``Derivation.Glue36.Ends.initialChecked, ``Derivation.Matching.postTyped]),
    (``Derivation.Glue36.Open.atOne, [``Derivation.Glue36.Open.unitTyped, ``Derivation.Glue36.Open.atTip,
      ``Derivation.Glue36.Open.hiBeta, ``Derivation.Glue36.Ends.finalChecked, ``Derivation.Glue36.upperChecked]),
    (``Derivation.Glue36.A4.casesTyped, [``Derivation.Glue36.A4.sectionReady, ``Derivation.Glue36.A4.testTyped,
      ``Derivation.Glue36.A4.checked, ``Derivation.Other.sumChecked]),
    (``Derivation.Glue36.A4.pointwiseOfEnds, [``Derivation.Glue36.A4.casesTyped, ``Derivation.Glue36.A4.Test.small,
      ``Derivation.Glue36.A4.Test.large, ``Derivation.Glue36.A4.flatCell, ``Derivation.TotalContraction.testAtTyped]),
    (``Derivation.Transport35.Square.ready, [``Derivation.Transport35.Square.checked,
      ``Derivation.GluingHorn.feTyped,
      ``Derivation.Transport35.Square.proof,
      ``Derivation.Transport35.Square.sweep]),
    (``Derivation.Transport35.Combination.ready0, [``Derivation.Transport35.Faces.checked0,
      ``Derivation.Transport35.Combination.checked0,
      ``Derivation.Transport35.Sweep.checked0,
      ``Derivation.Transport35.Square.ready]),
    (``Derivation.Transport35.sendTyped0, [``Derivation.Transport35.checkAt,
      ``Derivation.Transport35.send,
      ``Derivation.Transport35.transport]),
    (``Derivation.Transport35.chooseTyped0, [``Derivation.Transport35.checkAt,
      ``Derivation.Transport35.choose,
      ``Derivation.Transport35.selected]),
    (``Derivation.Transport35.arbitraryTyped0, [``Derivation.Transport35.sweepTyped,
      ``Derivation.Transport35.onAll,
      ``Derivation.Transport35.Product.markBeta,
      ``Derivation.Transport35.Combination.typed,
      ``Derivation.EdgeComposition.compositionTyped0]),
    (``Derivation.Transport35.transportTyped0, [``Derivation.Transport35.sweepTyped,
      ``Derivation.Transport35.onChosen,
      ``Derivation.Transport35.Product.selectTyped,
      ``Derivation.Transport35.Product.verticalTyped,
      ``Derivation.Transport35.Product.linesBeta,
      ``Derivation.Transport35.Product.startBeta,
      ``Derivation.EdgeComposition.compositionTyped0,
      ``Derivation.Promotion.DiagramTest.pTyped]),
    (``Derivation.Transport35.Combination.ready1, [``Derivation.Transport35.Faces.checked1,
      ``Derivation.Transport35.Combination.checked1,
      ``Derivation.Transport35.Sweep.checked1,
      ``Derivation.Transport35.Square.ready]),
    (``Derivation.Transport35.sendTyped1, [``Derivation.Transport35.checkAt,
      ``Derivation.Transport35.send,
      ``Derivation.Transport35.transport]),
    (``Derivation.Transport35.chooseTyped1, [``Derivation.Transport35.checkAt,
      ``Derivation.Transport35.choose,
      ``Derivation.Transport35.selected]),
    (``Derivation.Transport35.arbitraryTyped1, [``Derivation.Transport35.sweepTyped,
      ``Derivation.Transport35.onAll,
      ``Derivation.Transport35.Product.markBeta,
      ``Derivation.Transport35.Combination.typed,
      ``Derivation.EdgeComposition.compositionTyped1]),
    (``Derivation.Transport35.transportTyped1, [``Derivation.Transport35.sweepTyped,
      ``Derivation.Transport35.onChosen,
      ``Derivation.Transport35.Product.selectTyped,
      ``Derivation.Transport35.Product.verticalTyped,
      ``Derivation.Transport35.Product.linesBeta,
      ``Derivation.Transport35.Product.startBeta,
      ``Derivation.EdgeComposition.compositionTyped1,
      ``Derivation.Promotion.DiagramTest.pTyped]),
    (``Derivation.EdgeComposition.lowerAtTyped,[``Derivation.EdgeComposition.clipReady,
      ``Derivation.EdgeComposition.nestReady,
      ``Derivation.EdgeComposition.factorsReady,
      ``Derivation.GluingHorn.boundChecked]),
    (``Derivation.EdgeComposition.expansionTyped,[``Derivation.EdgeComposition.lowerAtTyped,
      ``Derivation.EdgeComposition.markTyped,
      ``Derivation.EdgeComposition.piTyped,
      ``Derivation.EdgeComposition.inheritsTyped]),
    (``Derivation.EdgeComposition.tapeTyped,[``Derivation.EdgeComposition.expansionTyped,
      ``Derivation.EdgeComposition.exchangeTyped]),
    (``Derivation.EdgeComposition.recognizeTyped,[``Derivation.RelativeGluing.diagonalRuleTyped,
      ``Derivation.RelativeGluing.localRuleTyped,
      ``Derivation.EdgeComposition.curryTyped]),
    (``Derivation.EdgeComposition.comparisonTyped,[``Derivation.EdgeComposition.tapeTyped,
      ``Derivation.EdgeComposition.recognizeTyped,
      ``Derivation.EdgeComposition.compareTwoChecked]),
    (``Derivation.EdgeComposition.criteriaTyped,[``Derivation.EdgeComposition.rightTyped,
      ``Derivation.EdgeComposition.facesTyped,
      ``Derivation.EdgeComposition.comparisonTyped]),
    (``Derivation.EdgeComposition.Outer.cocartTyped,[``Derivation.EdgeComposition.frontTyped,
      ``Derivation.EdgeComposition.Inner.composeTyped,
      ``Derivation.EdgeComposition.Outer.Corner.pathTyped,
      ``Derivation.EdgeComposition.Outer.Cocart.resultBeta]),
    (``Derivation.EdgeComposition.Outer.representTyped,[``Derivation.Matching.readTyped,
      ``Derivation.Matching.sideTyped,
      ``Derivation.EdgeComposition.curryTyped]),
    (``Derivation.EdgeComposition.Outer.transferTyped,[``Derivation.EdgeComposition.Outer.cocartTyped,
      ``Derivation.EdgeComposition.Outer.initialTyped,
      ``Derivation.EdgeComposition.Outer.sideTyped,
      ``Derivation.Matching.preTyped]),
    (``Derivation.EdgeComposition.Outer.markedTyped,[``Derivation.EdgeComposition.Outer.transferTyped,
      ``Derivation.EdgeComposition.Outer.representTyped,
      ``Derivation.EdgeComposition.Outer.secondTyped,
      ``Derivation.Matching.applyOrderTyped]),
    (``Derivation.EdgeComposition.squaresTyped,[``Derivation.EdgeComposition.Outer.markedTyped,
      ``Derivation.EdgeComposition.criteriaTyped,
      ``Derivation.Promotion.Squares.overEdgeTyped,
      ``Derivation.EdgeComposition.ViaSquare.fillerTyped]),
    (``Derivation.EdgeComposition.compositionTyped0,[``Derivation.EdgeComposition.ViaSquare.squares,
      ``Derivation.EdgeComposition.Total.restore0,
      ``Derivation.EdgeComposition.Unsort.checked0,
      ``Triangle.retractionTyped,
      ``Derivation.functionExtensionality,
      ``Derivation.EdgeComposition.Goal.beta]),
    (``Derivation.EdgeComposition.compositionTyped1,[``Derivation.EdgeComposition.ViaSquare.squares,
      ``Derivation.EdgeComposition.Total.restore1,
      ``Derivation.EdgeComposition.Unsort.checked1,
      ``Triangle.retractionTyped,
      ``Derivation.GlobalChoice.enlargeTyped,
      ``Derivation.EdgeComposition.Goal.beta]),
    (``Derivation.PowerSplit.compatibleTyped, [``Derivation.PowerSplit.etaProofChecked0,
      ``Derivation.PowerSplit.etaProofChecked1, ``Derivation.PowerSplit.namedTyped]),
    (``Derivation.PowerSplit.square, [``Derivation.PowerSplit.atTerms, ``Derivation.PowerSplit.beta]),
    (``Derivation.PowerSplit.step, [``Derivation.PowerSplit.compatibleTyped,
      ``Derivation.PowerSplit.square, ``Derivation.PowerSplit.sendTyped,
      ``Derivation.PowerTransfer.allDims]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.At.action0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Action.actChecked0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.packetBeta,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.constantTyped0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.proofTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compared0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compareLeft0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compareRight0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Compute.run,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.squareTyped0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.promote0, [``Derivation.Promotion.Rho.Outer.Ordinary.solve0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.previousTyped0,
      ``Derivation.Promotion.Rho.Outer.Cancel.termTyped, ``Derivation.Promotion.Rho.Pullback.Standard.comparison0,
      ``Derivation.Promotion.Rho.Literal.applyRestriction, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.At.action1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Action.actChecked1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.packetBeta,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.constantTyped1]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Apply.pathTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.proofTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compared1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compareLeft1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.compareRight1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Compute.run,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.squareTyped1]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.promote1, [``Derivation.Promotion.Rho.Outer.Ordinary.solve1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.triangleTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Slots.previousTyped1,
      ``Derivation.Promotion.Rho.Outer.Cancel.termTyped, ``Derivation.Promotion.Rho.Pullback.Standard.comparison1,
      ``Derivation.Promotion.Rho.Literal.applyRestriction, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped1]),
    (``Derivation.PowerTransfer.allDims, [``Derivation.PowerTransfer.power,
      ``Derivation.PowerTransfer.Strict.powered, ``Derivation.PowerTransfer.transfer,
      ``FiberComparison.comparisonTyped, ``Derivation.TotalContraction.moveTyped]),
    (``Derivation.PowerTransfer.criterion, [``Derivation.PowerTransfer.tests,
      ``Derivation.TotalContraction.zero, ``Derivation.TotalContraction.flatContract]),
    (``Derivation.EdgeComposition.Front.eliminateReady, [``Derivation.GluingHorn.pairChecked, ``Derivation.EdgeComposition.Front.centerReady]),
    (``Derivation.EdgeComposition.Front.wholeReady, [``Derivation.EdgeComposition.Front.eliminateReady, ``Derivation.Slice.inverseLawTyped]),
    (``Derivation.EdgeComposition.frontTyped, [``Derivation.EdgeComposition.Front.wholeReady,
      ``Derivation.EdgeComposition.Front.rightReady, ``Derivation.qinv]),
    (``Derivation.TotalContraction.restrictPoints, [``Derivation.TotalReflection.smallTyped,
      ``Derivation.TotalReflection.largeTyped, ``FlatPi.lamTyped]),
    (``Derivation.TotalContraction.overPoints, [``Derivation.TotalContraction.reachChecked0,
      ``Derivation.TotalContraction.reachChecked1, ``Derivation.TotalContraction.graphAtChecked0,
      ``Derivation.TotalContraction.graphAtChecked1, ``Derivation.TotalContraction.transfer]),
    (``Derivation.TotalContraction.zeroTest, [``Derivation.TotalContraction.overPoints,
      ``Derivation.TotalContraction.flatContract, ``Derivation.GlobalChoice.enlargeTyped,
      ``FlatFiber.comparisonTyped, ``FlatPi.appTyped]),
    (``Derivation.EdgeComposition.Inner.supportTyped, [``Derivation.GluingHorn.faceOpChecked, ``Derivation.GluingHorn.fullExtChecked]),
    (``Derivation.EdgeComposition.Inner.unionTyped, [``Derivation.RelativeGluing.relativeSumTyped,
      ``Derivation.EdgeComposition.Inner.supportTyped, ``Derivation.EdgeComposition.Inner.sectionTyped,
      ``Derivation.EdgeComposition.Inner.contractionReady, ``Derivation.Promotion.DiagramTest.proofTyped]),
    (``Derivation.EdgeComposition.rightTyped, [``Derivation.EdgeComposition.Inner.unionTyped, ``Derivation.EdgeComposition.Side.seeReady,
      ``Derivation.EdgeComposition.Side.ontoReady, ``Derivation.EdgeComposition.Inner.sideTyped]),
    (``Derivation.ProductLine.passageTyped, [``Derivation.ProductLine.hornTyped,
      ``Derivation.ProductLine.lowerTyped, ``Derivation.ProductLine.rezkTyped,
      ``Derivation.ProductLine.segalTyped, ``Derivation.SectionProduct.liftAllTyped]),
    (``Derivation.ProductLine.proofTyped, [``Derivation.ProductLine.passageTyped,
      ``Derivation.ProductLine.comparisonTyped, ``Realization.inverseDataTyped,
      ``Derivation.SectionProduct.sendAllTyped, ``ShortAction.proofTyped]),
    (``Derivation.VerticalTransport.action, [``Derivation.VerticalTransport.corollary,
      ``Derivation.VerticalTransport.atPoint, ``Derivation.MarkedRows.lineLiftOfLocal,
      ``Derivation.MarkedRows.linePreservesOfLocal]),
    (``Derivation.VerticalTransport.byDescent, [``Derivation.VerticalTransport.corollary,
      ``Probes.Descent.locality, ``Derivation.MarkedRows.lineLiftOfLocal,
      ``Derivation.MarkedRows.linePreservesOfLocal]),
    (``Derivation.VerticalTransport.extReady, [``Derivation.VerticalTransport.lineChecked, ``Derivation.GluingHorn.feTyped]),
    (``Derivation.VerticalTransport.corollary, [``Derivation.MarkedRows.projectionMorphism, ``Realization.inferTyped,
      ``Derivation.VerticalTransport.Open.complete, ``Derivation.VerticalTransport.extReady, ``Stationary.constantTyped]),
    (``Derivation.VerticalTransport.atPoint, [``Categories.tailTyped, ``Derivation.VerticalTransport.travel]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.atInterval,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Open.boundaryTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.mapChecked0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.commuteChecked0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.computes,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.frontTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.deriveChecked0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.startTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.startBeta0, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fromTotalTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fromSectionsTyped0, ``Derivation.Promotion.Rho.Pullback.turnReady0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.atInterval,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Open.boundaryTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.mapChecked1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.commuteChecked1]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.retainedTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.rhoTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.computes,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.frontTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fullTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.deriveChecked1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.startTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.startBeta1, ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fromTotalTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Seam.Joint.fromSectionsTyped1, ``Derivation.Promotion.Rho.Pullback.turnReady1]),
    (``Derivation.Promotion.Rho.Outer.Cancel.termTyped, [``Derivation.Promotion.Rho.Outer.Cancel.checked, ``Derivation.Promotion.Rho.Outer.Cancel.reflectChecked,
      ``Derivation.qinv]),
    (``Derivation.SectionProduct.productTyped, [``Derivation.MarkedRows.forthChecked, ``Derivation.MarkedRows.backChecked, ``Derivation.qinv]),
    (``Derivation.SectionProduct.markTyped, [``Derivation.Relative.strongChecked, ``Derivation.Distribute.lawTyped, ``Derivation.Distribute.reverseTyped]),
    (``Derivation.SectionProduct.lineTyped, [``Derivation.SectionProduct.productTyped, ``Derivation.SectionProduct.markTyped,
      ``Derivation.RelativeGluing.diagonalRuleTyped, ``Derivation.RelativeGluing.localRuleTyped]),
    (``Derivation.SectionProduct.liftAllTyped, [``Derivation.SectionProduct.lineTyped, ``Derivation.SectionProduct.keepChecked,
      ``Derivation.SectionProduct.liftReady, ``Derivation.SectionProduct.chosenReady]),
    (``Derivation.SectionProduct.sendAllTyped, [``Derivation.SectionProduct.lineTyped, ``Derivation.SectionProduct.splitReady,
      ``Derivation.SectionProduct.actionReady, ``LocalSelection.reattach]),
    (``Derivation.MarkedRows.verticalTyped,[``Derivation.RelativeGluing.restrictions,``Derivation.RelativeGluing.useFibersTyped,
      ``Derivation.GluingHorn.rowTyped]),
    (``Derivation.MarkedRows.productTyped,[``Derivation.MarkedRows.forthChecked,``Derivation.MarkedRows.backChecked,``Derivation.GluingHorn.feTyped,``Derivation.qinv]),
    (``Derivation.MarkedRows.gateAtTyped,[``Derivation.MarkedRows.productTyped,``Derivation.MarkedRows.retractsTyped]),
    (``Derivation.MarkedRows.columnTyped,[``Derivation.MarkDistribution.fiberTyped,``Derivation.MarkedRows.moveTyped]),
    (``Derivation.MarkedRows.generalTyped,[``Derivation.MarkedRows.columnTyped,``Derivation.MarkedRows.agreementChecked]),
    (``Derivation.MarkedRows.diagramTyped,[``Derivation.MarkedRows.generalTyped,``Derivation.MarkDistribution.displayTyped,
      ``Derivation.MarkedRows.restrictTyped,``Derivation.MarkedRows.gatePiReady]),
    (``Derivation.MarkedRows.guidedTyped,[``Derivation.MarkedRows.diagramTyped,``Derivation.MarkedRows.gateAtTyped,
      ``Derivation.MarkedRows.verticalTyped,``Derivation.MarkedRows.simpleTyped,``Derivation.RelativeGluing.sumAtTyped]),
    (``Derivation.MarkedRows.edgeTyped,[``Derivation.RelativeGluing.diagonalRuleTyped,``Derivation.RelativeGluing.localRuleTyped,
      ``Derivation.RelativeGluing.diagonalCutTyped,``Derivation.MarkedRows.guidedTyped,``Derivation.MarkedRows.gateTyped,
      ``Derivation.MarkedRows.pullChecked]),
    (``Derivation.MarkedRows.lineLiftOfLocal,[``Derivation.MarkedRows.supplyChecked,``Derivation.MarkedRows.edgeTyped,
      ``Derivation.MarkedRows.chooseReady]),
    (``Derivation.MarkedRows.linePreservesOfLocal,[``Derivation.MarkedRows.supplyChecked,``Derivation.MarkedRows.edgeTyped,
      ``Derivation.MarkedRows.arbitraryChecked,``LocalSelection.reattach]),
    (``Derivation.MarkedRows.classified,[``Derivation.MarkedRows.lineLiftOfLocal,``Derivation.MarkedRows.linePreservesOfLocal,
      ``Derivation.MarkedRows.throughGraph,``Derivation.GlueLift.openSelection,``Realization.allLinesTyped]),
    (``Derivation.MarkedRows.classifiedByDescent,[``Derivation.MarkedRows.classified,``Probes.Descent.locality]),
    (``Derivation.MarkedRows.onDecoder,[``Derivation.MarkedRows.classifiedByDescent,``Categories.decoder,``Derivation.GlueLift.keepsIdentity]),
    (``Derivation.MarkedRows.reindexFour, [``Cocart.restrictTyped, ``Cocart.congrAct]),
    (``Derivation.MarkedRows.pulledFour, [``Derivation.MarkedRows.reindexFour, ``Derivation.MarkedRows.pulledTyped]),
    (``Derivation.MarkedRows.projectionMorphism, [``Derivation.MarkedRows.throughGraph, ``Derivation.MarkedRows.pulledFour,
      ``Derivation.MarkedRows.projectTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv0, [``Derivation.Promotion.Rho.Outer.comparisonTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.decomposeTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.beta0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.overTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.commutesTyped0, ``Derivation.Promotion.Rho.Outer.Ordinary.pathChecked0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Context.comparePathTyped0]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge0, [``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge, ``Derivation.Promotion.Rho.Outer.Ordinary.etaBeta,
      ``Derivation.Promotion.Rho.Actual.leftReady0, ``Derivation.Promotion.Rho.Pullback.Standard.forgetEdgeTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped0, [``Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv0, ``Derivation.Promotion.Rho.Outer.Ordinary.overTyped0,
      ``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge0, ``Derivation.Promotion.Rho.Outer.Ordinary.Parameters.assignment,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Parameters.instantiate, ``Derivation.Promotion.Rho.Outer.Fibers.markedTyped0,
      ``Derivation.Promotion.Rho.Actual.carryReady0, ``Derivation.totalTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv1, [``Derivation.Promotion.Rho.Outer.comparisonTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.decomposeTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.beta1]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.overTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.commutesTyped1, ``Derivation.Promotion.Rho.Outer.Ordinary.pathChecked1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Context.comparePathTyped1]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge1, [``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge, ``Derivation.Promotion.Rho.Outer.Ordinary.etaBeta,
      ``Derivation.Promotion.Rho.Actual.leftReady1, ``Derivation.Promotion.Rho.Pullback.Standard.forgetEdgeTyped]),
    (``Derivation.Promotion.Rho.Outer.Ordinary.fixedTyped1, [``Derivation.Promotion.Rho.Outer.Ordinary.decomposeEquiv1, ``Derivation.Promotion.Rho.Outer.Ordinary.overTyped1,
      ``Derivation.Promotion.Rho.Outer.Ordinary.firstEdge1, ``Derivation.Promotion.Rho.Outer.Ordinary.Parameters.assignment,
      ``Derivation.Promotion.Rho.Outer.Ordinary.Parameters.instantiate, ``Derivation.Promotion.Rho.Outer.Fibers.markedTyped1,
      ``Derivation.Promotion.Rho.Actual.carryReady1, ``Derivation.totalTyped]),
    (``Derivation.MarkedRows.coherentOpen, [``Derivation.MarkedRows.Variables.liftOK, ``Derivation.MarkedRows.choice]),
    (``Derivation.MarkedRows.preservesOpen, [``Derivation.MarkedRows.Variables.projOK, ``Derivation.MarkedRows.projEq, ``Realization.allLinesTyped]),
    (``Derivation.MarkedRows.projectTyped, [``Derivation.MarkedRows.pulledTyped, ``Derivation.MarkedRows.glAtTyped, ``Derivation.MarkedRows.bodyBeta]),
    (``Derivation.MarkedRows.throughGraph, [``Derivation.GlueLift.openSelection, ``Derivation.RelativeGluing.large, ``Derivation.RelativeGluing.restrictSquare,
      ``Derivation.MarkedRows.coherentOpen, ``Derivation.MarkedRows.preservesOpen]),
    (``ShortAction.naturalShortTyped, [``ShortAction.liftedTyped, ``Derivation.Arrow.pathBodyTyped, ``ShortAction.topBeta, ``ShortAction.botBeta]),
    (``ShortAction.naturalDiagTyped, [``ShortAction.carriedTyped, ``ShortAction.diagBeta]),
    (``ShortAction.proofTyped, [``ShortAction.mainTyped, ``ShortAction.naturalShortTyped, ``ShortAction.naturalDiagTyped,
      ``TransportFactor.proofTyped, ``TransportHorn.shortTyped, ``TransportStart.Action.operationTyped,
      ``Derivation.Arrow.linesTyped, ``Derivation.Arrow.reflectTyped, ``Derivation.Arrow.sendTyped]),
    (``Derivation.Promotion.Rho.Outer.anyTyped0, [``Derivation.Promotion.Rho.Outer.Open.bothChecked0, ``Derivation.PairPaths.coneTyped0,
      ``Derivation.identitySystem]),
    (``Derivation.Promotion.Rho.Outer.splitTyped0, [``Derivation.Promotion.Rho.Outer.anyTyped0, ``Derivation.Promotion.Rho.Outer.relationTyped0,
      ``Derivation.Promotion.Rho.Outer.splitChecked0, ``Derivation.Promotion.Rho.Actual.decomposeReady0,
      ``Derivation.Vertical.liftTyped, ``Derivation.totalTyped]),
    (``Derivation.Promotion.Rho.Outer.regroupTyped0, [``Derivation.Promotion.Rho.Outer.arrangedReady0, ``Derivation.Promotion.Rho.Outer.groupedReady0,
      ``Derivation.Promotion.Rho.Outer.reorderLChecked0, ``Derivation.Promotion.Rho.Outer.reorderRChecked0,
      ``Derivation.Promotion.Rho.Outer.regroupChecked0, ``Derivation.qinv]),
    (``Derivation.Promotion.Rho.Outer.comparisonTyped0, [``Derivation.Promotion.Rho.Outer.splitTyped0, ``Derivation.Promotion.Rho.Outer.regroupTyped0,
      ``Derivation.Promotion.Rho.Outer.compareChecked0, ``Derivation.Promotion.Rho.Actual.composeTyped0]),
    (``Derivation.Promotion.Rho.Outer.anyTyped1, [``Derivation.Promotion.Rho.Outer.Open.bothChecked1, ``Derivation.PairPaths.coneTyped1,
      ``Derivation.identitySystem]),
    (``Derivation.Promotion.Rho.Outer.splitTyped1, [``Derivation.Promotion.Rho.Outer.anyTyped1, ``Derivation.Promotion.Rho.Outer.relationTyped1,
      ``Derivation.Promotion.Rho.Outer.splitChecked1, ``Derivation.Promotion.Rho.Actual.decomposeReady1,
      ``Derivation.Vertical.liftTyped, ``Derivation.totalTyped]),
    (``Derivation.Promotion.Rho.Outer.regroupTyped1, [``Derivation.Promotion.Rho.Outer.arrangedReady1, ``Derivation.Promotion.Rho.Outer.groupedReady1,
      ``Derivation.Promotion.Rho.Outer.reorderLChecked1, ``Derivation.Promotion.Rho.Outer.reorderRChecked1,
      ``Derivation.Promotion.Rho.Outer.regroupChecked1, ``Derivation.qinv]),
    (``Derivation.Promotion.Rho.Outer.comparisonTyped1, [``Derivation.Promotion.Rho.Outer.splitTyped1, ``Derivation.Promotion.Rho.Outer.regroupTyped1,
      ``Derivation.Promotion.Rho.Outer.compareChecked1, ``Derivation.Promotion.Rho.Actual.composeTyped1]),
    (``Derivation.TotalReflection.smallTyped, [``Derivation.TotalReflection.proofSmall, ``Derivation.TotalReflection.criterionChecked]),
    (``Derivation.TotalReflection.largeTyped, [``Derivation.TotalReflection.proofLarge, ``Derivation.TotalReflection.criterionChecked]),
    (``Derivation.TotalReflection.flatSmall, [``Derivation.TotalReflection.testSmall, ``Derivation.TotalReflection.smallTyped]),
    (``Derivation.TotalReflection.flatLarge, [``Derivation.TotalReflection.testLarge, ``Derivation.TotalReflection.largeTyped]),
    (``Derivation.MarkedRows.underTyped, [``Derivation.LocalFamilies.sigmaTyped, ``Derivation.LocalFamilies.piTyped,
      ``Derivation.RelativeGluing.localIdTyped]),
    (``Derivation.MarkedRows.simpleTyped, [``Derivation.RelativeGluing.atFiberTyped, ``Derivation.MarkedRows.underTyped]),
    (``Derivation.Arrow.apTyped, [``Derivation.Arrow.stepTyped, ``Derivation.Arrow.revTyped, ``Derivation.Limits.cancelReady]),
    (``Derivation.Arrow.combinedTyped, [``Derivation.Slice.extendTyped, ``Derivation.totalTyped, ``Derivation.Factor.compositeTyped]),
    (``Derivation.Arrow.outTyped, [``Derivation.postTyped, ``Derivation.Arrow.apTyped, ``Derivation.Arrow.combinedTyped]),
    (``Derivation.Arrow.linesTyped, [``Derivation.Arrow.flipTyped, ``Derivation.Arrow.outTyped, ``Derivation.Arrow.decoratedTyped]),
    (``Derivation.MarkedRows.useGateReady, [``Derivation.GluingHorn.recoverTyped, ``Derivation.MarkedRows.useGateChecked]),
    (``Derivation.MarkedRows.gateTyped, [``Derivation.GluingHorn.boundChecked, ``Derivation.MarkedRows.useGateReady,
      ``Derivation.MarkedRows.gateChecked]),
    (``Derivation.DiagonalCut.straightReady, [``Derivation.Relative.splitChecked, ``Derivation.DiagonalCut.pointChecked]),
    (``Derivation.DiagonalCut.seeReady, [``Derivation.Relative.identifyReady, ``Derivation.GluingHorn.pairChecked]),
    (``Derivation.DiagonalCut.ontoReady, [``Derivation.Matching.normChecked, ``Derivation.GluingHorn.feTyped]),
    (``Derivation.DiagonalCut.evalTyped, [``Derivation.DiagonalCut.seeReady, ``Derivation.DiagonalCut.straightReady,
      ``Derivation.DiagonalCut.ontoReady, ``Derivation.Matching.invTyped]),
    (``Derivation.DiagonalCut.compareTyped, [``Derivation.DiagonalCut.evalTyped, ``Derivation.Matching.squareTyped]),
    (``Derivation.DiagonalCut.denseTyped, [``Derivation.DiagonalCut.lowReady, ``Derivation.DiagonalCut.estimateChecked,
      ``Derivation.GluingHorn.LocalCut.typed]),
    (``Derivation.RelativeGluing.diagonalCutTyped, [``Derivation.DiagonalCut.compareTyped, ``Derivation.DiagonalCut.denseTyped]),
    (``Derivation.Matching.sideTyped, [``Derivation.Matching.seeReady, ``Derivation.Matching.ontoReady, ``Derivation.Matching.originReady]),
    (``Derivation.Matching.encodeTyped, [``Derivation.Matching.curryTyped, ``Derivation.Matching.sideTyped, ``Derivation.Matching.readTyped]),
    (``Derivation.Matching.pointTyped, [``Derivation.Matching.basedTyped, ``Derivation.Matching.readTyped]),
    (``Derivation.Matching.frontTyped, [``Derivation.Matching.atPathChecked, ``Derivation.Matching.transportChecked]),
    (``Derivation.Matching.diagramTyped, [``Derivation.Matching.atOrderChecked, ``Derivation.Matching.transportChecked]),
    (``Derivation.Matching.firstTyped, [``Derivation.Matching.markTyped, ``Derivation.Matching.frontTyped, ``Derivation.Matching.squareTyped]),
    (``Derivation.Matching.secondTyped, [``Derivation.Matching.pointTyped, ``Derivation.Matching.encodeTyped,
      ``Derivation.Matching.diagramTyped, ``Derivation.Matching.squareTyped]),
    (``Derivation.RelativeGluing.diagonalRuleTyped, [``Derivation.FixedEdge.fixedTyped, ``Derivation.Matching.firstTyped,
      ``Derivation.Matching.secondTyped, ``Derivation.Matching.testBeta]),
    (``Derivation.RelativeGluing.localRuleTyped, [``Derivation.FixedEdge.localTyped, ``Derivation.Matching.firstTyped,
      ``Derivation.Matching.secondTyped, ``Derivation.Matching.testBeta]),
    (``Derivation.Distribute.splitTyped,[``Derivation.Distribute.leftReady,``Derivation.Distribute.rightReady,``Derivation.ShortSeam.ready,``Derivation.qinv]),
    (``Derivation.Distribute.lawTyped,[``Derivation.Distribute.splitTyped,``Derivation.Distribute.byEquivReady]),
    (``Derivation.Distribute.assocTyped,[``Derivation.Distribute.Nest.assocChecked,``Derivation.qinv]),
    (``Derivation.Distribute.swapTyped,[``Derivation.Distribute.Switch.swapChecked,``Derivation.qinv]),
    (``Derivation.Distribute.reverseTyped,[``Derivation.GluingHorn.feTyped,``Derivation.qinv]),
    (``Derivation.MarkDistribution.sumTyped,[``Derivation.Distribute.lawTyped,``Derivation.Distribute.assocTyped,``Derivation.Distribute.swapTyped,
      ``Derivation.PairPaths.proofTyped0,``Derivation.Distribute.sumTyped,``Derivation.Distribute.piTyped]),
    (``Derivation.MarkDistribution.powerTyped,[``Derivation.Relative.strongChecked,``Derivation.Distribute.reverseTyped,``Derivation.Distribute.lawTyped]),
    (``Derivation.MarkDistribution.fiberTyped,[``Derivation.MarkDistribution.eraseTyped,``Derivation.MarkDistribution.Small.inductionChecked,``Derivation.MarkDistribution.sumTyped]),
    (``Derivation.MarkDistribution.displayTyped,[``Derivation.MarkDistribution.sumTyped,``Derivation.MarkDistribution.powerTyped,``Probes.Comparison.etaTyped]),
    (``TransportHorn.shortTyped, [``Derivation.ShortEdges.proofTyped,
      ``Derivation.Slice.extendTyped, ``TransportHorn.testBeta]),
    (``TransportHorn.proofTyped, [``Derivation.Vertical.liftTyped,
      ``TransportFactor.proofTyped,
      ``Derivation.ShortEdges.proofTyped,
      ``Derivation.ShortEdges.firstβ,
      ``Derivation.HornSpan.solveTyped,
      ``Derivation.Limits.cancelReady,
      ``TransportHorn.outputBeta]),
    (``Derivation.Promotion.Rho.Pullback.ready0, [``Derivation.Promotion.Rho.Pullback.checked0, ``Derivation.Promotion.Rho.Pullback.identityTyped,
      ``Display.embedGetTyped]),
    (``Derivation.Promotion.Rho.Pullback.Standard.comparison0, [``Derivation.Promotion.Rho.Pullback.assembledReady0, ``Derivation.Promotion.Rho.Pullback.Standard.equivalent0,
      ``Derivation.Promotion.Rho.Pullback.ready0, ``Derivation.Promotion.Rho.Pullback.Standard.Variables.mapTyped0,
      ``Derivation.Promotion.Rho.Pullback.Standard.newBeta, ``Derivation.Promotion.Rho.Pullback.Standard.oldBeta,
      ``Derivation.Promotion.Rho.Pullback.stepChecked0, ``Derivation.Promotion.Rho.Pullback.turnReady0,
      ``Derivation.Promotion.Rho.Pullback.cornerReady]),
    (``Derivation.Promotion.Rho.Pullback.Standard.preserves0, [``Derivation.Promotion.Rho.Pullback.Standard.first, ``Derivation.Promotion.Rho.Pullback.Standard.preserveTyped,
      ``Derivation.Promotion.Rho.Pullback.Standard.map0, ``Derivation.Promotion.Rho.Pullback.Standard.arrow0]),
    (``Derivation.Promotion.Rho.Pullback.Standard.restrict0, [``Derivation.Promotion.Rho.Pullback.Standard.comparison0, ``Derivation.Promotion.Rho.Pullback.Standard.preserves0,
      ``Derivation.Promotion.Rho.Pullback.postReady0, ``Derivation.Promotion.Rho.Pullback.Standard.combine,
      ``Derivation.Promotion.Rho.Literal.applyRestriction, ``Derivation.Promotion.Rho.Family.applyRule]),
    (``Derivation.Promotion.Rho.Pullback.ready1, [``Derivation.Promotion.Rho.Pullback.checked1, ``Derivation.Promotion.Rho.Pullback.identityTyped,
      ``Display.embedGetTyped]),
    (``Derivation.Promotion.Rho.Pullback.Standard.comparison1, [``Derivation.Promotion.Rho.Pullback.assembledReady1, ``Derivation.Promotion.Rho.Pullback.Standard.equivalent1,
      ``Derivation.Promotion.Rho.Pullback.ready1, ``Derivation.Promotion.Rho.Pullback.Standard.Variables.mapTyped1,
      ``Derivation.Promotion.Rho.Pullback.Standard.newBeta, ``Derivation.Promotion.Rho.Pullback.Standard.oldBeta,
      ``Derivation.Promotion.Rho.Pullback.stepChecked1, ``Derivation.Promotion.Rho.Pullback.turnReady1,
      ``Derivation.Promotion.Rho.Pullback.cornerReady]),
    (``Derivation.Promotion.Rho.Pullback.Standard.preserves1, [``Derivation.Promotion.Rho.Pullback.Standard.first, ``Derivation.Promotion.Rho.Pullback.Standard.preserveTyped,
      ``Derivation.Promotion.Rho.Pullback.Standard.map1, ``Derivation.Promotion.Rho.Pullback.Standard.arrow1]),
    (``Derivation.Promotion.Rho.Pullback.Standard.restrict1, [``Derivation.Promotion.Rho.Pullback.Standard.comparison1, ``Derivation.Promotion.Rho.Pullback.Standard.preserves1,
      ``Derivation.Promotion.Rho.Pullback.postReady1, ``Derivation.Promotion.Rho.Pullback.Standard.combine,
      ``Derivation.Promotion.Rho.Literal.applyRestriction, ``Derivation.Promotion.Rho.Family.applyRule]),
    (``Derivation.PairPaths.proofTyped0, [``Derivation.identitySystem,``Derivation.PairPaths.coneTyped0,
      ``Derivation.PairPaths.pointTyped0,``Derivation.PairPaths.collapseTyped]),
    (``Derivation.PairPaths.projectionTyped0, [``Derivation.PairPaths.projBodyTyped0,``Derivation.PairPaths.checked]),
    (``Derivation.PairPaths.proofTyped1, [``Derivation.identitySystem,``Derivation.PairPaths.coneTyped1,
      ``Derivation.PairPaths.pointTyped1,``Derivation.PairPaths.collapseTyped]),
    (``Derivation.PairPaths.projectionTyped1, [``Derivation.PairPaths.projBodyTyped1,``Derivation.PairPaths.checked]),
    (``Derivation.GlueLift.alignReady,[``Derivation.GlueLift.sourceReady,``Probes.Comparison.etaTyped]),
    (``Derivation.GlueLift.accessTyped,[``Derivation.GlueLift.factorReady,``Derivation.GluingHorn.boundChecked,``Derivation.GluingHorn.recoverTyped]),
    (``Derivation.GlueLift.encodeReady,[``Derivation.GlueLift.alignReady,``Derivation.GlueLift.gateChecked]),
    (``Derivation.GlueLift.packageReady,[``Derivation.GlueLift.pairReady,``Derivation.GluingHorn.feTyped]),
    (``Derivation.GlueLift.chooseReady,[``Derivation.GlueLift.encodeReady,``Derivation.GlueLift.packageReady,``Probes.Comparison.etaTyped]),
    (``Derivation.GlueLift.selectionTyped,[``Derivation.GlueLift.chooseReady,``Derivation.GlueLift.accessTyped,
      ``Derivation.RelativeGluing.simpleTyped,``LocalSelection.reattach,``Derivation.Promotion.DiagramTest.pTyped]),
    (``Derivation.GlueLift.withTriangle,[``Realization.allLinesTyped,``Realization.inverseDataTyped,
      ``Derivation.GlueLift.applyGraph,``Derivation.GlueLift.selectionTyped]),
    (``Derivation.GlueLift.openSelection,[``Derivation.GlueLift.linesLarge,``Derivation.GlueLift.withTriangle,``Triangle.promoteTyped]),
    (``Derivation.GlueLift.decoderSelection,[``Derivation.GlueLift.keepsIdentity,``Derivation.GlueLift.openSelection,
      ``Probes.Descent.locality,``Categories.decoder]),
    (``Derivation.FixedEdge.fixedTyped, [``Derivation.Promotion.FixedSide.toFixedTyped,
      ``Derivation.Slice.projectionTyped,``Derivation.Factor.compositeTyped,``Derivation.FixedEdge.mapBeta]),
    (``Derivation.FixedEdge.localTyped, [``Derivation.Promotion.FixedSide.fromFixedTyped,
      ``Derivation.Slice.projectionTyped,``Derivation.Factor.Start.dropTyped,``Derivation.FixedEdge.mapBeta]),
    (``Derivation.Factor.Start.initialTyped, [``Derivation.Factor.Start.unitTyped, ``Derivation.qinv]),
    (``TransportStart.proofTyped, [``Derivation.Factor.Start.initialTyped, ``Realization.inverseDataTyped]),
    (``TransportStart.Action.resultTyped, [``Derivation.Factor.Start.unitTyped,
      ``Derivation.Factor.Start.dropTyped,
      ``Derivation.Factor.Start.injBodyTyped,
      ``Derivation.Selection.sufficientTyped,
      ``Realization.inverseDataTyped,
      ``TransportStart.projectionBeta,
      ``TransportStart.Action.natural,
      ``Realization.compareSegal,
      ``Derivation.Push.walkingNullity]),
    (``Derivation.ShortEdges.dataTyped, [``Derivation.Seam.operationTyped, ``Derivation.Seam.joinedTyped]),
    (``Derivation.ShortEdges.joinedTyped, [``Derivation.ShortEdges.dataTyped, ``Derivation.Seam.mergeTyped, ``Derivation.Seam.alongChecked]),
    (``Derivation.ShortEdges.togetherTyped, [``Derivation.ShortEdges.joinedTyped, ``Derivation.ShortEdges.overlapChecked,
      ``Derivation.Seam.vertexReady, ``Derivation.ShortEdges.transportReady]),
    (``Derivation.ShortEdges.patchTyped, [``Derivation.Relative.fromSquareChecked, ``Derivation.Relative.patchTyped]),
    (``Derivation.ShortEdges.recoverTyped, [``Derivation.ShortEdges.patchTyped, ``Derivation.GluingHorn.feTyped,
      ``Derivation.Promotion.Interpolation.cancelChecked, ``Derivation.Promotion.Interpolation.extReady]),
    (``Derivation.ShortEdges.leftTyped, [``Derivation.ShortEdges.recoverTyped, ``Derivation.ShortEdges.beta]),
    (``Derivation.ShortEdges.rightTyped, [``Derivation.ShortSeam.typed, ``Derivation.ShortSeam.etaTyped]),
    (``Derivation.ShortEdges.proofTyped, [``Derivation.ShortEdges.togetherTyped, ``Derivation.ShortEdges.leftTyped,
      ``Derivation.ShortEdges.rightTyped, ``Derivation.qinv]),
    (``Derivation.RelativeGluing.relativeSumTyped,[``Derivation.RelativeGluing.extendTyped,``Derivation.RelativeGluing.chooseTyped,
      ``Derivation.RelativeGluing.leftTyped,``Derivation.RelativeGluing.rightTyped]),
    (``Derivation.RelativeGluing.atGluedTyped,[``Derivation.RelativeGluing.atFiberTyped,``Derivation.RelativeGluing.localIdTyped,
      ``Derivation.LocalFamilies.sigmaTyped,``Derivation.LocalFamilies.piTyped]),
    (``Derivation.RelativeGluing.restrictions,[``Derivation.RelativeGluing.pathsTyped,``Derivation.RelativeGluing.pathsBeta]),
    (``Derivation.RelativeGluing.fiberHornTyped,[``Derivation.RelativeGluing.relativeSumTyped,``Derivation.RelativeGluing.fiberChecked]),
    (``Derivation.RelativeGluing.appliedTyped,[``Derivation.GluingHorn.LocalCut.innerTyped,``Derivation.RelativeGluing.sumHornTyped,
      ``Derivation.RelativeGluing.fiberHornTyped,``Derivation.RelativeGluing.simpleTyped]),
    (``Derivation.RelativeGluing.innerTyped,[``Derivation.RelativeGluing.appliedTyped,``Derivation.RelativeGluing.restrictions,
      ``Triangle.restrictedPath,``Derivation.GluingHorn.feTyped]),
    (``Derivation.RelativeGluing.proved,[``Derivation.RelativeGluing.innerTyped,``Derivation.RelativeGluing.simpOverTyped,
      ``Derivation.RelativeGluing.rezkOverTyped,``Derivation.RelativeGluing.atGluedTyped]),
    (``Derivation.RelativeGluing.fromTests,[``Probes.Descent.locality,``Derivation.RelativeGluing.innerSmall,``Derivation.RelativeGluing.innerLarge,
      ``Derivation.RelativeGluing.combineSmall,``Derivation.RelativeGluing.combineLarge]),
    (``Derivation.RelativeGluing.applyTo,[``Derivation.RelativeGluing.sub_Glue,``Derivation.RelativeGluing.sub_Tests,``Derivation.RelativeGluing.sub_Map]),
    (``Derivation.RelativeGluing.fromFamilies,[``Derivation.RelativeGluing.fromTests,``Derivation.RelativeGluing.applyTo,
      ``Derivation.RelativeGluing.forgetLifts,``Triangle.promoteTyped]),
    (``Derivation.RelativeGluing.squareInner,[``Derivation.RelativeGluing.fromFamilies,``Derivation.RelativeGluing.glueTyped,
      ``Derivation.RelativeGluing.restrictSquare,``Triangle.inputComparison]),
    (``Derivation.ShortSeam.typed,[``Derivation.ShortSeam.homChecked,``Derivation.Relative.strongChecked,``Derivation.Seam.descentChecked]),
    (``Derivation.ShortSeam.etaTyped,[``Derivation.ShortSeam.etaChecked]),
    (``Derivation.Promotion.Rho.Actual.splitReady0, [``Derivation.Promotion.Rho.Actual.decomposeReady0, ``Derivation.Promotion.Rho.Actual.coordinatesTyped,
      ``Derivation.Promotion.Rho.Actual.totalize0, ``Derivation.Promotion.Rho.Actual.composeTyped0,
      ``Derivation.Promotion.Rho.Actual.splitChecked0]),
    (``Derivation.Promotion.Rho.Actual.carryReady0, [``Derivation.Promotion.Rho.Actual.prependTyped0, ``Derivation.Vertical.liftTyped,
      ``Derivation.totalTyped, ``Derivation.Promotion.Rho.Actual.inducedChecked,
      ``Derivation.Promotion.Rho.Actual.composeTyped0]),
    (``Derivation.Promotion.Rho.Literal.restrict0, [``Derivation.Promotion.Rho.Literal.compatible0, ``Derivation.Promotion.Rho.Literal.firstBeta,
      ``Derivation.Promotion.Rho.Actual.splitReady0, ``Derivation.Promotion.Rho.Actual.carryReady0,
      ``Derivation.Promotion.Rho.Actual.beforeChecked0, ``Derivation.Promotion.Rho.Literal.applyRestriction,
      ``Derivation.Promotion.Rho.Family.applyRule, ``Derivation.Promotion.Rho.Family.pointwiseTyped]),
    (``Derivation.Promotion.Rho.Actual.splitReady1, [``Derivation.Promotion.Rho.Actual.decomposeReady1, ``Derivation.Promotion.Rho.Actual.coordinatesTyped,
      ``Derivation.Promotion.Rho.Actual.totalize1, ``Derivation.Promotion.Rho.Actual.composeTyped1,
      ``Derivation.Promotion.Rho.Actual.splitChecked1]),
    (``Derivation.Promotion.Rho.Actual.carryReady1, [``Derivation.Promotion.Rho.Actual.prependTyped1, ``Derivation.Vertical.liftTyped,
      ``Derivation.totalTyped, ``Derivation.Promotion.Rho.Actual.inducedChecked,
      ``Derivation.Promotion.Rho.Actual.composeTyped1]),
    (``Derivation.Promotion.Rho.Literal.restrict1, [``Derivation.Promotion.Rho.Literal.compatible1, ``Derivation.Promotion.Rho.Literal.firstBeta,
      ``Derivation.Promotion.Rho.Actual.splitReady1, ``Derivation.Promotion.Rho.Actual.carryReady1,
      ``Derivation.Promotion.Rho.Actual.beforeChecked1, ``Derivation.Promotion.Rho.Literal.applyRestriction,
      ``Derivation.Promotion.Rho.Family.applyRule, ``Derivation.Promotion.Rho.Family.pointwiseTyped]),
    (``Derivation.Factor.decoratedTyped, [``Derivation.Vertical.liftTyped,
      ``Derivation.Promotion.Restricted.restoreChecked]),
    (``Derivation.Factor.diagonalTyped, [``Derivation.Factor.eliminateTyped,
      ``Derivation.Factor.atSideTyped,
      ``Derivation.qinv]),
    (``TransportFactor.projectionBeta, [``TransportFactor.sourceBeta,
      ``TransportFactor.longBeta,
      ``LocalSelection.pathsBeta]),
    (``TransportFactor.proofTyped, [``Derivation.Factor.compositeTyped,
      ``Derivation.Factor.decoratedTyped,
      ``Derivation.Factor.eliminateTyped,
      ``Derivation.Vertical.liftTyped,
      ``Derivation.Selection.sufficientTyped,
      ``Realization.inverseDataTyped,
      ``TransportFactor.projectionBeta,
      ``Realization.compareSegal,
      ``Derivation.Push.walkingNullity]),
    (``Derivation.PathRestriction.inductionReady, [``Derivation.Relative.eqIndChecked,
      ``Derivation.strongTyped, ``Derivation.Seam.descentChecked]),
    (``Derivation.PathRestriction.coneTyped, [``Derivation.PathRestriction.inductionReady]),
    (``Derivation.PathRestriction.recognitionTyped, [``Derivation.PathRestriction.coneTyped,
      ``Derivation.systemTyped]),
    (``Derivation.RelativeGluing.pathsTyped, [``Derivation.PathRestriction.recognitionTyped,
      ``Derivation.PathRestriction.squareTyped, ``Derivation.happlyEquivalence,
      ``Derivation.Limits.cancelReady]),
    (``Derivation.Promotion.Rho.edgeReady0, [``Derivation.Promotion.Rho.totalReady0, ``Derivation.Promotion.Rho.normalBeta,
      ``Derivation.Promotion.Rho.pointChecked0, ``Derivation.Promotion.Rho.edgeChecked0,
      ``Derivation.Vertical.liftTyped]),
    (``Derivation.Promotion.Rho.edgeReady1, [``Derivation.Promotion.Rho.totalReady1, ``Derivation.Promotion.Rho.normalBeta,
      ``Derivation.Promotion.Rho.pointChecked1, ``Derivation.Promotion.Rho.edgeChecked1,
      ``Derivation.Vertical.liftTyped]),
    (``Derivation.Promotion.Rho.Faces.convertTyped, [``Derivation.Promotion.Rho.projectChecked, ``Derivation.Promotion.Rho.reflectReady,
      ``Derivation.Promotion.Rho.Faces.proveChecked, ``Derivation.Promotion.Rho.Faces.atVariables,
      ``Derivation.Promotion.Rho.Faces.literalBeta, ``Derivation.Promotion.Rho.Faces.visibleTyped]),
    (``Derivation.Promotion.Rho.Family.fibersTyped, [``Derivation.Promotion.Rho.Faces.convertTyped, ``Derivation.Promotion.Triangular.overTriangleTyped,
      ``Derivation.Promotion.Triangular.intrinsicBeta]),
    (``Derivation.Promotion.Rho.Family.pointwiseTyped, [``Derivation.Promotion.Rho.Family.fibersTyped, ``Derivation.Promotion.Rho.Family.edgeBeta,
      ``Derivation.Promotion.Rho.Family.fiberBeta, ``Derivation.Promotion.Rho.Family.edgeTyped,
      ``Derivation.Promotion.Rho.Family.predTyped, ``Derivation.Promotion.Rho.Family.needTyped]),
    (``Derivation.Promotion.Rho.smallBase, [``Derivation.Promotion.Rho.edgeReady0, ``Derivation.Promotion.Rho.Family.applyRule,
      ``Derivation.Promotion.Rho.Family.pointwiseTyped]),
    (``Derivation.Promotion.Rho.largeBase, [``Derivation.Promotion.Rho.edgeReady1, ``Derivation.Promotion.Rho.Family.applyRule,
      ``Derivation.Promotion.Rho.Family.pointwiseTyped]),
    (``Cocart.allBasesTyped, [``Cocart.assignBeta, ``Cocart.restrictTyped, ``Cocart.classifyTyped,
      ``Cocart.assignTyped, ``Realization.labelsTyped, ``Specified.triangleTyped, ``SubtypeTest.uniqueName]),
    (``Probes.Descent.gluing, [``Probes.Descent.locality, ``Probes.Descent.allCubes,
      ``Probes.Descent.sorted, ``Probes.Descent.onFlag, ``Probes.Descent.fromTriangle, ``Directed.localPointInner]),
    (``Probes.Clipped.retraction, [``Probes.Clipped.roundTrip, ``Probes.Clipped.retractUnder,
      ``Probes.Clipped.emptyPath, ``Probes.Clipped.proofUnique]),
    (``Cocart.forFlatBasesTyped, [``Cocart.upgradeTyped, ``Cocart.classifyTyped, ``Triangle.classifyTyped,
      ``Derivation.Promotion.DiagramTest.specialize, ``Derivation.CocartRecord.opTyped, ``Descent.classifyTyped]),
    (``Cocart.decoder, [``Triangle.decoder, ``Cocart.upgradeTyped]),
    (``Derivation.Promotion.DiagramTest.specialize, [``Derivation.GlobalChoice.criterionTyped,
      ``Derivation.Promotion.Squares.overEdgeTyped, ``Derivation.Promotion.DiagramTest.repeatedTyped,
      ``Derivation.Promotion.FixedHorn.backTyped, ``Derivation.Promotion.DiagramTest.mereTyped]),
    (``Derivation.Promotion.Triangular.converted, [``Derivation.Promotion.Triangular.changeChecked, ``Derivation.Promotion.Triangular.onConstantsChecked,
      ``Derivation.Promotion.Triangular.computationChecked, ``Derivation.Promotion.Triangular.probesChecked,
      ``Derivation.Promotion.Triangular.transitionBeta, ``Derivation.Promotion.Triangular.compatibleBeta]),
    (``Derivation.Promotion.Triangular.codeTyped, [``Derivation.Promotion.Triangular.probesTyped, ``Derivation.Promotion.Triangular.marksTyped,
      ``Derivation.Promotion.Triangular.localTyped]),
    (``Derivation.Promotion.Triangular.fixedSquareTyped, [``Derivation.Promotion.Triangular.activeBeta, ``Derivation.Promotion.Triangular.converted,
      ``Derivation.Promotion.Squares.overEdgeTyped]),
    (``Derivation.Promotion.Triangular.retractTyped, [``Derivation.Promotion.Triangular.pointTyped, ``Triangle.retractionTyped,
      ``Triangle.orderingTyped]),
    (``Derivation.Promotion.Triangular.fixedEdge, [``Derivation.Promotion.Triangular.fixedSquareTyped, ``Derivation.Promotion.Triangular.intrinsicBeta,
      ``Derivation.Promotion.Triangular.sortedBeta, ``Derivation.Promotion.Triangular.retractTyped,
      ``Derivation.Promotion.Triangular.codeTyped, ``Derivation.Promotion.Triangular.recoverChecked,
      ``Derivation.Promotion.Interpolation.extReady]),
    (``Probes.Threshold.gluingFromHigher, [``Probes.Threshold.atEdge, ``Probes.Threshold.vertexDetection,
      ``Probes.Threshold.edgeDetection, ``Probes.Threshold.lineBounds, ``Probes.Comparison.atOrigin]),
    (``Derivation.GlobalChoice.criterionTyped, [``Derivation.GlobalChoice.comparisonTyped, ``Derivation.GlobalChoice.testPropTyped,
      ``Derivation.GlobalChoice.pullBodyChecked, ``Derivation.GlobalChoice.pushBodyChecked, ``Derivation.GlobalChoice.enlargeTyped]),
    (``Derivation.Promotion.Squares.fixedEdge, [``Derivation.Promotion.Squares.promoteTyped,
      ``Derivation.Promotion.Interpolation.recoverTyped, ``Derivation.Promotion.Squares.Testing.applyTestsTyped,
      ``Derivation.Promotion.Squares.atEveryPointTyped, ``Derivation.Promotion.FixedHorn.fixedTyped]),
    (``Derivation.Promotion.Interpolation.Bottom.operatorTyped, [``Derivation.Promotion.Interpolation.Bottom.solveTyped, ``Derivation.Promotion.Interpolation.Bottom.compareTyped,
      ``Derivation.Promotion.Interpolation.Bottom.beta, ``Derivation.Promotion.Interpolation.diagonalReady]),
    (``Derivation.Promotion.Interpolation.transportReady, [``Derivation.Promotion.Interpolation.agreeChecked, ``Derivation.Promotion.Interpolation.transportChecked,
      ``Derivation.GluingHorn.feTyped]),
    (``Derivation.Promotion.Interpolation.onSquareTyped, [``Derivation.Promotion.Interpolation.ruleChecked, ``Derivation.Promotion.Interpolation.transportReady,
      ``Derivation.Promotion.Interpolation.pathTyped, ``Derivation.Promotion.Interpolation.applyChecked,
      ``Derivation.Promotion.Interpolation.getChecked, ``Derivation.Promotion.Interpolation.lastReady]),
    (``Derivation.Promotion.Interpolation.Units.endpointTyped, [``Derivation.Promotion.Interpolation.Units.rawTyped, ``Derivation.Promotion.Interpolation.Units.specTyped,
      ``Derivation.Promotion.Interpolation.Units.lineTyped]),
    (``Derivation.Promotion.Interpolation.Square.rawTyped, [``Derivation.Promotion.Interpolation.Units.endpointTyped, ``Derivation.Promotion.Interpolation.Square.nTyped,
      ``Derivation.Promotion.Interpolation.Square.normalizationTyped, ``Derivation.Promotion.Interpolation.rowsReady,
      ``Derivation.Promotion.Interpolation.onSquareTyped]),
    (``Derivation.Promotion.Interpolation.Square.goalProofTyped, [``Derivation.Promotion.Interpolation.Square.rawTyped, ``Derivation.Promotion.Interpolation.Square.sideBeta,
      ``Derivation.Promotion.Interpolation.Square.recoveredBeta, ``Derivation.Promotion.Interpolation.Square.recChecked]),
    (``Derivation.Promotion.Interpolation.recoverTyped, [``Derivation.Promotion.Interpolation.Square.goalProofTyped, ``Derivation.Promotion.Interpolation.Square.injectTyped,
      ``Derivation.Promotion.Interpolation.Bottom.operatorTyped, ``Derivation.Promotion.Extension.markedTyped,
      ``Derivation.Promotion.Extension.acceptedTyped, ``Derivation.Promotion.Interpolation.Square.atDataTyped]),
    (``Derivation.Promotion.FixedHorn.fixedTyped, [``Derivation.Promotion.FixedSide.toFixedTyped, ``Derivation.Vertical.liftTyped]),
    (``Derivation.Promotion.FixedHorn.fibersTyped, [``Derivation.Promotion.FixedSide.fromFixedTyped, ``Derivation.Vertical.reflectTyped]),
    (``Probes.Comparison.gluingFromPositive, [``Probes.Comparison.atOrigin, ``Probes.Comparison.flatBounds,
      ``Derivation.GluingHorn.Unary.fromCubes, ``Derivation.GluingHorn.Unary.gluing]),
    (``Derivation.Promotion.Interpolation.pathTyped, [``Derivation.Promotion.Interpolation.lowerTyped,
      ``Derivation.Promotion.Interpolation.upperTyped, ``Derivation.Promotion.Interpolation.compareChecked,
      ``Derivation.Promotion.Interpolation.diagonalChecked, ``Derivation.Promotion.Interpolation.middleChecked,
      ``Derivation.Promotion.Interpolation.concludeChecked, ``Derivation.Promotion.Interpolation.extReady]),
    (``Derivation.Promotion.Interpolation.getChecked, [``Derivation.Promotion.Interpolation.evalChecked,
      ``Derivation.Promotion.Interpolation.getRawChecked, ``Derivation.Promotion.Interpolation.getBeta]),
    (``Derivation.Promotion.Interpolation.lastReady, [``Derivation.Promotion.Interpolation.lastChecked,
      ``Derivation.Promotion.Interpolation.extReady]),
    (``Derivation.Promotion.Interpolation.rowsReady, [``Derivation.Promotion.Geometry.unitReady,
      ``Derivation.Promotion.Interpolation.rowsChecked, ``Derivation.Promotion.Interpolation.rowsBeta]),
    (``Derivation.Promotion.Interpolation.diagonalReady, [``Derivation.Promotion.Interpolation.centerChecked,
      ``Derivation.Promotion.Interpolation.cancelChecked, ``Derivation.Promotion.Interpolation.fixedChecked,
      ``Derivation.Promotion.Interpolation.changeChecked, ``Derivation.Promotion.Interpolation.byDiagonalChecked]),
    (``Derivation.Promotion.Vertices.detectTyped, [``Derivation.Relative.strongChecked,
      ``Derivation.Relative.lineTyped, ``Derivation.Relative.patchTyped,
      ``Derivation.Promotion.Vertices.matchingTyped, ``Derivation.Promotion.Vertices.firstTyped,
      ``Derivation.Promotion.Vertices.lastTyped, ``Derivation.Promotion.Vertices.cancelReady]),
    (``Derivation.Promotion.Squares.Testing.vertices, [``Derivation.Promotion.Vertices.detectTyped,
      ``Derivation.Promotion.Squares.Testing.witnessTyped,
      ``Derivation.Promotion.Squares.Testing.probeBeta]),
    (``Derivation.Promotion.Squares.stationaryRowsTyped,
      [``Stationary.ruleTyped, ``Derivation.Promotion.Squares.selectedAt, ``Triangle.fiberSegal]),
    (``Derivation.Promotion.Squares.fromRecovery, [``Derivation.Promotion.Extension.squareRuleTyped,
      ``Derivation.Promotion.Squares.baseTyped, ``Derivation.Promotion.Squares.topTyped,
      ``Derivation.Promotion.Squares.onSegal, ``Derivation.Promotion.Squares.onRezk]),
    (``Derivation.Promotion.Restricted.reflectReady, [``Derivation.Promotion.Restricted.compareTyped,
      ``Derivation.Promotion.Restricted.extensionTyped, ``Derivation.Promotion.Restricted.coveredTyped,
      ``Derivation.Promotion.Restricted.reflectChecked, ``Derivation.Vertical.reflectTyped, ``Derivation.qinv]),
    (``Derivation.Promotion.Restricted.contractTyped, [``Derivation.Promotion.Restricted.reflectReady,
      ``Derivation.Promotion.Restricted.slideChecked, ``Derivation.Promotion.Restricted.restoreChecked,
      ``Derivation.Promotion.Restricted.packChecked, ``Derivation.Promotion.Restricted.contractChecked]),
    (``Derivation.Promotion.Extension.intervalTyped, [``Derivation.Promotion.Extension.solveChecked,
      ``Derivation.Promotion.Extension.adapter, ``Derivation.Promotion.Restricted.contractTyped]),
    (``Derivation.Promotion.Extension.markedTyped, [``Realization.inverseDataTyped,
      ``Realization.obligation, ``LocalSelection.reattach, ``Derivation.Promotion.Extension.onlyBeta]),
    (``Derivation.Promotion.Extension.squareRuleTyped, [``Derivation.Promotion.Extension.readyTyped,
      ``Derivation.Promotion.Extension.intervalTyped, ``Derivation.Promotion.Extension.moveChecked,
      ``Derivation.Promotion.Extension.markedTyped, ``LocalSelection.localEdgeProp,
      ``Derivation.Promotion.startLocalTyped, ``Derivation.Promotion.boundLocalTyped,
      ``Derivation.Promotion.Corners.Trace.localSideTyped]),
    (``Derivation.Promotion.Squares.diagonalTyped, [``Stationary.ruleTyped,
      ``Derivation.Promotion.startLocalTyped, ``Triangle.fiberSegal]),
    (``Derivation.Promotion.Squares.rimTyped, [``Stationary.ruleTyped,
      ``Derivation.Promotion.boundLocalTyped, ``Derivation.Promotion.Squares.rowsTyped]),
    (``Derivation.Promotion.Squares.localTyped, [``Stationary.ruleTyped,
      ``Derivation.Promotion.Corners.Trace.localSideTyped, ``Derivation.Promotion.Squares.fillTyped]),
    (``Stationary.constantTyped, [``Stationary.specializeTyped, ``Stationary.agreeableTyped,
      ``Stationary.targetBeta, ``Stationary.longBeta, ``Derivation.Constant.localEtaTyped,
      ``Derivation.Constant.combinedTyped, ``Derivation.Constant.collapseTyped,
      ``Derivation.Push.walkingNullity, ``Realization.assembledTyped]),
    (``Stationary.ruleTyped, [``Stationary.constantTyped, ``Judges.concat]),
    (``Derivation.Promotion.Diagonal.actualTyped, [``Derivation.Promotion.Diagonal.facesChecked,
      ``Derivation.Promotion.Diagonal.liftChecked, ``Derivation.Promotion.Diagonal.compareChecked,
      ``Derivation.Relative.lineTyped, ``Derivation.Relative.normalizedReady,
      ``Derivation.Relative.eqIndChecked]),
    (``Derivation.Promotion.Corners.assemblyTyped, [``Derivation.Promotion.Diagonal.compareTyped,
      ``Derivation.Promotion.Corners.identityChecked, ``Derivation.Promotion.Corners.lengthChecked,
      ``Derivation.Promotion.Corners.commonReady, ``Derivation.Promotion.Corners.leftChecked,
      ``Derivation.Promotion.Corners.rightReady, ``Derivation.Promotion.Corners.changeReady,
      ``Derivation.Promotion.Corners.closeChecked]),
    (``Derivation.Promotion.Corners.segmentsTyped, [``Derivation.Promotion.Corners.assemblyTyped,
      ``Derivation.Promotion.Corners.firstTyped, ``Derivation.Promotion.Corners.lastTyped,
      ``Derivation.Promotion.Corners.zeroTyped, ``Derivation.Promotion.Corners.oneTyped,
      ``Derivation.Promotion.startsTyped, ``Derivation.Promotion.stopsTyped]),
    (``Derivation.Promotion.Corners.Trace.onSquareTyped,
      [``Derivation.Promotion.Corners.Trace.actualTyped, ``Derivation.Promotion.Corners.segmentsTyped,
      ``Derivation.Promotion.Corners.Trace.originReady, ``Derivation.Promotion.Corners.Trace.stationaryChecked,
      ``Derivation.Promotion.Corners.Trace.Rows.sideOpen, ``Derivation.Promotion.Corners.Trace.Rows.rawBeta,
      ``Derivation.Promotion.Corners.Trace.Rows.innerBeta, ``Derivation.Promotion.Corners.Trace.Rows.startTyped]),
    (``Derivation.Promotion.Corners.Trace.localSideTyped,
      [``Derivation.Promotion.Corners.Trace.Rows.sidePathTyped,
      ``Derivation.Promotion.Corners.Trace.Rows.reindexBeta,
      ``Derivation.Promotion.Corners.Trace.Rows.datumTyped,
      ``Derivation.Promotion.Corners.Trace.Rows.localProofTyped, ``Judges.transport]),
    (``Directed.localPointInner, [``Directed.localCodesTyped, ``Directed.pointSegalTyped,
      ``Triangle.inputComparison, ``Categories.decoderSimp, ``Triangle.universalTyped]),
    (``Derivation.Promotion.Geometry.atBoundaryReady, [``Derivation.Promotion.agreeChecked,
      ``Derivation.Promotion.matchChecked, ``Derivation.Promotion.Geometry.vertexChecked,
      ``Derivation.Promotion.Geometry.endChecked, ``Derivation.Promotion.Geometry.selectChecked,
      ``Derivation.Promotion.Geometry.boundaryBeta, ``Derivation.GluingHorn.feTyped]),
    (``Derivation.Promotion.Geometry.unitReady, [``Derivation.Promotion.Geometry.baseChecked,
      ``Derivation.Promotion.Geometry.markedChecked, ``Derivation.Promotion.Geometry.byReflChecked,
      ``Derivation.Promotion.Geometry.stationaryChecked, ``Derivation.Promotion.Geometry.constantChecked,
      ``Derivation.Promotion.Geometry.constantBeta]),
    (``Derivation.Promotion.startLocalTyped, [``Derivation.Promotion.Input.selectTyped,
      ``Derivation.Promotion.Input.unitTyped, ``Derivation.Promotion.startTyped,
      ``Derivation.Promotion.initTyped, ``Derivation.Promotion.normalizationTyped,
      ``Derivation.Promotion.Geometry.firstChecked]),
    (``Derivation.Promotion.boundLocalTyped, [``Derivation.Promotion.Input.selectTyped,
      ``Derivation.Promotion.Input.unitTyped, ``Derivation.Promotion.boundTyped,
      ``Derivation.Promotion.Geometry.secondChecked, ``Derivation.Promotion.Geometry.codeBeta,
      ``Derivation.Promotion.Geometry.atBoundaryReady, ``Derivation.Promotion.Geometry.unitReady,
      ``Derivation.Promotion.startsTyped, ``Derivation.Promotion.stopsTyped]),
    (``Realization.inverseDataTyped, [``Realization.assembledTyped, ``Derivation.Loops.visibleTyped,
      ``Realization.cbTyped, ``Realization.ceTyped, ``Derivation.Sorting.coordinatePathTyped]),
    (``Derivation.Loops.visibleTyped, [``Derivation.Loops.loopBeta, ``Derivation.Loops.combinedTyped,
      ``Derivation.Loops.recordsTyped, ``Derivation.Loops.packageTyped, ``Derivation.Loops.turnTyped,
      ``Derivation.Loops.identifyTyped, ``Derivation.Loops.markTyped, ``Derivation.Loops.cornerTyped]),
    (``Realization.localChoices, [``Realization.inverseDataTyped, ``Realization.unique,
      ``Pointed.comparison, ``Derivation.Push.walkingNullity, ``Derivation.Inverses.criterionTyped]),
    (``Realization.lemma31, [``Realization.smallProductTyped, ``Realization.inverseDataTyped,
      ``Triangle.fiberSegal, ``Realization.allLinesTyped, ``LocalSelection.atLine]),
    (``Realization.lemma31Large, [``Realization.coherent, ``Realization.inverseDataTyped,
      ``Triangle.fiberSegal, ``LocalSelection.coherentProp, ``Mixed.productTyped]),
    (``Realization.lemma32, [``Realization.inverseDataTyped, ``Realization.subtype,
      ``SubtypeTest.sufficient, ``SubtypeTest.rezkFibers, ``SubtypeTest.innerFamily,
      ``Triangle.upgradeTyped, ``Categories.fourCompared]),
    (``Directed.byLinesTyped, [``Realization.labelsTyped, ``Realization.inverseDataTyped,
      ``Directed.fromCoherentTyped, ``Directed.pointInner]),
    (``Directed.readsByLines, [``Realization.labelsTyped, ``Directed.readsFromCoherent]),
    (``Realization.assembledTyped, [``Derivation.Trace.bridgeTyped,
      ``Realization.valCompositionTyped, ``Derivation.Segment.bottomTyped, ``Realization.cutActual]),
    (``Realization.valCompositionTyped, [``Derivation.Principal.compositionTyped,
      ``Realization.atEveryTyped, ``Realization.valFamTyped]),
    (``Derivation.Trace.bridgeTyped, [``Derivation.Trace.moveTyped, ``Derivation.AnchoredSections.ready,
      ``Derivation.Trace.upTyped, ``Derivation.Trace.lowerTyped]),
    (``Derivation.Trace.moveTyped, [``Derivation.Trace.mappedTyped, ``Derivation.Trace.changeOfIndexTyped]),
    (``Derivation.Trace.lowerTyped, [``Derivation.Marked.forgetTyped, ``Derivation.Trace.repTyped,
      ``Derivation.Trace.preTyped, ``Derivation.LocalFamilies.repChecked]),
    (``Derivation.GluingHorn.replaceTyped, [``Derivation.GluingHorn.rowChecked,
      ``Derivation.GluingHorn.changeChecked, ``Derivation.GluingHorn.retractTyped,
      ``Derivation.functionExtensionality, ``Derivation.qinv]),
    (``Derivation.GluingHorn.displayTyped, [``Derivation.GluingHorn.literalBeta,
      ``Derivation.GluingHorn.displayChecked, ``Derivation.GluingHorn.compareChecked,
      ``Derivation.GluingHorn.replaceTyped, ``Derivation.GluingHorn.totalBeta,
      ``Derivation.Limits.displayTotalTyped, ``Derivation.postTyped, ``Display.pointComparisonTyped]),
    (``Derivation.GluingHorn.assembleTyped, [``Derivation.GluingHorn.assembleChecked,
      ``Derivation.GluingHorn.displayTyped, ``Derivation.GluingHorn.displayBeta,
      ``Derivation.GluingHorn.rowsBeta, ``Derivation.GluingHorn.cutBeta,
      ``Derivation.GluingHorn.cutSquareTyped]),
    (``Directed.fromCodesTyped, [``Derivation.GluingHorn.assembleTyped,
      ``Derivation.GluingHorn.decodeChecked, ``Directed.sub_decoding,
      ``Categories.decoderSimp, ``Triangle.universalTyped]),
    (``Directed.pointInner, [``Directed.fromCodesTyped, ``Directed.fromSquaresBeta,
      ``Directed.combinedBeta, ``Triangle.inputComparison, ``Realization.inferTyped,
      ``Triangle.fiberSegal, ``Categories.decoderInner]),
    (``Directed.fromCoherentTyped, [``Directed.pointInner, ``Directed.fromLiftsTyped,
      ``Directed.pointSimplicial, ``Directed.pointComplete]),
    (``Directed.readsFromCoherent, [``Directed.pointInner, ``Directed.readsFromLifts,
      ``Directed.beta_line]),
    (``Derivation.Principal.compositionTyped, [``Derivation.Principal.diagramTyped,
      ``Derivation.Principal.fieldsBeta, ``Derivation.CutComposition.familyDirect,
      ``Derivation.Relative.Shift.packedResult, ``Derivation.Principal.schemeTyped,
      ``Derivation.Compose.composeTyped, ``Derivation.Compose.acrossTyped,
      ``Derivation.Compose.outputTyped, ``Derivation.Compose.firstTyped,
      ``Derivation.Compose.secondTyped, ``Derivation.Compose.storedTyped,
      ``Derivation.Segment.atStartTyped, ``Derivation.Segment.atFinishTyped]),
    (``Derivation.Marked.forgetTyped, [``Derivation.Marked.labelTyped,
      ``Derivation.Marked.actTyped, ``Derivation.Marked.forgetBeta,
      ``Derivation.Marked.forgetBodyTyped]),
    (``Derivation.AnchoredSections.result, [``Derivation.AnchoredSections.ready,
      ``Derivation.AnchoredSections.pullbackChecked, ``Derivation.AnchoredSections.retractReady,
      ``Derivation.AnchoredSections.atPointsReady, ``Derivation.AnchoredSections.pairChecked,
      ``Derivation.AnchoredSections.labelsReady, ``Derivation.AnchoredSections.labelChecked,
      ``Derivation.funext]),
    (``Derivation.AnchoredSections.isEquiv, [``Derivation.AnchoredSections.fromTrianglesReady,
      ``Derivation.AnchoredSections.combineChecked, ``Derivation.AnchoredSections.retractReady,
      ``Derivation.AnchoredSections.recoverReady, ``Derivation.AnchoredSections.sectionChecked,
      ``Derivation.Segment.basedExtTyped, ``Derivation.qinv, ``QuasiInverse.isEquivTyped]),
    (``Derivation.Limits.displayTotalTyped, [``Derivation.Limits.extendTyped, ``Derivation.Limits.seedBodyTyped,
      ``Derivation.Limits.chooseTyped, ``Derivation.Limits.beta, ``Derivation.Limits.leftTyped,
      ``Derivation.Limits.rightTyped, ``Derivation.Limits.repathTyped, ``Derivation.qinv]),
    (``Derivation.Limits.totalTyped, [``Derivation.Limits.displayTotalTyped, ``Derivation.Limits.constantSumTyped]),
    (``Derivation.CutComposition.result, [``Derivation.CutComposition.familyDirect,
      ``Derivation.CutComposition.directBeta, ``Derivation.CutComposition.familyReady,
      ``Derivation.CutComposition.indexReady, ``Derivation.CutComposition.flattenReady,
      ``Derivation.CutComposition.matchChecked, ``Derivation.CutComposition.tailLeftChecked,
      ``Derivation.CutComposition.tailRightChecked, ``Derivation.CutComposition.zeroReady,
      ``Derivation.CutComposition.oneReady, ``Derivation.CutComposition.joinReady,
      ``Derivation.Segment.compareTyped, ``Derivation.Relative.Shift.packedResult]),
    (``Derivation.GluingHorn.normTyped, [``Derivation.GluingHorn.normChecked,
      ``Derivation.Disjunction.eliminateTyped]),
    (``Derivation.GluingHorn.completeTyped, [``Derivation.GluingHorn.normTyped,
      ``Derivation.Seam.operationTyped, ``Derivation.GluingHorn.runBeta]),
    (``Derivation.GluingHorn.cutChoiceTyped, [``Derivation.GluingHorn.completeTyped,
      ``Derivation.GluingHorn.computes, ``Derivation.GluingHorn.overlapChecked]),
    (``Derivation.GluingHorn.cutTyped, [``Derivation.GluingHorn.cutChoiceTyped,
      ``Derivation.GluingHorn.apexChecked, ``Derivation.GluingHorn.faceOpChecked,
      ``Derivation.GluingHorn.closeOpChecked, ``Derivation.GluingHorn.leftChecked,
      ``Derivation.GluingHorn.rightTriangleChecked, ``Derivation.qinv]),
    (``Derivation.GluingHorn.estimateTyped, [``Derivation.GluingHorn.cutTyped,
      ``Derivation.GluingHorn.coverTyped, ``Derivation.GluingHorn.boundChecked]),
    (``Derivation.GluingHorn.cutSquareTyped, [``Derivation.GluingHorn.rawTyped,
      ``Derivation.GluingHorn.boundRuleTyped, ``Derivation.GluingHorn.provedTyped,
      ``Derivation.GluingHorn.estimateTyped, ``Derivation.GluingHorn.rawBeta,
      ``Derivation.GluingHorn.innerCutTyped]),
    (``Derivation.Limits.literalTyped, [``Derivation.Limits.limitTyped, ``Derivation.Limits.literalConv,
      ``Derivation.Limits.totalTyped, ``Derivation.Limits.combineTyped, ``Derivation.Limits.pathsTyped,
      ``Derivation.Limits.specBeta]),
    (``Realization.atEveryTyped, [``Derivation.Limits.termTyped, ``Derivation.Limits.moveTyped,
      ``Derivation.Limits.atHornTyped, ``Derivation.Limits.literalTyped, ``Judges.transport]),
    (``Derivation.Limits.pathsTyped, [``Derivation.Limits.recognitionTyped,
      ``Derivation.Limits.coneTyped, ``Derivation.Relative.localReady,
      ``Derivation.systemTyped, ``Derivation.Limits.squareTyped, ``Derivation.Limits.cancelReady,
      ``Derivation.strongTyped]),
    (``Derivation.Limits.combineTyped, [``Derivation.Limits.productLeftTyped,
      ``Derivation.Limits.prodRightTyped, ``Derivation.qinv]),
    (``Derivation.Relative.Shift.pointResult, [``Derivation.Relative.Shift.pointTyped,
      ``Derivation.Relative.Shift.segmentTyped, ``Derivation.Relative.Lattice.selfJoinTyped]),
    (``Derivation.Relative.Shift.segmentResult, [``Derivation.Relative.Shift.segmentTyped,
      ``Derivation.Relative.Shift.raisedTyped, ``Derivation.Relative.Shift.reflectedReady,
      ``Derivation.Relative.Shift.compareLTyped, ``Derivation.Relative.lowerFlexTyped,
      ``Derivation.Relative.Lattice.aboveTyped, ``Derivation.Relative.Lattice.coordChecked,
      ``Derivation.Relative.Lattice.joinHTyped, ``Derivation.Relative.compareTyped]),
    (``Derivation.Relative.Shift.clipResult, [``Derivation.Relative.Shift.cutTyped,
      ``Derivation.Relative.Shift.computedTyped, ``Derivation.Relative.Shift.firstReady,
      ``Derivation.Relative.Shift.secondReady, ``Derivation.Relative.Shift.compareRTyped,
      ``Derivation.Relative.upperFlexTyped, ``Derivation.Relative.Lattice.joinBTyped,
      ``Derivation.Relative.Lattice.meetHTyped, ``Derivation.Relative.compareTyped]),
    (``Derivation.Relative.Shift.longResult, [``Derivation.Relative.Shift.longTyped,
      ``Derivation.Relative.Shift.inheritTyped, ``Derivation.Relative.Shift.segmentTyped,
      ``Derivation.Relative.Shift.cutTyped, ``Derivation.Relative.Lattice.twiceTyped]),
    (``Derivation.Relative.Shift.packedResult, [``Derivation.Relative.Shift.packedTyped,
      ``Derivation.Seam.coherentTyped, ``Derivation.Relative.Shift.attachTyped,
      ``Derivation.Relative.Shift.transferChecked, ``Derivation.Relative.Shift.longTyped,
      ``Derivation.Relative.normalizedReady, ``Derivation.Relative.compareTyped]),
    (``Derivation.Relative.restrictReady, [``Derivation.Relative.homReady,
      ``Derivation.Relative.eqIndChecked, ``Derivation.strongTyped, ``Derivation.Relative.restrictBeta]),
    (``Derivation.Relative.patchTyped, [``Derivation.Relative.throughReady, ``Derivation.Relative.sectionChecked,
      ``Derivation.Relative.reorderReady, ``Derivation.Relative.splitChecked, ``Derivation.Relative.substitute,
      ``Derivation.Relative.coordinatesTyped, ``Derivation.Relative.gatherTyped, ``Derivation.Relative.meetingReady,
      ``Derivation.Relative.squareTyped, ``Derivation.Relative.overlapChecked, ``Derivation.Relative.extendAtChecked,
      ``Derivation.Disjunction.eliminateTyped]),
    (``Derivation.Relative.solveTyped, [``Derivation.Relative.compareTyped, ``Derivation.Relative.lawTyped,
      ``Derivation.Relative.traceReady, ``Derivation.Relative.patchPathsTyped, ``Derivation.Relative.witnessedReady,
      ``Derivation.Relative.fromSquareChecked, ``Derivation.Relative.patchTyped, ``Derivation.Relative.restrictReady]),
    (``Realization.graphTyped, [``Derivation.Segment.finalTyped, ``Derivation.Segment.beta,
      ``Derivation.Segment.completeTyped, ``Derivation.Segment.packagedTyped,
      ``Derivation.Segment.toTyped, ``Derivation.Segment.fromTyped, ``Derivation.Segment.cornerTyped,
      ``Derivation.Segment.bottomTyped, ``Derivation.Segment.basedExtTyped, ``Derivation.strongTyped,
      ``Derivation.Vertical.restoredTyped, ``Derivation.Vertical.returnedTyped,
      ``Derivation.Segment.descendTyped, ``Derivation.Segment.unitTyped]),
    (``Realization.onGraphTyped, [``Realization.graphTyped, ``Derivation.Segment.realizeTyped,
      ``LocalSelection.restrictionTyped]),
    (``Realization.liftsUnique, [``Realization.completeTyped, ``Realization.coherent, ``Triangle.fiberSegal]),
    (``Realization.codeSubtype, [``Realization.completeTyped, ``Realization.subtype]),
    (``Derivation.LocalFamilies.piTyped, [``Derivation.LocalFamilies.piChecked,
      ``Derivation.functionExtensionality, ``Derivation.qinv]),
    (``Derivation.LocalFamilies.sigmaTyped, [``Derivation.LocalFamilies.stageTyped,
      ``Derivation.LocalFamilies.buildBeta, ``Derivation.LocalFamilies.leftTriangle,
      ``Derivation.LocalFamilies.rightTriangle, ``Derivation.LocalFamilies.splitChecked,
      ``Derivation.LocalFamilies.finishTyped, ``Derivation.qinv]),
    (``Derivation.LocalFamilies.glTyped, [``Derivation.LocalFamilies.piTyped,
      ``Derivation.LocalFamilies.sigmaTyped, ``Derivation.LocalFamilies.shiftChecked,
      ``Display.pointComparisonTyped]),
    (``Directed.pointComplete, [``Directed.onProductTyped, ``Directed.combinedBeta,
      ``Derivation.LocalFamilies.rezkClosure, ``Derivation.LocalFamilies.glTyped,
      ``Categories.decoderRezk]),
    (``Directed.pointSimplicial, [``Directed.onProductTyped, ``Directed.combinedBeta,
      ``Derivation.LocalFamilies.simplicialClosure, ``Derivation.LocalFamilies.varyChecked,
      ``Derivation.LocalFamilies.glTyped, ``Categories.decoderSimp]),
    (``Directed.fromLiftsTyped, [``Directed.fromTestsTyped, ``Directed.insertPointsTyped,
      ``Directed.pointSimplicial, ``Directed.pointComplete, ``SubtypeTest.subtype]),
    (``Directed.readsFromLifts, [``Directed.readsFromTests, ``Directed.insertPointsTyped,
      ``Directed.pointSimplicial, ``Directed.pointComplete, ``Directed.beta_line]),
    (``Derivation.Seam.operationTyped, [``Derivation.Seam.joinedTyped, ``Derivation.Seam.combinedChecked,
      ``Derivation.Seam.onAllChecked, ``Derivation.Seam.tripleChecked, ``Derivation.Seam.naturalChecked,
      ``Derivation.Seam.restoredChecked, ``Derivation.Seam.centerOpTyped]),
    (``Derivation.Seam.extendTyped, [``Derivation.Seam.fillTyped, ``Derivation.Seam.coherentTyped,
      ``Derivation.Seam.boundReady, ``Derivation.Seam.atCornerChecked, ``Derivation.Seam.vertexReady,
      ``Derivation.Seam.turnChecked, ``Derivation.Seam.compatibleTyped, ``Derivation.Seam.eraseTyped,
      ``Derivation.Seam.mergeTyped, ``Derivation.Seam.liftReady, ``Derivation.Seam.familyTyped]),
    (``Realization.coherent, [``Realization.obligation, ``Realization.allLinesTyped,
      ``Triangle.fiberSegal, ``LocalSelection.coherentProp, ``Realization.overPoint,
      ``Pointed.comparison, ``Derivation.Inverses.proofTyped, ``Derivation.Vertical.localTyped]),
    (``Realization.subtype, [``SubtypeTest.sufficient, ``SubtypeTest.rezkFibers,
      ``SubtypeTest.innerFamily, ``Realization.allLinesTyped]),
    (``Realization.resultTyped, [``Pointed.comparison, ``Realization.diagramsBeta,
      ``Derivation.Push.walkingNullity, ``Derivation.Inverses.criterionTyped,
      ``Derivation.Inverses.endProofTyped, ``Derivation.Inverses.closeTyped]),
    (``Triangle.universalSegal, [``Triangle.universalTyped, ``Triangle.fiberBeta, ``Triangle.segalTyped]),
    (``Directed.readsDiagrams, [``Directed.readsFromTests, ``Realization.comparison, ``Realization.coherent]),
    (``LocalSelection.vertTyped, [``Derivation.Vertical.criterionTyped,
      ``Derivation.Vertical.localTyped, ``Derivation.Vertical.converseTyped,
      ``Derivation.Vertical.liftTyped, ``Derivation.Vertical.reflectTyped,
      ``Derivation.Vertical.retractTyped, ``Derivation.Vertical.relinkTyped,
      ``Derivation.Selection.localProofTyped, ``Derivation.bothTyped, ``LocalSelection.restrictionTyped]),
    (``LocalSelection.vertBeta, [``LocalSelection.mapBeta, ``LocalSelection.localBeta,
      ``LocalSelection.projectBeta, ``LocalSelection.labelBeta, ``LocalSelection.pathBeta]),
    (``Derivation.Vertical.isEquivTyped, [``Derivation.Vertical.restoredTyped,
      ``Derivation.Vertical.firstTyped, ``Derivation.Vertical.returnedTyped, ``Derivation.qinv]),
    (``Directed.unstraightenTyped, [``Directed.familyTyped, ``Directed.totalTyped,
      ``Directed.projectTyped, ``Categories.categoryTyped]),
    (``Directed.sectionTyped, [``Directed.edgeTyped, ``pairFiber]),
    (``Directed.initialTyped, [``Directed.equivalenceTyped, ``Derivation.Directed.zeroChecked,
      ``Derivation.functionExtensionality, ``Derivation.qinv]),
    (``Directed.phiComputes, [``Directed.terminalTyped, ``Derivation.Directed.oneChecked,
      ``Canonical.univalence, ``rightLaw]),
    (``Directed.programTyped, [``Directed.inSliceTyped, ``Directed.phiTyped, ``Directed.lineBeta]),
    (``Directed.fromTestsTyped, [``Directed.assembleTyped, ``Directed.nameTyped,
      ``Categories.classifyTyped, ``SubtypeTest.subtype, ``Directed.pathTyped,
      ``Derivation.LiftPath.checked, ``Directed.endPathTyped, ``Directed.phiTyped]),
    (``Directed.readsFromTests, [``Directed.readsAssembled, ``Directed.readsTyped,
      ``Directed.familyOnBeta, ``Directed.beta_line]),
    (``Directed.sub_assemble, [``Directed.sub_codePath, ``Directed.sub_endPath,
      ``Directed.sub_phi, ``Directed.sub_reads]),
    (``Derivation.Horn.extendTyped, [``Derivation.Horn.fillWithDiagonalTyped,
      ``Derivation.Horn.diagramTyped, ``Derivation.Horn.diagramChecked, ``Derivation.Horn.diagonalChecked,
      ``Derivation.Horn.triangleChecked, ``Derivation.Horn.facesChecked, ``Derivation.Horn.edgeTyped,
      ``Derivation.Horn.divideChecked, ``Derivation.Horn.blendChecked, ``Judges.basic]),
    (``Derivation.Disjunction.eliminateTyped, [``Derivation.Disjunction.choiceTyped,
      ``Derivation.Disjunction.viaTyped, ``Derivation.Disjunction.inductionChecked,
      ``Derivation.Other.sumChecked, ``Derivation.Other.truncChecked, ``Derivation.Selection.selfTyped]),
    (``Derivation.Disjunction.introTyped, [``Derivation.Disjunction.introChecked, ``Judges.basic]),
    (``Pointed.diagrams, [``Pointed.started, ``Pointed.rezk, ``Derivation.Push.walkingNullity,
      ``Derivation.PointedRezk.preservationTyped]),
    (``Pointed.atStart, [``Pointed.rezk, ``Pointed.vertexTyped, ``Pointed.computation]),
    (``Derivation.PointedRezk.preservationTyped, [``Derivation.PointedRezk.idTyped,
      ``Derivation.PointedRezk.piTyped, ``Derivation.PointedRezk.sigmaTyped,
      ``Derivation.strongTyped, ``Derivation.qinv, ``Derivation.funext]),
    (``Derivation.Push.walkingNullity, [``Derivation.Push.trianglesChecked,
      ``Derivation.Push.capsChecked, ``Derivation.Push.joinTermChecked, ``Derivation.Push.constantTermChecked,
      ``Derivation.Push.backChecked, ``Derivation.Push.ordinary, ``Judges.basic]),
    (``Derivation.pushoutTyped, [``Derivation.pushoutChecked, ``Derivation.validate,
      ``Derivation.Every.po, ``Derivation.Every.inL, ``Derivation.Every.inR]),
    (``Derivation.Push.computesTyped, [``Derivation.Push.computesChecked, ``Judges.basic]),
    (``Derivation.Push.uniqueTyped, [``Derivation.Push.uniqueChecked, ``Judges.basic]),
    (``Derivation.Other.sumOperation, [``Derivation.Other.sumChecked, ``Judges.basic]),
    (``Derivation.Other.truncOperation, [``Derivation.Other.truncChecked, ``Judges.basic]),
    (``SubtypeTest.criterionTyped, [``SubtypeTest.necessary, ``SubtypeTest.abstractTyped,
      ``SubtypeTest.uniqueProofTyped, ``Derivation.bothTyped, ``SubtypeTest.evidenceTyped,
      ``SubtypeTest.rezkProp, ``SubtypeTest.simProp, ``Triangle.hornProp, ``Products.splitFlatTyped]),
    (``SubtypeTest.evidenceTyped, [``Categories.fourCompared, ``Test.firstTyped, ``Triangle.upgradeTyped]),
    (``SubtypeTest.sufficient, [``LocalSelection.coherentProp, ``SubtypeTest.subtype, ``Test.resultTyped]),
    (``SubtypeTest.uniqueName, [``Categories.comparisonTyped, ``SubtypeTest.labelsTyped]),
    (``LocalSelection.localEdgeProp, [``LocalSelection.restrictionTyped, ``Derivation.Selection.localProofTyped]),
    (``LocalSelection.reattach, [``Derivation.Selection.returnTyped, ``Derivation.Selection.localProofTyped]),
    (``LocalSelection.uniqueLifts, [``LocalSelection.conclude, ``Derivation.Selection.sufficientTyped,
      ``Derivation.funext]),
    (``LocalSelection.coherentProp, [``LocalSelection.uniqueLifts, ``Mixed.productTyped, ``Mixed.extTyped]),
    (``Triangle.retractionTyped, [``Triangle.orderingBeta, ``Triangle.canonicalPath,
      ``Derivation.Sorting.proofTyped, ``Derivation.Sorting.coordinatePathTyped]),
    (``Triangle.universalTyped, [``Triangle.retractionTyped, ``Categories.decoderInner,
      ``Triangle.coordinates, ``Derivation.Sorting.transferTyped]),
    (``Triangle.comparisonTyped, [``Triangle.retractionTyped, ``Triangle.hornProp,
      ``Derivation.Sorting.uniqueRestrictionTyped, ``Derivation.Sorting.propSectionsTyped,
      ``Derivation.bothTyped, ``Mixed.extTyped, ``Triangle.inputComparison]),
    (``Triangle.forFlatBasesTyped, [``Triangle.globalTyped, ``Triangle.classifyTyped,
      ``Categories.classifyTyped, ``Triangle.upgradeTyped, ``Triangle.comparisonTyped,
      ``Descent.classifyTyped, ``Judges.tiny]),
    (``Categories.codeConversion, [``Categories.fieldConversion, ``Categories.evalSquares,
      ``Categories.evalLines, ``Space.transposeCongr]),
    (``Categories.classifyTyped, [``Categories.presentation, ``Categories.codeConversion,
      ``Categories.fourCompared, ``Categories.diagramsCompared, ``Mixed.termTyped,
      ``Products.compareRecordTyped, ``Products.splitFlatTyped, ``Derivation.divideEqual,
      ``Derivation.divideMixed, ``Derivation.productAt, ``Display.indexedComparison]),
    (``Categories.decoder, [``Categories.classifyTyped, ``Categories.ownTyped, ``Judges.piEta]),
    (``Categories.universalTyped, [``Categories.globalTyped, ``Descent.classifyTyped,
      ``Descent.resolveTyped, ``Descent.glueTyped, ``Categories.classifyTyped,
      ``Categories.liftsTyped, ``Categories.squareTyped, ``FlatPi.lamTyped, ``Judges.tiny]),
    (``Detection.reduction, [``Detection.projectionTestsTyped, ``Detection.projectionFullTyped,
      ``Detection.projectionEmbeddingTyped, ``Detection.projectionPointsTyped,
      ``Detection.continueWithTyped, ``Detection.testsTyped, ``Display.embedGetTyped]),
    (``Detection.liftTestsTyped, [``Detection.pullClosedTyped, ``Detection.pullUnique,
      ``Detection.pullAtTyped, ``Detection.projectionTestsTyped]),
    (``Walking.evaluateEdge, [``Walking.edgeTyped, ``Walking.Shape.middleTyped,
      ``Walking.evaluateAllTyped, ``Walking.localAtTyped, ``Walking.restrictionBeta,
      ``Judges.ap, ``FlatPi.lamTyped]),
    (``Walking.lemma12Reduction, [``Walking.testsTyped, ``Walking.edgeTyped,
      ``Walking.finishTyped, ``Walking.closeTyped, ``Walking.assembleAllTyped,
      ``Walking.edgePathTyped, ``Walking.atTimeTyped, ``Walking.pointTyped, ``Ext.bodyTyped,
      ``Detection.liftTestsTyped, ``Detection.collectTyped, ``Detection.testsTyped]),
    (``Walking.afterSeparation, [``Detection.Separates, ``Detection.liftAfterSeparation,
      ``Walking.closeTyped, ``Detection.liftTestsTyped]),
    (``Space.subtype, [``Space.atRaw, ``Derivation.covTyped, ``Derivation.contractTyped,
      ``Mixed.predicateProp, ``Space.bodyConversion]),
    (``Space.decoder, [``Space.classifyTyped, ``Space.ownTyped, ``Space.etaComposition,
      ``Space.codeConversion, ``Mixed.intervalSections, ``Judges.piEta]),
    (``Space.uniqueNameTyped, [``Space.comparisonTyped, ``Space.amazingProp, ``Test.productTyped]),
    (``Space.allNamesTyped, [``Space.squareTyped, ``Descent.onPoints, ``Derivation.byFibersAt,
      ``Derivation.graphTyped, ``Display.pointComparisonTyped]),
    (``Space.universalFamily, [``FlatPi.lamTyped, ``Space.universalTyped, ``Space.assignTyped,
      ``Space.assignBeta, ``Space.restricted, ``Space.decoder, ``Space.squareTyped,
      ``Space.uniqueNameTyped, ``Specified.triangleTyped, ``Derivation.subProofTyped,
      ``Space.wk_assign, ``Descent.embedding, ``Judges.letFlat, ``Judges.tiny]),
    (``Detection.uniquePowerTyped, [``Detection.uniqueAtTyped, ``Detection.pointwise,
      ``Test.pullTyped, ``Test.productTyped, ``Equiv.symmTyped, ``Transpose.atParametersTyped]),
    (``Detection.fullPowerTyped, [``Detection.squareAtTyped, ``Detection.squareTyped,
      ``Detection.liftRowTyped, ``Detection.cellTyped, ``Detection.columnTyped,
      ``Detection.run, ``Detection.sliceTyped, ``Detection.assembleTyped, ``Transpose.atParametersTyped]),
    (``Detection.powerPointsTyped, [``Detection.fillTyped, ``Detection.run, ``Detection.pointAt,
      ``FlatPi.appTyped, ``FlatPi.lamTyped]),
    (``Detection.flatEquivTyped, [``Detection.atFlatTyped, ``Detection.atBoxTyped,
      ``Detection.contractTyped, ``Test.flatProp, ``FlatFiber.comparisonTyped, ``Judges.letFlat]),
    (``Detection.testsTyped, [``Detection.fullPowerTyped, ``Detection.powerPointsTyped,
      ``Detection.uniquePowerTyped, ``Detection.flatEquivTyped]),
    (``Detection.detect, [``Detection.testsTyped, ``Detection.Separates]),
    (``FlatPi.lamTyped, [``FlatPi.eliminate, ``FlatPi.branchTyped, ``FlatPi.branchBeta,
      ``FlatPi.insert, ``Judges.letFlat, ``Conv.letFlat]),
    (``FlatPi.appTyped, [``Judges.inst, ``Judges.introFlat, ``FlatPi.inst, ``Conv.letFlat]),
    (``HProp.strengthenTyped, [``HProp.pathSpaceTyped, ``HProp.contractPathTyped,
      ``HProp.centerTyped, ``pathRecTyped, ``redoLawTyped, ``Test.applyProp]),
    (``HProp.weakenTyped, [``HProp.atPoints, ``Judges.fst]),
    (``HProp.commonLemma10, [``HProp.liftedTyped, ``HProp.abstractCommonTyped,
      ``HProp.comparisonTyped, ``FlatPi.lamTyped, ``HProp.via, ``HProp.sectionCombine,
      ``HProp.sectionValues, ``HProp.strengthenTyped, ``HProp.weakenTyped,
      ``Test.uniformTyped, ``Transpose.comparisonTermTyped]),
    (``HProp.lemma10, [``HProp.smallTyped, ``HProp.abstractNamesTyped,
      ``HProp.smallComparisonTyped, ``FlatPi.lamTyped, ``HProp.via, ``HProp.sectionCombine,
      ``HProp.sectionValues, ``HProp.strengthenTyped, ``HProp.weakenTyped, ``HProp.identityTyped,
      ``Mixed.propTermTyped, ``Mixed.termTyped, ``Judges.tiny, ``Judges.flatId, ``Canonical.univalence]),
    (``HProp.nameBeta, [``FlatPi.beta, ``HProp.sub_smallComparison, ``Conv.letFlat]),
    (``HProp.commonBeta, [``FlatPi.beta, ``HProp.sub_comparison, ``Conv.letFlat]),
    (``HProp.specialize, [``FlatPi.appTyped, ``HProp.atNameTyped, ``HProp.sub_comparisonType]),
    (``HProp.sub_small, [``HProp.sub_combine, ``HProp.sub_strengthen, ``HProp.sub_proof, ``Mixed.sub_propTerm]),
    (``HProp.sub_abstractNames, [``FlatPi.sub_lam, ``HProp.sub_smallComparison, ``Mixed.sub_term]),
    (``HProp.sub_lifted, [``HProp.sub_combine, ``HProp.sub_strengthen, ``HProp.sub_proof, ``Test.sub_uniform]),
    (``HProp.sub_abstractCommon, [``FlatPi.sub_lam, ``HProp.sub_comparison, ``Transpose.sub_comparison]),
    (``Test.uniformTyped, [``Test.iteratedProp, ``Test.predicateProp, ``Test.argsOK,
      ``Judges.replace, ``Test.sub_pointwise, ``Transpose.sub_iterated]),
    (``Test.sub_uniform, [``sub_sub, ``Test.sub_args, ``Test.uniform]),
    (``Mixed.predicateProp, [``Test.resultTyped, ``Mixed.testProp, ``Mixed.selectedProp, ``Mixed.intervalSections,
      ``Mixed.productTyped, ``Mixed.atFamilyTyped, ``Test.poweredFrom, ``Test.flatProp, ``Test.pullTyped]),
    (``Mixed.propTermTyped, [``Mixed.iteratedProp, ``Mixed.predicateProp, ``Test.predicateProp,
      ``Mixed.iterate, ``Test.argsOK, ``Judges.replace, ``Test.sub_pointwise, ``Transpose.sub_iterated]),
    (``Mixed.sub_propTerm, [``sub_sub, ``Test.sub_args, ``Mixed.propTerm]),
    (``Mixed.termTyped, [``Mixed.genericTyped,``Mixed.instantiation,``Mixed.smallSections,
      ``Mixed.intervalSections,``Mixed.iterate,``Transpose.intervalSections,
      ``Mixed.atFamilyTyped,``Mixed.extTyped,``Mixed.weakTyped,``Mixed.projection,
      ``Derivation.postTyped,``Transpose.liftedTyped,``Judges.replace]),
    (``Mixed.sub_term, [``sub_sub,``Mixed.term]),
    (``Test.resultTyped, [``Test.inFiberTyped, ``Test.atTripleTyped, ``Test.evaluatorTyped,
      ``Test.tripleTyped, ``Test.sectionPathTyped, ``Test.applyProp, ``Test.firstTyped, ``Test.secondTyped,
      ``unboxPath, ``Judges.ap]),
    (``Test.pullTyped, [``Test.pullAtTyped, ``Image.pullTyped, ``equivProof, ``Test.applyProp]),
    (``Test.productTyped, [``Test.viaTyped, ``Test.viaAtTyped, ``Test.pointAt,
      ``Test.applyProp, ``Ext.via, ``Ext.atFamilyTyped]),
    (``Test.flatProp, [``Test.flatAtFirstTyped, ``Test.flatAtTyped, ``Judges.letFlat, ``boxPath, ``Judges.flatId]),
    (``Test.predicateProp, [``Test.resultTyped, ``Test.testProp, ``Test.selectedProp, ``Test.indexTyped,
      ``Test.poweredProp, ``Test.productTyped, ``Test.flatProp, ``Test.pullTyped, ``Transpose.intervalSections]),
    (``Transpose.comparisonTermTyped, [``Transpose.universalTyped,``Transpose.argsOK,
      ``Transpose.cubeSections,``Transpose.intervalSections,``Judges.replace,
      ``Transpose.sub_statement,``Transpose.sub_iterated]),
    (``Transpose.sub_comparison, [``sub_sub,``Transpose.comparisonTerm]),
    (``Derivation.sectionTyped, [``Derivation.choiceTyped,``Derivation.throughTyped,
      ``Derivation.totalTyped,``Derivation.happlyEquivalence,``Derivation.leftTyped,
      ``Derivation.rightTyped,``QuasiInverse.isEquivTyped]),
    (``Transpose.intervalSections, [``Transpose.liftedTyped, ``Transpose.atParametersTyped,
      ``Derivation.sectionTyped, ``Transpose.sectionsTyped, ``Transpose.comparisonTyped,
      ``Transpose.sectionConversion, ``Display.poweredComparison, ``FlatEquiv.mapTyped,
      ``Canonical.univalence, ``Judges.tiny, ``Judges.flatId]),
    (``Ext.bodyTyped, [``Ext.applyTyped, ``Ext.familyBeta, ``Derivation.functionExtensionality]),
    (``Display.embedGetTyped, [``Display.moveTyped, ``Display.baseTyped, ``Judges.split,
      ``pathRecTyped, ``repackPathTyped]),
    (``Display.compareTyped, [``Display.leftAtTyped, ``Display.rightAtTyped, ``Display.embedGetTyped,
      ``Display.getEmbed, ``Ext.via, ``QuasiInverse.isEquivTyped]),
    (``Display.poweredComparison, [``Display.indexedComparison, ``Display.comparisonTyped,
      ``Display.compareTyped, ``Derivation.functionExtensionality, ``powBeta]),
    (``Equiv.symmTyped, [``Equiv.inverseLeftTyped, ``Equiv.inverseRightTyped, ``QuasiInverse.isEquivTyped]),
    (``FlatEquiv.mapTyped, [``FlatEquiv.boxed, ``flatRoundTrip, ``twiceFlatBeta, ``boxPath,
      ``Judges.letFlat, ``Judges.flatId, ``QuasiInverse.isEquivTyped]),
    (``Transpose.sectionsTyped, [``Transpose.comparisonTyped, ``FlatEquiv.mapTyped, ``Equiv.symmTyped,
      ``Equiv.composeTyped, ``Judges.flatId, ``Judges.tiny]),
    (``Domain.comparisonTyped, [``QuasiInverse.isEquivTyped, ``Domain.firstTyped, ``Domain.secondTyped,
      ``Domain.finishTyped, ``Domain.shiftTyped, ``fiberLaw, ``pathRecTyped]),
    (``FiberComparison.comparisonTyped, [``Over.totalTyped, ``Domain.comparisonTyped,
      ``FiberComparison.componentTyped, ``Image.onPathsTyped, ``Equiv.composeTyped,
      ``Equiv.changeStartTyped, ``Equiv.changeEndTyped]),
    (``Transpose.comparisonTyped, [``FiberComparison.comparisonTyped, ``Transpose.naturalityTyped,
      ``modalNaturalTyped, ``modalUnitTyped, ``FlatFiber.comparisonTyped, ``FlatFiber.asInverseTyped,
      ``Judges.tiny, ``Judges.flatId, ``Judges.letFlat]),
    (``Derivation.happlyEquivalence, [``Derivation.systemTyped,``Derivation.recognizeTyped,
      ``Derivation.sectionAtTyped,``Derivation.homSpaceTyped,``Derivation.collectTyped,
      ``Derivation.pairTransportTyped,``Derivation.basedTyped,``Derivation.weakFunext,
      ``Derivation.indEquivTyped,``Judges.ua,``Judges.piEta,``Judges.ind,``Judges.split]),
    (``Derivation.happlyRefl, [``Conv.beta,``Conv.ind]),
    (``Equiv.composeTyped, [``QuasiInverse.isEquivTyped, ``Equiv.combineTyped,
      ``Equiv.leftTyped, ``Equiv.rightTyped]),
    (``Image.onPathsTyped, [``QuasiInverse.isEquivTyped, ``Image.firstTyped, ``Image.secondTyped,
      ``Image.knownTyped, ``connectSelf, ``connectTyped, ``fiberLaw, ``pathRecTyped]),
    (``Over.totalTyped, [``Over.firstTyped, ``Over.secondTyped, ``Over.togetherTyped,
      ``repackPathTyped, ``QuasiInverse.isEquivTyped]),
    (``Derivation.functionExtensionality, [``Derivation.funext,``Derivation.Every.closed,
      ``Derivation.Every.piEta,``Derivation.Every.univalence,``Derivation.Every.split,
      ``Derivation.Every.ind,``Derivation.computation,``Derivation.shift_id]),
    (``Derivation.funext, [``Derivation.weakFunext,``Derivation.extBodyTyped,``Derivation.basedTyped,
      ``Derivation.postTyped,``Derivation.indEquivTyped,``Derivation.projectTyped,``Derivation.deformTyped,
      ``Derivation.certified,``Canonical.univalence,``Judges.piEta]),
    (``pathRecTyped, [``feedTyped, ``pathMotiveBeta, ``Judges.j, ``Judges.ind]),
    (``QuasiInverse.isEquivTyped, [``QuasiInverse.contractTyped, ``QuasiInverse.reachPointTyped,
      ``QuasiInverse.reachTyped, ``QuasiInverse.atReflTyped, ``QuasiInverse.moveTyped,
      ``QuasiInverse.straightenTyped, ``undoLawTyped, ``redoLawTyped, ``pathRecTyped, ``repackPathTyped]),
    (``FlatFiber.comparisonTyped, [``QuasiInverse.isEquivTyped, ``FlatFiber.leftLawTyped,
      ``FlatFiber.rightLawTyped, ``Judges.flatId, ``Judges.letFlat]),
    (``repackPathTyped, [``Judges.split, ``repackCaseTyped, ``Conv.fst, ``Conv.snd]),
    (``FlatFiber.leftLawTyped, [``FlatFiber.leftPathAtTyped, ``flatRoundTrip,
      ``FlatFiber.leftBoxPathTyped, ``repackPathTyped, ``boxPath, ``rightLaw, ``Judges.flatId]),
    (``FlatFiber.rightLawTyped, [``FlatFiber.rightPathAtTyped, ``FlatFiber.rightAtPair,
      ``FlatFiber.rightCaseTyped, ``FlatFiber.rightBoxPathTyped, ``FlatFiber.movePairTyped,
      ``leftLawTyped, ``leftLaw, ``repackPathTyped, ``Judges.flatId]),
    (``modalNaturalTyped, [``liftSquareTyped, ``Judges.letFlat, ``boxPath, ``Judges.flatId,
      ``twiceNatural, ``naturalTyped, ``preNaturality, ``whiskerTyped, ``matePathTyped]),
    (``modalUnitTyped, [``unitPathTyped, ``matePathTyped, ``preNaturality, ``boxPath, ``Judges.flatId]),
    (``sub_modalNatural, [``sub_liftSquare, ``sub_natural, ``sub_matePath, ``sub_pathMap]),
    (``FlatFiber.forwardTyped, [``flatRec, ``Judges.letFlat, ``FlatFiber.forwardPairTyped,
      ``pairFiber, ``inverseAt, ``Judges.flatId]),
    (``FlatFiber.backTyped, [``FlatFiber.backCaseTyped, ``FlatFiber.backBoxTyped,
      ``Judges.letFlat, ``pathMapTyped, ``Judges.mapFlat, ``FlatFiber.pairMapTyped]),
    (``FlatFiber.forwardPack, [``FlatFiber.forwardIntro, ``FlatFiber.forwardBeta, ``Conv.letFlat]),
    (``FlatFiber.backPack, [``FlatFiber.backIntro, ``FlatFiber.backBeta, ``Conv.letFlat]),
    (``Canonical.axiomTyped, [``Canonical.typed,``Canonical.mapTyped,``Canonical.datumTyped,
      ``Canonical.identityTyped,``Canonical.walkTyped,``Judges.split,``Judges.j,``Judges.ind]),
    (``Canonical.univalence, [``Canonical.typed,``Judges.ua]),
    (``Canonical.betaMap, [``Canonical.beta,``Conv.ind,``Conv.fst]),
    (``Judges.concat, [``Judges.transport, ``Judges.j, ``Judges.ind]),
    (``Judges.reverse, [``Judges.transport, ``Judges.j, ``Judges.ind]),
    (``reboxTyped, [``Judges.letFlat, ``Conv.extract]),
    (``matePathTyped, [``unboxPath, ``liftedBetaTyped, ``reboxTyped, ``Judges.concat, ``Conv.mapFlat, ``betaMate]),
    (``letFlatIntro, [``Judges.letFlat, ``Conv.letFlat, ``branchTyped, ``branch_inst, ``Judges.inst]),
    (``axiom3Typed, [``pathMapTyped, ``codeBase, ``codeMotiveTyped, ``Judges.letFlat, ``Judges.based, ``Judges.ind]),
    (``pathMapComputes, [``pathMapTyped, ``pathMapBeta, ``Conv.ind]),
    (``boxPathLaw, [``Judges.flatId, ``rightLaw]),
    (``Judges.inst, [``Judges.replace, ``SubOK.single, ``SubOK.under, ``Judges.wkLock, ``sub_ax]),
    (``preserve, [``ofOld, ``closed_type, ``closed_action]),
    (``newest_iff, [``repr_iff, ``variable_iff, ``RSTT.LICS.variable_access, ``RSTT.LICS.available]),
    (``blocked, [``unavailable, ``Judges.locked, ``Judges.support]),
    (``axiom8Typed, [``actionTyped, ``ordinaryAction, ``powerAction, ``invertibleTyped]),
    (``inverseTyped, [``inverseMap, ``inverseAt, ``contracts, ``Judges.tiny]),
    (``leftTriangle, [``leftLaw, ``fiberLaw, ``contracts, ``Judges.ap]),
    (``betaMate, [``rightTriangle, ``rightLaw, ``contracts]),
    (``transposeTyped, [``transposeAtTyped, ``relativeTyped, ``mapsTyped, ``unitTyped, ``mateTyped, ``Judges.tiny]),
    (``transpose_inst, [``transpose_sub, ``maps_sub, ``mate_sub])]
  for (n, expected) in lics38And39Tests ++ tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT.FlatParameters).isPrefixOf k do continue
      -- General renaming handles every constructor, even in derivations without tiny.
      if k == ``Judges.ren then continue
      -- Likewise for simultaneous substitution in the comparison and quasi-inverse proofs.
      if k == ``Judges.replace && [``HProp.strengthenTyped, ``QuasiInverse.isEquivTyped, ``FiberComparison.comparisonTyped,
        ``Transpose.comparisonTyped, ``Transpose.sectionsTyped, ``FlatEquiv.mapTyped].contains n then continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    if n == ``Derivation.Preserved38.images then
      for d in [``Derivation.HomLocality.jointTyped, ``Derivation.HomLocality.separateTyped,
          ``Derivation.Fiber38.ofImages, ``Derivation.NamedArrows.byDescent,
          ``Derivation.TotalContraction.Detects, ``Detection.SeparatesAt] do
        if seen.contains d then throwError "Unexpected dependency {d} used by {n}"
    if n == ``Derivation.Directed38.corollary38 then
      for d in [``Derivation.HomLocality.jointTyped, ``Derivation.HomLocality.separateTyped,
          ``Derivation.Directed38.stableOfSegal, ``Derivation.Directed38.byDescent,
          ``Derivation.TriangleAssembly.lemma39, ``Derivation.AdjustedTransport.component] do
        if seen.contains d then throwError "Unexpected dependency {d} used by {n}"
    if [``Transpose.comparisonTyped, ``Transpose.sectionsTyped, ``FlatEquiv.mapTyped].contains n &&
        (seen.contains ``Judges.ua || seen.contains ``Judges.piEta) then
      throwError "Transposition used univalence or function eta"
    if [``HProp.strengthenTyped, ``QuasiInverse.isEquivTyped, ``FiberComparison.comparisonTyped].contains n then
      for d in [``Judges.ua, ``Judges.piEta, ``Judges.flatId, ``Judges.tiny, ``Judges.letFlat, ``Judges.reprT,
        ``Judges.eps, ``Judges.flat, ``Judges.out, ``Judges.introFlat, ``Judges.mapFlat] do
        if seen.contains d then throwError "Unexpected primitive {d} used by {n}"
    if [``Walking.lemma12Reduction, ``Detection.reduction, ``Detection.testsTyped].contains n &&
        seen.contains ``Detection.Separates then
      throwError "Construction of the tests used cube detection"
    if n == ``Test.resultTyped then
      for d in [``Judges.ua, ``Judges.piEta, ``Judges.flatId, ``Judges.tiny] do
        if seen.contains d then throwError "Unexpected primitive {d} in the single test"
    if n == ``Canonical.axiomTyped && seen.contains ``Judges.ua then
      throwError "Typing idtoequiv used univalence"
    if n == ``axiom3Typed && seen.contains ``Judges.flatId then
      throwError "Typing the canonical map used its equivalence witness"
    if n == ``axiom8Typed && seen.contains ``Judges.tiny then
      throwError "Type formation used the tiny witness"
    logInfo m!"Checked {expected.length} dependencies of {n}."
