import RezkGeometry
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison RSTT.Simplicial.Split RSTT.Simplicial.Split.Classified
open RSTT.Simplicial.Split.Parameter
#print axioms ClosedGeometry.closed_rezk
#print axioms ClosedGeometry.ordinaryPower
#print axioms ClosedGeometry.shapePower
#print axioms rezk_iff
#print axioms idtoiso_at
#print axioms compareIdentity
#print axioms discrete_iff
#print axioms group_iff
#print axioms transfer
#print axioms forward
#print axioms backward
#print axioms External.Real.theorem103
#print axioms External.Real.theorem104
#print axioms External.Real.theorem109
#print axioms External.Real.Shapes.theorem103
#print axioms External.Real.Shapes.theorem104
#print axioms External.Real.Shapes.theorem109
#print axioms External.Real.pointwise
#print axioms External.Real.isoExt
#print axioms External.Real.Shapes.pointwise
#print axioms External.Real.Shapes.isoExt
#print axioms External.Real.Projection.trivial
#print axioms External.Real.tests_iff
#print axioms ordinaryTests
#print axioms shapeTests
#print axioms ordinaryRezk
#print axioms shapeRezk
#print axioms External.Real.read107
#print axioms External.Real.read108Edge
#print axioms External.Real.read108
#print axioms External.Real.represented1011
#print axioms External.Real.identify1011
#print axioms External.Real.identifyAt

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`RezkTransfer, `FiniteDiagrams, `GroupoidTransfer, `SectionTransfer, `ClosedGeometry, `RezkGeometry]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations across the transfer packages."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``ClosedGeometry.closed_rezk, [``ClosedGeometry.closed_segal, ``ClosedGeometry.source_test,
      ``ClosedGeometry.nameSource, ``ClosedGeometry.cellName, ``ClosedGeometry.Binder.wallAt,
      ``ClosedGeometry.comparison, ``ClosedGeometry.iso, ``ClosedGeometry.realize_diagram,
      ``ClosedGeometry.restrictionComparison, ``Pasting.Finite.source_iff, ``OpenCore.directions]),
    (``ClosedGeometry.ordinaryPower, [``ClosedGeometry.closed_rezk, ``ordinaryRezk,
      ``External.Real.theorem109, ``ClosedGeometry.arrowCode, ``ClosedGeometry.Pi.exponential,
      ``piBeta, ``piEta, ``lam_natural]),
    (``ClosedGeometry.shapePower, [``ClosedGeometry.closed_rezk, ``shapeRezk,
      ``External.Real.Shapes.theorem109, ``ClosedGeometry.shapeCode, ``ClosedGeometry.identify]),
    (``rezk_iff, [``css, ``valid_iff, ``FreeSegal.segalSpace, ``completeness, ``Fillers.makeRezk, ``Fillers.forgetRezk, ``RSTT.Simplicial.Segal.theorem512, ``criterion_test, ``comparison, ``Presentation.iso, ``Presentation.realize_diagram, ``Pasting.Finite.source_iff]),
    (``idtoiso_at, [``Fillers.sendsRefl, ``Internal.idtoisoBeta, ``Pasting.Finite.identity_at]),
    (``compareIdentity, [``basedPaths, ``path_trivial, ``Pasting.Finite.source_identity]),
    (``discrete_iff, [``Rays.local_iff, ``Rays.compare, ``Pasting.Finite.first_iff]),
    (``group_iff, [``External.Real.group_iff, ``all_arrows, ``edgeComparison, ``edge_group, ``factor, ``Groupoidal.edgeAmbient]),
    (``forward, [``External.Real.forward, ``External.Real.discreteSegal, ``Open.Relative.section46, ``External.Real.inverseContr, ``Internal.all, ``External.Uniform.valid]),
    (``backward, [``External.Real.backward, ``Internal.backward]),
    (``External.Real.pointwise, [``External.Real.theorem103, ``External.Real.general103,
      ``External.Real.liftCommon, ``External.Real.ext, ``External.Real.inverseContr,
      ``Internal.pointForward, ``Internal.assembleBeta, ``RSTT.Simplicial.Segal.theorem65,
      ``External.Meaning.weak, ``Fibers.equiv_iff, ``Open.Naturality.applyAt_pull]),
    (``External.Real.Shapes.pointwise, [``External.Real.Shapes.theorem103,
      ``External.Real.general103, ``External.Real.Shapes.liftCommon,
      ``External.Real.shapeExt, ``External.Real.inverseContr, ``Open.Relative.section46,
      ``Internal.Shapes.pointForward, ``Internal.Shapes.assembleBeta,
      ``RSTT.Simplicial.Segal.theorem65Shape, ``External.Meaning.weak,
      ``Fibers.equiv_iff, ``Open.Naturality.applyAt_pull]),
    (``External.Real.isoExt, [``External.Real.theorem104, ``External.Real.viaMatch,
      ``External.Real.recoverEdges, ``External.Real.isoJoin, ``Internal.giveIso,
      ``Internal.takeVia, ``Internal.useReflection, ``External.Real.equivalence,
      ``External.Meaning.weak, ``Open.Naturality.applyAt_pull]),
    (``External.Real.Shapes.isoExt, [``External.Real.Shapes.theorem104,
      ``External.Real.Shapes.viaMatch, ``External.Real.Shapes.recoverEdges, ``External.Real.isoJoin,
      ``Internal.Shapes.giveIso, ``Internal.Shapes.takeVia, ``Internal.Shapes.useReflection,
      ``External.Real.equivalence, ``External.Meaning.weak, ``Open.Naturality.applyAt_pull]),
    (``External.Real.tests_iff, [``External.Real.projection_iff, ``External.Real.internalChecks,
      ``External.Real.horns, ``Fillers.makeRezk, ``Fillers.forgetRezk,
      ``RSTT.Simplicial.Segal.fromSegalAt, ``RSTT.Simplicial.Segal.fromGeneric,
      ``Telescope.forallAt, ``Telescope.contractible]),
    (``ordinaryRezk, [``css, ``ordinaryTests, ``External.Real.theorem109, ``External.Real.ordinarySegal,
      ``External.Real.recoverAll, ``Internal.collectTotalVia, ``Internal.presentBased,
      ``External.Real.retractBody, ``External.Real.totalJoin, ``External.Real.tests_iff,
      ``External.Real.weak, ``External.Real.inverseContr]),
    (``shapeRezk, [``css, ``shapeTests, ``External.Real.Shapes.theorem109, ``External.Real.shapeSegal,
      ``External.Real.Shapes.recoverAll, ``Internal.Shapes.collectTotalVia, ``Internal.Shapes.presentBased,
      ``External.Real.retractBody, ``External.Real.totalJoin, ``External.Real.tests_iff,
      ``Open.Relative.section46, ``External.Real.inverseContr]),
    (``External.Real.read107, [``External.Real.readRelative, ``Internal.theorem107, ``Internal.transportRefl]),
    (``External.Real.read108Edge, [``Internal.theorem108Edge, ``Internal.pathNaturalityRefl]),
    (``External.Real.read108, [``External.Real.overPath, ``External.Real.inverseContr,
      ``Internal.overArrowPath, ``Internal.mapIsoBeta, ``Internal.theorem108Edge]),
    (``External.Real.represented1011, [``Internal.Represented.result, ``Internal.Represented.cancel,
      ``RSTT.Simplicial.Segal.Yoneda.precompose]),
    (``External.Real.identify1011, [``External.Real.readRelative, ``Internal.Represented.identify,
      ``Internal.idtoisoEquiv]),
    (``External.Real.identifyAt, [``External.Real.two, ``Internal.Represented.identify,
      ``Internal.theorem1011Rezk, ``Internal.theorem1011]),
    (``transfer, [``forward, ``backward, ``Rays.discrete, ``group])]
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
    if n == ``transfer then
      for d in [``Groupoidal.theorem1010, ``Groupoidal.complete, ``Groupoidal.discrete] do
        if seen.contains d then throwError "Transfer relies on the independent geometric proof {d}"
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
