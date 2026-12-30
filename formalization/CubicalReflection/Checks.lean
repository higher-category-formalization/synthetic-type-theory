import CubicalReflection
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open TinyInterval.Derived

#print axioms Bridge.isIso_eta
#print axioms Resolution.relative
#print axioms reflected_cone
#print axioms reflected_terminal
#print axioms Tiny.flat_natural
#print axioms Tiny.relative
#print axioms Tiny.universal
#print axioms Tests.descent
#print axioms Tests.reflected
#print axioms ReedyTest.embedded
#print axioms Requests.detects
#print axioms Requests.upgrade
#print axioms Locus.generic
#print axioms Locus.pull
#print axioms Locus.relative
#print axioms Arrows.recognizes
#print axioms Arrows.decoded
#print axioms Families.complete
#print axioms Families.selection
#print axioms Families.represents
#print axioms Families.row_roundtrip

#print axioms Tiny.right_iff
#print axioms Arrows.tiny_decoded
#print axioms Columns.power_natural
#print axioms Selection.criterion
#print axioms Selection.arbitrary
#print axioms Selection.iff_cocartesian
#print axioms Selection.relative
#print axioms Selection.universal

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`CubicalReflection).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in CubicalReflection."
  let tests := [
    (``Resolution.relative, [``Resolution.unit_weak, ``Resolution.unit_mono, ``mixed], []),
    (``reflected_cone, [``restrict_pullback, ``Rows.test], []),
    (``Tiny.universal, [``Tiny.classification, ``Tiny.relative, ``Test.relift], []),
    (``Tests.reflected, [``Tests.restricted, ``Filter.derived, ``Filter.left], []),
    (``Locus.pull, [``Locus.classify, ``Locus.recognize,
      ``HigherToposTheory.isCartesianFibration_iff_forall_stdSimplex], [``Families.classifier]),
    (``Arrows.decoded, [``Arrows.selection, ``Arrows.witness, ``Dependent.relative,
      ``RSTT.Grothendieck.Dual.LocalLifts.display_trivial_over, ``Locus.cubical,
      ``LeanFormalizations.CompleteSegalSpaces.coherentNerve_isReedyTrivialFibration_iff_rlp_monomorphisms],
      [``Families.classifier, ``Requests.combined, ``RSTT.Grothendieck.Dual.LocalLifts.choices]),
    (``Arrows.tiny_decoded, [``Tiny.right_iff, ``Tiny.split, ``Arrows.decoded], []),
    (``Selection.arbitrary, [``Selection.criterion, ``Selection.untranspose, ``Tiny.sliced,
      ``Arrows.cubical_iff, ``Columns.power_natural, ``Columns.interchange,
      ``LeanFormalizations.CompleteSegalSpaces.coherentNerveHorizontalColumnsIso],
      [``Families.classifier, ``Requests.combined, ``RSTT.Grothendieck.Dual.LocalLifts.choices]),
    (``Selection.relative, [``Selection.recover, ``Selection.extension, ``Tiny.over],
      [``Requests.combined]),
    (``Families.row_roundtrip, [``Families.roundtrip, ``Families.underlying, ``Requests.isIso], [])]
  for (n, required, forbidden) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless localDecl k do continue
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
    for d in forbidden do
      if seen.contains d then throwError "Unexpected dependency of {n} on {d}"
  logInfo m!"Verified {tests.length} proof dependency tests."
