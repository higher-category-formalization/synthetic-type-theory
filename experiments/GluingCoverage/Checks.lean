import FlatParameters.GluingDenseInner
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn

#print axioms LocalCut.transferTyped
#print axioms LocalCut.denseTyped
#print axioms LocalCut.unaryToSquareTyped
#print axioms LocalCut.innerTyped
#print axioms Directed.localPointInner
open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`TriangulatedModel).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`FlatParameters).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`CubicalReflection).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`TriangulatedSyntax).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."
  let tests : List (Name × List Name) := [
    (``LocalCut.transferTyped, [``LocalCut.triangleChecked,``LocalCut.changeBeta,``recoverTyped,``rowTyped]),
    (``LocalCut.denseTyped, [``LocalCut.transferTyped,``cutTyped,``LocalCut.caseTyped,``LocalCut.forthTyped,
      ``LocalCut.backTyped,``propEitherTyped]),
    (``LocalCut.typed, [``LocalCut.upperChecked,``LocalCut.lowerChecked,``LocalCut.denseTyped,``boundChecked]),
    (``LocalCut.unaryToSquareTyped, [``LocalCut.moveChecked,``LocalCut.squareChecked,``joinedTyped,``cappedTyped]),
    (``LocalCut.innerTyped, [``LocalCut.unaryToSquareTyped,``LocalCut.cutBySquareTyped,``LocalCut.typed,``rawBeta]),
    (``Directed.localPointInner, [``LocalCut.innerTyped,``useDecodeTyped,``Directed.pointSegalTyped,
      ``Directed.fromSquaresBeta,``Triangle.inputComparison])]
  for (n, required) in tests do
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
    if seen.contains ``GluingHorn.cutSquareTyped || seen.contains ``Directed.pointInner || seen.contains ``GluingHorn.unary then
      throwError "Unexpected reliance on the unrestricted estimates in {n}"
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
