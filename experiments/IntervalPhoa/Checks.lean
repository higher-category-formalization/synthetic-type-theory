import TriangulatedModel.PhoaPrinciple
import FlatParameters.PhoaPrinciple
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT RSTT.Triangulated RSTT.Triangulated.Context
open RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn
open A2.Phoa

#print axioms Phoa.impliesUnaryTyped
#print axioms Phoa.impliesCutTyped
#print axioms Phoa.innerCutOfNormal
#print axioms A2.Phoa.iso
#print axioms normalTerm
#print axioms unaryTerm
#print axioms principleTerm
#print axioms normalElab
#print axioms unaryElab
#print axioms principleElab
#print axioms normalTerm_pull
#print axioms unaryTerm_pull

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
    (``Phoa.impliesUnaryTyped, [``Phoa.toNormalChecked,``Phoa.startChecked,``Phoa.finishChecked,
      ``Phoa.deriveChecked,``Phoa.capChecked,``TT.Basic.joinAbsorb,``TT.Basic.meetAbsorb]),
    (``Phoa.impliesCutTyped, [``GluingHorn.cutSquareTyped,``GluingHorn.rawBeta,``Phoa.unaryOfPhoa]),
    (``Phoa.innerCutOfNormal, [``GluingHorn.boundRuleTyped,``Phoa.unaryOfNormal]),
    (``A2.Phoa.iso, [``A2.Phoa.bit_le,``A2.Phoa.bits,``A2.Phoa.ext,``A2.Phoa.polynomial_eval]),
    (``arrows_pull, [``A2.Phoa.cylinder_step,``Family.body_change]),
    (``normalTerm, [``A2.Phoa.equation,``A2.Phoa.normal,``A2.Phoa.app,``Family.lam]),
    (``unaryTerm, [``A2.Phoa.lower_bound,``A2.Phoa.upper_bound,``A2.Phoa.ordered,``Family.pack]),
    (``principleTerm, [``A2.Phoa.determined,``A2.Phoa.read_functions,``A2.Phoa.start_agrees,
      ``A2.Phoa.finish_agrees,``A2.equal,``A2.Phoa.at_top]),
    (``normalElab, [``Russell.Elab.join,``Russell.Elab.meet,``A2.Phoa.appElab]),
    (``unaryElab, [``Russell.Elab.order,``A2.Phoa.highElab,``A2.Phoa.lowElab,``Russell.Elab.sigma]),
    (``principleElab, [``A2.Phoa.detectElab,``A2.Phoa.Reads.detect,``A2.Phoa.detectType_pull]),
    (``normalTerm_pull, [``A2.Phoa.form_pull,``A2.Phoa.arrows_pull,``Family.lam_pull,``A2.id_mono]),
    (``unaryTerm_pull, [``A2.Phoa.both_pull,``Family.sigma_pull,``A2.Phoa.pair_mono,``Family.lam_pull])]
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
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
