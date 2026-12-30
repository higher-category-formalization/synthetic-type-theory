import ArrowColumns
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.Split.Parameter.ArrowColumns
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
open LeanFormalizations.Quasicategories

#print axioms cylinder
#print axioms fixed_iff
#print axioms read_to
#print axioms read_h
#print axioms read_v
#print axioms read_target
#print axioms read_identity
#print axioms Presentation.iso
#print axioms Presentation.over_base
#print axioms Presentation.identity

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`ArrowColumns).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Presentation.iso, ``Presentation.over_base, ``Presentation.identity] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of ArrowColumns."

/- Follow bodies including the local auxiliary proofs produced by Lean.
A mention only in the type of a theorem does not pass this test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let tests := [
    (``read_v, [``fixedSourceArrowsMap_onCylinder]),
    (``read_h, [``fixedSourceArrowsHomEquiv_naturality]),
    (``read_target, [``fixedSourceArrowsHomEquiv_target]),
    (``read_identity, [``constArrow_cylinder]),
    (``toFiber, [``baseCylinder, ``fixedSourceArrowsHomEquiv]),
    (``baseCylinder, [``fixed_iff, ``cylinder]),
    (``Presentation.cells, [``Presentation.e, ``toFiber, ``represent]),
    (``Presentation.cell_h, [``read_h, ``Presentation.natural, ``cylinder_h]),
    (``Presentation.cell_v, [``read_v, ``Presentation.natural, ``cylinder_v]),
    (``Presentation.iso, [``Presentation.level, ``Presentation.cell_h]),
    (``Presentation.level, [``Presentation.cell_v]),
    (``Presentation.over_base, [``Presentation.target, ``destination, ``read_target]),
    (``Presentation.identity, [``read_identity, ``Presentation.unit, ``Presentation.natural, ``constant_form])]
  for (n, required) in tests do
    let mut deps : NameSet := {}
    let mut work := [n]
    while let k :: rest := work do
      work := rest
      let some ci := env.checked.get.find? k | throwError "Missing declaration {k}"
      let some body := ci.value? (allowOpaque := true) | throwError "No body for {k}"
      for d in body.getUsedConstants do
        if deps.contains d then continue
        deps := deps.insert d
        if n.isPrefixOf d && n != d then work := d :: work
    for d in required do
      unless deps.contains d do throwError "Body of {n} does not use {d}"
  logInfo m!"Verified direct dependencies of {tests.length} proof and program bodies."
