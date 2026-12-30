import SegalParameter
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Split
open RSTT.Simplicial.Split.Parameter

#print axioms OpenCore.Constructors.stable
#print axioms OpenCore.beta_of_equations
#print axioms OpenCore.classifiers
#print axioms OpenCore.directions
#print axioms OpenCore.read_natural
#print axioms OpenCore.read_through
#print axioms OpenCore.atOccurrence
#print axioms Free.proofs
#print axioms Free.occurrence
#print axioms Free.segalSpace
#print axioms Free.interpreted
#print axioms Free.recover
#print axioms Free.viaRealization

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`SegalParameter).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``OpenCore.classifiers, ``OpenCore.atOccurrence, ``Free.viaRealization] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of SegalParameter."

/- Follow bodies including the local auxiliary proofs produced by Lean.
A mention only in the type of a theorem does not pass this test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let tests := [
    (``Ordinary.useSymbol, [``Ordinary.Derivation.symbolF]),
    (``Ordinary.generic, [``Ordinary.useSymbol]),
    (``Free.formation, [``Ordinary.generic]),
    (``Free.proofs, [``Segal.theorem55, ``Free.formation]),
    (``OpenCore.through, [``Classifying.interpret]),
    (``OpenCore.classifiers, [``OpenCore.Constructors.stable, ``Parameter.Profile.Laws.criterion]),
    (``OpenCore.directions, [``OpenCore.read, ``Segal.theorem55]),
    (``Free.interpreted, [``OpenCore.through, ``Free.proofs, ``OpenCore.classifiers]),
    (``Free.external, [``Free.assignedAt, ``Parameter.tested]),
    (``Free.viaRealization, [``Free.interpreted, ``Free.external, ``OpenCore.act]),
    (``OpenCore.atOccurrence, [``OpenCore.open55, ``Descent.Coordinates.Basic.apply_symbol])]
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
