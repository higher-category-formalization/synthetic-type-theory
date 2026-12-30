import FreeSegal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Split
open RSTT.Simplicial.Split.Parameter

#print axioms FreeSegal.restriction
#print axioms FreeSegal.constructors
#print axioms FreeSegal.assigned
#print axioms FreeSegal.sections
#print axioms FreeSegal.recover
#print axioms FreeSegal.segalSpace
#print axioms FreeSegal.atOccurrence
#print axioms FreeSegal.Transport.openLine
#print axioms FreeSegal.Transport.alongName
#print axioms FreeSegal.Transport.transport
#print axioms FreeSegal.Transport.along_pull
#print axioms FreeSegal.Transport.mixed
#print axioms FreeSegal.Transport.action_pull
#print axioms FreeSegal.Dependent.reads
#print axioms FreeSegal.Dependent.occurrence
#print axioms FreeSegal.PathTransfer.unitLaw
#print axioms FreeSegal.PathTransfer.triangleLaw
#print axioms FreeSegal.PathTransfer.compositionLaw
#print axioms FreeSegal.PathTransfer.reindex

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`FreeSegal).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``FreeSegal.constructors, ``FreeSegal.atOccurrence, ``FreeSegal.segalSpace] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of FreeSegal."

/- Follow bodies including the local auxiliary proofs produced by Lean.
A mention only in the type of a theorem does not pass this test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let tests := [
    (``FreeSegal.Dependent.reads, [``Open.Model.assigned_last]),
    (``FreeSegal.Dependent.occurrence, [``Descent.Coordinates.Basic.apply_symbol,
      ``FreeSegal.Dependent.readsDisplay]),
    (``FreeSegal.PathTransfer.reindex, [``Open.Model.subTm, ``FreeSegal.PathTransfer.realizes]),
    (``FreeSegal.PathTransfer.unitLaw, [``FreeSegal.PathTransfer.path, ``Segal.Covariant.unit]),
    (``FreeSegal.PathTransfer.triangleLaw, [``FreeSegal.PathTransfer.path,
      ``Segal.DependentTriangle.transportTriangle]),
    (``FreeSegal.PathTransfer.compositionLaw, [``FreeSegal.PathTransfer.path,
      ``Segal.DependentTriangle.transportComposition]),
    (``FreeSegal.Transport.mixed, [``FreeSegal.Transport.transport, ``FreeSegal.Transport.presents_pull]),
    (``FreeSegal.Transport.presents_pull, [``Open.Model.subTm, ``FreeSegal.Transport.close_pull]),
    (``FreeSegal.Transport.transport, [``FreeSegal.Transport.edge, ``FreeSegal.Transport.lift]),
    (``FreeSegal.Transport.lift, [``FreeSegal.Transport.openLine, ``FreeSegal.Transport.alongName,
      ``FreeSegal.Transport.atFace, ``Segal.Covariant.chosen, ``Segal.Covariant.act]),
    (``FreeSegal.Transport.openLine, [``Open.Ext.openSection]),
    (``FreeSegal.Transport.action_pull, [``Segal.action_ps, ``Segal.action_sub]),
    (``FreeSegal.segalSpace, [``Free.viaRealization, ``Open.Model.equations,
      ``FreeSegal.constructors, ``FreeSegal.assigned]),
    (``FreeSegal.atOccurrence, [``OpenCore.atOccurrence, ``FreeSegal.constructors,
      ``Open.Model.equations]),
    (``FreeSegal.sections, [``Free.interpreted, ``Open.Model.equations, ``FreeSegal.constructors]),
    (``FreeSegal.constructors, [``FreeSegal.readRestriction, ``FreeSegal.readDiagram,
      ``FreeSegal.observation, ``FreeSegal.binder]),
    (``FreeSegal.readRestriction, [``Open.Eval.agree, ``FreeSegal.restriction]),
    (``FreeSegal.restriction, [``Open.Ext.openSection, ``Open.Ext.restrict, ``Open.Eval.extLam]),
    (``FreeSegal.assigned, [``Open.Named.slot]),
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
