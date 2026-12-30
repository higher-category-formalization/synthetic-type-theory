import OrdinarySlice
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.Split.Parameter RSTT.Simplicial.Split.Parameter.OrdinarySlice
open RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.Transfer.YonedaComparison.OnNerves

#print axioms classify_line
#print axioms paths
#print axioms standard
#print axioms correspond
#print axioms triangle
#print axioms unit
#print axioms change
#print axioms strict
#print axioms strict_target
#print axioms strict_unit
#print axioms strict_geometric
#print axioms value_strict
#print axioms Ordinary.evaluates
#print axioms Ordinary.evaluates_any
#print axioms maps
#print axioms sectionsOver
#print axioms evaluated
#print axioms Ordinary.overEquiv
#print axioms Ordinary.evaluation_at_identity
#print axioms Ordinary.every_map
#print axioms Ordinary.encode
#print axioms Ordinary.interpreted
#print axioms Ordinary.commutes
#print axioms Ordinary.weak

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`OrdinarySlice).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``strict_geometric, ``Ordinary.overEquiv, ``Ordinary.evaluation_at_identity] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of OrdinarySlice."

/- Follow bodies including the local auxiliary proofs produced by Lean.
A mention only in the type of a theorem does not pass this test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let tests := [
    (``asPath, [``ArrowColumns.start, ``Based.src]),
    (``asDirected, [``ArrowColumns.start, ``ArrowColumns.finish]),
    (``classify_line, [``Based.read_classify]),
    (``paths, [``Based.line_ext, ``classify_line]),
    (``standard, [``paths, ``Based.identity_line, ``asPath_target]),
    (``correspond, [``ArrowColumns.Presentation.natural]),
    (``strict_geometric, [``geometric, ``standard]),
    (``geometric, [``cells_eq]),
    (``cells_eq, [``ArrowColumns.Presentation.read_cells, ``correspond]),
    (``value_reindex, [``unit]),
    (``Ordinary.evaluates, [``value_strict, ``Diagram.evaluation]),
    (``sectionsOver, [``maps, ``ArrowColumns.Presentation.over_base]),
    (``evaluated, [``ArrowColumns.Presentation.identity, ``map_comp]),
    (``Ordinary.evaluation_at_identity, [``evaluated, ``Ordinary.evaluates]),
    (``Ordinary.every_map, [``Ordinary.evaluation_at_identity]),
    (``Ordinary.interpreted, [``RSTT.Simplicial.Split.External.Lines.evalAt, ``Ordinary.evaluates]),
    (``Ordinary.commutes, [``Ordinary.evaluation_at_identity, ``Ordinary.interpreted]),
    (``Ordinary.weak, [``RSTT.Simplicial.Split.External.Native.arrowWeak,
      ``RSTT.Simplicial.Split.NerveReedy.fibrant, ``RSTT.Simplicial.Split.NerveReedy.left])]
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
