import VerticalSlice
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.VerticalSlice
open LeanFormalizations.CompleteSegalSpaces Lean

#print axioms sections
#print axioms fiber
#print axioms square
#print axioms transfer
#print axioms invertible_restriction
#print axioms transport
#print axioms transfer_iso

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`VerticalSlice).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``sections, ``fiber, ``square, ``transfer, ``transport, ``transfer_iso] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in VerticalSlice."

run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[``transfer_iso]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing declaration {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
  for n in [``verticalParameterHomEquiv, ``verticalSliceMappingSpaceHomEquiv,
      ``verticalSlicePointEvaluation, ``ReedySliceRestriction.restriction_evaluation_fst,
      ``square, ``transfer, ``transport] do
    unless seen.contains n do throwError "Missing proof dependency {n}"
  logInfo "Checked dependencies of the comparison."
