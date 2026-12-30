import Cocartesian.Uniform
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Grothendieck

#print axioms overSimplex
#print axioms Coherent.pointwise
#print axioms Pointwise.iff_closed
#print axioms Local.global
#print axioms Dual.Selection.baseChange
#print axioms Dual.overlap
#print axioms Dual.initial
#print axioms Dual.CartPair.replaceFirst
#print axioms Dual.comm
#print axioms Dual.rightIso
#print axioms Dual.pair
#print axioms Dual.simplex
#print axioms Dual.Selection.closed
#print axioms Coherent.closed
#print axioms Coherent.global
#print axioms Coherent.cocartesian
#print axioms Dual.choose
#print axioms coherent_iff
#print axioms criterion
#print axioms Dual.Request.classify_pre
#print axioms Dual.Selection.uniform
#print axioms Dual.selection_iff
#print axioms uniform_iff
#print axioms Construction.square
#print axioms Construction.cocartesian
#print axioms Construction.coherent
#print axioms Construction.restrict_base
#print axioms Construction.restrict_comparison
#print axioms Construction.local_iff
#print axioms Construction.classified
#print axioms Construction.relative
#print axioms BaseChange.endpoint
#print axioms BaseChange.transport
#print axioms Construction.value_equivalence
#print axioms Construction.exists_action
#print axioms Construction.action
#print axioms Construction.classified_iff
#print axioms Construction.fromRelative_equivalence

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`Cocartesian).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in Cocartesian."
