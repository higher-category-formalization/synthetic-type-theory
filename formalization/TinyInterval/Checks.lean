import TinyInterval
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms TinyInterval.from_to
#print axioms TinyInterval.uncurry_curry
#print axioms TinyInterval.curry_uncurry
#print axioms TinyInterval.counit_unique
#print axioms TinyInterval.mateN_unmateN
#print axioms TinyInterval.unmateN_mateN
#print axioms TinyInterval.lift_forward
#print axioms TinyInterval.lift_back
#print axioms TinyInterval.Test.transpose_section

#print axioms TinyInterval.Test.transpose_as_lift
#print axioms TinyInterval.Classifier.classifyS
#print axioms TinyInterval.Classifier.Selected.selection
#print axioms TinyInterval.Classifier.selected_of_representables
#print axioms TinyInterval.Classifier.factors_Cat
#print axioms TinyInterval.Classifier.cat_lifts
#print axioms TinyInterval.Classifier.Universal.local_test
#print axioms TinyInterval.Classifier.classifyCat
#print axioms TinyInterval.Classifier.Selected.square
#print axioms TinyInterval.Classifier.Covariant.cocartesian
#print axioms TinyInterval.Classifier.includeS_over

#print axioms TinyInterval.Map.Trivial.rightN
#print axioms TinyInterval.Map.Trivial.baseChange
#print axioms TinyInterval.Test.coverage
#print axioms TinyInterval.Labels.source_trivial
#print axioms TinyInterval.Ordered.inner
#print axioms TinyInterval.Ordered.promote
#print axioms TinyInterval.Ordered.geometry
#print axioms TinyInterval.Ordered.classify
#print axioms TinyInterval.Ordered.cocartesian_iff

#print axioms TinyInterval.Reflection.simplicial_iff
#print axioms TinyInterval.Reflection.simplicial_L
#print axioms TinyInterval.Reflection.reflect_into
#print axioms TinyInterval.Reflection.eta_natural
#print axioms TinyInterval.Reflection.local_iff_inverse
#print axioms TinyInterval.Reflection.local_nerve
#print axioms TinyInterval.Reflection.local_cube
#print axioms TinyInterval.Reflection.local_interval
#print axioms TinyInterval.Reflection.local_labels
#print axioms TinyInterval.Reflection.Shift.pullbackL
#print axioms TinyInterval.Reflection.Shift.naturalL
#print axioms TinyInterval.Reflection.Shift.eta_pullback
#print axioms TinyInterval.Reflection.IsTerminal.reflector

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`TinyInterval).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."
