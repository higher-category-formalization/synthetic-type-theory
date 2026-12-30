import Reedy

open Lean RSTT.Simplicial.Transfer.Reedy

#print axioms roundTrip
#print axioms presentation
#print axioms lifts
#print axioms fibration
#print axioms rectangleTest
#print axioms matching
#print axioms expIso
#print axioms exp_post
#print axioms exp_pre
#print axioms displayIso
#print axioms display_fibration
#print axioms extension
#print axioms changeName
#print axioms changeTerm
#print axioms boundaryValue
#print axioms good_cancel
#print axioms good_llp
#print axioms LeftHorns.left
#print axioms startTest
#print axioms corner_test
#print axioms left_iff
#print axioms initialComparison
#print axioms a27
#print axioms a29_test
#print axioms weightedIso
#print axioms vertical_test
#print axioms segal
#print axioms a22Iso
#print axioms a21
#print axioms shape_a21
#print axioms shape_trivial
#print axioms extension_trivial
#print axioms native_a21

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Transfer.Reedy).isPrefixOf u then
      acc.push n
    else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} Reedy declarations."
