import Pilot

open Lean RSTT.Simplicial.Transfer.Reedy

#print axioms roundTrip
#print axioms presentation
#print axioms lifts
#print axioms fibration
#print axioms rectangleTest
#print axioms matching
#print axioms model
#print axioms expIso
#print axioms exp_post
#print axioms exp_pre
#print axioms displayIso
#print axioms display_fibration
#print axioms extension
#print axioms changeName
#print axioms changeTerm
#print axioms boundaryValue
#print axioms smallReedy
#print axioms smallTrivial
#print axioms genericReedy
#print axioms genericTrivial
#print axioms universeExtension
#print axioms good_cancel
#print axioms good_llp
#print axioms LeftHorns.left
#print axioms startTest
#print axioms corner_test
#print axioms left_iff
#print axioms initialComparison
#print axioms a27
#print axioms a29_test
#print axioms directed
#print axioms NonStrict.separates
#print axioms weightedIso
#print axioms vertical_test
#print axioms segal
#print axioms a22Iso
#print axioms a21
#print axioms shape_a21
#print axioms shape_trivial
#print axioms comparisons
#print axioms native_a21
#print axioms codes_fibrant
#print axioms classify_codes
#print axioms leibniz_fibration
#print axioms leibniz_trivial
#print axioms leibniz_trivial_weight
#print axioms leibniz_fibrant
#print axioms homotopy_iff
#print axioms homotopy_left
#print axioms interpreted_segal
#print axioms geometric_tests
#print axioms eliminate_path
#print axioms endpoints_trivial
#print axioms contract_trivial
#print axioms contraction_iff
#print axioms reedy_contraction
#print axioms extension_trivial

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
