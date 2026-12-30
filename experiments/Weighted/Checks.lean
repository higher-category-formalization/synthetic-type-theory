import Weighted
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Weighted
universe u v

example (X : Double.{u}) (h : MatchingTest (Double.a22 X)) :
    BoundaryTest (restriction (inclusion (hornInSimplex 3 2)) X) :=
  (shape_horns X).mpr ((a21_matching X).mpr h) 3 2 (by decide) (by decide)

example (X : Double.{u}) (h : ShapeHornTest X) :
    BoundaryTest (restriction (rs520 0) X) :=
  (shape_generators X).mp h 0

example (C : Cat.{u,v}) (m n : Nat) :
    HasLift (rim n).into (restriction (rs520 m) C.object) :=
  (shape_generators C.object).mp (nerve C) m n

example (m : Nat) :
    Square (generator m) (inclusion (pushIncl (boundaryInSimplex m) horn₂₁InSimplex)) :=
  compare520 m

#print axioms untranspose_transpose
#print axioms transpose_untranspose
#print axioms Cover.universal
#print axioms interchange
#print axioms second
#print axioms a22_level
#print axioms compare520
#print axioms compare520At
#print axioms comparePushoutRight
#print axioms matching_test
#print axioms Coface.lift
#print axioms Clamp.fills
#print axioms Grid.Index.meet
#print axioms Grid.Index.cell
#print axioms Grid.all_stages
#print axioms a23_tests
#print axioms a21_matching
#print axioms shape_matching
#print axioms shape_generators
#print axioms nerve

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer.Weighted).isPrefixOf n then acc.push n else acc)
    (#[] : Array Name)
  for n in [``a22_level, ``matching_test, ``Grid.Index.cell, ``a23_tests, ``a21_matching,
      ``shape_matching, ``shape_generators, ``nerve] do
    unless names.contains n do throwError "Expected declaration {n} is missing"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} weighted transfer declarations."
