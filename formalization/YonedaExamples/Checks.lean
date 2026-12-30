import YonedaExamples
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT.YonedaBridge RSTT.YonedaBridge.Examples RSTT.Simplicial.Split

#print axioms RSTT.YonedaBridge.Examples.action
#print axioms ofRealization
#print axioms allParameters
#print axioms finiteSkeleton
#print axioms finitePointed
#print axioms finiteRepresentable

open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.YonedaBridge.Examples.action, [``RezkExamples.comparison, ``Pair.existsComparison,
      ``Pair.compatible, ``Pair.viaFamily_square, ``Pair.row_weak,
      ``RSTT.Simplicial.Split.External.Native.yonedaWeak]),
    (``finiteSkeleton, [``RezkExamples.skeleton, ``RezkExamples.comparison, ``covariantFullyFaithful]),
    (``finitePointed, [``RezkExamples.allPointed, ``RezkExamples.comparison, ``natural]),
    (``finiteRepresentable, [``RezkExamples.allPointed, ``RezkExamples.comparison, ``Pair.allTests])]
  for (n, expected) in tests do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      if let some ci := env.find? k then
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
