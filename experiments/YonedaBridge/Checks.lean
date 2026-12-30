import YonedaBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split
open LeanFormalizations.CompleteSegalSpaces

open RSTT.Simplicial.Split.Representable
open HigherToposTheory LeanFormalizations.Quasicategories
open RSTT.YonedaBridge

#print axioms Axes.comparison
#print axioms Axes.horizontal_weak
#print axioms Pair.fromOrdered_weak
#print axioms Pair.fromLeft_weak
#print axioms Pair.evaluates
#print axioms Pair.restrict_all
#print axioms align
#print axioms Printed.value_eq
#print axioms Pair.atIdentity
#print axioms Pair.embedding
#print axioms Pair.normalized
#print axioms Pair.strictEmbedding

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`YonedaBridge]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in YonedaBridge."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Pair.evaluates, [``Representable.trivial, ``Native.yonedaWeak,
      ``rlp_monomorphisms_representableLeftMapEvaluation, ``Axes.comparison, ``Axes.horizontal_weak]),
    (``Pair.restrict_all, [``Pair.restricts, ``Pair.strictMap_point, ``Pair.pointwise, ``Pair.rowPoint_eval, ``Pair.cssPoint_eval]),
    (``Pair.embedding, [``Pair.input, ``align, ``Pair.fromOrdered_weak, ``Pair.fromLeft_weak,
      ``printedYonedaRightMappingToSections_value_comparison,
      ``printedYonedaRightMappingSpaceMap_geometric,
      ``rlp_monomorphisms_printedYonedaSectionIdentityEvaluation]),
    (``Pair.strictEmbedding, [``Strict.square, ``Strict.original, ``Pair.largeFiber,
      ``printedYonedaStrictSectionEvaluation_comparison, ``printedYonedaStrictSectionsToClassifier_geometric,
      ``Printed.value_eq, ``Native.yonedaWeak]),
    (``Pair.normalized, [``Pair.embedding, ``Pair.anySection, ``Representable.right, ``RelativeYoneda.join,
      ``Native.yonedaWeak])]
  for (n, expected) in tests do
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
