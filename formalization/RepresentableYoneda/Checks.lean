import RepresentableYoneda
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split
open LeanFormalizations.CompleteSegalSpaces

open RSTT.Simplicial.Split.Representable
#print axioms Representable.trivial
#print axioms identity_edge
#print axioms natural
#print axioms inverseSquare
#print axioms leftUnit
#print axioms precomposition
#print axioms compose_triangle
#print axioms component_comp
#print axioms fullyFaithful
#print axioms row_proj

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`RepresentableYoneda]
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
  logInfo m!"Audited {names.size} declarations across the transfer packages."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Representable.trivial, [``RelativeYoneda.join, ``Native.yonedaWeak, ``compareAt]),
    (``component_comp, [``component_inverse, ``mulPoint]),
    (``compose_triangle, [``triangle, ``duplicate_source, ``duplicate_proj, ``duplicate_face, ``value_seq]),
    (``precomposition, [``right, ``RelativeYoneda.choicePath]),
    (``fullyFaithful, [``components, ``Native.yonedaWeak])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
