import HigherFin
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split RSTT.Simplicial.Segal
open LeanFormalizations.CompleteSegalSpaces

open RSTT.ClassifyingDiagram RSTT.RezkComparison
#print axioms Higher.kan_left
#print axioms Higher.identify
#print axioms Higher.leftCoefficient
#print axioms Higher.transfer
#print axioms Higher.skeleton
#print axioms Higher.allPointed
#print axioms Higher.zeroIso
#print axioms Higher.concrete
#print axioms Higher.groups
#print axioms Higher.retract
#print axioms Higher.detects
#print axioms Higher.loop
#print axioms Higher.mappingLoop

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`HigherFin]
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
    (``Higher.transfer, [``RelativeYoneda.join, ``Native.yonedaWeak, ``Higher.leftCoefficient, ``Higher.kan_left, ``Groupoidal.discrete]),
    (``Higher.groups, [``Higher.transfer, ``Higher.zeroIso, ``Higher.chains, ``Higher.kan]),
    (``Higher.loop, [``Higher.retract, ``Higher.detects, ``Higher.zeroIso]),
    (``Higher.mappingLoop, [``Higher.retract, ``Higher.detects, ``RelativeYoneda.sectionOf, ``RelativeYoneda.join, ``Native.yonedaWeak])]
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
