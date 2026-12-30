import ReedyYoneda
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split RSTT.Simplicial.Segal
open LeanFormalizations.CompleteSegalSpaces

#print axioms Lines.presentation
#print axioms Lines.slice
#print axioms Lines.arrow
#print axioms Lines.join
#print axioms Native.arrow
#print axioms Native.yoneda
#print axioms Native.yonedaWeak

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`CovariantTransfer, `YonedaTransfer, `YonedaGeometry, `VerticalSlice,
    `ArrowColumns, `ReedyYoneda]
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
    (``Native.yonedaWeak, [``Native.yoneda, ``Native.arrow, ``Lines.slice,
      ``YonedaArrowComparison.isIso_covariantYonedaEvaluation_iff_arrowEvaluation,
      ``VerticalSlice.transfer_iso, ``Parameter.ArrowColumns.Presentation.iso,
      ``Lines.equivalence, ``Lines.reads, ``Lines.readId, ``Lines.readEnds,
      ``Probe.sections_pull, ``Probe.twiceAt, ``Meaning.criterion,
      ``Fibers.equiv_iff, ``Proof.laws, ``Yoneda.Direct.component, ``Yoneda.compute,
      ``RSTT.Ordinary.Inverse.equiv, ``Real.localExt, ``Weak.realize, ``Input.left,
      ``Input.covName, ``Open.sound]),
    (``Proof.both, [``Yoneda.componentPath, ``Yoneda.Direct.component]),
    (``Natural.inverseSquare, [``Yoneda.Target.onEdge, ``Real.ext])]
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
