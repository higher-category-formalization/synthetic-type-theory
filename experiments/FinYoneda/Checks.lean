import FinYoneda
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.Evaluation
open RSTT.Simplicial.Split.External
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.Quasicategories

example {E X : BisimplicialSet} {p : E ⟶ X}
    (hx : IsCompleteSegalSpaceSpec X)
    (hp : IsReedyLeftFibration p) (a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (covariantYonedaEvaluation p a)) :=
  Native.yoneda hx hp a

noncomputable example (s : Pointed.Size) :
    (Functor.const SimplexCategoryᵒᵖ).obj (Pointed.Elem s) ≅ B Pointed.underlying s :=
  fiberIso Pointed.names s

noncomputable example (s : Pointed.All) :
    (Functor.const SimplexCategoryᵒᵖ).obj (Pointed.Val s) ≅ B Pointed.allUnderlying s :=
  fiberIso Pointed.allNames s

#print axioms Evaluation.fiberIso
#print axioms Evaluation.transfer
#print axioms Evaluation.readValue_weak
#print axioms Evaluation.skeleton
#print axioms Evaluation.allPointed

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == `FinYoneda then acc.push n else acc)
    (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of FinYoneda."
  for (n, ds) in [
      (``Evaluation.skeleton, [``Evaluation.transfer, ``Pointed.names]),
      (``Evaluation.allPointed, [``Evaluation.transfer, ``Pointed.allNames]),
      (``Evaluation.transfer, [``Native.yonedaWeak, ``Names.left, ``RSTT.ClassifyingDiagram.complete]),
      (``Evaluation.readValue_weak, [``Evaluation.transfer, ``Evaluation.fiberIso]),
      (``Evaluation.fiberIso, [``Evaluation.restrict, ``Evaluation.identify])] do
    -- Lean can place the naturality proof in an auxiliary declaration.
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless names.contains k do continue
      let some ci := env.find? k | throwError "Missing {k}"
      let some body := ci.value? (allowOpaque := true) | continue
      todo := body.getUsedConstants.toList ++ todo
    for d in ds do
      unless seen.contains d do throwError "{n} does not use {d}"
  logInfo "Verified dependencies of both applications, the general statement and the fiber comparison."
