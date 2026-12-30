import OpenModels
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.OpenSemantics.Graph
universe u v w

noncomputable example {M : Interpretation.{u} sig} (ok : M.Models theory)
    {X : Type v} {Y : X → Type w}
    (h : ∀ x, Inverse (Transfer.hornRestriction ok (Y x))) :
    Inverse (Transfer.hornRestriction ok ((x : X) → Y x)) :=
  Instance.restrictionProduct ok X Y h

open RSTT.OpenOrdinary RSTT.Simplicial.OpenSegal

#print axioms Derivation.regular
#print axioms Derivation.natural
#print axioms theorem55
#print axioms rule56Pi
#print axioms rule56Shape
#print axioms sound
#print axioms State.pull_comp
#print axioms State.interpret_pull
#print axioms Display.read_at
#print axioms Segal.fromInjective
#print axioms Transfer.criterion
#print axioms Instance.base
#print axioms Instance.fiber
#print axioms Instance.product
#print axioms weak_realizer
#print axioms instance46
#print axioms Instance.restrictionProduct_at
#print axioms ShapeDisplay.product_at
#print axioms Examples.different
#print axioms Examples.noElement
#print axioms Examples.noSection
#print axioms Examples.noGenericSegal

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`RSTT.Ordinary.Derivation, `RSTT.Parameter.Derivation, `RSTT.Semantics.Graph.sound,
      `RSTT.OpenOrdinary.Derivation.evalPoint, `RSTT.OpenOrdinary.Derivation.decodeUnit] do
    if env.contains n then throwError "Unexpected system or rule {n}"
  for n in [``Derivation.point, ``Derivation.pointOn, ``Derivation.idElim, ``Derivation.star,
      ``Derivation.domainF, ``Derivation.fiberF, ``Derivation.displayEq, ``sound,
      ``rule56Pi, ``rule56Shape, ``Segal.allDemands, ``Transfer.commutes,
      ``ShapeDisplay.product, ``Instance.restrictionProduct] do
    unless env.contains n do throwError "Missing declaration {n}"
  for ns in [`RSTT.OpenOrdinary, `RSTT.Simplicial.OpenSegal, `RSTT.Simplicial.OpenTriangleRetract,
      `RSTT.OpenSemantics] do
    let names := env.constants.fold (fun acc n _ =>
      if ns.isPrefixOf n then acc.push n else acc) (#[] : Array Name)
    if names.isEmpty then throwError "No declarations checked in {ns}"
    for n in names do
      for ax in ← collectAxioms n do
        unless ax == ``propext || ax == ``Quot.sound ||
            (ns == `RSTT.OpenSemantics && ax == ``Classical.choice) do
          throwError "{n} depends on unexpected axiom {ax}"
    logInfo m!"Checked {names.size} declarations in {ns}."
