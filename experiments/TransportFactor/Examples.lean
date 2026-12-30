import FlatParameters.FactorLong
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace RecoveryAudit
open Lean RSTT RSTT.FlatParameters

def dependencies (c : ConstantInfo) : Array Name :=
  let extra := match c with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  c.type.getUsedConstants ++ extra

def excluded : List Name := [`HigherToposTheory, `Straightening, `RSTT.Grothendieck,
  `RSTT.CategoryUniverse, `RSTT.ModalSTT, `RSTT.Triangulated, `RSTT.HornLifts,
  `RSTT.FlatParameters.Derivation.GluingHorn]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``TransportFactor.proofTyped] do
    let mut seen : Std.HashSet Name := {root}
    let mut queue := #[root]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      i := i+1
      if excluded.any (·.isPrefixOf k) && ![``Derivation.GluingHorn.fe, ``Derivation.GluingHorn.feTyped, ``Derivation.GluingHorn.mapCongr].contains k then throwError "unexpected dependency of {root} on {k}"
      let some ci := env.find? k | throwError "unknown declaration {k}"
      for d in dependencies ci do
        if seen.contains d then continue
        seen := seen.insert d
        queue := queue.push d
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.Factor.compositeTyped,
        ``Derivation.Factor.decoratedTyped,
        ``Derivation.Factor.eliminateTyped,
        ``Derivation.Vertical.liftTyped,
        ``Derivation.Selection.sufficientTyped,
        ``Realization.inverseDataTyped,
        ``TransportFactor.projectionBeta,
        ``Realization.compareSegal,
        ``Derivation.Push.walkingNullity] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.TransportFactor
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms TransportFactor.proofTyped
example (Γ : Env) :
    Judges (Γ.lock .flat) TransportFactor.proof
      (Realization.conditional fun a => Form.arr (TT.hasLocal a)
        (Form.isEquiv (TransportFactor.flagged a) (TT.dsections a)
          (Form.lam (TransportFactor.flagged a) fun z => TT.diag (Form.fst z)))) :=
  TransportFactor.proofTyped _
