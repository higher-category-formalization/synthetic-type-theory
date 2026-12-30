import FlatParameters.ShortFinish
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
  for root in [``ShortAction.proofTyped] do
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
    for d in [``Derivation.Arrow.linesTyped, ``Derivation.Arrow.pathBodyTyped,
        ``ShortAction.naturalShortTyped, ``ShortAction.naturalDiagTyped,
        ``ShortAction.liftedTyped, ``ShortAction.mainTyped,
        ``TransportFactor.proofTyped, ``TransportHorn.shortTyped,
        ``TransportStart.Action.operationTyped, ``Derivation.Arrow.sendTyped,
        ``Derivation.Arrow.reflectTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.ShortAction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms ShortAction.naturalShortTyped
#print axioms ShortAction.naturalDiagTyped
#print axioms ShortAction.proofTyped
example (Γ : Env) : Judges (Γ.lock .flat) ShortAction.proof (ShortAction.conclusion 0) :=
  ShortAction.proofTyped _
example (Γ : Env) : Judges (TransportStart.Action.context Γ)
    naturalShort shortSquare := naturalShortTyped Γ
example (Γ : Env) : Judges (TransportStart.Action.context Γ)
    naturalDiag diagSquare := naturalDiagTyped Γ
