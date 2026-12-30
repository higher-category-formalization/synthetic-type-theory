import FlatParameters.ConstantUnit
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace ConstantAudit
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
  `RSTT.FlatParameters.Derivation.GluingHorn, `RSTT.FlatParameters.Derivation.Promotion]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``Stationary.constantTyped, ``Stationary.ruleTyped] do
    let mut seen : Std.HashSet Name := {root}
    let mut queue := #[root]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      i := i+1
      if excluded.any (·.isPrefixOf k) then throwError "unexpected dependency of {root} on {k}"
      let some ci := env.find? k | throwError "unknown declaration {k}"
      for d in dependencies ci do
        if seen.contains d then continue
        seen := seen.insert d
        queue := queue.push d
    unless seen.contains ``Realization.assembledTyped do throwError "lost marked composition in {root}"
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.Push.walkingNullity, ``Derivation.Constant.localEtaTyped,
        ``Derivation.Constant.collapseTyped, ``Derivation.Constant.combinedTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end ConstantAudit

open RSTT RSTT.TT RSTT.TT.Form RSTT.FlatParameters
set_option maxRecDepth 35000

example (Γ : Env) : Judges Γ Stationary.result
    ((all (U 0) fun X => arr (TT.segal X) (arr (TT.rezk X)
      (all (arr I X) fun s => arr (TT.localEdge (lam I fun _ => X) s)
        (all I fun i => all I fun j => eq (app s i) (app s j))))) 0) :=
  Stationary.constantTyped Γ

example (Γ : Env) : Judges Γ Stationary.onLifts
    ((all (U 0) fun X => arr (TT.segal X) (arr (TT.rezk X)
      (all (TT.hasLocal (lam I fun _ => X)) fun H =>
        all X fun x => all I fun i => eq (app (fst (app H x)) i) x))) 0) :=
  Stationary.ruleTyped Γ

#print axioms Stationary.constantTyped
#print axioms Stationary.ruleTyped
