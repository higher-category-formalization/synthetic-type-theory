import FlatParameters.SectionProducts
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
  `RSTT.CategoryUniverse, `RSTT.ModalSTT, `RSTT.Triangulated, `RSTT.HornLifts]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``Derivation.SectionProduct.sendAllTyped] do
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
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.SectionProduct.productTyped,
        ``Derivation.SectionProduct.markTyped,
        ``Derivation.SectionProduct.lineTyped,
        ``Derivation.RelativeGluing.diagonalRuleTyped,
        ``Derivation.RelativeGluing.localRuleTyped,
        ``Derivation.SectionProduct.strongBodyChecked,
        ``Derivation.SectionProduct.keepChecked,
        ``Derivation.SectionProduct.splitReady,
        ``LocalSelection.reattach,
        ``Derivation.SectionProduct.passReady] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.SectionProduct
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

open RSTT.FlatParameters.Derivation

#print axioms SectionProduct.lineTyped
#print axioms SectionProduct.liftAllTyped
#print axioms SectionProduct.sendAllTyped

example (Γ : Env) : Judges (Γ.lock .flat) liftAllOp (lifts Form.I GlueLift.chosenLine 0) :=
  liftAllTyped _
example (Γ : Env) : Judges Γ sendAllOp
    (sends Form.I Promotion.DiagramTest.P GlueLift.chosenLine GlueLift.compares 0) :=
  sendAllTyped Γ
example (Γ : Env) : Judges Γ lineOp (productWith Form.I Promotion.DiagramTest.P 0) :=
  lineTyped Γ
