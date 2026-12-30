import FlatParameters.FixedHorn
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
  for root in [``Derivation.Promotion.FixedHorn.fixedTyped, ``Derivation.Promotion.FixedHorn.fibersTyped] do
    let mut seen : Std.HashSet Name := {root}
    let mut queue := #[root]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      i := i+1
      if excluded.any (·.isPrefixOf k) && ![``Derivation.GluingHorn.fe, ``Derivation.GluingHorn.feTyped].contains k then throwError "unexpected dependency of {root} on {k}"
      let some ci := env.find? k | throwError "unknown declaration {k}"
      for d in dependencies ci do
        if seen.contains d then continue
        seen := seen.insert d
        queue := queue.push d
    if root == ``Derivation.Promotion.FixedHorn.fixedTyped then
      unless seen.contains ``Derivation.Vertical.liftTyped && seen.contains ``Derivation.Promotion.Restricted.restoreChecked do
        throwError "lost the labeled contraction or dependent pair reconstruction"
    else
      unless seen.contains ``Derivation.Vertical.reflectTyped do
        throwError "lost reflection of the labeled contraction"
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion
open FixedHorn
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
example (Γ : Env) : Judges Γ (lifted forth)
    (Form.all (Geometry.domain Form.I) (fun d => Form.arr (Extension.allLocal d) (allFixed d)) 0) :=
  fixedTyped Γ
example (Γ : Env) : Judges Γ (lifted FixedHorn.back)
    (Form.all (Geometry.domain Form.I) (fun d => Form.arr (allFixed d) (Extension.allLocal d)) 0) :=
  fibersTyped Γ
#print axioms fixedTyped
#print axioms fibersTyped
