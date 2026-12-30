import FlatParameters.GlobalAt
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
  for root in [``Derivation.Promotion.DiagramTest.closedComparisonTyped, ``Derivation.Promotion.DiagramTest.specialize] do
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
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.Promotion.Squares.overEdgeTyped,
        ``Derivation.Promotion.DiagramTest.repeatedTyped,
        ``Derivation.Promotion.DiagramTest.mereTyped,
        ``Derivation.GlobalChoice.criterionTyped,
        ``Derivation.GlobalHorn.ruleTyped,
        ``Derivation.Promotion.FixedHorn.backTyped,
        ``LocalSelection.localEdgeProp,
        ``Derivation.Promotion.Vertices.detectTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion
open DiagramTest
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
example (Γ : Env) : Judges Γ closedComparison closedStatement := closedComparisonTyped Γ

example {Γ : Env} {x h r v : Expr} (hx : Judges Γ x (.univ 1))
    (hh : Judges Γ h (x.fn (.univ 0))) (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (DiagramTest.atFamily x h r v)
      (equivType (Categories.coherent x h) (globalLifts x h)) :=
  specialize hx hh hr hv
#print axioms closedComparisonTyped
#print axioms specialize
