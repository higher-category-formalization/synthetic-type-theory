import FlatParameters.TotalCriterion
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
  for root in [``Derivation.TotalContraction.zeroTest] do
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
    for d in [``Derivation.TotalContraction.graphAtChecked0,
        ``Derivation.TotalContraction.graphAtChecked1,
        ``Derivation.TotalContraction.reachChecked0,
        ``Derivation.TotalContraction.reachChecked1,
        ``Derivation.TotalReflection.small, ``Derivation.TotalReflection.large,
        ``Derivation.TotalContraction.flatContract,
        ``Derivation.GlobalChoice.enlargeTyped,
        ``FlatFiber.comparisonTyped, ``FlatPi.appTyped, ``FlatPi.lamTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms TotalContraction.restrictPoints
#print axioms TotalContraction.zeroTest

variable {Γ : Env} {n : Nat} {x a b f u : Expr}
example (hn : n ≤ 1) (hc : Detects n)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (RelativeGluing.Map x a b))
    (hu : Judges Γ u (onTotal x a b f)) :
    ∃ v, Judges Γ v (Detection.flatTest (Display.total x a) (Display.total x b)
       (TotalContraction.projection x a b f)) := by
  obtain ⟨_,k⟩ := restrictPoints hn hx ha hb hf hu
  exact zeroTest hn hx ha hb hf k hc
