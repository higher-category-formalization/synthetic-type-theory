import FlatParameters.PowerStep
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
  for root in [``Derivation.PowerSplit.step] do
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
    for d in [``Derivation.PowerSplit.etaProofChecked0,
        ``Derivation.PowerSplit.etaProofChecked1,
        ``Derivation.PowerSplit.square, ``Derivation.PowerSplit.sendTyped,
        ``Derivation.PowerTransfer.allDims, ``Derivation.PowerTransfer.power,
        ``Derivation.PowerTransfer.Strict.powered,
        ``Derivation.PowerTransfer.Strict.witness,
        ``Derivation.TotalContraction.moveTyped,
        ``Derivation.GlobalChoice.enlargeTyped,
        ``FiberComparison.comparisonTyped, ``FlatPi.appTyped, ``FlatPi.lamTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.PowerTransfer
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms PowerSplit.step
open RSTT.FlatParameters.Derivation.PowerSplit
example {Γ : Env} {x a b f t : Expr} {n : Nat} (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (RelativeGluing.Map x a b))
    (ht : Judges Γ t (PowerSplit.tested 0 x.power (lines x a) (lines x b) (send x a f))) :
    ∃ z, Judges Γ z (PowerSplit.tested 1 x a b f) :=
  PowerSplit.step hn 0 hx ha hb hf ht
