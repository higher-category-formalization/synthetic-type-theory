import FlatParameters.FiberDetection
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
  for root in [``Derivation.LineInduction.lemma34] do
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
    for d in [``Derivation.LineInduction.cutTyped, ``Derivation.LineInduction.fromTests,
        ``Derivation.LineInduction.carryData, ``Derivation.LineInduction.newPoints,
        ``Derivation.LineInduction.everyCube, ``Derivation.TotalContraction.restrictPoints,
        ``Derivation.TotalContraction.overPoints, ``Derivation.TotalContraction.flatContract,
        ``Derivation.PowerSplit.step, ``Derivation.PowerTransfer.criterion,
        ``Derivation.ProductLine.passageTyped, ``ShortAction.proofTyped,
        ``Derivation.SectionProduct.sendAllTyped, ``Derivation.SectionProduct.liftAllTyped,
        ``Derivation.functionExtensionality, ``FiberComparison.comparisonTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms LineInduction.lemma34
example {Γ : Env} {x a b f u v h : Expr} {n : Nat} (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (RelativeGluing.Map x a b))
    (hu : Judges Γ u (Categories.four x a)) (hv : Judges Γ v (Categories.four x b))
    (hh : Judges Γ h (GlueLift.Preserves x a b f))
    (a5 : Detects n) (a6 : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z)) :
    (∃ k, Judges Γ k (onTotal x a b f)) ↔ ∃ k, Judges Γ k (pointwise x a b f) :=
  LineInduction.lemma34 hn hx ha hb hf (Categories.tailTyped hu) (Categories.tailTyped hv) hh a5 a6
