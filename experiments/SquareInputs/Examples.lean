import FlatParameters.PromotionRemaining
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
  for root in [``Derivation.Promotion.Squares.remaining, ``Derivation.Promotion.Squares.fromRecovery] do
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
    unless seen.contains ``Realization.assembledTyped do throwError "lost marked composition in {root}"
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.Push.walkingNullity, ``Derivation.Constant.localEtaTyped,
        ``Derivation.Promotion.Squares.rowsTyped, ``Triangle.fiberSegal, ``Stationary.ruleTyped,
        ``Derivation.Promotion.Extension.squareRuleTyped, ``Derivation.Constant.collapseTyped, ``Derivation.Constant.combinedTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit



open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion.Squares
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
example (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n atEveryPoint) (atSquares n (stationaryRows Y selected 6)) :=
  stationaryRowsTyped Γ n
example (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n conditional) (atSquares n (Form.arr recovery conclusion 6)) :=
  remaining Γ n
example {Γ : Env} {n : Nat} {p : Expr} (h : Judges (context Γ n) p (recovery 6)) :
    Judges Γ (bindInputs n (.two .app conditional p)) (atSquares n (conclusion 6)) :=
  fromRecovery h

#print axioms stationaryRowsTyped
#print axioms remaining
#print axioms fromRecovery
