import FlatParameters.PromotionSquareTests
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace SquareAudit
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
  for root in [``Derivation.Promotion.Squares.rimTyped, ``Derivation.Promotion.Squares.localTyped] do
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
        ``Derivation.Constant.collapseTyped, ``Derivation.Constant.combinedTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end SquareAudit


open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion
open Squares Computation
set_option maxRecDepth 36000
set_option maxHeartbeats 4500000

example (Γ : Env) : Judges Γ marking (under markAt 0) := markingTyped Γ
example (Γ : Env) : Judges Γ boundary (under boundAt 0) := boundaryTyped Γ
example (Γ : Env) : Judges Γ side (under sideAt 0) := sideTyped Γ

example (Γ : Env) (n : Nat) : Judges Γ (bindInputs n (applyTo marking))
    (atSquares n (markAt Y selected 6)) := diagonalTyped Γ n
example (Γ : Env) (n : Nat) : Judges Γ (bindInputs n (applyTo boundary))
    (atSquares n (boundAt Y selected 6)) := rimTyped Γ n
example (Γ : Env) (n : Nat) : Judges Γ (bindInputs n sideEvidence)
    (atSquares n (Squares.localAt Y selected 6)) := Squares.localTyped Γ n

#print axioms Squares.diagonalTyped
#print axioms Squares.rimTyped
#print axioms Squares.localTyped
