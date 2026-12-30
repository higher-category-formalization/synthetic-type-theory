import FlatParameters.PromotionTheorem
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
  for root in [``Derivation.Promotion.Squares.fibers, ``Derivation.Promotion.Squares.fixedEdge] do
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
    if root == ``Derivation.Promotion.Squares.fixedEdge then
      unless seen.contains ``Derivation.Promotion.FixedHorn.fixedTyped do
        throwError "lost fixed-side comparison"
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Realization.assembledTyped,
        ``Derivation.Push.walkingNullity,
        ``Derivation.Constant.localEtaTyped,
        ``Derivation.Promotion.Squares.rowsTyped,
        ``Triangle.fiberSegal,
        ``Stationary.ruleTyped,
        ``Derivation.Promotion.Extension.squareRuleTyped,
        ``Derivation.Promotion.Interpolation.recoverTyped,
        ``Derivation.Promotion.Interpolation.pathTyped,
        ``Derivation.Promotion.Squares.Testing.applyTestsTyped,
        ``Derivation.Promotion.Vertices.detectTyped,
        ``Derivation.Promotion.Squares.atEveryPointTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion
open Squares
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
example (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n promote) (atSquares n (Extension.allLocal Y 6)) :=
  fibers Γ n
example (Γ : Env) :
    Judges Γ (bindInputs 0 overEdge) (atSquares 0 (FixedHorn.allFixed Y 6)) :=
  fixedEdge Γ 0
example (Γ : Env) :
    Judges Γ (bindInputs 1 overEdge) (atSquares 1 (FixedHorn.allFixed Y 6)) :=
  fixedEdge Γ 1

#print axioms recoverTyped
#print axioms fibers
#print axioms fixedEdge
