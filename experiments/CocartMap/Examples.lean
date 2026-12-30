import FlatParameters.CocartCanonical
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
  for root in [``Cocart.assignTyped, ``Cocart.canonicalTyped, ``Cocart.allBasesTyped] do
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
    unless seen.contains ``TT.cat && seen.contains ``TT.catTest do
      throwError "missing literal category code"
    if root != ``Cocart.assignTyped then
      for d in [``Cocart.classifyTyped, ``Cocart.assignBeta, ``Specified.triangleTyped,
          ``SubtypeTest.uniqueName, ``Realization.labelsTyped, ``Descent.resolveTyped,
          ``Cocart.assignTyped, ``Cocart.uniqueRightTyped] do
        unless seen.contains d do throwError "missing {d} in {root}"
    for d in [``Cocart.fromCodeTyped, ``Cocart.restrictTyped, ``Categories.decoder,
        ``Derivation.Promotion.DiagramTest.specialize,
        ``Derivation.GlobalChoice.criterionTyped,
        ``Derivation.Promotion.Squares.overEdgeTyped,
        ``Derivation.Promotion.Vertices.detectTyped,
        ``Derivation.CocartRecord.opTyped,
        ``Derivation.totalTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion
open Cocart
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
example (Γ : Env) : Judges Γ Cocart.allBases Cocart.statement :=
  Cocart.allBasesTyped Γ

example {Γ : Env} {x : Expr} (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (Cocart.certificate x) (FlatParameters.invertible (.one .flat (Categories.maps x))
      (.one .flat (Cocart.displayed x)) (.one .mapFlat (Cocart.assign x))) :=
  Cocart.canonicalTyped hx

example (x f : Expr) :
    Conv (twice (Cocart.forget x) (Cocart.assign x) f)
      (.two .app (Categories.forget x) f) := Cocart.assignBeta _ _
#print axioms Cocart.assignTyped
#print axioms Cocart.canonicalTyped
#print axioms Cocart.allBasesTyped
