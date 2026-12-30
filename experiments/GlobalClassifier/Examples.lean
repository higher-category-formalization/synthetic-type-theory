import FlatParameters.CocartClassify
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
  for root in [``Cocart.upgradeTyped, ``Cocart.decoder, ``Cocart.classifyTyped, ``Cocart.forFlatBasesTyped] do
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
    if root == ``Cocart.upgradeTyped then
      if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
        throwError "unexpected raw universe in the selection comparison"
    else
      unless seen.contains ``TT.cat && seen.contains ``TT.catTest do
        throwError "missing the actual category code in {root}"
    if root == ``Cocart.forFlatBasesTyped then
      for d in [``Triangle.classifyTyped, ``Descent.classifyTyped, ``Categories.classifyTyped,
          ``Mixed.termTyped] do
        unless seen.contains d do throwError "missing {d} in {root}"
    for d in [``Derivation.Promotion.DiagramTest.specialize,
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
example (Γ : Env) : Judges Γ Cocart.decode (Cocart.conditions TT.cat TT.objects) :=
  Cocart.decoder Γ
example {Γ : Env} {x : Expr} (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (Cocart.global x)
      (equivType (.one .flat (Categories.maps x)) (.one .flat (Cocart.displayed x))) :=
  Cocart.globalTyped hx
example (Γ : Env) : Judges Γ Cocart.forFlatBases Cocart.statement :=
  Cocart.forFlatBasesTyped Γ

#print axioms Cocart.decoder
#print axioms Cocart.classifyTyped
#print axioms Cocart.forFlatBasesTyped
