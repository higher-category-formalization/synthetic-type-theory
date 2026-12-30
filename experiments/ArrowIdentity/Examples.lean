import FlatParameters.ArrowReturn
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
  for root in [``Derivation.ArrowIdentity.byDescent] do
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
    if seen.contains ``TT.spaces then throwError "unexpected space code dependency"
    for d in [``Judges.flatId, ``Derivation.LineInduction.lemma34, ``Derivation.Glue36.Applied.equivalence,
        ``Derivation.Glue36.Applied.gluePreserves, ``Derivation.Transport35.onChosen,
        ``Derivation.Diagram38.Reverse.leftAt, ``Derivation.Diagram38.Reverse.criterion,
        ``Derivation.ArrowIdentity.readout, ``Derivation.ArrowIdentity.bySquareChecked,
        ``Derivation.Diagram38.vertical, ``Derivation.Diagram38.fromName, ``Derivation.Diagram38.etaTyped,
        ``Derivation.SmallNames.classifyTyped, ``Categories.classifyTyped, ``Probes.Descent.locality,
        ``TT.cat, ``TT.catTest, ``TT.objects, ``Realization.labelsTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT.TT (Expr)
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
#print axioms ArrowIdentity.atName
#print axioms ArrowIdentity.cylinder
#print axioms ArrowIdentity.byDescent

example {Γ : Env} {x e : Expr}
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ t => ∃ k, Judges Δ k t))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (b : Probes.Descent.checks u)
    (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    ∃ k, Judges Γ k (invertible (.one .flat (Diagram38.input x))
      (.one .flat (Diagram38.target x)) (.one .mapFlat (Diagram38.map x))) :=
  ArrowIdentity.byDescent a4 a5 a6 u b hx
