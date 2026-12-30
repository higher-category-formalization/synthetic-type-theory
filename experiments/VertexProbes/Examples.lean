import FlatParameters.ProbeVertices
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace ProbeAudit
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
  `RSTT.CategoryUniverse, `RSTT.ModalSTT, `RSTT.Triangulated, `RSTT.HornLifts, `RSTT.FlatParameters.Stationary,
  `RSTT.FlatParameters.Derivation.GluingHorn]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``Derivation.Promotion.Squares.Testing.applyTestsTyped] do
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
    for d in [``Derivation.Relative.strongChecked, ``Derivation.Relative.patchTyped,
        ``Derivation.Relative.lineTyped, ``Derivation.Promotion.Vertices.linkTyped,
        ``Derivation.Promotion.Vertices.congruentChecked, ``Derivation.Promotion.Vertices.cancelReady] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end ProbeAudit




open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation.Promotion.Squares
open Testing
set_option maxRecDepth 41000
set_option maxHeartbeats 8500000

example (Γ : Env) (n : Nat) (f : Face) :
    Judges (context Γ n) (witness f) (actual f) := witnessTyped Γ n f
example (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n applyTests) (atSquares n (detected Y 6)) := vertices Γ n

#print axioms vertices
