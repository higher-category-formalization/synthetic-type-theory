import FlatParameters.VertexDetection
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace VertexAudit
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
  `RSTT.CategoryUniverse, `RSTT.ModalSTT, `RSTT.Triangulated, `RSTT.HornLifts, `RSTT.FlatParameters.Stationary, `RSTT.FlatParameters.Realization,
  `RSTT.FlatParameters.Derivation.GluingHorn]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``Derivation.Promotion.Vertices.detectTyped] do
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

end VertexAudit



open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry Promotion.Vertices
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def vertex (k i j : Form) := all (ord meet j i) fun p =>
  all I fun r => eq (four k r i j p) (four k lo i j p)

def statement := all (domain I) fun d =>
  arr (TT.innerAt d)
    (arr (TT.innerAt (lam I fun i => lam I fun _ => app (bottom I lo d) i))
    (arr (TT.innerAt (lam I fun _ => lam I (app (bottom I lo d))))
    (arr (TT.innerAt (lam I fun i => lam I fun _ => app (north I hi d) i))
    (arr (TT.innerAt (lam I fun _ => lam I (app (north I hi d))))
    (all (arr I (pathSystem I meet d)) fun k =>
      arr (vertex k lo lo) (arr (vertex k hi lo) (arr (vertex k hi hi)
        (eq (app k lo) (app k hi)))))))))

example (Γ : Env) : Judges Γ detect (statement 0) := detectTyped Γ
#print axioms detectTyped
