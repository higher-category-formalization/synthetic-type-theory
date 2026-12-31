import FlatParameters.CatSmallPaths
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A client of the small-retract construction and its dependency audit. -/
namespace CatSmallAudit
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
  for root in [``Derivation.HomLocality.catSmallPaths] do
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{root} depends on {ax}"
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
    for d in [``Derivation.HomLocality.SmallRelation.checked,
        ``Derivation.HomLocality.SmallRelation.embeddingChecked,
        ``Derivation.Disjunction.undo, ``Judges.ua, ``Canonical.mapTyped,
        ``Derivation.FamilyPaths.objectEmbedding, ``TT.cat, ``TT.objects, ``Realization.labelsTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root} checked {i} dependencies"

end CatSmallAudit

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation.HomLocality
open RSTT.TT RSTT.TT.Form
#print axioms SmallRelation.checked
#print axioms SmallRelation.embeddingChecked
#print axioms catSmallPaths

/-- One internal family of retractions including the entire path data
of the decoder-after-encoder comparison. -/
example (Γ : Env) : Judges Γ catSmallOp
    (all (fun _ => TT.cat) (fun x => all (fun _ => TT.cat) fun y =>
      let p := eq x y
      Form.sum (U 0) fun s =>
      Form.sum (arr p s) fun f =>
      Form.sum (arr s p) fun g =>
      all p fun z => eq (app g (app f z)) z) 0) :=
  catSmallPaths Γ
