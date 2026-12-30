import CategoryUniverse
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Inspect the entire kernel graph reachable from each entry, including
declarations in other packages. Keep a shortest path to each target. -/

namespace ClassifierAudit
open Lean
open RSTT.CategoryUniverse RSTT.Grothendieck
open RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World

def targets : List Name := [
  ``HigherToposTheory.catInfinity,
  ``HigherToposTheory.exists_classifiesLargeCartesianFibration_iff,
  ``HigherToposTheory.exists_classifiesCocartesianFibration,
  ``Straightening.straightenFunctor,
  ``Straightening.unstraightenFunctor,
  ``Straightening.unstraighten_equivalence,
  ``RSTT.ModalSTT.OrdinaryCat.Theory,
  ``Sieve.exists_classifier]

/-- The mask has the same order as targets. Both presence and absence
are checked. The small and large existence results are separate. -/
def entries : List (Name × String) := [
  (``Categories.codes,                         "10000000"),
  (``Intrinsic.rezk,                           "00000000"),
  (``Intrinsic.label,                          "10011100"),
  (``Intrinsic.family,                         "10011100"),
  (``Sieve.factor,                             "00000000"),
  (``Sieve.exists_classifier,                  "11000001"),
  (``OrdinaryFamilies.criterion,               "11000001"),
  (``Intrinsic.criterion,                      "11011101"),
  (``Diagrams.classification,                  "10001100"),
  (``Diagrams.readCode_eq,                     "10000000"),
  (``Diagrams.changeChoices_path,              "10001000"),
  (``Diagrams.toLifts_weak,                    "10001100"),
  (``Diagrams.code_iff,                        "10011100"),
  (``Diagrams.familyCode_iff,                  "10001100"),
  (``Interval.directed,                        "10000000"),
  (``RSTT.ModalSTT.OrdinaryCat.typed,          "00000010"),
  (``Encoding.atCat,                           "10000000"),
  (``Encoding.every,                           "10000010"),
  (``Straightening.exists_comparison,         "10100000"),
  (``Straightening.straightening_equivalence, "10011100")]

def edges (c : ConstantInfo) : Array Name :=
  let extra := match c with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  c.type.getUsedConstants ++ extra

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for (entry,expected) in entries do
    let mut seen : Std.HashSet Name := {entry}
    let mut queue := #[(entry, [entry])]
    let mut i := 0
    while h : i < queue.size do
      let (n,path) := queue[i]
      i := i+1
      let some ci := env.find? n | throwError "missing kernel declaration {n}"
      for d in edges ci do
        if seen.contains d then continue
        seen := seen.insert d
        if targets.contains d then
          logInfo m!"{String.intercalate " / " ((d::path).reverse.map toString)}"
        queue := queue.push (d,d::path)
    let mask := String.ofList <| targets.map fun t => if seen.contains t then '1' else '0'
    unless mask == expected do
      throwError "{entry}: expected {expected}, found {mask}"
    logInfo m!"{entry}    {i} declarations    {mask}"

end ClassifierAudit
