import HornLifts.Preserving.Classification
import HornLifts.Preserving.Proper
import HornLifts.Preserving.Restricted
import Lean.Elab.Command

/-! Traverse the kernel graph, including dependencies through types, opaque
proofs, constructors and declarations defined in upstream libraries. -/

namespace PreservingAudit
open Lean RSTT.Grothendieck RSTT.Grothendieck.HornLifts.Diagrams

def targets : List Name := [
  ``HigherToposTheory.catInfinity,
  ``HigherToposTheory.exists_classifiesLargeCartesianFibration_iff,
  ``HigherToposTheory.exists_classifiesCocartesianFibration,
  ``HigherToposTheory.exists_originalMarkedStraighteningIdentityLabelEquivalence,
  ``Straightening.Enriched.models,
  ``Straightening.unstraightenFunctor,
  ``Straightening.straightenFunctor,
  ``Straightening.unstraighten_equivalence]

/-- Check both presence and absence in the order specified in targets.
The middle group uses the chosen slice model as part of its type. -/
def entries : List (Name × String) := [
  (``vertical_isIso,                "00000000"),
  (``geometric_lift,                "00000000"),
  (``diagrams_iff,                  "00000000"),
  (``Interval.nonfull,              "00000000"),
  (``preserving_quasicategory,       "00000000"),
  (``unrestricted_quasicategory,     "00000000"),
  (``wide_iff,                      "00000000"),
  (``Interval.proper,               "00000000"),
  (``core_iso,                       "00000000"),
  (``parameter_iff,                  "00000000"),
  (``selected_fibration,             "00000000"),
  (``selected_range,                 "00000000"),
  (``path_iso,                       "00000000"),
  (``liftsOver_iff,                  "00000000"),
  (``liftFiber_iff,                  "00000000"),
  (``liftFiber_contractible,         "00000000"),
  (``marked_lift,                   "00011000"),
  (``on_vertex,                     "00011000"),
  (``classifyDiagrams_equiv,        "10011101"),
  (``choicesOver_iff,                "10011101"),
  (``classifier_fibers,              "10011101"),
  (``ambient_fiber,                  "10011101"),
  (``compareFibers_weak,             "10011101"),
  (``represents_iff,                "10011111"),
  (``Represents.reindex,            "10011100")]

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

end PreservingAudit
