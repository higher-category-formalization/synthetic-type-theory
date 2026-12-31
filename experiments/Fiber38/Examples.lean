import FlatParameters.Fiber38Null
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A client of the fixed-endpoint comparison and its dependency audit. -/
namespace Fiber38Audit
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
  for root in [``Derivation.Fiber38.ofImages] do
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
    for d in [`RSTT.FlatParameters.Derivation.HomLocality.jointTyped,
        `RSTT.FlatParameters.Derivation.HomLocality.separateTyped,
        `RSTT.FlatParameters.Derivation.Directed38.stableOfSegal,
        `RSTT.FlatParameters.Derivation.NamedArrows.byDescent] do
      if seen.contains d then throwError "unexpected {d} in {root}"
    for d in [``Derivation.Fiber38.embedding, ``Derivation.Fiber38.imageTyped,
        ``Derivation.Fiber38.criterionTyped, ``Derivation.Fiber38.extendTyped,
        ``Derivation.Fiber38.startTyped, ``Derivation.Fiber38.recoveryChecked,
        ``Derivation.Fiber38.endpointChecked, ``Derivation.Fiber38.casesTyped,
        ``Derivation.Fiber38.combineTyped, ``Derivation.Fiber38.typed,
        ``Derivation.FamilyPaths.objectEmbedding, ``Derivation.Edge38.sendTyped,
        ``Derivation.HomEndpoints.comparisonTyped, ``Derivation.HomLocality.Transfer.typed,
        ``Derivation.HomLocality.ofEnds, ``TT.cat, ``TT.objects] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root} checked {i} dependencies"

end Fiber38Audit

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.TT (Expr)
open Diagram38.Projection (Hom)
#print axioms Fiber38.typed
#print axioms Fiber38.imageTyped
#print axioms Fiber38.embedding
#print axioms Fiber38.ofImage
#print axioms Fiber38.ofImages

variable {Γ : Env} {a b e : Expr}
example (he : Judges Γ e (Detection.embedding TT.cat.power Diagram38.arrowType Edge38.read))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    ∃ k, Judges Γ k (Detection.embedding (HomEndpoints.separate TT.cat a b)
      ((Expr.two .app TT.objects a).fn (.two .app TT.objects b)) (Fiber38.imageAt a b)) :=
  Fiber38.embedding he ha hb

example (he : Judges Γ e (Detection.embedding TT.cat.power Diagram38.arrowType Edge38.read))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
    (h : ∀ {Δ : Env} {x y q : Expr}, Judges Δ x TT.cat → Judges Δ y TT.cat →
      Judges Δ q (HomEndpoints.separate TT.cat x y).power →
      ∃ p, Judges Δ p (.two .ident
        (.two .app (Fiber38.imageAt x y) (.two .app q (.basic .lo)))
        (.two .app (Fiber38.imageAt x y) (.two .app q (.basic .hi))))) :
    ∃ k, Judges Γ k (invertible (Hom a b) (Hom a b).power (TotalContraction.stable (Hom a b))) :=
  Fiber38.ofImages he ha hb h
