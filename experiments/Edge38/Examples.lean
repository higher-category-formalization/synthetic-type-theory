import FlatParameters.Corollary38
import FlatParameters.Directed38
import FlatParameters.Glue39
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace Direct38Audit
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
  for root in [``Derivation.Directed38.corollary38] do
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
    for d in [``Derivation.HomLocality.jointTyped,
        ``Derivation.Directed38.stableOfSegal,
        ``Derivation.Directed38.ofSegal,
        ``Derivation.Directed38.byDescent,
        ``Derivation.TriangleAssembly.lemma39,
        ``Derivation.AdjustedTransport.component] do
      if seen.contains d then throwError "unexpected dependency {d}"
    for d in [``Derivation.ArrowIdentity.cylinder,
        ``Derivation.Edge38.detect,
        ``Derivation.Edge38.Pairs.hChecked,
        ``Derivation.Edge38.classified,
        ``Derivation.Edge38.invertibleUncurry,
        ``Derivation.MarkedNames.uniqueTyped,
        ``Derivation.Fiber38.embedding,
        ``Derivation.Fiber38.ofImages,
        ``Derivation.Preserved38.images,
        ``Derivation.Preserved38.compare,
        ``Derivation.Preserved38.Universal.keepsRead,
        ``Derivation.Directed38.ofStable,
        ``Derivation.NamedArrows.boxed,
        ``Probes.Descent.locality,
        ``TT.cat,
        ``TT.objects] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end Direct38Audit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
set_option maxRecDepth 33000
set_option maxHeartbeats 6000000

#print axioms Edge38.embedding
#print axioms Directed38.stableByTransport
#print axioms Directed38.corollary38

example {Γ : Env} {a b e : Expr}
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : TotalContraction.Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (checks : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (equivType (HomEndpoints.joint TT.cat a b)
      (.one .flat ((Expr.two .app TT.objects a).fn (.two .app TT.objects b)))) := by
  rw [Diagram38.Projection.jointCat]
  exact Directed38.corollary38 a4 a5 a6 u checks ha hb
