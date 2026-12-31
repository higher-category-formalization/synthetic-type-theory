import FlatParameters.Directed38
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A client of the stable-hom comparison and its dependency audit. -/
namespace Directed38Audit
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
  for root in [``Derivation.Directed38.byDescent] do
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
    for d in [``Derivation.Directed38.stableOfSegal, ``Derivation.HomLocality.jointTyped,
        ``Derivation.HomLocality.catSmallPaths, ``Derivation.Directed38.ofStable, ``Derivation.TotalContraction.extract,
        ``Derivation.TotalContraction.Detects, ``Equiv.symmTyped, ``Equiv.composeTyped,
        ``Derivation.NamedArrows.byDescent, ``Derivation.NamedArrows.boxed,
        ``Derivation.Diagram38.Projection.hom, ``TT.cat, ``TT.objects] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root} checked {i} dependencies"

end Directed38Audit

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.TT (Expr)
open TotalContraction (Detects stable)
open Diagram38.Projection (Hom)
#print axioms Directed38.ofStable
#print axioms Directed38.ofLocality
#print axioms Directed38.byDescentOfStable

example {Γ : Env} {a b e s : Expr}
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ t => ∃ k, Judges Δ k t))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (bd : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (invertible (Hom a b) (Hom a b).power (stable (Hom a b)))) :
    ∃ k, Judges Γ k (equivType (fiber TT.cat.power Diagram38.Projection.eval
      (Diagram38.Projection.pair a b))
      (.one .flat ((Expr.two .app TT.objects a).fn (.two .app TT.objects b)))) :=
  Directed38.byDescentOfStable a4 a5 a6 u bd ha hb hs

#print axioms Directed38.stableOfSegal
#print axioms Directed38.ofSegal
#print axioms Directed38.byDescent

example {Γ : Env} {a b e s : Expr}
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ t => ∃ k, Judges Δ k t))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (bd : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (Horn.segalType TT.cat)) :
    ∃ k, Judges Γ k (equivType (Hom a b)
      (.one .flat ((Expr.two .app TT.objects a).fn (.two .app TT.objects b)))) :=
  Directed38.byDescent a4 a5 a6 u bd ha hb hs
