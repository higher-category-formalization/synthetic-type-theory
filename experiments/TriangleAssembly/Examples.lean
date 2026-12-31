import FlatParameters.Glue39Diagram
import FlatParameters.NamedDua
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace Glue39Audit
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
  for root in [``Derivation.TriangleAssembly.lemma39] do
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
    for d in [``TT.cat,
        ``TT.spaces,
        ``TT.objects,
        ``TT.catTest,
        ``Derivation.ArrowIdentity.cylinder,
        ``Derivation.NamedArrows.byDescent] do
      if seen.contains d then throwError "unexpected dependency {d}"
    for d in [``Derivation.AdjustedTransport.Normal.comparison,
        ``Derivation.AdjustedTransport.Normal.reached,
        ``Derivation.TriangleAssembly.byPoint,
        ``Derivation.TriangleAssembly.normalFour,
        ``Derivation.GlueSquares.restriction,
        ``Derivation.Triangle39.recovered,
        ``Derivation.Triangle39.shiftTotal,
        ``Derivation.SquareTransport.fromFour,
        ``Derivation.LineInduction.lemma34,
        ``Derivation.Glue36.Applied.gluePreserves,
        ``Derivation.FamilyPaths.paths,
        ``Probes.Descent.locality] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end Glue39Audit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open Triangle39 (base)
open TriangleAssembly (normal witness)
open Glue36.Applied (choices)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

#print axioms TriangleAssembly.lemma39
#print axioms TriangleAssembly.fromDiagram

example {Γ : Env} {x a u e : Expr}
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : TotalContraction.Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (units : Probes.Comparison.Units Γ) (bnd : Probes.Descent.checks units)
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (Categories.four (base x) a)) :
    let b := Triangle39.back x (IteratedGlue.B₁ x (Triangle39.a₀ x a)
      (Triangle39.mid x a) (Triangle39.a₂ x a)
      (Triangle39.f x a (Triangle39.w₀ x (choices u)))
      (Triangle39.g x a (Triangle39.w₁ x (choices u))))
    ∃ d h p, witness Γ x a (choices u) d ∧
      Judges Γ h (Categories.four (base x) b) ∧
      Judges Γ (.one .fst d) (RelativeGluing.Map (base x) a b) ∧
      Judges Γ (.one .fst (.one .snd d)) (GlueLift.Preserves (base x) a b (.one .fst d)) ∧
      Judges Γ (.one .snd (.one .snd d)) (TotalContraction.onTotal (base x) a b (.one .fst d)) ∧
      Judges Γ p (.two .ident a b) :=
  TriangleAssembly.lemma39 a4 a5 a6 units bnd hx ha hu
