import FlatParameters.GlueEquivalence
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
  for root in [``Derivation.Glue36.Applied.byDescent] do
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
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.LineInduction.lemma34, ``Derivation.Glue36.Applied.forGlue,
        ``Derivation.Glue36.A4.pointwiseOfEnds, ``Derivation.Glue36.Applied.gluePreserves,
        ``Derivation.Glue36.Motion.shiftTyped, ``Derivation.Glue36.Motion.climbTyped,
        ``Derivation.Glue36.Motion.replaceTyped, ``Derivation.Glue36.Open.throughTyped,
        ``Derivation.Glue36.Open.alongOneTyped, ``Derivation.Glue36.Open.atZero,
        ``Derivation.FamilyPaths.paths, ``Probes.Descent.locality] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

open RSTT.FlatParameters.Derivation.Glue36
open RSTT.FlatParameters.Derivation.Glue36.Applied
open RSTT.FlatParameters.Derivation.RelativeGluing (Product)
#print axioms Applied.equivalence
#print axioms Applied.corollary37
#print axioms Applied.byDescent

example {Γ : Env} {x a u e : Expr} (a4 : Judges Γ e (A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (v : Probes.Comparison.Units Γ) (p : Probes.Descent.checks v)
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (Categories.four (Product x) a)) :
    ∃ t, Judges Γ t (onTotal (Product x) a (B (args x a (choices u)))
      (Applied.map (args x a (choices u)))) :=
  (Applied.byDescent a4 a5 a6 v p hx ha hu).1
