import FlatParameters.FamilyEndpoints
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
  for root in [``Derivation.FamilyPaths.byEndpoints, ``Derivation.FamilyPaths.flatEndpoints] do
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
    for d in [``Judges.flatId, ``Derivation.LineInduction.lemma34, ``Derivation.Glue36.A4.pointwiseOfEnds,
        ``Derivation.TotalReflection.smallTyped, ``Derivation.TotalReflection.largeTyped,
        ``Derivation.GlobalChoice.enlargeTyped, ``Derivation.functionExtensionality,
        ``Derivation.FamilyPaths.identifyTyped0, ``Derivation.FamilyPaths.identifyTyped1] do
      unless seen.contains d do throwError "missing {d} in {root}"
    for d in [``TT.cat, ``TT.catTest, ``TT.objects, ``Derivation.FamilyPaths.uniqueTyped,
        ``Derivation.SmallPower.proofTyped, ``Realization.labelsTyped,
        ``Derivation.FamilyPaths.align] do
      unless seen.contains d == (root == ``Derivation.FamilyPaths.flatEndpoints) do
        throwError "unexpected status for {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
#print axioms FamilyPaths.byEndpoints
#print axioms FamilyPaths.recover
#print axioms FamilyPaths.flatEndpoints

example {Γ : Env} {x a b f r s u : Expr} {n : Nat} (hn : n ≤ 1)
    (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (RelativeGluing.Map x a b)) (hu : Judges Γ u (onTotal x a b f))
    (hr : Judges Γ r (Categories.names x a)) (hs : Judges Γ s (Categories.names x b)) :
    ∃ p q k, Judges Γ p (.two .ident a b) ∧
      Judges Γ q (.two .ident (FamilyPaths.along x a b r p) s) ∧
      Judges Γ k (.two .ident (.one .fst r) (.one .fst s)) := by
  obtain ⟨_,_,t,h⟩ := FamilyPaths.recover hn hx ha hb hf hu hr hs
  obtain ⟨_,m⟩ := FamilyPaths.codes hn hx ha hb hr hs t
  exact ⟨_,_,_,t,h,m⟩
