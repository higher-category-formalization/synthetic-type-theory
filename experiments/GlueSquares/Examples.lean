import FlatParameters.GlueSquareRestrict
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
  for root in [``Derivation.GlueSquares.restriction] do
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
    for d in [``TT.cat, ``TT.spaces, ``TT.objects, ``TT.catTest] do
      if seen.contains d then throwError "unexpected classifier dependency {d}"
    for d in [``Derivation.ArrowIdentity.bySquareChecked,
        ``Derivation.Glue36.Applied.equivalence, ``Derivation.Glue36.Applied.gluePreserves,
        ``Derivation.LineInduction.lemma34, ``Derivation.GlueSquares.identify,
        ``Derivation.Diagram38.sameRebuild, ``Derivation.GlueSquares.atPoint,
        ``Derivation.GlueSquares.pullTotal, ``Derivation.IteratedGlue.reindex,
        ``Derivation.TotalContraction.transfer, ``Derivation.TotalReflection.largeTyped,
        ``Derivation.GlueSquares.destMoveTyped, ``Derivation.GlueSquares.sourceMoveTyped,
        ``Judges.transport] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT.TT (Expr)
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.TotalContraction
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
open RSTT.FlatParameters.Derivation.GlueSquares (commutes families)
open RSTT.FlatParameters.Derivation.RelativeGluing (Map Glue)
#print axioms GlueSquares.families
#print axioms GlueSquares.restriction

example {Γ : Env} {x a b c d f g h k u v p : Expr}
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x a c)) (hk : Judges Γ k (Map x b d))
    (hu : Judges Γ u (onTotal x a c h)) (hv : Judges Γ v (onTotal x b d k))
    (hp : Judges Γ p (commutes x a f g h k)) :
    ∃ t, Judges Γ t (.two .ident (Glue x a b f) (Glue x c d g)) :=
  families hx ha hb hc hd hf hg hh hk hu hv hp

example {Γ : Env} {x y a b t w : Expr} (hx : Judges Γ x (.univ 1))
    (hy : Judges Γ y (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hw : Judges Γ w (GlueSquares.maps x a b))
    (ht : Judges Γ t (y.fn x)) :
    ∃ f h p q, Conv f (after y (.one .fst w) t) ∧
      Judges Γ f (Map y (after y a t) (after y b t)) ∧
      Judges Γ h (GlueLift.Preserves y (after y a t) (after y b t) f) ∧
      Judges Γ p (onTotal y (after y a t) (after y b t) f) ∧
      Judges Γ q (.two .ident (after y a t) (after y b t)) := by
  obtain ⟨_,e,c⟩ := GlueSquares.pull hx hy ha hb hw ht
  obtain ⟨_,q⟩ := GlueSquares.path hy (hy.after ha ht) (hy.after hb ht) e
  obtain ⟨r,s,t⟩ := GlueSquares.preserves e
  exact ⟨_,_,_,_,c,r,s,t,q⟩
