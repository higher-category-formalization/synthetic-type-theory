import TriangulatedModel.SharpReplacement

/-!
# Small replacement for sharp displays

Restriction of an arbitrary injective replacement to a small test
admits a small model. Descent of these models and the ambient
embedding yield a small replacement with acyclic comparison on every
base change.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}

section
variable {C : Cubes.{u+1}} (P : Over C) (hp : IsSmall P.hom) (h : Sharp P)

include hp h in
theorem models (R : Replacement P) {K : Cubes.{u+1}} (x : K ⟶ C) (hk : CellSmall K) :
    Local.Model (pullback.fst x R.q.hom) :=
  Local.model_of_small (pullback.fst x P.hom)
    (cells_of_small _ (small_pullback (IsPullback.of_hasPullback _ _).flip hp) hk)
    hk ((act R.i).app (Over.mk x)).left
    (stable R.i h (sharp R.q) (Over.mk x)) (act_first R.i _)

include hp h in
theorem compare (R : Replacement P) :
    ∃ (V : Cubes.{u+1}) (q : V ⟶ C) (j : P.left ⟶ V),
      j ≫ q = P.hom ∧ IsSmall q ∧ Fibration q ∧ WeakEquivalence j := by
  obtain ⟨V,q,f,e,sm,fq,wf⟩ := Local.global_model R.q.hom
    (Local.trivial R.q.hom (fun _ x hx => models P hp h R x hx))
  obtain ⟨j,_,jq,wj⟩ := Local.restore e (initial.to P.left) (initial.to V) R.i.left
    (initialIsInitial.hom_ext _ _)
  exact ⟨V,q,j,jq.trans (Over.w R.i),sm,fq,wj⟩

include hp h in
theorem bounded : ∃ R : Replacement P, IsSmall R.q.hom := by
  obtain ⟨Y,q,j,w,s,f,t⟩ := Ambient.upgrade P.hom hp (compare P hp h (replace P))
  obtain ⟨c,g⟩ := (mem_trivialCofibrations_iff _).mp t
  exact ⟨⟨Over.mk q,Over.homMk j w,(cof_iff _).mp c,g,f⟩,s⟩

def smallFactor (hp : IsSmall P.hom) (h : Sharp P) := (bounded P hp h).choose

theorem coded (hp : IsSmall P.hom) (h : Sharp P) :
    HasCode (smallFactor P hp h).q.hom :=
  (recognized _).mpr ⟨(bounded P hp h).choose_spec,(smallFactor P hp h).fib⟩

end

end HomotopyPushout
end RSTT.Triangulated
