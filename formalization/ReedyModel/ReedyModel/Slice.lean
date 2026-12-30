import Reedy.Diagram
import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
The presheaf slice adjunction on the actual Mathlib category. The transport
argument follows LeanFormalizations.Quasicategories.SimplicialDependentProduct
at add9228c, using the product site and currying in addition to the size lift.
-/
open CategoryTheory LeanFormalizations.Quasicategories
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Transfer.Reedy
universe u v

theorem slice_transport {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Limits.HasPullbacks C] [Limits.HasPullbacks D] (e : C ≌ D)
    {X Y : C} (p : X ⟶ Y) (h : (Over.pullback (e.functor.map p)).IsLeftAdjoint) :
    (Over.pullback p).IsLeftAdjoint := by
  let f := Over.postEquiv (X := X) e
  let g := Over.postEquiv (X := Y) e
  let q := e.functor.map p
  let square : Over.map p ⋙ g.functor ≅ f.functor ⋙ Over.map q :=
    NatIso.ofComponents (fun A => Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (e.functor.map A.hom ≫ q) = e.functor.map (A.hom ≫ p)
      simp [q])) (by
      intro A B i
      apply Over.OverMorphism.ext
      change e.functor.map i.left ≫ 𝟙 _ = 𝟙 _ ≫ e.functor.map i.left
      simp)
  let adj := f.toAdjunction.comp ((Over.mapPullbackAdj q).comp g.symm.toAdjunction)
  let comp : Over.map p ≅ f.functor ⋙ Over.map q ⋙ g.inverse :=
    (Over.map p).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _ g.unitIso ≪≫
      Functor.isoWhiskerRight square g.inverse
  exact Functor.isLeftAdjoint_of_iso
    ((Over.mapPullbackAdj p).rightAdjointUniq (adj.ofNatIsoLeft comp.symm)).symm

theorem bisimplicialSlicePullback_isLeftAdjoint {X Y : BisimplicialSet.{u}} (p : X ⟶ Y) :
    (Over.pullback p).IsLeftAdjoint := by
  let site := ULiftHomULiftCategory.equiv.{u,u,0,0} Gridᵒᵖ
  let e : BisimplicialSet.{u} ≌ Diagram.{u} := Functor.currying
  let f : Diagram.{u} ≌ ((ULiftHom.{u} (ULift.{u} Gridᵒᵖ))ᵒᵖ ⥤ Type u) :=
    ((opOpEquivalence Grid).symm.trans site.op).congrLeft
  apply slice_transport (e.trans f) p
  exact presheafSlicePullback_isLeftAdjoint _

end RSTT.Simplicial.Transfer.Reedy
