import Reedy.Left
import Reedy.Vertical

/-! A.21 with HCFP Segal spaces and the Mathlib internal-hom map of
the actual inner horn, including its restriction to Foundation shapes. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MonoidalClosed Double

abbrev central := (SSet.horn.{u} 2 1).ι

def a22Map (X : BisimplicialSet.{u}) :=
  (pre (verticallyDiscrete.map central)).app X

private def preIso {U V : BisimplicialSet.{u}} (e : U ≅ V) (X : BisimplicialSet.{u}) :
    (ihom U).obj X ≅ (ihom V).obj X where
  hom := (pre e.inv).app X
  inv := (pre e.hom).app X
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, CategoryTheory.Iso.hom_inv_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, CategoryTheory.Iso.inv_hom_id, pre_id]; rfl

def a22Iso (X : Double.{u}) :
    CategoryTheory.Arrow.mk (map (rs55 X)) ≅ CategoryTheory.Arrow.mk (a22Map (obj X)) := by
  let i := inclusion horn₂₁InSimplex
  let e := verticallyDiscrete.mapIso innerIso.{u}
  let f := verticallyDiscrete.mapIso (simplices.{u} 2)
  have c : e.inv ≫ verticallyDiscrete.map (weight i) =
      verticallyDiscrete.map central ≫ f.inv := by
    rw [← cancel_epi e.hom, CategoryTheory.Iso.hom_inv_id_assoc]
    have k : e.hom ≫ verticallyDiscrete.map central = verticallyDiscrete.map (weight i) ≫ f.hom := by
      rfl
    rw [← Category.assoc, k, Category.assoc, CategoryTheory.Iso.hom_inv_id, Category.comp_id]
  refine CategoryTheory.Arrow.isoMk ((expIso _ X) ≪≫ preIso f _)
    ((expIso _ X) ≪≫ preIso e _) ?_
  change ((expIso _ X).hom ≫ (pre f.inv).app _) ≫ (pre (verticallyDiscrete.map central)).app _ =
    map (restrict (horizontal i) X) ≫ (expIso _ X).hom ≫ (pre e.inv).app _
  rw [Category.assoc, ← Category.assoc (map _), exp_pre, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, c]

theorem a21 (X : Double.{u}) :
    IsSegalSpace (obj X) ↔
      IsReedyFibrant (obj X) ∧ IsReedyTrivialFibration (a22Map (obj X)) := by
  rw [segal]
  exact and_congr_right fun _ =>
    (Weighted.shape_horns X).symm.trans ((Weighted.shape_matching X).trans
      ((matching _).trans (trivial_iso (a22Iso X))))

theorem shape_a21 (X : Double.{u}) :
    IsSegalSpace (obj X) ↔
      IsReedyFibrant (obj X) ∧ IsReedyTrivialFibration (map (rs55 X)) :=
  (a21 X).trans (and_congr_right fun _ => (trivial_iso (a22Iso X)).symm)

end
end RSTT.Simplicial.Transfer.Reedy
