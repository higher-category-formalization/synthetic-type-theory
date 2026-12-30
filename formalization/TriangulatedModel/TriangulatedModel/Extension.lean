import TriangulatedModel.Cotensor

/-!
# Modal transport of dependent extension types

A weight inclusion specifies an extension problem, including the two
ends of a vertical path. The target of the Leibniz cotensor records its
boundary and its value on the base. All pullbacks below are actual
pullbacks of these two maps.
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

open MonoidalCategory MonoidalClosed

def shapeLock : Cubes.{u} ⥤ Cubes.{u} := colim ⋙ constant
def shapeDiscrete : shapeLock.{u} ⊣ discrete := colimConstAdj.comp constantPoint

variable {K L : SSet.{u}} {E B X : Cubes.{u}} {p : E ⟶ B}
  {i : K ⟶ L}

abbrev Problem (i : K ⟶ L) (p : E ⟶ B) :=
  internalHom.PullbackObjObj (constant.map i) p

def problem (i : K ⟶ L) (p : E ⟶ B) : Problem i p :=
  Functor.PullbackObjObj.ofHasPullback internalHom _ _

variable (P : Problem i p)

abbrev Extension (x : X ⟶ P.pt) := pullback P.π x
abbrev display (x : X ⟶ P.pt) : Extension P x ⟶ X := pullback.snd _ _

namespace Cotensors

variable {M : Cubes.{u} ⥤ Cubes.{u}} (C : Cotensors M) [M.IsRightAdjoint]

def mapped : Problem i (M.map p) where
  pt := M.obj P.pt
  fst := M.map P.fst ≫ (C.iso K).hom.app E
  snd := M.map P.snd ≫ (C.iso L).hom.app B
  isPullback := (P.isPullback.map M).of_iso (Iso.refl _) ((C.iso K).app E)
    ((C.iso L).app B) ((C.iso K).app B)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((C.iso K).hom.naturality p) (C.comparison i B)
  π := (C.iso L).inv.app E ≫ M.map P.π
  π_fst := by
    apply (cancel_epi ((C.iso L).hom.app E)).mp
    rw [← Category.assoc, Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← M.map_comp, P.π_fst]
    exact C.comparison i E
  π_snd := by
    apply (cancel_epi ((C.iso L).hom.app E)).mp
    rw [← Category.assoc, Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← M.map_comp, P.π_snd]
    exact (C.iso L).hom.naturality p

private theorem preservationSquare (x : X ⟶ P.pt) :
    IsPullback (M.map (pullback.fst P.π x) ≫ (C.iso L).hom.app E)
      (M.map (display P x)) (mapped P C).π (M.map x) := by
    refine ((IsPullback.of_hasPullback P.π x).map M).of_iso (Iso.refl _)
      ((C.iso L).app E) (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact (Category.comp_id _).trans (Iso.hom_inv_id_app_assoc (C.iso L) E _).symm
def preservation (x : X ⟶ P.pt) :
    M.obj (Extension P x) ≅ Extension (mapped P C) (M.map x) :=
  (preservationSquare P C x).isoPullback

@[reassoc]
theorem preservation_over (x : X ⟶ P.pt) :
    (preservation P C x).hom ≫ display (mapped P C) (M.map x) = M.map (display P x) :=
  (preservationSquare P C x).isoPullback_hom_snd

@[reassoc]
theorem preservation_value (x : X ⟶ P.pt) :
    (preservation P C x).hom ≫ pullback.fst _ _ =
      M.map (pullback.fst P.π x) ≫ (C.iso L).hom.app E :=
  (preservationSquare P C x).isoPullback_hom_fst

end Cotensors

end RSTT.Triangulated
