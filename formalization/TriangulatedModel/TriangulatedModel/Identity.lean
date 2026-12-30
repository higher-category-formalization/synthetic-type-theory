import TriangulatedModel.Endpoints

/-!
# Identity types and crisp induction

The fiber of a boundary extension with constant base path is the
dependent identity type. Transport by a mode agrees with the identity
type of the two transported terms. The comparison takes a specified
path to its modal image and preserves the constant path.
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

namespace Identity

variable {X E B : Cubes.{u}} (p : E ⟶ B) (a b : X ⟶ E) (h : a ≫ p = b ≫ p)

abbrev boundary (p : E ⟶ B) := problem endInclusion p

def data (h : a ≫ p = b ≫ p) : X ⟶ (boundary p).pt :=
  pullback.lift (endpoints a b) ((a ≫ p) ≫ still pathWeight B) (by
    change endpoints a b ≫ (exp ends).map p =
      ((a ≫ p) ≫ still pathWeight B) ≫ (pre (constant.map endInclusion)).app B
    rw [endpoints_post, h, endpoints_same, Category.assoc _ (still pathWeight B) _, still_pre])

abbrev space (h : a ≫ p = b ≫ p) := Extension (boundary p) (data p a b h)
abbrev over (h : a ≫ p = b ≫ p) := display (boundary p) (data p a b h)
abbrev value (h : a ≫ p = b ≫ p) := pullback.fst (boundary p).π (data p a b h)

theorem fibration [Fibration p] : Fibration (over p a b h) := display_fibration _ _

theorem fixed_data :
    a ≫ still pathWeight E ≫ (boundary p).π = data p a a rfl := by
  apply (boundary p).isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, (boundary p).π_fst]
    change a ≫ still pathWeight E ≫ (pre (constant.map endInclusion)).app E =
      data p a a rfl ≫ pullback.fst _ _
    rw [still_pre, data, pullback.lift_fst, endpoints_same]
  · rw [Category.assoc, Category.assoc, (boundary p).π_snd]
    change a ≫ still pathWeight E ≫ (exp pathWeight).map p =
      data p a a rfl ≫ pullback.snd _ _
    rw [still_natural, data, pullback.lift_snd, Category.assoc]

def reflexivity : X ⟶ space p a a rfl :=
  pullback.lift (a ≫ still pathWeight E) (𝟙 X)
    ((Category.assoc _ _ _).trans ((fixed_data p a).trans (Category.id_comp _).symm))

theorem reflexivity_value :
    reflexivity p a ≫ value p a a rfl = a ≫ still pathWeight E :=
  pullback.lift_fst _ _ _

variable {M : Cubes.{u} ⥤ Cubes.{u}} [M.IsRightAdjoint] {C : Cotensors M} (hc : Normal C)

theorem induced (M : Cubes.{u} ⥤ Cubes.{u}) (h : a ≫ p = b ≫ p) :
    M.map a ≫ M.map p = M.map b ≫ M.map p := by
  rw [← M.map_comp, ← M.map_comp, h]

def targetIso (C : Cotensors M) :
    M.obj (boundary p).pt ≅ (boundary (M.map p)).pt :=
  (C.mapped (boundary p)).isPullback.isoPullback

private theorem projection (C : Cotensors M) :
    M.map (boundary p).π ≫ (targetIso p C).hom =
      (C.iso pathWeight).hom.app E ≫ (boundary (M.map p)).π := by
  let Q := C.mapped (boundary p)
  have he : Q.π ≫ (targetIso p C).hom = (boundary (M.map p)).π := by
    apply (boundary (M.map p)).isPullback.hom_ext
    · rw [Category.assoc, (boundary (M.map p)).π_fst]
      exact (congrArg (Q.π ≫ ·) Q.isPullback.isoPullback_hom_fst).trans Q.π_fst
    · rw [Category.assoc, (boundary (M.map p)).π_snd]
      exact (congrArg (Q.π ≫ ·) Q.isPullback.isoPullback_hom_snd).trans Q.π_snd
  rw [← he, ← Category.assoc]
  exact congrArg (· ≫ (targetIso p C).hom) (Iso.hom_inv_id_app_assoc (C.iso pathWeight) E _).symm

include hc in
theorem data_modal :
    M.map (data p a b h) ≫ (targetIso p C).hom =
      data (M.map p) (M.map a) (M.map b) (induced p a b M h) := by
  apply (boundary (M.map p)).isPullback.hom_ext
  · rw [Category.assoc]
    change _ ≫ (C.mapped (boundary p)).isPullback.isoPullback.hom ≫ pullback.fst _ _ =
      _ ≫ pullback.fst _ _
    rw [IsPullback.isoPullback_hom_fst]
    change _ ≫ M.map (pullback.fst _ _) ≫ (C.iso ends).hom.app E = _
    rw [← Category.assoc, ← M.map_comp, data, pullback.lift_fst, data, pullback.lift_fst]
    exact endpoints_modal hc a b
  · rw [Category.assoc]
    change _ ≫ (C.mapped (boundary p)).isPullback.isoPullback.hom ≫ pullback.snd _ _ =
      _ ≫ pullback.snd _ _
    rw [IsPullback.isoPullback_hom_snd]
    change _ ≫ M.map (pullback.snd _ _) ≫ (C.iso pathWeight).hom.app B = _
    rw [← Category.assoc, ← M.map_comp, data, pullback.lift_snd, data, pullback.lift_snd,
      M.map_comp, M.map_comp, Category.assoc, hc]

private theorem square (hc : Normal C) :
    IsPullback (M.map (value p a b h) ≫ (C.iso pathWeight).hom.app E)
      (M.map (over p a b h)) (boundary (M.map p)).π
      (data (M.map p) (M.map a) (M.map b) (induced p a b M h)) :=
  ((IsPullback.of_hasPullback (boundary p).π (data p a b h)).map M).of_iso (Iso.refl _)
    ((C.iso pathWeight).app E) (Iso.refl _) (targetIso p C) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (projection p C) ((data_modal p a b h hc).trans (Category.id_comp _).symm)

def comparison (hc : Normal C) :
    M.obj (space p a b h) ≅ space (M.map p) (M.map a) (M.map b) (induced p a b M h) :=
  (square p a b h hc).isoPullback

include hc in
theorem comparison_refl :
    M.map (reflexivity p a) ≫ (comparison p a a rfl hc).hom =
      reflexivity (M.map p) (M.map a) := by
  apply pullback.hom_ext
  · rw [Category.assoc, comparison, IsPullback.isoPullback_hom_fst, ← Category.assoc,
      ← M.map_comp, reflexivity_value, M.map_comp, Category.assoc, hc]
    exact (reflexivity_value _ _).symm
  · have r : reflexivity p a ≫ over p a a rfl = 𝟙 X := pullback.lift_snd _ _ _
    rw [Category.assoc, comparison, IsPullback.isoPullback_hom_snd, ← M.map_comp, r, M.map_id]
    exact (pullback.lift_snd _ _ _).symm

/-- LICS Axiom 3 in the orientation from path induction, with its computation rule. -/
def idToModal (hc : Normal C) :=
  (comparison p a b h hc).symm

include hc in
theorem idToModal_refl :
    reflexivity (M.map p) (M.map a) ≫ (idToModal p a a rfl hc).hom =
      M.map (reflexivity p a) := by
  rw [← comparison_refl p a hc]
  rw [Category.assoc, idToModal, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

end Identity
end RSTT.Triangulated
