import HornLifts.Preserving.Range

/-! The enriched image factor for a map with prescribed ranges. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

section
universe w

variable {A D : SmallSimplicialCategory.{w}} (F : A ⟶ D)
  {P : D → Prop} {R : ∀ x y : D, (x ⟶[SSet.{w}] y) _⦋0⦌ → Prop}
  (h : IsSimplicialSubcategoryData P R)
  (o : ∀ a : A, P (F.obj a))
  (m : ∀ a b : A, Subcomplex.range (F.map a b) =
    vertexSpannedSubcomplex (R (F.obj a) (F.obj b)))

def restrict : A ⟶ h.simplicialSubcategory where
  obj x := ⟨F.obj x,o x⟩
  map x y := Subcomplex.lift (F.map x y) (m x y).le
  map_id x := by
    rw [← cancel_mono (vertexSpannedSubcomplex (R (F.obj x) (F.obj x))).ι]
    change _ = Subcomplex.lift _ (h.range_eId_le ⟨F.obj x,o x⟩) ≫ _
    rw [Category.assoc,Subcomplex.lift_ι,Subcomplex.lift_ι,F.map_id]
  map_comp x y z := by
    rw [← cancel_mono (vertexSpannedSubcomplex (R (F.obj x) (F.obj z))).ι]
    change _ = ((_ ⊗ₘ _) ≫ Subcomplex.lift _ (h.range_eComp_le
      ⟨F.obj x,o x⟩ ⟨F.obj y,o y⟩ ⟨F.obj z,o z⟩)) ≫ _
    simp only [Category.assoc,Subcomplex.lift_ι, F.map_comp]
    rw [tensorHom_comp_tensorHom_assoc,Subcomplex.lift_ι, Subcomplex.lift_ι]

private theorem lift_isIso {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f]
    (p : Y.Subcomplex) (e : Subcomplex.range f = p) :
    IsIso (Subcomplex.lift f e.le) := by
  subst p
  exact inferInstanceAs (IsIso (Subcomplex.toRange f))

include h o m in
theorem restrict_map_iso [∀ x y, Mono (F.map x y)] (x y : A) :
    IsIso ((restrict F h o m).map x y) := lift_isIso _ _ (m x y)

/-- Detect a strict isomorphism from the object function and the enriched maps. -/
theorem enriched_iso (b : Function.Bijective F.obj) (i : ∀ x y, IsIso (F.map x y)) :
    IsIso F := by
  obtain ⟨G,w,_⟩ := LeanFormalizations.Quasicategories.existsUnique_enrichedFactor F b.1 i (𝟙 D) b.2
  refine ⟨G,(LeanFormalizations.Quasicategories.existsUnique_enrichedFactor F b.1 i F (fun a => ⟨a,rfl⟩)).unique ?_ (Category.id_comp F),w⟩
  exact (Category.assoc F G F).trans ((congrArg (F ≫ ·) w).trans (Category.comp_id F))

end

end RSTT.Grothendieck.HornLifts.Diagrams
