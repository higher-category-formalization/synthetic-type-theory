import TriangulatedModel.PathComparison

/-! # The path-to-equivalence function and its univalence witness as terms -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Ua
open Universe
variable {X Y : Cubes.{u+1}} (s t : (universeType X).Value)

def pair : X ⟶ Maps.pair.{u} := prod.lift s.val t.val
abbrev equality := (universeType X).identity s t
def equiv : Family X := ⟨equivDisplay,pair s t⟩
def invertible : Family X := ⟨uaDisplay,pair s t⟩

theorem square :
    IsPullback (equality s t).coord (equality s t).projection (Diagonal.endpoints U) (pair s t) := by
  have h : (equality s t).name ≫ (Diagonal.flatten U).hom = pair s t := by
    rw [Diagonal.flatten,Iso.symm_hom]
    apply prod.hom_ext
    · rw [Category.assoc,IsPullback.isoPullback_inv_fst,pair,prod.lift_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc,IsPullback.isoPullback_inv_snd,pair,prod.lift_snd]
      exact pullback.lift_snd _ _ _
  have z : IsPullback (equality s t).name (𝟙 X) (Diagonal.flatten U).hom (pair s t) :=
    IsPullback.of_vert_isIso ⟨h.trans (Category.id_comp _).symm⟩
  have k := (equality s t).square.paste_vert z
  rw [Category.comp_id] at k
  exact k

def onPath : ((equiv s t).pull (equality s t).projection).Value :=
  ⟨(equality s t).coord ≫ canonical.left,by
    change (_ ≫ _) ≫ Equivalences.display = _ ≫ pair s t
    have h : canonical.{u}.left ≫ Equivalences.display = Diagonal.endpoints U := Over.w _
    rw [Category.assoc,h]
    exact (square s t).w⟩

abbrev function := (equality s t).pi ((equiv s t).pull (equality s t).projection)

def idToEquiv : (function s t).Value := (equality s t).lam _ (onPath s t)

theorem body : (equality s t).body _ (idToEquiv s t) = onPath s t :=
  Family.beta _ _ _

theorem apply (p : (equality s t).Value) :
    ((equality s t).app _ (idToEquiv s t) p).val = p.val ≫ canonical.left := by
  rw [Family.app,body]
  change (equality s t).graph p ≫ (equality s t).coord ≫ canonical.left = _
  rw [Family.graph_coord_assoc]

theorem compute :
    ((equality s s).app _ (idToEquiv s s) ((universeType X).refl s)).val =
      s.val ≫ identityProof := by
  rw [apply]
  change (s.val ≫ Diagonal.refl U) ≫ canonical.left = _
  rw [Category.assoc,beta]

theorem compute_map :
    ((equality s s).app _ (idToEquiv s s) ((universeType X).refl s)).val ≫
      Equivalences.witness = s.val ≫ Maps.name := by
  rw [compute,Category.assoc,identity_map]

def generic : Maps.pair.{u} ⟶ Fibers.isEquiv canonical := (univalent (𝟙 _)).choose

theorem generic_over : generic.{u} ≫ Fibers.proof canonical = 𝟙 _ :=
  (univalent (𝟙 _)).choose_spec

def ua : (invertible s t).Value :=
  ⟨pair s t ≫ generic,by
    change (_ ≫ _) ≫ Fibers.proof canonical = pair s t
    rw [Category.assoc,generic_over,Category.comp_id]⟩

theorem pull_pair (f : Y ⟶ X) :
    pair (change s f) (change t f) = f ≫ pair s t := by
  rw [pair,pair,Limits.prod.comp_lift]
  rfl

theorem pull_ua (f : Y ⟶ X) :
    (ua (change s f) (change t f)).val = f ≫ (ua s t).val := by
  change pair (change s f) (change t f) ≫ generic = f ≫ pair s t ≫ generic
  rw [pull_pair,Category.assoc]

end Ua
end RSTT.Triangulated.Context
