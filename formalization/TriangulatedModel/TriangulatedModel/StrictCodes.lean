import TriangulatedModel.StrictBox
import TriangulatedModel.CodeResolution

/-!
# Coding flat variables and boxes in the strict presentation

In a strict world, coding the locked family can take place
before the comparison with the left adjoint. Its name then
differs by associativity. We use the same classifier square
and project the common generic resolution.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace World

open Locked.Transport
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded)

abbrev code {G : World.{u+1}} (A : Fam G.lock) (h : A.d.Bounded) := decode (A.classify h)

theorem code_name :
    G.name (code A h).name = Locked.name .flat (coded .flat (G.opened A) h) := by
  apply congrArg ((adj .flat).homEquiv _ _)
  exact (Category.assoc _ _ _).symm

theorem raw_pullback :
    IsPullback (Locked.coord .flat (G.opened A) ≫ (read .flat).map (A.d.tag h)) (G.pop A)
      ((read .flat).map Universe.generic) (G.name (code A h).name) := by
  rw [code_name]
  exact raw_square .flat (G.opened A) h

def scopeIso : (G.scope A).obj ≅ (G.scope (code A h)).obj :=
  (G.raw_pullback A h).flip.isoPullback

@[reassoc] theorem scopeIso_pop :
    (G.scopeIso A h).hom ≫ G.pop (code A h) = G.pop A :=
  (G.raw_pullback A h).flip.isoPullback_hom_fst

@[reassoc] theorem scopeIso_coord :
    (G.scopeIso A h).hom ≫ Locked.coord .flat (G.opened (code A h)) =
      Locked.coord .flat (G.opened A) ≫ (read .flat).map (A.d.tag h) :=
  (G.raw_pullback A h).flip.isoPullback_hom_snd

abbrev original := G.boxTy A (Locked.boundedFactor .flat A.d h)
abbrev resolved := G.boxTy (code A h) (common .flat)

def presented : Presents (G.resolved A h) (Over.mk (G.original A h).projection) :=
  ⟨(G.original A h).coord ≫ project .flat A.d h,by
    change IsPullback _ _ (common .flat).q.hom (G.name (code A h).name)
    rw [code_name]
    exact (presentation .flat (G.opened A) h).square⟩

def boxIso : (G.original A h).total ≅ (G.resolved A h).total :=
  (G.presented A h).toTotal

theorem scopeIso_include :
    G.includeAt A (Locked.boundedFactor .flat A.d h) ≫ (G.boxIso A h).hom =
      (G.scopeIso A h).hom ≫ G.includeAt (code A h) (common .flat) := by
  apply (G.resolved A h).square.hom_ext
  · have e : G.includeAt (code A h) (common .flat) ≫ (G.resolved A h).coord =
        Locked.coord .flat (G.opened (code A h)) ≫ (common .flat).i.left :=
      Locked.promote_snd _ _ _
    rw [Category.assoc,boxIso,Presents.value,Category.assoc,e,scopeIso_coord_assoc]
    change Locked.promote .flat (G.opened A) _ ≫ (Locked.smallBox .flat (G.opened A) h).coord ≫
      project .flat A.d h = _
    rw [Locked.promote_snd_assoc]
    exact congrArg (Locked.coord .flat (G.opened A) ≫ ·) (project_intro .flat A.d h)
  · rw [Category.assoc,boxIso,Presents.projection,Category.assoc]
    exact (Locked.promote_fst .flat (G.opened A) _).trans
      ((G.scopeIso_pop A h).symm.trans
        (congrArg (_ ≫ ·) (Locked.promote_fst .flat (G.opened (code A h)) _).symm))

end World
end StrictFlat
end Context
end RSTT.Triangulated
