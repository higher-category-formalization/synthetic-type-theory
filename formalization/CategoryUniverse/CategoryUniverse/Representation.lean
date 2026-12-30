import CategoryUniverse.Elements
import HornLifts.Pushforward
import SpaceBridge.Transport

/-! Classification of coherent families by internal terms and computation
of the dependent projection on objects and directed arrows. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Grothendieck Grothendieck.HornLifts
open Simplicial.Split.External
namespace Elements
open HigherToposTheory.PresentableFibrations Simplicial.SpaceBridge
open SSet

variable {T : Double.{u+1}} (F : Hom T codes.{u})

def classified : Straightening.Comparison (drop F) (code F) := by
  have c := (Straightening.roundTrip (𝟙 catInfinity.{u})).some.baseChange (square F)
  rw [Category.comp_id] at c
  exact c.some

theorem fiber (s : Δ[0] ⟶ base (T:=T)) :
    ∃ f : pullback (drop F) s ⟶
      Straightening.lift.obj (catInfinity.vertexEquiv (SSet.yonedaEquiv (s ≫ code F))).1,
        SSet.categoricalEquivalences f :=
  (classification (classified F)).exists_lifted_fiber_equivalence s

theorem push {x y : catInfinity.{u} _⦋0⦌}
    (d : Δ[1] ⟶ base (T:=T)) (e : SSet.Edge x y)
    (w : d ≫ code F = SSet.yonedaEquiv.symm e.edge)
    {g : pullback (drop F) (edgeEndpointPoint d 0) ⟶ pullback (drop F) (edgeEndpointPoint d 1)}
    (hg : (IntervalCorrespondence.ofEdge (drop F) d).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (catInfinity.edgeToFunctor e)) :=
  HornLifts.transport (classified F) d e w hg

theorem recover (G : Hom T codes.{u}) :
    Nonempty (Presents (drop F) (code G)) ↔ AreHomotopic (code F) (code G) :=
  (presentation_iff (cocartesian F)).trans (classified F).homotopic_iff.symm

variable {B : SSet.{u+1}}

def names (B : SSet.{u+1}) :
    Hom (Transport.context B) codes.{u} ≃ (B ⟶ catInfinity.{u}) :=
  (Equiv.ofBijective Transport.row
    (show Function.Bijective (Transport.row (K:=B) (X:=codes.{u})) from
      ⟨fun _ _ => Transport.faithful, Transport.liftRow⟩)).trans
        (Iso.homCongr (Iso.refl B) (row _))

def coordinates (B : SSet.{u+1}) : B ≅ base (T := Transport.context B) where
  hom := Transport.row (.id _)
  inv := {
    app _ := TypeCat.ofHom id
    naturality := by
      intro m n i
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg (fun j => B.map j z) (Transport.write_read i) }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

theorem compute (f : Hom (Transport.context B) codes.{u}) : names B f = (coordinates B).hom ≫ code f := by
  change 𝟙 B ≫ Transport.row f ≫ (row _).hom = _
  rw [Category.id_comp]
  rfl

theorem size (a : HornLifts.Family B) :
    (∃ f : Hom (Transport.context B) codes.{u}, Nonempty (Presents a.projection (names B f))) ↔
      ∀ s : (Δ[0] : SSet.{u+1}) ⟶ B,
        IsEssentiallySmallQuasicategory.{u} (pullback a.projection s) := by
  rw [← HornLifts.large_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨names B f,h⟩
  · rintro ⟨f,h⟩
    exact ⟨(names B).symm f,by rw [Equiv.apply_symm_apply]; exact h⟩

end Elements
end
end RSTT.CategoryUniverse
