import SpaceBridge.Equivalence
import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import CoherentYoneda.Pair.Strict

/-! Classify the whole family in a single small Reedy presentation. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace Diagram
open Simplicial.Transfer.Reedy Simplicial.DirectedUniverse

variable {B : SSet.{u+1}} (H : B ⟶ spaces.{u})

abbrev base := coherentNerve.map H
abbrev total := pullback native (base H)
abbrev projection := pullback.snd native (base H)

theorem reedy : IsReedyLeftFibration (projection H) := by
  have p := Nerve.coherent_left leftFibrations_pointedSpacesProjection.{u}
  have sq := IsPullback.of_hasPullback native (base H)
  exact ⟨isReedyFibration_of_isPullback sq p.1, fun n =>
    (monomorphisms SSet).rlp.of_isPullback
      (isPullback_relativeHorizontalRestriction_of_isPullback sq _) (p.2 n)⟩

theorem small {m n : ℕ} (y : ((coherentNerve.obj B).obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    Small.{u} {x // ((projection H).app (op ⦋m⦌)).app (op ⦋n⦌) x = y} := by
  let h := (Types.isPullback_iff _ _ _ _).mp
    (((IsPullback.of_hasPullback native (base H)).app (op ⦋m⦌)).app (op ⦋n⦌))
  let w := ((base H).app (op ⦋m⦌)).app (op ⦋n⦌)
  let g := ((pullback.fst native (base H)).app (op ⦋m⦌)).app (op ⦋n⦌)
  let := smallNerve (w y)
  apply small_of_injective (f := fun x =>
    (⟨g x.val,(ConcreteCategory.congr_hom h.1 _).trans (congrArg w x.property)⟩ :
      {z // (native.app (op ⦋m⦌)).app (op ⦋n⦌) z = w y}))
  intro x z e
  exact Subtype.ext (h.2.1 _ _ ⟨congrArg Subtype.val e,x.property.trans z.property.symm⟩)

def name := Classical.choose (Simplicial.SpaceBridge.classify (reedy H) (small H))
def tag := Classical.choose (Classical.choose_spec (Simplicial.SpaceBridge.classify (reedy H) (small H)))
theorem square : IsPullback (tag H) (projection H) (map pointed) (name H) :=
  Classical.choose_spec (Classical.choose_spec (Simplicial.SpaceBridge.classify (reedy H) (small H)))

def code := (coherentNerveCompRowZeroIso.app B).inv ≫ rowZero.map (name H)
def read := code H ≫ decodeSpaces


/-- Two presentations of the same named family over the whole parameter. -/
def fiberIso : genericAt (code H) ≅ spec H := by
  let t := coherentNerveCompRowZeroIso.{u+1}
  let _ : PreservesLimits rowZero.{u+1} := verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits
  let G := Over.mk (rowZero.map (projection H))
  let q := (square H).map rowZero
  let r := (IsPullback.of_hasPullback native (base H)).map rowZero
  have s : IsPullback (rowZero.map (pullback.fst native (base H)) ≫ (t.app _).hom)
      (rowZero.map (projection H)) pointedSpacesProjection ((t.app B).hom ≫ H) := r.of_iso (Iso.refl _) (t.app _) (Iso.refl _) (t.app _)
    (by simp) (by simp) (t.hom.naturality pointedSpacesProjection)
    (by rw [Iso.refl_hom,Category.id_comp]; exact t.hom.naturality H)
  let e : G ≅ genericAt (rowZero.map (name H)) :=
    CategoryTheory.Over.isoMk q.isoPullback q.isoPullback_hom_snd
  let e' : G ≅ spec ((t.app B).hom ≫ H) :=
    CategoryTheory.Over.isoMk s.isoPullback s.isoPullback_hom_snd
  let k := (t.app B).inv
  refine (Over.pullbackComp k (rowZero.map (name H))).app (Over.mk family) ≪≫
    (Over.pullback k).mapIso (e.symm ≪≫ e') ≪≫
    ((Over.pullbackComp k ((t.app B).hom ≫ H)).app (Over.mk pointedSpacesProjection)).symm ≪≫ ?_
  exact eqToIso (congrArg spec ((t.app B).inv_hom_id_assoc H))

theorem compare : AreHomotopic (read H) H :=
  (classifyUnique ((Rel.iso (fiberIso H).symm).trans (genericFamilyAt (code H)))).symm

end Diagram

abbrev pairBase (A : SSet.{u}) := U.obj A.op ⊗ U.obj A

open CartesianMonoidalCategory MonoidalClosed

variable (A : SSet.{u})

def homDiagram : pairBase A ⟶ spaces.{u} :=
  Functor.LaxMonoidal.μ U A.op A ≫ mappingSpaceDiagram (fst A.op A) (snd A.op A)

abbrev names := Diagram.code (homDiagram A)
def homFamily := Diagram.read (homDiagram A)

theorem agreement : AreHomotopic (homFamily A)
    (Functor.LaxMonoidal.μ U A.op A ≫ printedYonedaMap A) := by
  rw [printedYonedaMap_eq_mappingSpaceDiagram]
  exact Diagram.compare _

def embedding := curry (homFamily A)

end
end RSTT.YonedaBridge
