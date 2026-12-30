import CoherentYoneda.RowSlice
import CoherentYoneda.Induced

/-! Compare the induced map with both forms of transferred §9 evaluation. -/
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
namespace Pair
variable {X : BisimplicialSet.{u}} (a b : Vertex X) (h : IsCompleteSegalSpaceSpec X)

abbrev newMap := Interval.act (covariant X)
  (ULift.up (opVertex a)) (ULift.up (opVertex b))

def commonOutput :
    toKanHomotopyCategory.obj (Interval.hom (covariant X)
      (ULift.up (opVertex a)) (ULift.up (opVertex b))) ≅
      toKanHomotopyCategory.obj (Printed.codomain (opVertex a) (opVertex b)) :=
  let B := (Q X).op
  let : ((ihom (U.obj B.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  Classical.choose (Interval.triangle (natural B) (ULift.up (opVertex a)) (ULift.up (opVertex b)))

theorem change :
    toKanHomotopyCategory.map (newMap a b) ≫ (commonOutput a b).hom =
      toKanHomotopyCategory.map (Printed.induced (opVertex a) (opVertex b)) := by
  let B := (Q X).op
  let : ((ihom (U.obj B.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact Classical.choose_spec (Interval.triangle (natural B) (ULift.up (opVertex a)) (ULift.up (opVertex b)))

theorem transfer :
    (transferred a b h).inv ≫ (output a b h).hom ≫ (commonOutput a b).inv =
      (input a b h).hom ≫ toKanHomotopyCategory.map (newMap a b) := by
  rw [← Category.assoc,Pair.embedding,Category.assoc,← change,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem direct (s : edges a b ⟶ maps a b) (hs : s ≫ Representable.evaluation a b = 𝟙 _) :
    letI : (Q X).op.Quasicategory := opCategory h
    big.map s ≫ (largeSections a b h).hom ≫ (Strict.target (opVertex a) (opVertex b)).hom ≫
      (commonOutput a b).inv =
    (largeFiber a b h).hom ≫ (Strict.source (opVertex a) (opVertex b)).hom ≫
      toKanHomotopyCategory.map (newMap a b) := by
  let : (Q X).op.Quasicategory := opCategory h
  apply (cancel_mono (commonOutput a b).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,change]
  exact strictEmbedding a b h s hs

end Pair

end
end RSTT.YonedaBridge
