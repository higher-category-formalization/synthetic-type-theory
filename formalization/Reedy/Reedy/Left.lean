import Diagrams.Start
import Reedy.Horns
import Reedy.Interchange
import Reedy.Delta

/-! A.27, geometric part. All lifting statements are propositions.
None requires choosing lifts naturally or assuming uniqueness. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MonoidalClosed

theorem left_iff {E A : BisimplicialSet.{u}} {p : E ⟶ A}
    (hp : IsReedyFibration p)
    (s : internalHom.PullbackObjObj (verticallyDiscrete.map endpoint) p) :
    IsReedyLeftFibration p ↔ IsReedyTrivialFibration s.π := by
  constructor
  · intro h
    apply trivial_of_leftHorns s
    obtain ⟨Q,e⟩ := good_llp p
    have v : ∀ n, Good p (horizontalInitialVertex n) := h.2
    have c : ∀ ⦃X Y Z : SSet.{u}⦄ (i : X ⟶ Y) (j : Y ⟶ Z), [Mono j] →
        Good p i → Good p (i ≫ j) → Good p j :=
      fun _ _ _ i j _ => good_cancel hp i j
    rw [e] at v c
    intro n i hi
    rw [e]
    exact LeftHorns.left Q.llp v c i hi
  · exact fun h => ⟨hp, initial_tests s h⟩

theorem trivial_iso {a b : CategoryTheory.Arrow BisimplicialSet.{u}} (e : a ≅ b) :
    IsReedyTrivialFibration a.hom ↔ IsReedyTrivialFibration b.hom := by
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms,
    isReedyTrivialFibration_iff_rlp_monomorphisms]
  exact MorphismProperty.arrow_mk_iso_iff _ e

def endpointCorner {E A : BisimplicialSet.{u}} (p : E ⟶ A) :=
  Functor.PullbackObjObj.ofHasPullback internalHom (verticallyDiscrete.map endpoint) p

def verticalIso {U V K L : SSet.{u}} {i : U ⟶ V} {j : K ⟶ L}
    (e : CategoryTheory.Arrow.mk i ≅ CategoryTheory.Arrow.mk j) :
    CategoryTheory.Arrow.mk (verticallyDiscrete.map i) ≅
      CategoryTheory.Arrow.mk (verticallyDiscrete.map j) :=
  verticallyDiscrete.mapArrow.mapIso e

open Double RSTT.Simplicial.Families

def initialComparison {E A : Double.{u}} (p : Hom E A) :
    CategoryTheory.Arrow.mk (map (Extension.display (horizontal start) p)) ≅
      CategoryTheory.Arrow.mk (endpointCorner (map p)).π :=
  displayIso start p ≪≫ Functor.PullbackObjObj.π_iso_of_iso_left
    (G := internalHom) (f₁ := CategoryTheory.Arrow.mk (verticallyDiscrete.map (weight start)))
    (f₁' := CategoryTheory.Arrow.mk (verticallyDiscrete.map endpoint))
    (f₃ := CategoryTheory.Arrow.mk (map p))
    (corner start p) (endpointCorner (map p)) (verticalIso startIso)

theorem a27 {E A : Double.{u}} (p : Hom E A)
    (hp : IsReedyFibration (map p)) :
    RectangleTest (Extension.display (horizontal start) p) ↔ IsReedyLeftFibration (map p) :=
  (rectangleTest _).trans ((trivial_iso (initialComparison p)).trans
    (left_iff hp (endpointCorner (map p))).symm)

open RSTT.Simplicial.Families.Covariant

/-- The initial-face test on the pullback of base arrows and sources. -/
theorem a29_test {X Y : Double} (p : Hom X Y)
    (hp : IsReedyFibration (map p)) :
    IsReedyTrivialFibration (map (a29 p)) ↔ IsReedyLeftFibration (map p) :=
  (rectangleTest (a29 p)).symm.trans ((Start.test p).symm.trans (a27 p hp))

end
end RSTT.Simplicial.Transfer.Reedy
