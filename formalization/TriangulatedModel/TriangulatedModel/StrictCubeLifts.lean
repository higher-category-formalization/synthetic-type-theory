import TriangulatedModel.TruncationDetection
import TriangulatedModel.StrictIterated

/-!
# Vertex lifts in every horizontal dimension

For a fibration, such lifts imply surjectivity in all bidegrees.
In the vertical direction we lift successively from a face of
each simplex. In the horizontal direction use the retract of a
cube. No choices of lifts have to commute.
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

namespace World.Closed

open SSet

theorem all_degrees {T S : SSet.{u}} (p : T ⟶ S) [Fibration p]
    (h : Function.Surjective (p.app (op ⦋0⦌))) : Epi p := by
  rw [NatTrans.epi_iff_epi_app]
  intro j
  apply (epi_iff_surjective _).mpr
  obtain ⟨⟨n⟩⟩ := j
  induction n with
  | zero => exact h
  | succ n ih =>
    intro y
    let i := stdSimplex.δ.{u} (0 : Fin (n + 2))
    let b : Δ[n+1] ⟶ S := yonedaEquiv.symm y
    obtain ⟨x,e⟩ := ih (yonedaEquiv (i ≫ b))
    let a : Δ[n] ⟶ T := yonedaEquiv.symm x
    have s : CommSq a i p b := by
      constructor
      rw [show a = yonedaEquiv.symm x from rfl,yonedaEquiv_symm_comp,e,Equiv.symm_apply_apply]
    have : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff _).mpr
      (inferInstanceAs (Mono (stdSimplex.δ.{u} (0 : Fin (n+2)))))
    have : WeakEquivalence i := (weakEquivalence_iff _).mpr
      (simplicialGeometricWeakEquivalences_stdSimplex _)
    refine ⟨yonedaEquiv s.lift,?_⟩
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply,s.fac_right]

variable {E X : Cubes.{u}} (p : E ⟶ X)

def CubicalLifts :=
  ∀ n : ℕ, Function.Surjective ((p.app (op (Shape.cube n))).app (op ⦋0⦌))

theorem at_shape (h : CubicalLifts p) (P : Shape) :
    Function.Surjective ((p.app (op P)).app (op ⦋0⦌)) := by
  obtain ⟨n,s,r,e⟩ := Shape.retract P
  intro y
  obtain ⟨x,hx⟩ := h n ((X.map r.op).app _ y)
  refine ⟨(E.map s.op).app _ x,?_⟩
  have w : X.map r.op ≫ X.map s.op = 𝟙 (X.obj (op P)) := by
    rw [← X.map_comp,← op_comp,e]
    exact X.map_id _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality s.op) (op ⦋0⦌)) x).trans ?_
  change (X.map s.op).app _ ((p.app (op (Shape.cube n))).app _ x) = _
  rw [hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) y

theorem covers_all [hp : Fibration p] (h : CubicalLifts p) : Epi p := by
  rw [NatTrans.epi_iff_epi_app]
  intro j
  have := Rows.component p hp j
  exact all_degrees _ (at_shape p h j.unop)

end World.Closed
end StrictFlat
end Context
end RSTT.Triangulated
