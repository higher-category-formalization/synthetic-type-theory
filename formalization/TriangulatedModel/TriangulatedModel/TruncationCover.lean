import TriangulatedModel.TruncationImage
import TriangulatedModel.SmallTrivial

/-! # Descent of triviality along an epimorphic cover of the base

A simplex in a fixed cube of the base lifts along the cover by
Yoneda. No natural or simultaneous choice of these lifts is needed.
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


namespace Truncation
open Universe


open SSet
variable {X Y E B : Cubes.{u}} {c : X ⟶ E} {p : E ⟶ B} {q : X ⟶ Y} {b : Y ⟶ B}

theorem epi_of_pullback (s : IsPullback c q p b) [Epi p] : Epi q := by
  rw [NatTrans.epi_iff_epi_app]
  intro j
  rw [NatTrans.epi_iff_epi_app]
  intro d
  rw [epi_iff_surjective]
  intro y
  obtain ⟨x,h⟩ := (epi_iff_surjective ((p.app j).app d)).mp inferInstance ((b.app j).app d y)
  obtain ⟨z,_,w⟩ := Types.exists_of_isPullback ((s.app j).app d) x y h
  exact ⟨z,w⟩

theorem cover_simplex (b : Y ⟶ B) [Epi b] (P : Shape) (n : ℕ)
    (f : (parameter (represent P)).obj Δ[n] ⟶ B) : ∃ g, g ≫ b = f := by
  let e := (Represent.adjunction P).homEquiv Δ[n] B
  obtain ⟨x,h⟩ := (epi_iff_surjective ((b.app (op P)).app (op ⦋n⦌))).mp inferInstance
    (yonedaEquiv (e f))
  refine ⟨((Represent.adjunction P).homEquiv Δ[n] Y).symm (yonedaEquiv.symm x), ?_⟩
  apply e.injective
  rw [show e = _ from rfl,Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]
  change yonedaEquiv.symm x ≫ b.app (op P) = e f
  rw [yonedaEquiv_symm_comp,h,Equiv.symm_apply_apply]

theorem trivial_cover (s : IsPullback c q p b) [Epi b] [Fibration p]
    (h : trivialFibrations _ q) : trivialFibrations _ p := by
  refine ⟨mem_fibrations _,(weakEquivalence_iff _).mp ?_⟩
  rw [TinyInterval.Derived.weak_iff]
  intro j
  suffices t : trivialFibrations SSet.{u} (p.app j) from (mem_trivialFibrations_iff _).mp t |>.2
  rw [← cofibrations_rlp,modelCategoryQuillen.cofibrations_eq,rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let P := j.unop
  let i := (parameter (represent P)).map (boundary.{u} n).ι
  have hi : cofibrations _ i := (parameters_quillen (represent P)).map_cofibration
    (boundary.{u} n).ι ((cofibration_iff _).mp
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr inferInstance))
  apply ((Represent.adjunction P).hasLiftingProperty_iff _ p).mp
  constructor
  intro a f sq
  obtain ⟨g,w⟩ := cover_simplex b P n f
  let k := s.lift a (i ≫ g) (by rw [Category.assoc,w];exact sq.w)
  have t : CommSq k i q g := ⟨s.lift_snd _ _ _⟩
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ hi h
  refine CommSq.HasLift.mk' ⟨t.lift ≫ c,?_,?_⟩
  · change i ≫ t.lift ≫ c = _
    rw [← Category.assoc,t.fac_left]
    exact s.lift_fst _ _ _
  · rw [Category.assoc,s.w,← Category.assoc,t.fac_right,w]

end Truncation
end RSTT.Triangulated
