import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.CocartesianEdges

/-!
# Local lifting and the composition test

This file works over simplicial sets, dualizing the HTT Cartesian API.
The inner fibration hypothesis ensures that the total object over each
simplex and each strict fiber are quasicategories. There is no requirement
that the base itself be a quasicategory.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Check an edge after pulling back along its own image. -/
def Local (p : X ⟶ S) (e : Δ[1] ⟶ X) : Prop :=
  IsLocallyCartesianEdge (opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e)

/-- The external condition of having individual local lifts. -/
def Pointwise (p : X ⟶ S) : Prop :=
  IsLocallyCartesianFibration (opFunctor.map p)

/-- Work on the dual triangle, with both short edges required to be local. -/
def Closed (p : X ⟶ S) : Prop :=
  ∀ σ : Δ[2] ⟶ opFunctor.obj X,
    IsLocallyCartesianEdge (opFunctor.map p) (stdSimplex.δ 2 ≫ σ) →
    IsLocallyCartesianEdge (opFunctor.map p) (stdSimplex.δ 0 ≫ σ) →
    IsLocallyCartesianEdge (opFunctor.map p) (stdSimplex.δ 1 ≫ σ)

theorem Pointwise.iff_closed (h : Pointwise p) :
    IsCocartesianFibration p ↔ Closed p :=
  (IsLocallyCartesianFibration.isCartesianFibration_tfae h).out 1 2

theorem Local.global (h : Pointwise p) (hc : Closed p) {e : Δ[1] ⟶ X}
    (he : Local p e) : IsCocartesianEdge p e :=
  IsLocallyCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long h hc he

namespace Dual

/-- The lift of a family of arrows with specified targets in the total space.
Every test object is allowed, including a square of varying input arrows. -/
def Selection (p : X ⟶ S) : Prop :=
  ∀ (T : SSet.{u}) (b : T ⊗ Δ[1] ⟶ S) (y : T ⟶ X), ι₁ ≫ b = y ≫ p →
    ∃ l : T ⊗ Δ[1] ⟶ X, ι₁ ≫ l = y ∧ l ≫ p = b ∧
      ∀ t : T _⦋0⦌, IsLocallyCartesianEdge p
        (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 _) ≫ l)

/-- Pulling back a choice of families of lifts. -/
theorem Selection.baseChange {X' S' : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'} {g : S' ⟶ S}
    (h : Selection p) (pb : IsPullback a p' p g) : Selection p' := by
  intro T b y tend
  obtain ⟨l, ly, lp, localL⟩ := h T (b ≫ g) (y ≫ a)
    (by rw [← Category.assoc, tend, Category.assoc, Category.assoc, pb.w])
  refine ⟨pb.lift l b lp, ?_, pb.lift_snd _ _ _, fun t ↦ ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, ly]
    · rw [Category.assoc, pb.lift_snd, tend]
  · rw [isLocallyCartesianEdge_iff_of_isPullback pb, Category.assoc, pb.lift_fst]
    exact localL t

/-- Testing at one point recovers the HTT local lifting hypothesis. -/
theorem Selection.pointwise [InnerFibration p] (h : Selection p) :
    IsLocallyCartesianFibration p := by
  refine (isLocallyCartesianFibration_iff p).2 fun e y hy ↦ ?_
  have hc : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.{u}.symm 1) =
      stdSimplex.δ (0 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  open CartesianMonoidalCategory in
    obtain ⟨l, ly, lp, localL⟩ := h Δ[0] (snd _ _ ≫ e) y
      (by rw [← Category.assoc, ι₁_snd, hc, hy])
    let t := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
    let i : Δ[1] ⟶ Δ[0] ⊗ Δ[1] := lift (SSet.const t) (𝟙 _)
    refine ⟨i ≫ l, ?_, ?_, localL t⟩
    · have eq : stdSimplex.δ (0 : Fin 2) ≫ i = ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [ι₁_snd, hc, Category.assoc]; exact Category.comp_id _
      rw [← Category.assoc, eq, ly]
    · rw [Category.assoc, lp, ← Category.assoc]
      exact Category.id_comp _

end Dual

/-- Coherent selection of local cocartesian lifts, presented by duality. -/
def Coherent (p : X ⟶ S) : Prop := Dual.Selection (opFunctor.map p)

/-- Isolating the geometric input. Pullback to a simplex gives a
quasicategory, in particular to a vertex. Rezk completeness would have
to be verified after comparison with a simplicial-space presentation. -/
theorem overSimplex (p : X ⟶ S) [InnerFibration p] {n : ℕ} (f : Δ[n] ⟶ S) :
    (pullback p f).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd p f)

theorem oppositeInner (p : X ⟶ S) [InnerFibration p] : InnerFibration (opFunctor.map p) :=
  (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))

theorem Coherent.pointwise [InnerFibration p] (h : Coherent p) : Pointwise p := by
  have := oppositeInner p
  exact Dual.Selection.pointwise h

end RSTT.Grothendieck

end

/-!
# Cancellation in the homotopy category

In the square of chosen lifts, `a ≫ b` and `b ≫ c` are Cartesian, and
`a` lies over an identity. Factor `b` through the first composite.
The resulting endomorphisms are invertible by Cartesian cancellation.
No uniqueness of factorization in the homotopy category is assumed.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck

variable {X S : SSet.{u}} {p : X ⟶ S}

namespace Dual

variable [S.Quasicategory] [InnerFibration p]

theorem overlap {w x y z : X.HomotopyCategory}
    (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z)
    (hab : cartesianMorphisms p (a ≫ b)) (hbc : cartesianMorphisms p (b ≫ c))
    (ha : IsIso ((mapHomotopyCategory p).map a)) : IsIso a := by
  let F := mapHomotopyCategory p
  obtain ⟨r, hr, hrp⟩ := hab.exists_factorization b (inv (F.map a))
    (by rw [Functor.map_comp]; exact IsIso.inv_hom_id_assoc _ _)
  have h₁ : IsIso (a ≫ r) := by
    refine (isIso_iff_cartesianMorphisms (p := p) _).2 ⟨?_, ?_⟩
    · apply (cartesianMorphisms_comp_iff hab).1
      rw [Category.assoc, hr]
      exact hab
    · rw [Functor.map_comp, hrp]
      change IsIso (F.map a ≫ inv (F.map a))
      rw [IsIso.hom_inv_id]
      infer_instance
  have h₂ : IsIso (r ≫ a) := by
    refine (isIso_iff_cartesianMorphisms (p := p) _).2 ⟨?_, ?_⟩
    · apply (cartesianMorphisms_comp_iff hbc).1
      rw [Category.assoc, ← Category.assoc a b, ← Category.assoc, hr]
      exact hbc
    · rw [Functor.map_comp, hrp]
      change IsIso (inv (F.map a) ≫ F.map a)
      rw [IsIso.inv_hom_id]
      infer_instance
  have eq : r ≫ inv (a ≫ r) = inv (r ≫ a) ≫ r := by
    rw [← cancel_mono (a ≫ r), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, ← Category.assoc r a, IsIso.inv_hom_id_assoc]
  refine ⟨⟨r ≫ inv (a ≫ r), ?_, ?_⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · rw [eq, Category.assoc, IsIso.inv_hom_id]

end Dual

end RSTT.Grothendieck

end
