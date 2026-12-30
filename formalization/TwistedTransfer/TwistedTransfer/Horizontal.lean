import TwistedTransfer.Relative
import SpaceBridge.Extension
import LeanFormalizations.Quasicategories.FibrationDuality

/-! Horizontal subdivision and Reedy lifting with arbitrary vertical parameters. -/
open CategoryTheory Limits Opposite SSet MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
open scoped Simplicial
namespace RSTT.TwistedTransfer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable (X : BisimplicialSet.{u})

abbrev rev (X : BisimplicialSet.{u}) := SimplicialObject.opFunctor.obj X

abbrev double (X : BisimplicialSet.{u}) := twistedArrowOrdinal.op ⋙ X

def first : double X ⟶ X where
  app d := X.map (AugmentedSimplexCategory.inl' d.unop d.unop).op
  naturality d e f := by
    change X.map (twistedArrowOrdinal.map f.unop).op ≫ X.map (inl' e.unop e.unop).op =
      X.map (inl' d.unop d.unop).op ≫ X.map f
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg (fun a => X.map a.op) (inl_comp_tensorHom
      (x₁ := .of e.unop) (x₂ := .of e.unop) (y₁ := .of d.unop) (y₂ := .of d.unop)
      f.unop (SimplexCategory.rev.map f.unop))

def second : double X ⟶ rev X where
  app d := X.map (AugmentedSimplexCategory.inr' d.unop d.unop).op
  naturality d e f := by
    change X.map (twistedArrowOrdinal.map f.unop).op ≫ X.map (inr' e.unop e.unop).op =
      X.map (inr' d.unop d.unop).op ≫ X.map (SimplexCategory.rev.map f.unop).op
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg (fun a => X.map a.op) (inr_comp_tensorHom
      (x₁ := .of e.unop) (x₂ := .of e.unop) (y₁ := .of d.unop) (y₂ := .of d.unop)
      f.unop (SimplexCategory.rev.map f.unop))

def ends : double X ⟶ X ⨯ rev X := prod.lift (first X) (second X)

/-- The covariant convention. The base retains the order of both factors. -/
def projection : rev (double X) ⟶ rev (X ⨯ rev X) :=
  SimplicialObject.opFunctor.map (ends X)

abbrev test (K : SSet.{u}) := horizontalWeightedLimit (transposeSimplicialSpace X) K

abbrev post {X Y : BisimplicialSet.{u}} (p : X ⟶ Y) (K : SSet.{u}) :=
  horizontalWeightedLimitMap (horizontalColumnFunctors.flip.map p) K

abbrev pre {K L : SSet.{u}} (j : K ⟶ L) :=
  horizontalRestriction (transposeSimplicialSpace X) j

variable {X} {K L : SSet.{u}}

private theorem post_comp {Y Z : BisimplicialSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : SSet.{u}) : post f K ≫ post g K = post (f ≫ g) K := by
  ext k a
  exact Category.assoc _ _ _

private theorem pre_post {Y : BisimplicialSet.{u}} (f : X ⟶ Y) (j : K ⟶ L) :
    pre X j ≫ post f K = post f L ≫ pre Y j := by
  ext k a
  exact Category.assoc _ _ _

private theorem joint {Y : BisimplicialSet.{u}} {A : SSet.{u}}
    {a b : A ⟶ test (X ⨯ Y) K}
    (h : a ≫ post prod.fst K = b ≫ post prod.fst K)
    (k : a ≫ post prod.snd K = b ≫ post prod.snd K) : a = b := by
  ext d v
  let F := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj d
  change (a.app d v : K ⟶ F.obj (X ⨯ Y)) = b.app d v
  apply (cancel_mono (prodComparison F X Y)).mp
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prodComparison_fst]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) v
  · rw [Category.assoc, Category.assoc, prodComparison_snd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app k d) v

abbrev rel {Y : BisimplicialSet.{u}} (f : X ⟶ Y) (j : K ⟶ L) :=
  relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j

private theorem solve (j : K ⟶ L) {n : ℕ} (S : (Δ[n] : SSet.{u}).Subcomplex)
    (hp : (∀ {A B : SSet.{u}} (i : A ⟶ B), [Mono i] → HasLiftingProperty i (pre X j)) ∨
      (innerFibrations (pre X j) ∧ ∃ i : Fin (n+1), i ≠ 0 ∧ S = SSet.horn n i)) :
    HasLiftingProperty S.ι (rel (ends X) j) := by
  constructor
  intro w t sq
  let y := t ≫ pullback.snd (post (ends X) K) (pre (X ⨯ rev X) j)
  let z := t ≫ pullback.fst (post (ends X) K) (pre (X ⨯ rev X) j)
  have hw : w ≫ pre (double X) j = S.ι ≫ z := by
    unfold z
    rw [← Category.assoc, ← sq.w, Category.assoc, relativeHorizontalRestriction_fst]
  have ha : w ≫ post (ends X) L = S.ι ≫ y := by
    unfold y
    rw [← Category.assoc, ← sq.w, Category.assoc, relativeHorizontalRestriction_snd]
  have hb : y ≫ pre (X ⨯ rev X) j = z ≫ post (ends X) K := by
    unfold y z
    rw [Category.assoc, Category.assoc, pullback.condition]
  have left := congrArg (fun a => a ≫ post (prod.fst (X := X) (Y := rev X)) L) ha
  have right := congrArg (fun a => a ≫ post (prod.snd (X := X) (Y := rev X)) L) ha
  have l := congrArg (fun a => a ≫ post (prod.fst (X := X) (Y := rev X)) K) hb
  have r := congrArg (fun a => a ≫ post (prod.snd (X := X) (Y := rev X)) K) hb
  simp only [Category.assoc, pre_post, post_comp, ends, prod.lift_fst, prod.lift_snd] at left right l r
  obtain ⟨a,hw',hl,hr,hz⟩ := Relative.extend (pre X j) hp w
    (y ≫ post prod.fst L) (y ≫ post prod.snd L) z left right hw
    (by rw [Category.assoc]; exact l) (by rw [Category.assoc]; exact r)
  refine ⟨⟨⟨a, hw', ?_⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, relativeHorizontalRestriction_fst]
    exact hz
  · rw [Category.assoc, relativeHorizontalRestriction_snd]
    change a ≫ post (ends X) L = y
    apply joint
    · rw [Category.assoc, post_comp, ends, prod.lift_fst]
      exact hl
    · rw [Category.assoc, post_comp, ends, prod.lift_snd]
      exact hr

private theorem map_lift {A B D P : SSet.{u}} (u : A ⟶ D) (v : B ⟶ D)
    (a : P ⟶ A) (b : P ⟶ B) (w : a ≫ u = b ≫ v) :
    pullback.lift (SSet.opFunctor.map a) (SSet.opFunctor.map b)
        (by rw [← Functor.map_comp, ← Functor.map_comp,w]) =
      SSet.opFunctor.map (pullback.lift a b w) ≫ pullbackComparison SSet.opFunctor u v := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackComparison_comp_fst,
      ← Functor.map_comp, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, pullbackComparison_comp_snd,
      ← Functor.map_comp, pullback.lift_snd]

/-- Restricting a vertical family of simplices commutes with horizontal
reversal, up to the comparison of the two chosen pullbacks. -/
private def reverseRel {Y : BisimplicialSet.{u}} (f : X ⟶ Y) (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (SSet.opFunctor.map (rel f j)) ≅ CategoryTheory.Arrow.mk (rel (SimplicialObject.opFunctor.map f) j) := by
  let C := SSet.opEquivalence.functor
  let e := asIso (pullbackComparison C (post f K) (pre Y j))
  refine CategoryTheory.Arrow.isoMk (Iso.refl _) e ?_
  rw [Iso.refl_hom, Category.id_comp]
  exact map_lift (post f K) (pre Y j) (pre X j) (post f L) (pre_post f j)

/-- Reedy fibrancy suffices for the matching part. -/
theorem matching (hx : IsReedyFibrant X) : IsReedyFibration (projection X) := by
  apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary _).mpr
  intro n
  rw [fibration_iff, modelCategoryQuillen.fibrations_eq]
  intro K L j hj
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose _ _ j).mpr
  have h : (monomorphisms SSet).rlp (rel (ends X) j) := by
    have ha : anodyneExtensions j := fun _ _ p hp => hp _ hj
    have hr := rlp_monomorphisms_horizontalRestriction_transpose hx ha
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact solve j _ (.inl (fun i hi => hr i hi))
  exact (((monomorphisms SSet).rlp.arrow_mk_iso_iff (reverseRel (ends X) j)).mp
    ((rlp_monomorphisms_op_iff _).mpr h)) _ inferInstance

/-- The two-variable hom family. No completeness assumption. -/
theorem left (hx : IsSegalSpace X) : IsReedyLeftFibration (projection X) := by
  refine ⟨matching hx.1, ?_⟩
  intro n K L j hj
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose _ _ j).mpr
  have h : rightFibrations (rel (ends X) j) := by
    have hi := innerFibration_transposeHorizontalRestriction_of_isSegalSpace hx j
    rintro _ _ _ ⟨i,hi'⟩
    exact solve j _ (.inr ⟨(innerFibration_iff _).mp hi,i,by omega,rfl⟩)
  exact leftAnodyneExtensions_initialVertex n _
    ((leftFibrations.arrow_mk_iso_iff (reverseRel (ends X) j)).mp
      ((rightFibrations_iff_op_leftFibrations _).mp h))

end
end RSTT.TwistedTransfer
