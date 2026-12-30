module

public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter3.SharpSliceSimplicialModel
import HigherToposTheory.Chapter1.EnrichedDiagramFree
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

/-! # From parameterized families to enriched natural isomorphisms -/

@[expose] public section

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.MarkedSSet
noncomputable section
universe u v a b c d

namespace RSTT.Grothendieck.Straightening.NaturalSquares

set_option backward.isDefEq.respectTransparency false

/-- A square of marked families detects the corresponding square of sharp maps. -/
theorem sharp_square {T K : SSet.{u}} {L L' M M' : MarkedSSetOver T}
    (f : L ⟶ L') (g : M ⟶ M') (a : K ⟶ (sharpMapOver L M : SSet.{u}))
    (b : K ⟶ (sharpMapOver L' M' : SSet.{u}))
    (h : (sharpMapOverEquiv K L M a).1 ≫ g.left =
      sharp.obj K ◁ f.left ≫ (sharpMapOverEquiv K L' M' b).1) :
    a ≫ sharpMapOverPostcomp L g = b ≫ sharpMapOverPrecomp f M' := by
  apply (sharpMapOverEquiv K L M').injective
  apply Subtype.ext
  rw [sharpMapOverEquiv_comp_postcomp, sharpMapOverEquiv_precomp]
  exact h

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{b} A] [EnrichedOrdinaryCategory V A]
  {B : Type c} [Category.{d} B] [EnrichedOrdinaryCategory V B]

/-- Invert both comparison components in an enriched naturality square. -/
theorem invert {K : V} {X X' Y Y' : B} (f : X ≅ X') (g : Y ≅ Y')
    (a : K ⟶ (X ⟶[V] Y)) (b : K ⟶ (X' ⟶[V] Y'))
    (h : b ≫ eHomWhiskerLeft V X' g.inv = a ≫ eHomWhiskerRight V f.inv Y) :
    a ≫ eHomWhiskerLeft V X g.hom = b ≫ eHomWhiskerRight V f.hom Y' := by
  have k := congrArg (· ≫ eHomWhiskerRight V f.hom Y ≫ eHomWhiskerLeft V X g.hom) h
  rw [Category.assoc, Category.assoc, eHom_whisker_exchange_assoc,
    ← eHomWhiskerRight_comp_assoc, ← eHomWhiskerLeft_comp] at k
  simpa only [Iso.hom_inv_id, Iso.inv_hom_id, eHomWhiskerRight_id,
    eHomWhiskerLeft_id, Category.comp_id, Category.id_comp] using k.symm

variable (P Q : EnrichedFunctor V A B) (e : ∀ X, P.obj X ≅ Q.obj X)

open EnrichedFunctorCategory

/-- Assemble ordinary components into a pair of inverse unit-graded transformations. -/
def enrichedIso (naturality : ∀ X Y, P.map X Y ≫ eHomWhiskerLeft V (P.obj X) (e Y).hom =
    Q.map X Y ≫ eHomWhiskerRight V (e X).hom (Q.obj Y)) :
    EnrichedFunctorCategory.of P ≅ EnrichedFunctorCategory.of Q where
  hom := homOfComponents (fun X => (ForgetEnrichment.equivInverse V B).map (e X).hom)
    naturality
  inv := homOfComponents (fun X => (ForgetEnrichment.equivInverse V B).map (e X).inv)
    (fun X Y => invert (e X).symm (e Y).symm (Q.map X Y) (P.map X Y) (naturality X Y))
  hom_inv_id := by
    apply EnrichedFunctorCategory.hom_ext
    intro X
    rw [app_comp, app_id, app_homOfComponents, app_homOfComponents, ← Functor.map_comp,
      Iso.hom_inv_id]
    exact (ForgetEnrichment.equivInverse V B).map_id _
  inv_hom_id := by
    apply EnrichedFunctorCategory.hom_ext
    intro X
    rw [app_comp, app_id, app_homOfComponents, app_homOfComponents, ← Functor.map_comp,
      Iso.inv_hom_id]
    exact (ForgetEnrichment.equivInverse V B).map_id _

/-- Ordinary naturality follows by evaluating the enriched square on a point. -/
def underlyingIso (naturality : ∀ X Y, P.map X Y ≫ eHomWhiskerLeft V (P.obj X) (e Y).hom =
    Q.map X Y ≫ eHomWhiskerRight V (e X).hom (Q.obj Y)) :
    enrichedUnderlying P ≅ enrichedUnderlying Q :=
  NatIso.ofComponents e fun {X Y} f => by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight]
    change (eHomEquiv V) ((eHomEquiv V).symm _) ≫ _ = (eHomEquiv V) ((eHomEquiv V).symm _) ≫ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
      naturality X Y]

end RSTT.Grothendieck.Straightening.NaturalSquares
