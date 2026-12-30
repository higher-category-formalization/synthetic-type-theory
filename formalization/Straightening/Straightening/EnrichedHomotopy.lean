module

public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter3.EnrichedTransformationHomotopy
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter1.SingularPointedHomotopyComparison
import all HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import all HigherToposTheory.Chapter5.LocallySmallYoneda

/-! # Homotopy of mixed-size enriched functors via objectwise weak equivalences -/

public section

open CategoryTheory MonoidalCategory HomotopicalAlgebra Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type (u+1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  (T : EnrichedModelTensors SSet.{u} A)
  {I : Type (u+1)} [EnrichedCategory SSet.{u} I]

private abbrev D (A : Type (u+1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :=
  simplicialEnrichmentULift.{u,u+1} (BifibrantObject A)

private abbrev Pt {X Y : BifibrantObject A} (q : X.obj ⟶ Y.obj) :
    (𝟙_ SSet.{u+1}) ⟶ ((show D A from X) ⟶[SSet.{u+1}] (show D A from Y)) :=
  let U := SSet.uliftFunctor.{u+1,u}
  Functor.LaxMonoidal.ε U ≫ U.map (show (𝟙_ SSet.{u}) ⟶ (X.obj ⟶[SSet.{u}] Y.obj) from eHomEquiv SSet.{u} q)

include T in
open SimplicialComponents in
private theorem inv_edge {X Y : BifibrantObject A} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ X.obj)
    (h : (weakEquivalences A).Q.map (f ≫ g) = (weakEquivalences A).Q.map (𝟙 X.obj)) :
    Nonempty (Edge ((eComp SSet.{u+1} (show D A from X) (show D A from Y) (show D A from X)).app
      (op ⦋0⦌) (((Pt (X := X) (Y := Y) f).app _ PUnit.unit), ((Pt (X := Y) (Y := X) g).app _ PUnit.unit)))
      ((eId SSet.{u+1} (show D A from X)).app (op ⦋0⦌) PUnit.unit)) := by
  have hK : ((show D A from X) ⟶[SSet.{u+1}] (show D A from X)).KanComplex :=
    bifibrant_hom_kan.{u,u+1,u,u+1} A T (ULift.up X) (ULift.up X)
  apply path_of_piZero_eq
  let U := SSet.uliftFunctor.{u+1,u}
  change π₀.mk ((U.map (eComp SSet.{u} X.obj Y.obj X.obj)).app _
      ((Functor.LaxMonoidal.μ U _ _).app _
        (ULift.up (pointVertex A f), ULift.up (pointVertex A g)))) =
    π₀.mk (ULift.up ((eId SSet.{u} X.obj).app _ PUnit.unit))
  rw [ulift_μ_app]
  have k := congrArg (liftComponentMap.{u,u+1} (X.obj ⟶[SSet.{u}] X.obj))
    (pointVertex_eq_of_map_eq A T X X (f ≫ g) (𝟙 _) h)
  unfold pointVertex at k
  rw [eHomEquiv_comp, eHomEquiv_id] at k
  exact k

include T in
private theorem weak_invertible {X Y : BifibrantObject A} (f : X.obj ⟶ Y.obj)
    (hf : WeakEquivalence f) :
    IsHomotopyInvertible (x := (show D A from X)) (y := (show D A from Y))
      ((Pt (X := X) (Y := Y) f).app _ PUnit.unit) := by
  let Q := (weakEquivalences A).Q
  have : IsIso (Q.map f) := (weakEquivalence_iff_localization_isIso _).1 hf
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization Q Y.obj X.obj (inv (Q.map f))
  refine ⟨(Pt (X := Y) (Y := X) g).app _ PUnit.unit,
    inv_edge T (X := X) (Y := Y) f g ?_, inv_edge T (X := Y) (Y := X) g f ?_⟩
  · rw [Q.map_comp, hg, IsIso.hom_inv_id, Q.map_id]
  · rw [Q.map_comp, hg, IsIso.inv_hom_id, Q.map_id]

variable (F G : EnrichedFunctor SSet.{u} I (BifibrantObject A))
    (q : ∀ x, (F.obj x).obj ⟶ (G.obj x).obj)
    (hq : ∀ x, WeakEquivalence (q x))
    (hn : ∀ x y, F.map x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x).obj (q y) =
      G.map x y ≫ eHomWhiskerRight SSet.{u} (q x) (G.obj y).obj)

private def raisedNat :
    GradedNatTrans (𝟙_ (Center SSet.{u+1})) (simplicialEnrichmentULiftMap.{u,u+1} I F)
      ((show simplicialEnrichmentULift.{u,u+1} I ⟶ _ from 𝟙 _).comp _
        (simplicialEnrichmentULiftMap.{u,u+1} I G)) where
  app x := Pt (X := F.obj x) (Y := G.obj x) (q x)
  naturality x y := by
    rw [Center.tensorUnit_β]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨k, ⟨f⟩⟩
    let U := SSet.uliftFunctor.{u+1,u}
    let a := F.obj x
    let b := F.obj y
    let c := G.obj x
    let d := G.obj y
    change (U.map (eComp SSet.{u} a.obj b.obj d.obj)).app n
      ((Functor.LaxMonoidal.μ U _ _).app n
        (ULift.up ((F.map x y).app n f), (Pt (X := b) (Y := d) (q y)).app n k)) =
     (U.map (eComp SSet.{u} a.obj c.obj d.obj)).app n
      ((Functor.LaxMonoidal.μ U _ _).app n
        ((Pt (X := a) (Y := c) (q x)).app n k, ULift.up ((G.map x y).app n f)))
    rw [ulift_μ_app, ulift_μ_app]
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app (hn x y) n) f)

include T hq hn in
theorem raised_homotopy :
    AreHomotopic (simplicialNerveFunctor.map (simplicialEnrichmentULiftMap.{u,u+1} I F))
      (simplicialNerveFunctor.map (simplicialEnrichmentULiftMap.{u,u+1} I G)) := by
  have hD : ∀ x y : D A, (x ⟶[SSet.{u+1}] y).KanComplex := fun x y =>
    bifibrant_hom_kan.{u,u+1,u,u+1} A T (ULift.up x) (ULift.up y)
  exact areHomotopic_nerve_of_enrichedTransformation hD _ _ (raisedNat F G q hn)
    (fun x => weak_invertible T (X := F.obj x) (Y := G.obj x) (q x) (hq x))

include T hq hn in
theorem enriched_homotopy :
    AreHomotopic (simplicialNerveMapOfEnrichedFunctor.{u,u+1} I F)
      (simplicialNerveMapOfEnrichedFunctor.{u,u+1} I G) := by
  have h := raised_homotopy T F G q hq hn
  let i := simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} I)
  let j := simplicialNerveEnrichmentULiftIso.{u,u+1}
    (ForgetEnrichment SSet.{u} (BifibrantObject A))
  have r := (h.comp_right j.hom).comp_left i.inv
  rw [simplicialNerveEnrichmentULiftIso_naturality,
    simplicialNerveEnrichmentULiftIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc] at r
  exact r


attribute [local instance] uliftEnrichment

@[expose] def liftObjects : EnrichedFunctor SSet.{u} I (ULift.{u+1} (BifibrantObject A)) where
  obj x := ULift.up (F.obj x)
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

include T hq hn in
theorem lifted_homotopy :
    AreHomotopic (simplicialNerveFunctor.map (simplicialEnrichmentULiftMap.{u,u+1} I (liftObjects F)))
      (simplicialNerveFunctor.map (simplicialEnrichmentULiftMap.{u,u+1} I (liftObjects G))) := by
  let L := simplicialEnrichmentULiftMap.{u,u+1} I (liftObjects F)
  let M := simplicialEnrichmentULiftMap.{u,u+1} I (liftObjects G)
  let α : GradedNatTrans (𝟙_ (Center SSet.{u+1})) L
      ((show simplicialEnrichmentULift.{u,u+1} I ⟶ _ from 𝟙 _).comp _ M) :=
    { app := (raisedNat F G q hn).app
      naturality := (raisedNat F G q hn).naturality }
  exact areHomotopic_nerve_of_enrichedTransformation
    (bifibrant_hom_kan.{u,u+1,u,u+1} A T) L M α
    (fun x => weak_invertible T (X := F.obj x) (Y := G.obj x) (q x) (hq x))

omit [ModelCategory A] in
/-- Applying an enriched functor preserves the full naturality square. -/
theorem enriched_map_natural {B : Type (u+1)} [Category.{u} B]
    [EnrichedOrdinaryCategory SSet.{u} B] (U : EnrichedFunctor SSet.{u} A B)
    {X Y X' Y' : A} {K : SSet.{u}} (f : K ⟶ (X ⟶[SSet.{u}] Y))
    (g : K ⟶ (X' ⟶[SSet.{u}] Y')) (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ eHomWhiskerLeft SSet.{u} X b = g ≫ eHomWhiskerRight SSet.{u} a Y') :
    (f ≫ U.map X Y) ≫ eHomWhiskerLeft SSet.{u} (U.obj X) ((enrichedUnderlying U).map b) =
    (g ≫ U.map X' Y') ≫ eHomWhiskerRight SSet.{u} ((enrichedUnderlying U).map a) (U.obj Y') := by
  rw [Category.assoc, Category.assoc, ← enriched_map_whisker_left, ← enriched_map_whisker_right,
    ← Category.assoc, ← Category.assoc, h]

end RSTT.Grothendieck.Straightening
