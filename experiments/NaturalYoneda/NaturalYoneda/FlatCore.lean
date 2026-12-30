import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Flat parameters via the equivalence core

For a quasicategory the equivalence core is Kan. The universal property
for Kan sources supplies the counit, the factorization operation and its
strict substitution equations. We also keep a map to a base fixed.

This concerns actual simplicial maps. It does not identify a bisimplicial
fibrant replacement with the core.
-/

namespace RSTT.Simplicial.DirectedUniverse.Modal.FlatCore

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (kanComplex_equivalenceCore)

universe u
noncomputable section

variable {K L X Y Z B : SSet.{u}}

abbrev flat (X : SSet.{u}) : SSet.{u} := equivalenceCore X

abbrev counit (X : SSet.{u}) : flat X ⟶ X := (equivalenceCore X).ι

abbrev flatMap (f : X ⟶ Y) : flat X ⟶ flat Y := equivalenceCoreMap f

theorem kan (X : SSet.{u}) [X.Quasicategory] : (flat X).KanComplex :=
  kanComplex_equivalenceCore X

theorem flatMap_id (X : SSet.{u}) : flatMap (𝟙 X) = 𝟙 (flat X) :=
  equivalenceCoreFunctor.map_id X

theorem flatMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    flatMap (f ≫ g) = flatMap f ≫ flatMap g :=
  equivalenceCoreFunctor.map_comp f g

theorem naturality (f : X ⟶ Y) :
    flatMap f ≫ counit Y = counit X ≫ f :=
  equivalenceCoreMap_ι f

theorem hom_ext {f g : K ⟶ flat X} (h : f ≫ counit X = g ≫ counit X) :
    f = g :=
  (cancel_mono (equivalenceCore X).ι).1 h

section Factorization

variable [K.KanComplex]

/-- Interpret a map from a space parameter as a map into the core. -/
def factor (f : K ⟶ X) : K ⟶ flat X :=
  (equivalenceCoreLiftEquiv K X).symm f

@[simp] theorem factor_counit (f : K ⟶ X) : factor f ≫ counit X = f :=
  (equivalenceCoreLiftEquiv K X).apply_symm_apply f

theorem factor_unique (f : K ⟶ X) (g : K ⟶ flat X) (h : g ≫ counit X = f) :
    g = factor f :=
  hom_ext (h.trans (factor_counit f).symm)

theorem existsUnique_factor (f : K ⟶ X) : ∃! g : K ⟶ flat X, g ≫ counit X = f :=
  ⟨factor f, factor_counit f, fun g h => factor_unique f g h⟩

@[simp] theorem factor_forget (g : K ⟶ flat X) : factor (g ≫ counit X) = g :=
  (factor_unique _ g rfl).symm

theorem factor_pre [L.KanComplex] (k : L ⟶ K) (f : K ⟶ X) :
    factor (k ≫ f) = k ≫ factor f := by
  apply hom_ext
  rw [factor_counit, Category.assoc, factor_counit]

theorem factor_post (f : K ⟶ X) (g : X ⟶ Y) :
    factor (f ≫ g) = factor f ≫ flatMap g := by
  apply hom_ext
  rw [factor_counit, Category.assoc, naturality, ← Category.assoc, factor_counit]

/-- Lifts of a parameter along a display correspond to lifts of the
factored parameter along the map of cores. No fibrancy of the display
or of its base is required for this strict comparison. -/
def liftsEquiv (p : X ⟶ B) (s : K ⟶ B) :
    { f : K ⟶ X // f ≫ p = s } ≃
      { g : K ⟶ flat X // g ≫ flatMap p = factor s } where
  toFun f := ⟨factor f.val, by rw [← factor_post, f.property]⟩
  invFun g := ⟨g.val ≫ counit X, by
    rw [Category.assoc, ← naturality, ← Category.assoc, g.property, factor_counit]⟩
  left_inv f := Subtype.ext (factor_counit f.val)
  right_inv g := Subtype.ext (factor_forget g.val)

/-- Reindexing a lift gives the same underlying map into the core. -/
theorem liftsEquiv_pre [L.KanComplex] (k : L ⟶ K) (p : X ⟶ B) (s : K ⟶ B)
    (f : { f : K ⟶ X // f ≫ p = s }) :
    (liftsEquiv p (k ≫ s) ⟨k ≫ f.val, by rw [Category.assoc, f.property]⟩).val =
      k ≫ (liftsEquiv p s f).val :=
  factor_pre k f.val

end Factorization

/-- A Kan parameter is fixed up to a specified simplicial isomorphism. -/
def kanIso (K : SSet.{u}) [K.KanComplex] : flat K ≅ K where
  hom := counit K
  inv := factor (𝟙 K)
  hom_inv_id := by
    apply hom_ext
    rw [Category.assoc, factor_counit, Category.comp_id, Category.id_comp]
  inv_hom_id := factor_counit (𝟙 K)

/-- These two maps agree even before restricting to quasicategories. -/
theorem flatMap_counit (X : SSet.{u}) :
    flatMap (counit X) = counit (flat X) :=
  hom_ext (naturality (counit X))

/-- On quasicategories both counits of the iterated core are isomorphisms. -/
def idempotent (X : SSet.{u}) [X.Quasicategory] : flat (flat X) ≅ flat X :=
  letI := kan X
  kanIso (flat X)

theorem idempotent_hom (X : SSet.{u}) [X.Quasicategory] :
    (idempotent X).hom = counit (flat X) := rfl

def comult (X : SSet.{u}) [X.Quasicategory] : flat X ⟶ flat (flat X) :=
  (idempotent X).inv

theorem comult_counit (X : SSet.{u}) [X.Quasicategory] :
    comult X ≫ counit (flat X) = 𝟙 (flat X) :=
  (idempotent X).inv_hom_id

theorem comult_flatMap_counit (X : SSet.{u}) [X.Quasicategory] :
    comult X ≫ flatMap (counit X) = 𝟙 (flat X) := by
  rw [flatMap_counit, comult_counit]

theorem comult_natural [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    comult X ≫ flatMap (flatMap f) = flatMap f ≫ comult Y := by
  apply hom_ext
  rw [Category.assoc, naturality, ← Category.assoc, comult_counit, Category.id_comp,
    Category.assoc, comult_counit, Category.comp_id]

theorem coassoc (X : SSet.{u}) [X.Quasicategory] [(flat X).Quasicategory] :
    comult X ≫ flatMap (comult X) = comult X ≫ comult (flat X) := by
  apply hom_ext
  rw [Category.assoc, naturality, ← Category.assoc, comult_counit, Category.id_comp,
    Category.assoc, comult_counit, Category.comp_id]

end
end RSTT.Simplicial.DirectedUniverse.Modal.FlatCore
