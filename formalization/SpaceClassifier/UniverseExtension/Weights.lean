import UniverseExtension.Classifier
import ReedyModel.General

/-!
Leibniz powers by arbitrary small bisimplicial weights.
This adapts the presentation change of Reedy.Power and Reedy.Display to
weights varying in both directions. Only the comparison with HCFP raises
the weight. The displayed section object retains the original small weight.
-/
open CategoryTheory Limits MonoidalCategory
open HigherToposTheory LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.UniverseExtension.Weights
open Transfer Transfer.Double Transfer.Reedy Families Families.Extension
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K L : Double.{0}} {E P : Double.{u}} {Z : BisimplicialSet.{u}}

abbrev H (K : Double.{0}) := obj (raise.{u} K)

def swap (K : Double.{0}) (Z : BisimplicialSet.{u}) :
    Hom (dataOf (H K ⊗ Z)) (prod (dataOf Z) K) where
  app z := (z.2,z.1.down)
  nat a b z := Prod.ext rfl (K.comp a (.id _) (.id _) b z.1.down)

def unswap (K : Double.{0}) (Z : BisimplicialSet.{u}) :
    Hom (prod (dataOf Z) K) (dataOf (H K ⊗ Z)) where
  app z := (⟨z.2⟩,z.1)
  nat a b z := Prod.ext (congrArg ULift.up (K.comp a (.id _) (.id _) b z.2).symm) rfl

abbrev Pow (K : Double.{0}) (E : Double.{u}) := Double.power K E

def evaluate (K : Double.{0}) (E : Double.{u}) :
    H K ⊗ obj (Pow K E) ⟶ obj E :=
  express ((uncurry (Hom.id (Pow K E))).comp (swap K (obj (Pow K E))))

def transposeMap (f : H K ⊗ Z ⟶ obj E) : Z ⟶ obj (Pow K E) :=
  express (curry ((extract f).comp (unswap K Z)))

theorem evaluation (f : Z ⟶ obj (Pow K E)) :
    H K ◁ f ≫ evaluate K E =
      express ((uncurry (extract f)).comp (swap K Z)) := by
  ext i j z; rfl

theorem transpose_evaluation (f : Z ⟶ obj (Pow K E)) :
    transposeMap (H K ◁ f ≫ evaluate K E) = f := by
  rw [evaluation]
  change express (curry (uncurry (extract f))) = f
  rw [curry_uncurry, full]

theorem evaluation_transpose (f : H K ⊗ Z ⟶ obj E) :
    H K ◁ transposeMap f ≫ evaluate K E = f := by
  rw [evaluation]
  change express ((uncurry (curry ((extract f).comp (unswap K Z)))).comp (swap K Z)) = f
  rw [uncurry_curry]
  exact full f

def expIso (K : Double.{0}) (E : Double.{u}) :
    obj (Pow K E) ≅ (ihom (H K)).obj (obj E) where
  hom := MonoidalClosed.curry (evaluate K E)
  inv := transposeMap (MonoidalClosed.uncurry (𝟙 _))
  hom_inv_id := by
    have inj : Function.Injective (fun f : obj (Pow K E) ⟶ obj (Pow K E) =>
        (H K ◁ f ≫ evaluate K E)) :=
      Function.LeftInverse.injective (g := transposeMap) (fun f => transpose_evaluation f)
    apply inj
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluation_transpose,
      ← MonoidalClosed.uncurry_natural_left, Category.comp_id, MonoidalClosed.uncurry_curry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, evaluation_transpose]

theorem exp_post (K : Double.{0}) (p : Hom E P) :
    map (postAt K p) ≫ (expIso K P).hom =
      (expIso K E).hom ≫ (ihom (H K)).map (map p) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left]
  simp only [expIso, MonoidalClosed.uncurry_curry]
  ext i j z; rfl

theorem exp_pre (i : Hom K L) (E : Double.{u}) :
    map (restrict i E) ≫ (expIso K E).hom =
      (expIso L E).hom ≫ (MonoidalClosed.pre (map (grow i))).app (obj E) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
  simp only [expIso, MonoidalClosed.uncurry_curry]
  ext i j z; rfl

def corner (i : Hom K L) (p : Hom E P) :
    MonoidalClosed.internalHom.PullbackObjObj (map (grow i)) (map p) where
  pt := obj (Parameters i p)
  fst := map (Sec.var (postAt K p) (restrict i P)).map ≫ (expIso K E).hom
  snd := map (Sec.drop (postAt K p) (restrict i P)) ≫ (expIso L P).hom
  isPullback := (context (postAt K p) (restrict i P)).of_iso
    (CategoryTheory.Iso.refl _) (expIso K E) (expIso L P) (expIso K P)
    (by rw [CategoryTheory.Iso.refl_hom, Category.id_comp])
    (by rw [CategoryTheory.Iso.refl_hom, Category.id_comp]) (exp_post K p) (exp_pre i P)
  π := (expIso L E).inv ≫ map (Extension.display i p)
  π_fst := by
    rw [Category.assoc, ← Category.assoc (map _)]
    change (expIso L E).inv ≫ map (restrict i E) ≫ (expIso K E).hom = _
    rw [exp_pre, CategoryTheory.Iso.inv_hom_id_assoc]
    rfl
  π_snd := by
    rw [Category.assoc, ← Category.assoc (map _)]
    change (expIso L E).inv ≫ map (postAt L p) ≫ (expIso L P).hom = _
    rw [exp_post, CategoryTheory.Iso.inv_hom_id_assoc]
    rfl

def displayIso (i : Hom K L) (p : Hom E P) :
    CategoryTheory.Arrow.mk (map (Extension.display i p)) ≅
      CategoryTheory.Arrow.mk (corner i p).π :=
  CategoryTheory.Arrow.isoMk (expIso L E) (CategoryTheory.Iso.refl _) (by
    change (expIso L E).hom ≫ (expIso L E).inv ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Iso.hom_inv_id_assoc, Category.comp_id]; rfl)


theorem fib (i : Hom K L) [Mono (map (grow.{u} i))] {p : Hom E P}
    (hp : IsReedyFibration (map p)) :
    IsReedyFibration (map (Extension.display i p)) := by
  have h := leibniz_fibration (map (grow i)) hp (corner i p)
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp] at h ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (displayIso i p)).mpr h

theorem triv (i : Hom K L) [Mono (map (grow.{u} i))] {p : Hom E P}
    (hi : ∀ d, simplicialGeometricWeakEquivalences ((map (grow.{u} i)).app d))
    (hp : IsReedyFibration (map p)) :
    IsReedyTrivialFibration (map (Extension.display i p)) := by
  have h := leibniz_trivial_weight (map (grow i)) hi hp (corner i p)
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at h ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (displayIso i p)).mpr h

end
end RSTT.Simplicial.UniverseExtension.Weights
