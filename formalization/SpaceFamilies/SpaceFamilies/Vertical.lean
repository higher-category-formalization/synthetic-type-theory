import SpaceFamilies.Witness
import VerticalSlice.Parameter

/-! The witness projection on the native HCFP vertical mapping space.
The first comparison allows a weight varying in both directions. -/

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.Simplicial.SpaceFamilies
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension DirectedUniverse Split.Parameter

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open MonoidalCategory HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
open Split.VerticalSlice

namespace Power
variable {A B : Double.{u}} {Z : BisimplicialSet.{u}}

def lower (A : Double.{u}) : Hom (dataOf (obj A)) A :=
  extract (𝟙 (obj A))

def raise (A : Double.{u}) : Hom A (dataOf (obj A)) :=
  raw (Functor.currying.counitIso.inv.app (diagram A))

def turn (A : Double.{u}) (Z : BisimplicialSet.{u}) :
    Hom (dataOf (obj A ⊗ Z)) (prod (dataOf Z) A) where
  app z := (z.2,z.1)
  nat i j z := Prod.ext rfl ((lower A).nat i j z.1)

def unturn (A : Double.{u}) (Z : BisimplicialSet.{u}) :
    Hom (prod (dataOf Z) A) (dataOf (obj A ⊗ Z)) where
  app z := (z.2,z.1)
  nat i j z := Prod.ext ((raise A).nat i j z.2) rfl

def ev (A B : Double.{u}) : obj A ⊗ obj (Double.power A B) ⟶ obj B :=
  express ((uncurry (Hom.id (Double.power A B))).comp (turn A _))

def transpose (f : obj A ⊗ Z ⟶ obj B) : Z ⟶ obj (Double.power A B) :=
  express (curry ((extract f).comp (unturn A Z)))

theorem compute (f : Z ⟶ obj (Double.power A B)) :
    obj A ◁ f ≫ ev A B = express ((uncurry (extract f)).comp (turn A Z)) := by
  ext i j z; rfl

theorem eta (f : Z ⟶ obj (Double.power A B)) :
    transpose (obj A ◁ f ≫ ev A B) = f := by
  rw [compute]
  change express (curry (uncurry (extract f))) = f
  rw [curry_uncurry,full]

theorem beta (f : obj A ⊗ Z ⟶ obj B) :
    obj A ◁ transpose f ≫ ev A B = f := by
  rw [compute]
  change express ((uncurry (curry ((extract f).comp (unturn A Z)))).comp (turn A Z)) = f
  rw [uncurry_curry]
  exact full f

def comparison (A B : Double.{u}) :
    obj (Double.power A B) ≅ (ihom (obj A)).obj (obj B) where
  hom := MonoidalClosed.curry (ev A B)
  inv := transpose (MonoidalClosed.uncurry (𝟙 _))
  hom_inv_id := by
    have inj : Function.Injective (fun f : obj (Double.power A B) ⟶
        obj (Double.power A B) => (obj A ◁ f ≫ ev A B)) :=
      Function.LeftInverse.injective (g := transpose) (fun f => eta f)
    apply inj
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, beta,
      ← MonoidalClosed.uncurry_natural_left, Category.comp_id, MonoidalClosed.uncurry_curry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,beta]

end Power

local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

theorem vertical_trivial {Y Z : BisimplicialSet.{u}} {p : Y ⟶ Z}
    (hp : IsReedyTrivialFibration p) :
    trivialFibrations SSet (p.app (op ⦋0⦌)) := by
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
  intro A B i hi
  refine ⟨fun {a b} sq => ?_⟩
  have : HasLiftingProperty (ReedySliceRestriction.parameterMap i) p :=
    (isReedyTrivialFibration_iff_rlp_monomorphisms _).mp hp _
      (ReedySliceRestriction.mono_parameterMap i)
  have t : CommSq ((verticalParameterHomEquiv _ _).symm a)
      (ReedySliceRestriction.parameterMap i) p ((verticalParameterHomEquiv _ _).symm b) := by
    constructor
    apply (verticalParameterHomEquiv A Z).injective
    rw [in_base,Equiv.apply_symm_apply,← show verticalMap i =
      ReedySliceRestriction.parameterMap i from rfl, in_param,Equiv.apply_symm_apply,sq.w]
  refine ⟨⟨⟨verticalParameterHomEquiv _ _ t.lift, ?_, ?_⟩⟩⟩
  · rw [← in_param]
    exact (congrArg (verticalParameterHomEquiv A Y) t.fac_left).trans (Equiv.apply_symm_apply _ _)
  · rw [← in_base, t.fac_right,Equiv.apply_symm_apply]

/-- The mapping space is the same object used for the Yoneda comparison. -/
abbrev mapping (X : Double.{u+1}) := verticalMappingObject (obj X) (obj Spaces.{u})

variable {X : Double.{u+1}} (h : IsReedyFibrant (obj X))

abbrev W := (obj (witness h).total).obj (op ⦋0⦌)

def forgetWitness : W h ⟶ mapping X :=
  (map (witness h).projection).app (op ⦋0⦌) ≫ (Power.comparison X Spaces).hom.app (op ⦋0⦌)

theorem classifier_trivial : trivialFibrations SSet (forgetWitness h) :=
  (trivialFibrations _).comp_mem _ _ (vertical_trivial (witness_trivial h))
    ((trivialFibrations _).of_isIso _)

theorem relative {L K : SSet.{u+1}} (i : L ⟶ K) [Mono i] (s : L ⟶ W h)
    (a : K ⟶ mapping X) (e : s ≫ forgetWitness h = i ≫ a) :
    ∃ t : K ⟶ W h, i ≫ t = s ∧ t ≫ forgetWitness h = a := by
  have t := classifier_trivial h
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq] at t
  have : HasLiftingProperty i (forgetWitness h) := t i inferInstance
  have sq : CommSq s i (forgetWitness h) a := ⟨e⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩


end
end RSTT.Simplicial.SpaceFamilies
