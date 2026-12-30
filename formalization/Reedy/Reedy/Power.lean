import Reedy.Diagram
import Diagrams.Extension
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor

/-! The exponential by a small horizontal weight. K is allowed to be
small even when all the parameter and family levels live in Type u. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u

open RSTT.Simplicial.Families MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K L : Space.{0}} {E P : Double.{u}} {Z : BisimplicialSet.{u}}

def space (K : Space.{0}) : SSet.{u} where
  obj m := ULift.{u} (K.level m.unop.len)
  map a := TypeCat.ofHom fun z => ⟨K.pull (read a.unop) z.down⟩
  map_id _ := by ext z; exact (K.id z.down)
  map_comp a b := by ext z; exact (K.comp (read a.unop) (read b.unop) z.down).symm

def weight (i : Map K L) : space.{u} K ⟶ space.{u} L where
  app _ := TypeCat.ofHom fun z => ⟨i.app z.down⟩
  naturality _ _ f := by ext z; exact congrArg ULift.up (i.nat (read f.unop) z.down)

abbrev H (K : Space.{0}) := verticallyDiscrete.obj (space.{u} K)
abbrev dataOf (Z : BisimplicialSet.{u}) := forget (Functor.uncurry.obj Z)

def express (f : Hom (dataOf Z) E) : Z ⟶ obj E :=
  Functor.currying.unitIso.hom.app Z ≫ Functor.curry.map (out f)

def extract (f : Z ⟶ obj E) : Hom (dataOf Z) E :=
  raw (Functor.uncurry.map f ≫ Functor.currying.counitIso.hom.app (diagram E))

theorem full (f : Z ⟶ obj E) : express (extract f) = f := by
  ext i j z; rfl

def swap (K : Space.{0}) (Z : BisimplicialSet.{u}) :
    Hom (dataOf (H K ⊗ Z)) (prod (dataOf Z) (horiz K)) where
  app z := (z.2,z.1.down)
  nat _ _ _ := rfl

def unswap (K : Space.{0}) (Z : BisimplicialSet.{u}) :
    Hom (prod (dataOf Z) (horiz K)) (dataOf (H K ⊗ Z)) where
  app z := (⟨z.2⟩,z.1)
  nat _ _ _ := rfl

abbrev Pow (K : Space.{0}) (E : Double.{u}) := Double.power (horiz K) E

def evaluate (K : Space.{0}) (E : Double.{u}) :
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

def expIso (K : Space.{0}) (E : Double.{u}) :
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

theorem exp_post (K : Space.{0}) (p : Hom E P) :
    map (postAt (horiz K) p) ≫ (expIso K P).hom =
      (expIso K E).hom ≫ (ihom (H K)).map (map p) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left]
  simp only [expIso, MonoidalClosed.uncurry_curry]
  ext i j z; rfl

theorem exp_pre (i : Map K L) (E : Double.{u}) :
    map (restrict (horizontal i) E) ≫ (expIso K E).hom =
      (expIso L E).hom ≫ (MonoidalClosed.pre (verticallyDiscrete.map (weight i))).app (obj E) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
  simp only [expIso, MonoidalClosed.uncurry_curry]
  ext i j z; rfl

end
end RSTT.Simplicial.Transfer.Reedy
