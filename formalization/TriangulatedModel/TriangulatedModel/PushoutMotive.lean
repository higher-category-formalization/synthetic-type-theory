import TriangulatedModel.PushoutCodes

/-!
# A generic small motive

Parameters classify arbitrary universe-valued families on the
pullback of a given display. Applied to a pushout, the parameter
change preserves the chosen replacement and its constructors.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Motive

variable (T : Over B)

abbrev names := Simplicial.Test.sections T.hom U.{u}

theorem names_fib [Fibration T.hom] : Fibration (names T).hom := by
  have := Universe.fibrant.{u}
  have : Fibration (CartesianMonoidalCategory.fst T.left U.{u}) :=
    Simplicial.Test.product_fibration U _
  exact Products.fibration _ _

def parameters (K : Over B) : (K ⟶ names T) ≃ (pullback K.hom T.hom ⟶ U.{u}) :=
  Simplicial.Test.value T.hom U K

def universal := parameters T (names T) (𝟙 _)

theorem compute {K : Over B} (h : K ⟶ names T) :
    changeBase h T ≫ universal T = parameters T K h := by
  have w := Simplicial.Test.natural T.hom U.{u} h (𝟙 _)
  rw [Category.comp_id] at w
  exact w.symm

theorem represents {K : Over B} (d : pullback K.hom T.hom ⟶ U.{u}) :
    ∃! h : K ⟶ names T, changeBase h T ≫ universal T = d := by
  refine ⟨(parameters T K).symm d,?_,?_⟩
  · dsimp only
    rw [compute,Equiv.apply_symm_apply]
  · intro h e
    rw [compute] at e
    exact (parameters T K).eq_symm_apply.mpr e

abbrev genericMotive := Over.mk (pullback.fst (universal T) Universe.generic)

theorem code : HasCode (genericMotive T).hom :=
  ⟨universal T,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

theorem fib : Fibration (genericMotive T).hom := ((recognized _).mp (code T)).2

theorem classified (K : Over B) (M : Over (pullback K.hom T.hom)) (h : HasCode M.hom) :
    ∃ (a : K ⟶ names T) (b : M.left ⟶ (genericMotive T).left),
      IsPullback b M.hom (genericMotive T).hom (changeBase a T) := by
  obtain ⟨d,y,p⟩ := h
  obtain ⟨a,e,_⟩ := represents T d
  let b := pullback.lift (M.hom ≫ changeBase a T) y
    (by rw [Category.assoc,e];exact p.w.symm)
  refine ⟨a,b,IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (universal T) Universe.generic).flip⟩
  rw [show b ≫ pullback.snd _ _ = y from pullback.lift_snd _ _ _,e]
  exact p

end Motive
end HomotopyPushout
end RSTT.Triangulated
