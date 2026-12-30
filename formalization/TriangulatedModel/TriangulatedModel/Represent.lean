import TriangulatedModel.Mapping
import TriangulatedModel.Sets

/-!
# Testing with actual representables

The right adjoint to tensoring with a represented shape and a vertical
parameter is evaluation. Its uniqueness identifies the full flat
mapping space and the simplicial set occurring in the component tests.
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

open MonoidalCategory

def represent (P : Shape) : Cubes.{u} where
  obj Q := (Functor.const _).obj (ULift.{u} (Q.unop ⟶ P))
  map i := { app := fun _ => ↾fun a => ⟨i.unop ≫ a.down⟩, naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Represent

private theorem apply_eq {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x :=
  ConcreteCategory.congr_hom h x

variable (P : Shape) {X : Cubes.{u}} {K : SSet.{u}}

def sample (f : represent P ⊗ constant.obj K ⟶ X) : K ⟶ X.obj (op P) where
  app d := ↾fun x => (f.app (op P)).app d (ULift.up.{u} (𝟙 P), x)
  naturality := by
    intro d e i
    ext x
    exact apply_eq ((f.app (op P)).naturality i) (ULift.up.{u} (𝟙 P), x)

def realize (f : K ⟶ X.obj (op P)) : represent P ⊗ constant.obj K ⟶ X where
  app Q :=
    { app := fun d => ↾fun x => (X.map x.1.down.op).app d (f.app d x.2)
      naturality := by
        intro d e i
        ext x
        exact (congrArg ((X.map x.1.down.op).app e) (ConcreteCategory.congr_hom (f.naturality i) x.2)).trans
          (ConcreteCategory.congr_hom ((X.map x.1.down.op).naturality i) _) }
  naturality := by
    intro Q R i
    ext d x
    exact apply_eq (NatTrans.congr_app (X.map_comp x.1.down.op i) d) _

def adjunction : parameter (represent.{u} P) ⊣ (evaluation _ _).obj (op P) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K X =>
        { toFun := sample P
          invFun := realize P
          left_inv := by
            intro f
            ext Q d x
            exact (apply_eq (NatTrans.congr_app (f.naturality x.1.down.op) d)
              (ULift.up.{u} (𝟙 P),x.2)).symm
          right_inv := by
            intro f
            ext d x
            exact apply_eq (NatTrans.congr_app (X.map_id (op P)) d) _ }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

def yoneda : mapping (represent.{u} P) ≅ (evaluation _ _).obj (op P) :=
  (parameters _).rightAdjointUniq (adjunction P)

theorem weak {Y : Cubes.{u}} (f : X ⟶ Y) :
    WeakEquivalence ((mapping (represent P)).map f) ↔ WeakEquivalence (f.app (op P)) := by
  let e := yoneda.{u} P
  rw [← weakEquivalence_postcomp_iff _ (e.hom.app Y), e.hom.naturality,
    weakEquivalence_precomp_iff]
  rfl

end Represent

variable {X Y : Cubes.{u}}

theorem separate_maps (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ n, WeakEquivalence ((mapping (represent (Shape.cube n))).map f) := by
  rw [cube_detection]
  exact forall_congr' fun n => (Represent.weak _ _).symm

theorem simplex_maps (R : Resolution X) (n : ℕ) :
    WeakEquivalence ((mapping (represent (Shape.chain ⦋n⦌))).map R.unit) :=
  (Represent.weak _ _).mpr (simplex_stability R n)

end RSTT.Triangulated
