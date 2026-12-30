import TriangulatedModel.ThickLocalUnary

/-! Every function in a represented context is an element of
the interval exponential at that context. The test on its graph
uses application via the interval adjunction. -/

open CategoryTheory Opposite TinyInterval.Derived MonoidalClosed
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
attribute [local instance] kanQuillenModelCategory

variable {P : Object} {X Z : Spaces.{u}}

def functionCode (f : Value (next P)) : represented.{u} P ⟶ shift.obj interval where
  app A :=
    { app := fun _ => ↾fun x => ULift.up (reindex (extend.map x.down) f)
      naturality := by intros; rfl }
  naturality := by
    intro A B i
    ext d x
    apply ULift.ext
    change (extend.map (i.unop ≫ x.down)) ≫ (show next P ⟶ I from f) =
      extend.map i.unop ≫ extend.map x.down ≫ _
    rw [extend.map_comp,Category.assoc]

def readCode (F : represented.{u} P ⟶ shift.obj interval) : Value (next P) :=
  ((F.app (op P)).app (op ⦋0⦌) (ULift.up (𝟙 P))).down

theorem read_write (f : Value (next P)) : readCode (functionCode.{u} f) = f := rfl

theorem write_read (F : represented.{u} P ⟶ shift.obj interval) : functionCode (readCode F) = F := by
  ext A d x
  let g : op P ⟶ A := x.down.op
  let j : op ⦋0⦌ ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  let b := ULift.up.{u} (𝟙 P)
  have v := ConcreteCategory.congr_hom ((F.app (op P)).naturality j) b
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality g) d) b
  exact (congrArg ((shift.obj interval).map g |>.app d) v.symm).trans w.symm

def codes : Value (next P) ≃ (represented.{u} P ⟶ shift.obj interval) :=
  ⟨functionCode,readCode,read_write,write_read⟩

def withArg (a : X ⟶ represented P) (i : X ⟶ interval) : X ⟶ represented (next P) where
  app A :=
    { app := fun d => ↾fun x => ULift.up (tuple (underlying a A d x) (read i A d x))
      naturality := by
        intro d e j
        ext x
        have u : underlying a A e ((X.obj A).map j x) = underlying a A d x :=
          congrArg ULift.down (ConcreteCategory.congr_hom ((a.app A).naturality j) x)
        have v : read i A e ((X.obj A).map j x) = read i A d x :=
          congrArg ULift.down (ConcreteCategory.congr_hom ((i.app A).naturality j) x)
        exact congrArg ULift.up (congrArg₂ tuple u v) }
  naturality := by
    intro A B j
    ext d x
    have u : underlying a B d ((X.map j).app d x) = j.unop ≫ underlying a A d x :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality j) d) x)
    have v : read i B d ((X.map j).app d x) = j.unop ≫ (show A.unop ⟶ I from read i A d x) :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality j) d) x)
    exact congrArg ULift.up (congrArg₂ tuple u v)

def one (X : Spaces.{u}) : X ⟶ interval where
  app _ := { app := fun _ => ↾fun _ => ULift.up (show _ ⟶ I from (⊤ : Value _)), naturality := by intros; rfl }
  naturality := by intros; rfl

def apply (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) : X ⟶ interval := lift a i ≫ Power.uncurry F

def witness (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) := (estimate (readCode F)).inclusion (withArg a i)

theorem witness_iff (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) (A : Objectᵒᵖ) (d : SimplexCategoryᵒᵖ) (x : (X.obj A).obj d) :
    (estimate (readCode F)).holds (underlying (withArg a i) A d x) ↔
      read (apply F a (one X)) A d x ⊓ read i A d x ≤ read (apply F a i) A d x ∧
      read (apply F a i) A d x ≤ read (apply F a (one X)) A d x := by
  rw [← write_read F,read_write]
  rfl

theorem local_application (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) (h : ComparisonLocal Z) :
    WeakEquivalence ((pre (witness F a i)).app Z) :=
  local_unary _ _ h

end
end RSTT.IntervalSite
