import TriangulatedModel.BinaryVary
import TriangulatedModel.PushoutMotive
import TriangulatedModel.Pairs

/-! # The two constructor variables and the motive -/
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
variable {B : Cubes.{u+1}}

namespace Binary
open Section

namespace Rule
open Substitution
open VariableGlue (liftBase)
variable (X Y : Over B) (Q : Replacement (raw X Y))
  [Fibration X.hom] [Fibration Y.hom]


def mapsType (X Z : Over B) [Fibration X.hom] [Fibration Z.hom] : Context.Family B :=
  ⟨⟨_,_,(maps X Z).hom,by
    have : Fibration (pullback.snd Z.hom X.hom) :=
      (fibration_iff _).mpr ((fibrations _).of_isPullback
        (IsPullback.of_hasPullback _ _) (mem_fibrations Z.hom))
    exact Products.fibration X.hom (pullback.snd Z.hom X.hom)⟩,𝟙 _⟩

abbrev L := mapsType X Q.q
abbrev R := (mapsType Y Q.q).pull (L X Y Q).projection

def motives : Context.Family (R X Y Q).total :=
  ⟨⟨_,_,(Motive.names Q.q).hom, Motive.names_fib Q.q⟩,
    (R X Y Q).projection ≫ (L X Y Q).projection⟩

abbrev base : Over B :=
  Over.mk ((motives X Y Q).projection ≫ (R X Y Q).projection ≫ (L X Y Q).projection)

def leftVar : base X Y Q ⟶ maps X Q.q :=
  Over.homMk ((motives X Y Q).projection ≫ (R X Y Q).projection ≫ (L X Y Q).coord)
    (by
      have h : (L X Y Q).coord ≫ (maps X Q.q).hom = (L X Y Q).projection :=
        (L X Y Q).square.w.trans (Category.comp_id _)
      rw [Category.assoc,Category.assoc,h];rfl)

def rightVar : base X Y Q ⟶ maps Y Q.q :=
  Over.homMk ((motives X Y Q).projection ≫ (R X Y Q).coord)
    (by
      have h : (R X Y Q).coord ≫ (maps Y Q.q).hom =
          (R X Y Q).projection ≫ (L X Y Q).projection :=
        (R X Y Q).square.w.trans (congrArg ((R X Y Q).projection ≫ ·)
          (Category.comp_id _))
      rw [Category.assoc,h];rfl)

def motiveVar : base X Y Q ⟶ Motive.names Q.q :=
  Over.homMk (motives X Y Q).coord (motives X Y Q).square.w

def lTerm : (L X Y Q).Value :=
  ⟨(quoted (inl X Y Q) (Over.mk (𝟙 B))).left,Over.w _⟩
abbrev withL := (L X Y Q).graph (lTerm X Y Q)

def rTerm : ((R X Y Q).pull (withL X Y Q)).Value :=
  ⟨(quoted (inr X Y Q) (Over.mk (𝟙 B))).left,(Over.w _).trans (by
    change 𝟙 B = (L X Y Q).graph _ ≫ (L X Y Q).projection ≫ 𝟙 B
    rw [Context.Family.graph_projection_assoc])⟩

abbrev enter := (R X Y Q).pair (withL X Y Q) (rTerm X Y Q)
abbrev args := (motives X Y Q).pull (enter X Y Q)
abbrev choice : Over (base X Y Q).left := Over.mk ((motives X Y Q).lift (enter X Y Q))

theorem enter_base :
    enter X Y Q ≫ (R X Y Q).projection ≫ (L X Y Q).projection = 𝟙 B := by
  rw [enter,Context.Family.pair_projection_assoc]
  exact Context.Family.graph_projection _ _

end Rule
end Binary
end HomotopyPushout
end RSTT.Triangulated
