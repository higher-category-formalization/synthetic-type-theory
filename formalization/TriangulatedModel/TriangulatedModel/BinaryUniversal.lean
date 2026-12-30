import TriangulatedModel.BinaryRule
import TriangulatedModel.PresentedArrow
import TriangulatedModel.FiberMap

/-! # Small binary coproducts over two universe names -/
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
variable {Γ Δ : Cubes.{u+1}}

namespace Binary
open Section

namespace Universal
open Context


abbrev base := Universe.U.{u} ⨯ Universe.U.{u}
abbrev fst : base.{u} ⟶ Universe.U.{u} := prod.fst
abbrev snd : base.{u} ⟶ Universe.U.{u} := prod.snd
abbrev X := Over.mk (pullback.fst fst.{u} Universe.generic)
abbrev Y := Over.mk (pullback.fst snd.{u} Universe.generic)

theorem x_code : HasCode X.{u}.hom :=
  ⟨fst,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩
theorem y_code : HasCode Y.{u}.hom :=
  ⟨snd,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

instance x_fib : Fibration X.{u}.hom := Maps.first_fib _
instance y_fib : Fibration Y.{u}.hom := Maps.first_fib _

abbrev Q := Binary.replace X.{u} Y x_code y_code
abbrev Z := Q.{u}.q
abbrev target := FiberMap.family Z.{u} (𝟙 _)

theorem bounded : target.{u}.d.Bounded :=
  ((recognized _).mp (Binary.small X Y x_code y_code)).1

abbrev L := Rule.L X.{u} Y Q
abbrev R := Rule.R X.{u} Y Q
abbrev M := Rule.motives X.{u} Y Q
abbrev E := Rule.predicate X.{u} Y Q
abbrev type := Rule.type X.{u} Y Q
abbrev term := Rule.term X.{u} Y Q

def presentX : Presents (decode (code fst.{u})) X :=
  ⟨pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

def presentY : Presents (decode (code snd.{u})) Y :=
  ⟨pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

def presentZ : Presents target.{u} Z :=
  ⟨𝟙 _,show IsPullback (𝟙 _) Z.hom Z.hom (𝟙 _) from IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩⟩

def left : (Context.arrow (decode (code fst.{u})) target).Value :=
  presentX.term presentZ (Binary.inl X Y Q)
def right : (Context.arrow (decode (code snd.{u})) target).Value :=
  presentY.term presentZ (Binary.inr X Y Q)

theorem left_beta :
    presentX.{u}.toTotal.hom ≫ ((decode (code fst)).body _ left).val = (Binary.inl X Y Q).left :=
  (Presents.term_beta _ _ _).trans (Category.comp_id _)

theorem right_beta :
    presentY.{u}.toTotal.hom ≫ ((decode (code snd)).body _ right).val = (Binary.inr X Y Q).left :=
  (Presents.term_beta _ _ _).trans (Category.comp_id _)

variable (a b : (universeType Γ).Value)
abbrev name : Γ ⟶ base.{u} := prod.lift a.val b.val
abbrev family := FiberMap.family Z (name a b)
abbrev sum := (family a b).classify bounded

theorem name_change (k : Δ ⟶ Γ) :
    name (Context.change a k) (Context.change b k) = k ≫ name a b :=
  (Limits.prod.comp_lift _ _ _).symm

theorem sum_change (k : Δ ⟶ Γ) :
    sum (Context.change a k) (Context.change b k) = Context.change (sum a b) k :=
  Subtype.ext ((congrArg (· ≫ target.d.name bounded) (name_change a b k)).trans
    (Category.assoc _ _ _))

end Universal
end Binary
end HomotopyPushout
end RSTT.Triangulated
