import TriangulatedModel.TruncationUniversal

/-! # The projected unit evaluated in the decoded truncation -/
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


namespace Truncation
open Universe

open HomotopyPushout HomotopyPushout.Section Universe.Split
namespace Universal
open Context
variable {Γ Δ : Cubes.{u+1}}

open Substitution
variable (a : (universeType Γ).Value)

abbrev K := Over.mk a.val
abbrev image := arg (K a) Z
abbrev inclusion := Substitution.arrow (K a) (Rule.unit X)
instance : Epi (inclusion a).left := Rule.cover X (K a) _
instance : Mono (image a).hom := (IsPullback.of_hasPullback a.val Z.hom).flip.mono_snd_of_mono

def present : Presents (decode (trunc a)) (image a) :=
  ⟨second (K a) Z ≫ tag,
    (IsPullback.of_hasPullback a.val Z.hom).flip.paste_horiz (target.d.names bounded)⟩

def result : ((decode (trunc a)).pull (decode a).projection).Value :=
  ⟨(decode a).coord ≫ inc Universe.generic ≫ tag,by
    change _ ≫ Universe.generic = (decode a).projection ≫ a.val ≫ outName
    rw [Category.assoc,Category.assoc]
    have e : tag ≫ Universe.generic = Z.hom ≫ outName := (target.d.names bounded).w
    rw [e,← Category.assoc (inc _)]
    have q : inc Universe.generic ≫ Z.hom = Universe.generic := inc_inclusion _
    rw [q,← Category.assoc]
    exact congrArg (· ≫ outName) (decode a).square.w⟩

def unit : (Context.arrow (decode a) (decode (trunc a))).Value := (decode a).lam _ (result a)

theorem compute : ((decode a).body _ (unit a)).val = (inclusion a).left ≫ (present a).coord := by
  rw [unit,Context.Family.beta]
  change (decode a).coord ≫ inc Universe.generic ≫ tag =
    sub (K a) (Rule.unit X) ≫ second (K a) Z ≫ tag
  rw [← Category.assoc (sub _ _),act_second,Category.assoc]
  rfl

theorem projected :
    Binary.eval (Over.homMk (mapTerm a).val (mapTerm a).2 : K a ⟶ maps X Z) =
      (decode a).coord ≫ inc Universe.generic := by
  let k : K a ⟶ Over.mk (𝟙 Universe.U.{u}) := Over.homMk a.val (Category.comp_id _)
  have e : (Over.homMk (mapTerm a).val (mapTerm a).2 : K a ⟶ maps X Z) =
      k ≫ Binary.quoted (Rule.unit X) (Over.mk (𝟙 _)) :=
    Over.OverMorphism.ext (map_beta a)
  rw [e]
  exact (congrArg Binary.eval (Binary.quoted_change (Rule.unit X) k)).trans
    (Binary.eval_quoted (Rule.unit X) (K a))

theorem eval_unit (x : (decode a).Value) :
    ((decode a).app _ (unit a) x).val =
      (decode a).graph x ≫ Binary.eval (Over.homMk (mapTerm a).val (mapTerm a).2 :
        K a ⟶ maps X Z) ≫ tag := by
  rw [unit,Context.Family.app_beta,projected,Category.assoc]
  rfl

theorem apply_unit (x : (decode a).Value) :
    ((decode a).app _ (unit a) x).val = x.val ≫ inc Universe.generic ≫ tag := by
  rw [unit,Context.Family.app_beta]
  exact (decode a).graph_coord_assoc _ _

theorem unit_change (k : Δ ⟶ Γ) :
    (unit (Context.change a k)).val = k ≫ (unit a).val := by
  refine Eq.trans ?_ (congrArg Subtype.val
    ((decode a).lam_pull _ (result a) k))
  refine Locked.lam_of_variables (decode a).d (decode (trunc a)).d
    (Context.change a k).val (k ≫ a.val) _ _
    (result (Context.change a k)) (substitute (result a) ((decode a).lift k)) rfl ?_
  intro W x y _ e
  change x ≫ (decode (Context.change a k)).coord ≫ inc _ ≫ tag =
    y ≫ (decode a).lift k ≫ (decode a).coord ≫ inc _ ≫ tag
  rw [Context.Family.lift_coord_assoc,← Category.assoc,← Category.assoc y]
  exact congrArg (· ≫ inc _ ≫ tag) e

end Universal
end Truncation
end RSTT.Triangulated
