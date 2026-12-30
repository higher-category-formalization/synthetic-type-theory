import TriangulatedModel.BinaryArrows
import TriangulatedModel.SplitAp

/-! # Applying the two ordinary functions evaluates the projected injections -/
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


theorem app_presented {C : Cubes.{u+1}} {D E : Context.Family C} {S T : Over C}
    (s : Presents D S) (t : Presents E T) (f : S ⟶ T) (k : Γ ⟶ C)
    (m : Γ ⟶ D.d.V) (n : Γ ⟶ E.d.V)
    (hm : m = k ≫ D.name) (hn : n = k ≫ E.name)
    (x : (Context.Family.mk D.d m).Value)
    (g : (Context.arrow (Context.Family.mk D.d m) (Context.Family.mk E.d n)).Value)
    (hg : g.val = k ≫ (s.term t f).val)
    (a : Γ ⟶ S.left) (ha : a ≫ S.hom = k) (hx : a ≫ s.coord = x.val) :
    ((Context.Family.mk D.d m).app _ g x).val = a ≫ f.left ≫ t.coord := by
  subst m;subst n
  have w : (D.pull k).graph x ≫ D.lift k = a ≫ s.toTotal.hom := by
    apply D.square.hom_ext
    · rw [Category.assoc,D.lift_coord,Category.assoc,s.value,hx]
      exact (D.pull k).graph_coord x
    · rw [Category.assoc,D.lift_projection,Category.assoc,s.projection,ha]
      exact (D.pull k).graph_projection_assoc x _
  have e : g = FunctionPath.replace D E (s.term t f) k := Subtype.ext hg
  change (D.pull k).graph x ≫ ((D.pull k).body ((E.pull k).pull (D.pull k).projection) g).val = _
  rw [e,FunctionPath.body_change,← Category.assoc,w,Category.assoc,Presents.term_beta]

variable (a b : (universeType Γ).Value)

def leftInput (u : (decode a).Value) : Γ ⟶ X.left :=
  pullback.lift (name a b) u.val ((Limits.prod.lift_fst a.val b.val).trans u.2.symm)

theorem left_eval (u : (decode a).Value) :
    ((decode a).app _ (leftArrow a b) u).val =
      pullback.lift (𝟙 Γ) (leftInput a b u)
        ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm) ≫
        Binary.eval (Over.homMk (leftTerm a b).val (leftTerm a b).2 :
          Over.mk (name a b) ⟶ maps X Z) ≫ tag := by
  rw [read_left,Category.assoc]
  refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
  exact app_presented presentX presentOut (Binary.inl X Y Q) (name a b) a.val
    (name a b ≫ outName) (Limits.prod.lift_fst a.val b.val).symm rfl u (leftArrow a b) rfl
    (leftInput a b u) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

def rightInput (u : (decode b).Value) : Γ ⟶ Y.left :=
  pullback.lift (name a b) u.val ((Limits.prod.lift_snd a.val b.val).trans u.2.symm)

theorem right_eval (u : (decode b).Value) :
    ((decode b).app _ (rightArrow a b) u).val =
      pullback.lift (𝟙 Γ) (rightInput a b u)
        ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm) ≫
        Binary.eval (Over.homMk (rightTerm a b).val (read_code a b) :
          Over.mk (name a b) ⟶ maps Y Z) ≫ tag := by
  rw [read_right,Category.assoc]
  refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
  exact app_presented presentY presentOut (Binary.inr X Y Q) (name a b) b.val
    (name a b ≫ outName) (Limits.prod.lift_snd a.val b.val).symm rfl u (rightArrow a b) rfl
    (rightInput a b u) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Universal
end Binary
end HomotopyPushout
end RSTT.Triangulated
