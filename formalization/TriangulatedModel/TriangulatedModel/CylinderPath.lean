import TriangulatedModel.SmallDoubleCylinder

/-!
# Gluing in the vertical identity type

Curry the actual cylinder map into the cotensor used by the
identity display. Compute its two endpoints and its projection.
The resulting proof survives any injective replacement.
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
variable {B : Cubes.{u}} {A X Y Z : Over B}


open MonoidalCategory MonoidalClosed Identity
variable {U E : Cubes.{u}} (p : E ⟶ B) (c : weight ⊗ U ⟶ E)

theorem at_end (b : Bool) :
    curry c ≫ evalAt b E = (endPoint b U ≫ c) ≫ Identity.singleton E := by
  have h (f : U ⟶ E) :
      f ≫ Identity.singleton E = curry ((λ_ U).hom ≫ f) := by
    rw [CartesianMonoidalCategory.leftUnitor_hom, Identity.singleton, still,
      ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]
    rfl
  rw [h,endPoint,Category.assoc,Iso.hom_inv_id_assoc]
  exact curry_pre_app (constant.map (Identity.vertex b)) c

theorem at_boundary :
    curry c ≫ (pre (constant.map endInclusion)).app E =
      endpoints (endPoint false U ≫ c) (endPoint true U ≫ c) := by
  apply endpoints_ext
  intro b
  rw [Category.assoc,← evalAt_eq,at_end,endpoints_pre]
  cases b <;> rfl

theorem curve_eq (u v : U ⟶ E) (e : u ≫ p = v ≫ p)
    (l : endPoint false U ≫ c = u) (r : endPoint true U ≫ c = v)
    (w : c ≫ p = CartesianMonoidalCategory.snd _ _ ≫ u ≫ p) :
    curry c ≫ (boundary p).π = data p u v e := by
  apply (boundary p).isPullback.hom_ext
  · rw [Category.assoc,π_pre,at_boundary,l,r]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc,π_post]
    have q : curry c ≫ (exp pathWeight).map p = (u ≫ p) ≫ still pathWeight B := by
      change curry c ≫ (ihom weight).map p = _
      rw [← curry_natural_right,w,still,← curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd]
    exact q.trans (pullback.lift_snd _ _ _).symm

/-- A map from the cylinder to a displayed pushout candidate.
Its path may vary freely. Equivalence of restriction is proved
separately at the chosen replacement. -/
structure CylinderCone (P : Over B) where
  q : Over B
  i : P ⟶ q
  fib : Fibration q.hom

attribute [instance] CylinderCone.fib

abbrev CylinderCone.ofReplacement {P : Over B} (R : Replacement P) : CylinderCone P :=
  ⟨R.q,R.i,R.fib⟩

instance {P : Over B} : Coe (Replacement P) (CylinderCone P) := ⟨CylinderCone.ofReplacement⟩

variable (f : A ⟶ X) (g : A ⟶ Y) (R : CylinderCone (rawSum f g))

abbrev inl := HomotopyPushout.left f g ≫ R.i
abbrev inr := HomotopyPushout.right f g ≫ R.i

abbrev pathMap : weight ⊗ A.left ⟶ R.q.left := (joint f g ≫ R.i).left
abbrev src := (f ≫ inl f g R).left
abbrev tgt := (g ≫ inr f g R).left

theorem path_over : src f g R ≫ R.q.hom = tgt f g R ≫ R.q.hom :=
  (Over.w (f ≫ inl f g R)).trans (Over.w (g ≫ inr f g R)).symm

theorem path_boundary : curry (pathMap f g R) ≫ (boundary R.q.hom).π =
    data R.q.hom (src f g R) (tgt f g R) (path_over f g R) := by
  apply curve_eq
  · exact congrArg (fun t => Over.Hom.left t) (show enter A false ≫ joint f g ≫ R.i =
      f ≫ inl f g R by rw [← Category.assoc,HomotopyPushout.start,Category.assoc])
  · exact congrArg (fun t => Over.Hom.left t) (show enter A true ≫ joint f g ≫ R.i =
      g ≫ inr f g R by rw [← Category.assoc,finish,Category.assoc])
  · exact (Over.w (joint f g ≫ R.i)).trans
      (congrArg (CartesianMonoidalCategory.snd weight A.left ≫ ·) (Over.w (f ≫ inl f g R)).symm)

def gluePath : A.left ⟶ space R.q.hom (src f g R) (tgt f g R) (path_over f g R) :=
  pullback.lift (curry (pathMap f g R)) (𝟙 _) ((path_boundary f g R).trans
    (Category.id_comp _).symm)

theorem gluePath_base : gluePath f g R ≫
    over R.q.hom (src f g R) (tgt f g R) (path_over f g R) = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem gluePath_value : gluePath f g R ≫
    value R.q.hom (src f g R) (tgt f g R) (path_over f g R) = curry (pathMap f g R) :=
  pullback.lift_fst _ _ _

end HomotopyPushout
end RSTT.Triangulated
