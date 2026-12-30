import Geometric.Strict

/-!
# Pushout product with a strict unique filling condition

For a map of powers that is an isomorphism, currying in one variable
fills the entire product. Cancellation in the same variable shows
agreement on the other boundary. This argument has no assumption on
the first inclusion. It is a strict presheaf counterpart of RS 5.20.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Weighted Double

universe u v w z
variable {A : Space.{u}} {B : Space.{v}} {W : Double.{w}} {X : Double.{z}}
  (P : Part A) (Q : Part B)

namespace Product

abbrev rightWeight := horiz (P.cross Q).obj
abbrev fullWeight (A B : Space) := horiz (times A B)

/-- Restriction to A × Q followed by a change of bracketing. -/
def baseIn (W : Double) :
    Hom (prod (prod W (horiz A)) (horiz Q.obj)) (prod W (rightWeight P Q)) where
  app z := (z.1.1,⟨(z.1.2,z.2.val), Or.inr z.2.property⟩)
  nat _ _ _ := rfl

/-- Restriction to P × B with the same bracketing. -/
def sideIn (W : Double) :
    Hom (prod (prod W (horiz P.obj)) (horiz B)) (prod W (rightWeight P Q)) where
  app z := (z.1.1,⟨(z.1.2.val,z.2), Or.inl z.1.2.property⟩)
  nat _ _ _ := rfl

def rebracket (W : Double) (A B : Space) :
    Hom (prod W (fullWeight A B)) (prod (prod W (horiz A)) (horiz B)) where
  app z := ((z.1,z.2.1),z.2.2)
  nat _ _ _ := rfl

theorem cover {a b : Hom (prod W (rightWeight P Q)) X}
    (r : a.comp (baseIn P Q W) = b.comp (baseIn P Q W))
    (l : a.comp (sideIn P Q W) = b.comp (sideIn P Q W)) : a = b := by
  apply Hom.ext
  intro m n z
  rcases z with ⟨x,⟨⟨u,v⟩,h⟩⟩
  cases h with
  | inl hu => exact Hom.at l ((x,⟨u,hu⟩),v)
  | inr hv => exact Hom.at r ((x,u),⟨v,hv⟩)

variable (s : Inverse (restrict (horizontal Q.into) X))

def extend (f : Hom (prod W (rightWeight P Q)) X) :
    Hom (prod W (fullWeight A B)) X :=
  (Strict.fill s (f.comp (baseIn P Q W))).comp (rebracket W A B)

theorem extend_right (f : Hom (prod W (rightWeight P Q)) X) :
    (extend P Q s f).comp (tensor (.id W) (horizontal (P.cross Q).into)) = f := by
  apply cover P Q
  · exact Strict.computes s (f.comp (baseIn P Q W))
  · apply Strict.cancel s
    have e := Strict.computes s (f.comp (baseIn P Q W))
    exact Hom.ext fun z => Hom.at e ((z.1.1,z.1.2.val),z.2)

theorem extend_left (f : Hom (prod W (fullWeight A B)) X) :
    extend P Q s (f.comp (tensor (.id W) (horizontal (P.cross Q).into))) = f :=
  let g : Hom (prod (prod W (horiz A)) (horiz B)) (prod W (fullWeight A B)) :=
    ⟨fun z => (z.1.1,z.1.2,z.2),fun _ _ _ => rfl⟩
  congrArg (fun a => Hom.comp a (rebracket W A B)) (Strict.unique s (f.comp g))

include s in
theorem cancel {f g : Hom W (Double.power (fullWeight A B) X)}
    (e : (restrict (horizontal (P.cross Q).into) X).comp f =
      (restrict (horizontal (P.cross Q).into) X).comp g) : f = g := by
  apply uncurry_inj
  exact (extend_left P Q s (uncurry f)).symm.trans
    ((congrArg (extend P Q s) (congrArg uncurry e)).trans (extend_left P Q s (uncurry g)))

def inverse : Inverse (restrict (horizontal (P.cross Q).into) X) := by
  let v := Double.power (rightWeight P Q) X
  let g := curry (extend P Q s (uncurry (Hom.id v)))
  have e : (restrict (horizontal (P.cross Q).into) X).comp g = Hom.id v :=
    (congrArg curry (extend_right P Q s (uncurry (Hom.id v)))).trans (curry_uncurry _)
  exact ⟨g, cancel P Q s (congrArg
    (fun a : Hom v v => a.comp (restrict (horizontal (P.cross Q).into) X)) e), e⟩

end Product
end RSTT.Simplicial.Transfer.Geometric
