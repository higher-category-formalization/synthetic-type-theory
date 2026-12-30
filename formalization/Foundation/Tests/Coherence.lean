import Foundation.RSTT.Segal

/-!
# A tetrahedron with the four prescribed faces

All six edges and the three input paths are free. In particular d is
independent of the chosen long edge in the middle shuffle.
-/
namespace Tests.Coherence
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {x y z w c f g h a b d p q r : Tm sig n m}
  (C : HasType B Γ c (isSegal A)) (F : Edge B Γ A x y f) (G : Edge B Γ A y z g)
  (H : Edge B Γ A z w h)
  (P : HasType B Γ p (.path (hom A x z) (comp c x y z f g) a))
  (Q : HasType B Γ q (.path (hom A y w) (comp c y z w g h) b))
  (R : HasType B Γ r (.path (hom A x w) (comp c x z w a h) d))
include C F G H P Q R

example : HasType B Γ
    ((Spine.mk A c x y z w f g h).route (associativity C F G H).term a b d p q r)
    (.path (hom A x w) (comp c x y w f b) d) :=
  (Coherence.typed C F G H).routeTyped P Q R

example : Witness B Γ (.ext (Simplicial.boundary 3) (simplex 3) (A.ps .weaken)
    (Shell.fourFaces (asCell A c x y z f g a p) (asCell A c y z w g h b q)
      (asCell A c x z w a h d r) (asCell A c x y w f b d
        ((Spine.mk A c x y z w f g h).route (associativity C F G H).term a b d p q r)))) :=
  Coherence.theorem516 C F G H P Q R

end Tests.Coherence
