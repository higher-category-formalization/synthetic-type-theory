import Foundation.RSTT.Simplicial.Segal.Fourth
import Foundation.RSTT.Ordinary.Derived.Identity.Classify
import Foundation.RSTT.Simplicial.Segal.Split.Inner
import Foundation.RSTT.Simplicial.Segal.Coherence

/-!
# RS Corollary 5.22

Fix the three faces from 5.16. Sum over the fourth *triangle* first,
then use 5.12 to compare its base with the paths s : b ∘ f = d.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j k : Tm sig n m} {σ : TSub sig n m l}

def Shell.totalContr (D : Shell B Γ A x y z w f g h a b d u v i j)
    (s : Witness B Γ (isSegal A))
    (ax : InnerAnodyne.Provides (Simplicial.horn 3 2) (simplex 3)) :
    Contr B Γ (Shell.choices A f b d u v i) :=
  D.fourthIso.contractRight (((Split.omit2 ax).changeSource
    ⟨Shell.hornSame.backward, Shell.hornSame.forward⟩).contract s D.partialData.boundary)

namespace Coherence

variable {p q r s : Tm sig n m}
  (C : HasType B Γ c (isSegal A)) (F : Edge B Γ A x y f)
  (G : Edge B Γ A y z g) (H : Edge B Γ A z w h)
  (P : HasType B Γ p (.path (hom A x z) (comp c x y z f g) a))
  (Q : HasType B Γ q (.path (hom A y w) (comp c y z w g h) b))
  (R : HasType B Γ r (.path (hom A x w) (comp c x z w a h) d))
  (S : HasType B Γ s (.path (hom A x w) (comp c x y w f b) d))

/-- The arrow and its internal proof of equivalence. The domain has
the orientation of the printed corollary, from s to (5.17). -/
def theorem522 (ax : InnerAnodyne.Provides (Simplicial.horn 3 2) (simplex 3)) :
    let e := (Spine.mk A c x y z w f g h).route (associativity C F G H).term a b d p q r
    let L := Ty.path (.path (hom A x w) (comp c x y w f b) d) s e
    let M := Shell.fill A (asCell A c x y z f g a p) (asCell A c y z w g h b q)
      (asCell A c x z w a h d r) (asCell A c x y w f b d s)
    Σ t : Witness B Γ (L.arrow M), Witness B Γ (L.isEquiv M t.term) := by
  let U := asCellTyped C F G P
  let V := asCellTyped C G H Q
  let I := asCellTyped C U.diag H R
  let J := asCellTyped C F V.diag S
  let D := Shell.mk U V I J
  let K := triangleMapTyped F V.diag (composeEdge C F V.diag) (composeCell C F V.diag) I.diag
  let E := (typed C F G H).routeTyped P Q R
  obtain ⟨t, o⟩ := theorem516 C F G H P Q R
  unfold Spine.problem at o
  rw [← Shell.family_inst] at o
  have m := Classify.typed K D.familyForm S E o
  have l := Classify.equiv K D.familyForm S E o (theorem512 C F V.diag I.diag)
    (D.totalContr C.witness ax)
  rw [Shell.family_inst] at m l
  exact ⟨m.witness, l⟩

end Coherence
end RSTT.Simplicial.Segal
