import Foundation.RSTT.Segal

/-! RS 5.21 with an open boundary. No extensionality in the retract. -/
namespace Tests.Tetrahedral
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {h : Tm sig n m} {u : Tm sig (n+1) m}

example (k : Split.Side) (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) :
    JudgmentalRetract B Γ (Split.smallFill k A h) (Split.bigFill k A h)
      (.lam (Split.sectionMap k (.var 0))) (.lam (Split.pull k (.var 0))) :=
  Split.retract c d

example (ax : InnerAnodyne.Provides (Simplicial.horn 3 1) (simplex 3))
    (a : Witness B Γ (isSegal A))
    (d : HasType (B.over (Simplicial.horn 3 1)) (Γ.ps .weaken) u (A.ps .weaken)) :
    Contr B Γ (.ext (Simplicial.horn 3 1) (simplex 3) (A.ps .weaken) u) :=
  (Split.omit1 ax).contract a d

example (ax : InnerAnodyne.Provides (Simplicial.horn 3 2) (simplex 3))
    (a : Witness B Γ (isSegal A))
    (d : HasType (B.over (Simplicial.horn 3 2)) (Γ.ps .weaken) u (A.ps .weaken)) :
    Contr B Γ (.ext (Simplicial.horn 3 2) (simplex 3) (A.ps .weaken) u) :=
  (Split.omit2 ax).contract a d

/-- The fourth path is free. No equality with the 5.16 route is assumed. -/
example {x y z w c f g a b d p q r s : Tm sig n m}
    (C : HasType B Γ c (isSegal A)) (F : Edge B Γ A x y f)
    (G : Edge B Γ A y z g) (H : Edge B Γ A z w h)
    (P : HasType B Γ p (.path (hom A x z) (comp c x y z f g) a))
    (Q : HasType B Γ q (.path (hom A y w) (comp c y z w g h) b))
    (R : HasType B Γ r (.path (hom A x w) (comp c x z w a h) d))
    (S : HasType B Γ s (.path (hom A x w) (comp c x y w f b) d))
    (ax : InnerAnodyne.Provides (Simplicial.horn 3 2) (simplex 3)) :
    let e := (Spine.mk A c x y z w f g h).route (associativity C F G H).term a b d p q r
    let L := Ty.path (.path (hom A x w) (comp c x y w f b) d) s e
    let M := Shell.fill A (asCell A c x y z f g a p) (asCell A c y z w g h b q)
      (asCell A c x z w a h d r) (asCell A c x y w f b d s)
    Σ t : Witness B Γ (L.arrow M), Witness B Γ (L.isEquiv M t.term) :=
  Coherence.theorem522 C F G H P Q R S ax

end Tests.Tetrahedral
