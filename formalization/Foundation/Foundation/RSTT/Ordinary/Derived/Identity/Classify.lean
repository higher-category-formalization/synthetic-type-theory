import Foundation.RSTT.Ordinary.Derived.Identity.EquivChain

/-!
# Classifying a fiber by paths in a different base

Given an equivalence k and a family P with contractible total space,
a chosen b in P(k y) classifies P(k x) by paths x = y. The first
transport has the opposite variance, in the fiber of k over k x.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n}
  {Γ : Ctx S n m} {A D : Ty S n m} {P : Ty S n (m+1)}
  {k x y b : Tm S n m}

def Tm.classify (A D : Ty S n m) (k : Tm S n m) (P : Ty S n (m+1))
    (x y b : Tm S n m) :=
  Tm.compose (.pathMap D (k.app y) P b (k.app x))
    (.pathMap A x (D.fiberField k (k.app x)) (.refl (k.app x)) y)

namespace Classify
variable (K : HasType B Γ k (A.arrow D))
  (H : IsType B (Γ.snoc D) P) (X : HasType B Γ x A) (Y : HasType B Γ y A)
  (Z : HasType B Γ b (P.sub (TSub.one (k.app y))))

def start : HasType B Γ (.refl (k.app x)) ((D.fiberField k (k.app x)).sub (TSub.one x)) := by
  rw [Ty.fiberField_inst]
  exact .introId (K.applyArrow X)

def typed : HasType B Γ (.classify A D k P x y b)
    ((Ty.path A x y).arrow (P.sub (TSub.one (k.app x)))) := by
  let u := K.applyArrow X
  have a := (K.fiber u).openSigma.2.pathMap X (start K X) Y
  rw [Ty.fiberField_inst] at a
  exact a.composeArrow (H.pathMap (K.applyArrow Y) Z u)

def equiv (e : Witness B Γ (A.isEquiv D k)) (t : Contr B Γ (.sigma D P)) :
    Witness B Γ ((Ty.path A x y).isEquiv (P.sub (TSub.one (k.app x)))
      (.classify A D k P x y b)) := by
  let u := K.applyArrow X
  let v := K.applyArrow Y
  have a := (K.fiber u).openSigma.2.pathMap X (start K X) Y
  have p := Total.pathMapEquiv (e.atFiber u) X (start K X) Y
  rw [Ty.fiberField_inst] at a p
  exact ComposeFiber.composeEquiv a (H.pathMap v Z u) p.typed (Total.pathMapEquiv t v Z u).typed

def beta (z : HasType B Γ b (P.sub (TSub.one (k.app x)))) :
    TmEq B Γ ((Tm.classify A D k P x x b).app (.refl x)) b (P.sub (TSub.one (k.app x))) := by
  let u := K.applyArrow X
  let d := (K.fiber u).openSigma.2
  have a := d.pathMap X (start K X) X
  have p := d.transportBeta X (start K X)
  rw [Ty.fiberField_inst] at a p
  let c := H.pathMap u z u
  exact (a.composeAt c (.introId X)).trans ((c.arrowCongr p).trans (H.transportBeta u z))

end Classify
end RSTT.Ordinary
