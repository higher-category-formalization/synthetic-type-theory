import Foundation.RSTT.Ordinary.Derived.Identity.Projection

/-! # A judgmental isomorphism has contractible fibers -/
namespace RSTT.Ordinary.JudgmentalIso

variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n}
  {Γ : Ctx S n m} {A D : Ty S n m} {f g x : Tm S n m}

def inversePair (g : Tm S n m) := Tm.pair g.expand (.refl (.var 0))

variable (d : JudgmentalIso B Γ A D f g)

def sectionData : FiberSection B Γ A D f (inversePair g) := by
  let h := d.backward.regular.out.openPi.1
  let a := d.subst (.shift h.extend)
  let e := a.backward.cancelAt a.forward a.right h.newest
  exact ⟨d.forward, a.forward.fiberPair d.backward.expand
    (.conv (.introId h.newest) (.pathEq (.tyRefl h.newest.regular.out)
      e.sym (.refl h.newest)))⟩

def atImage (X : HasType B Γ x A) :
    Witness B Γ (A.fiberLine D f (inversePair g) x (f.app x) (.refl (f.app x))) := by
  let y := d.forward.applyArrow X
  let e := d.forward.cancelAt d.backward d.left X
  let u := d.backward.cancelAt d.forward d.right y
  let l := (d.forward.fiber y).openSigma.2
  rw [Ty.fiberLine, inversePair, Tm.sub, Tm.expand_inst]
  refine (l.pairCongr e ?_).toPath
  rw [Ty.fiberField_inst]
  exact .eqConv (.refl (.introId y)) (.pathEq (.tyRefl y.regular.out) u.sym (.refl y))

def isEquiv : Witness B Γ (A.isEquiv D f) := by
  let a := d.sectionData.domain
  refine d.sectionData.equivalence ?_
  rw [Ty.atImage, inversePair, Tm.sub, Tm.expand_sub]
  exact (d.subst (.shift a.extend)).atImage a.newest

end RSTT.Ordinary.JudgmentalIso
