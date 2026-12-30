import Foundation.RSTT.Simplicial.Yoneda.OrdinaryExt

/-! Composing an inverse pair with a judgmental change of presentation. -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

namespace Functions

def leftStep (j : JudgmentalIso B Γ E A i k) (r : Inverse B Γ A D f g)
    (a : HasType B Γ x E) :
    Path B Γ E ((Tm.compose k g).app ((Tm.compose f i).app x)) x := by
  let e := j.forward.composeAt r.forward a
  let b := r.forward.applyArrow (j.forward.applyArrow a)
  let p := ((r.backward.composeArrow j.backward).arrowCongr e).trans (r.backward.composeAt j.backward b)
  let q := (r.leftAt (j.forward.applyArrow a)).ap j.backward
  exact q.changeEnds p.sym (j.forward.cancelAt j.backward j.left a)

def rightStep (j : JudgmentalIso B Γ E A i k) (r : Inverse B Γ A D f g)
    (a : HasType B Γ x D) :
    Path B Γ D ((Tm.compose f i).app ((Tm.compose k g).app x)) x :=
  let b := r.backward.applyArrow a
  let e := (j.forward.arrowCongr (r.backward.composeAt j.backward a)).trans
    (j.backward.cancelAt j.forward j.right b)
  let p := (j.forward.composeAt r.forward ((r.backward.composeArrow j.backward).applyArrow a)).trans
    (r.forward.arrowCongr e)
  p.toPath.concat (r.flip.leftAt a)

def throughIso (j : JudgmentalIso B Γ E A i k) (r : Inverse B Γ A D f g) (w : WeakFunext B Γ) :
    Inverse B Γ E D (.compose f i) (.compose k g) := by
  let a := j.forward.regular.out.openPi.1
  let b := r.backward.regular.out.openPi.1
  apply inverse w (j.forward.composeArrow r.forward) (r.backward.composeArrow j.backward)
  · rw [Tm.expand, Tm.compose_sub, Tm.compose_sub]
    exact leftStep (j.subst (.shift a.extend)) (r.wk a) a.newest
  · rw [Tm.expand, Tm.compose_sub, Tm.compose_sub]
    exact rightStep (j.subst (.shift b.extend)) (r.wk b) b.newest

end Functions
end RSTT.Simplicial.Segal
