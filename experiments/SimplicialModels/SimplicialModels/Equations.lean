import SimplicialModels.Substitution
import SimplicialModels.Restriction

/-!
# Syntax-level computation laws

The generic semantic beta laws and the substitution lemmas now give
actual certificates at the raw terms in the computation rules.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double
universe u v
variable {n m : Nat} {B : Base theory n} {G : Profile m} {a b : Kind}
  {I : Cube sig} {D : Shape I} {s t : Point sig n}
  {X : Double.{u}} {W : Double.{v}}

theorem atPoint (hs : Typed B.cube s I) (h : Holds B (D.atPoint s)) :
    substitute (BaseMap.member hs h) =
      (enter B D).comp (pair (.id _) (coordinates hs h)) :=
  Hom.ext fun _ => Subtype.ext (funext fun j => by cases j using Fin.cases <;> rfl)

theorem Env.atPoint (e : Env X W B G) (hs : Typed B.cube s I) (h : Holds B (D.atPoint s)) :
    e.rebase (BaseMap.member hs h) = e.withPoint D ((coordinates hs h).comp e.pt) := by
  refine Env.ext ?_ (fun _ => rfl)
  change (substitute _).comp e.pt = _
  rw [Families.atPoint]
  rfl

namespace Code
variable {r : Tm sig (n+1) m} {y : Tm sig n (m+1)} {f : Tm sig n m}

theorem shapeBeta (d : Code (B.over D) G r a) (hs : Typed B.cube s I)
    (h : Holds B (D.atPoint s)) :
    ∃ k : Code B G (r.ps (.single s)) a,
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B G),
        (Code.eval (.abs d) hs h).run e = k.run e := by
  obtain ⟨k,e⟩ := d.rebase (BaseMap.member hs h)
  exact ⟨k,fun x => by rw [e,Env.atPoint,evalBeta]⟩

theorem pointOn (d : Code (B.over D) G r a) (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (h : Holds B (D.atPoint s)) (j : Holds B (D.atPoint t)) (eq : Holds B (.eq s t)) :
    ∃ k : Code B G (r.ps (.single s)) a, ∃ l : Code B G (r.ps (.single t)) a,
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B G),
        k.run e = l.run e := by
  obtain ⟨k,e⟩ := d.shapeBeta hs h
  obtain ⟨l,f⟩ := d.shapeBeta ht j
  exact ⟨k,l,fun x => (e x).symm.trans (((abs d).evalEq hs ht h j eq x).trans (f x))⟩

theorem shapeEta (d : Code B G f (.diag D a)) (w : WF B.cube B.faces) :
    ∃ k : Code B G (.extLam D f.openSection) (.diag D a),
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B G), k.run e = d.run e := by
  obtain ⟨k,h⟩ := d.rebase (BaseMap.enter w D)
  refine ⟨.abs (.eval k (.var 0) (genericMember (B := B) w D)),?_⟩
  intro Y Z e
  erw [openAbs, runEval, h]
  exact curry_uncurry (d.run e)

theorem ordinaryBeta (w : WF B.cube B.faces) (d : Code B (more G a) y b)
    (x : Code B G f a) :
    ∃ k : Code B G (y.sub (.one f)) b,
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B G),
        (Code.app (.lam d) x).run e = k.run e := by
  let images : Images B (more G a) G (TSub.one f) := Fin.cases x (fun i => .var i)
  obtain ⟨k,h⟩ := d.subst w images
  refine ⟨k,?_⟩
  intro Y Z e
  rw [appBeta,h]
  apply congrArg (run d)
  refine Env.ext rfl ?_
  intro i
  cases i using Fin.cases <;> rfl

theorem ordinaryEta (d : Code B G f (.arr a b)) :
    ∃ k : Code B G (.lam (.app (f.ren Fin.succ) (.var 0))) (.arr a b),
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B G), k.run e = d.run e := by
  have h : Aligned G (more G a) Fin.succ := fun _ => rfl
  obtain ⟨k,r⟩ := d.rename h
  refine ⟨.lam (.app k (.var 0)),?_⟩
  intro Y Z e
  erw [openLam,runApp,r]
  exact curry_uncurry (d.run e)

/-- For restriction the selected map does not depend on the certificate.
The arrow type fixes each intermediate kind, and the point map forgets
which derivation proved membership. -/
theorem restriction_independent {F : Shape I}
    (d : Code B G (.restriction F) (.arr (.diag D a) (.diag F a)))
    (j : Shape.Inclusion theory F D) (w : WF B.cube B.faces) (X : Double.{u}) :
    d.interpret X = (restriction G a w j).interpret X := by
  unfold Tm.restriction Tm.openSection at d
  cases d with
  | lam t =>
    cases t with
    | abs x =>
      cases x with
      | eval f hs h =>
        cases f
        rfl

end Code
end RSTT.Simplicial.Families
