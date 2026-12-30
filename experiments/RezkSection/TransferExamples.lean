import SectionTransfer.Css

/-! Independent tests of both object-language and open-model endpoints. -/
namespace RSTT.Simplicial.Split.SectionTests
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison Internal External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D : Ty sig n m} {c d f g a : Tm sig n m}
  {I : Cube sig} {K : Shape I} {W : Double.{u}}
  {e : Open.Env (stage B) m W} {T Y : FamilyAt W}

/- Check that the transferred map is literally the forward map from 10.3 and
10.4. Weak funext is introduced below only to type those original expressions. -/
example (w : WeakFunext B Γ)
    (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (r : Edge B Γ (A.arrow D) f g a) (l : Legal (@M.table) Γ e)
    (p : Named (@M.table) e (bi (A.arrow D) c f g a) T)
    (q : Named (@M.table) e (pointBi A D d f g a) Y) :
    Real.Stable M e (theorem103 w C U r).forward T Y :=
  Real.pointwise C U r l p q

example (w : WeakFunext B Γ)
    (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
    (l : Legal (@M.table) Γ e) (p : Named (@M.table) e (isos (A.arrow D) c f g) T)
    (q : Named (@M.table) e (pointIso A D d f g) Y) :
    Real.Stable M e (theorem104 w C U F G).forward T Y :=
  Real.isoExt C U F G l p q

example (w : WeakFunext B Γ) (ax : Ordinary.Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken))
    (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (r : Edge B Γ (.diagram K D) f g a) (l : Legal (@M.table) Γ e)
    (p : Named (@M.table) e (bi (.diagram K D) c f g a) T)
    (q : Named (@M.table) e (Shapes.pointBi K D d f g a) Y) :
    Real.Stable M e (Shapes.theorem103 w ax o C U r).forward T Y :=
  Real.Shapes.pointwise C U r l p q

example (w : WeakFunext B Γ) (ax : Ordinary.Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken))
    (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
    (l : Legal (@M.table) Γ e) (p : Named (@M.table) e (isos (.diagram K D) c f g) T)
    (q : Named (@M.table) e (Shapes.pointIso K D d f g) Y) :
    Real.Stable M e (Shapes.theorem104 w ax o C U F G).forward T Y :=
  Real.Shapes.isoExt C U F G l p q

example (K : Shape I) (t : IsType B Γ A) (s : IsType B Γ D) (h : Real.ReedyTests M B Γ D) :
    Real.ReedyTests M B Γ (.diagram K (A.arrow D)) :=
  Real.shapeTests K (t.arr s) (Real.ordinaryTests t s h)

open Classified

example {X : Double.{u}} (h : IsReedyFibrant (obj X)) (c : IsCompleteSegalSpaceSpec (obj X)) :
    Nonempty (interpretation h (rezkForm (baseForm.arr (Diagram.form line baseForm)))).Value :=
  (tests h _).mpr (Real.ordinaryTests baseForm (Diagram.form line baseForm) (shapeTests h line c))

example {X : Double.{u}} (h : IsReedyFibrant (obj X)) (c : IsCompleteSegalSpaceSpec (obj X)) :
    Nonempty (interpretation h (rezkForm (Diagram.form triangle (baseForm.arr baseForm)))).Value :=
  (tests h _).mpr (Real.shapeTests triangle (baseForm.arr baseForm) (ordinaryTests h baseForm c))

end
end RSTT.Simplicial.Split.SectionTests
