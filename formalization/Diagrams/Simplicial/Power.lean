import Simplicial.Double

/-!
# Internal powers and RS v5 (A.22)

A generalized (m,n)-element of X^K is a natural map Δ[m] ⊠ Δ[n] × K → X.
The two directions of the exponential adjunction and the commuting square
below use precisely this action on generalized elements.
-/
namespace RSTT.Simplicial.Transfer.Double
universe u v w z t

variable {A : Double.{u}} {B : Double.{v}} {C : Double.{w}} {D : Double.{z}} {X : Double.{t}}

def power (K : Double.{u}) (X : Double.{v}) : Double where
  level m n := Hom (prod (rectangle m n) K) X
  pull a b y := y.comp (tensor (post a b) (.id K))
  id _ := rfl
  comp _ _ _ _ _ := rfl

/-- Transpose a family of maps with arbitrary parameter object A. -/
def curry (f : Hom (prod A B) X) : Hom A (power B X) where
  app x := {
    app := fun z => f.app (A.pull z.1.1 z.1.2 x, z.2)
    nat := by
      intro i j m n a b z
      refine Eq.trans ?_ (f.nat a b (A.pull z.1.1 z.1.2 x, z.2))
      exact congrArg f.app (Prod.ext (A.comp z.1.1 z.1.2 a b x).symm rfl) }
  nat a b x := by
    apply Hom.ext
    intro i j z
    exact congrArg f.app (Prod.ext (A.comp _ _ _ _ x) rfl)

def uncurry (f : Hom A (power B X)) : Hom (prod A B) X where
  app {m n} z := (f.app z.1).app (top m n, z.2)
  nat := by
    intro i j m n a b z
    change (f.app (A.pull a b z.1)).app (top i j, B.pull a b z.2) =
      X.pull a b ((f.app z.1).app (top m n, z.2))
    rw [f.nat]
    exact (f.app z.1).nat a b (top m n, z.2)

theorem uncurry_curry (f : Hom (prod A B) X) : uncurry (curry f) = f := by
  apply Hom.ext
  intro m n z
  exact congrArg f.app (Prod.ext (A.id z.1) rfl)

theorem curry_uncurry (f : Hom A (power B X)) : curry (uncurry f) = f := by
  apply Hom.ext
  intro m n x
  apply Hom.ext
  intro i j z
  change (f.app (A.pull z.1.1 z.1.2 x)).app (top i j, z.2) = (f.app x).app z
  exact congrArg (fun y : Hom (prod (rectangle i j) B) X => y.app (top i j,z.2))
    (f.nat z.1.1 z.1.2 x)

def restrict (i : Hom A B) (X : Double.{t}) : Hom (power B X) (power A X) where
  app {m n} z := z.comp (tensor (.id (rectangle m n)) i)
  nat _ _ _ := rfl

theorem curry_restrict (i : Hom A B) (f : Hom (prod C B) X) :
    curry (f.comp (tensor (.id C) i)) = (restrict i X).comp (curry f) := rfl

def powerIso (e : Equiv A B) (X : Double.{t}) : Equiv (power B X) (power A X) where
  hom := restrict e.hom X
  inv := restrict e.inv X
  left z := Hom.ext fun x => congrArg z.app (Prod.ext rfl (e.right x.2))
  right z := Hom.ext fun x => congrArg z.app (Prod.ext rfl (e.left x.2))

def restrictionSquare {i : Hom A B} {j : Hom C D} (e : Comparison i j)
    (X : Double.{t}) : Comparison (restrict j X) (restrict i X) where
  source := powerIso e.target X
  target := powerIso e.source X
  comm z := Hom.ext fun x => congrArg z.app (Prod.ext rfl (e.comm x.2).symm)

/-- Exponentiation by the *standard* horizontal inclusion of the inner horn. -/
def a22 (X : Double.{t}) := restrict (boxMap innerIncl) X

/-- Restrict along the horizontal image of the actual Foundation inclusion. -/
def rs55 (X : Double.{t}) := restrict (horizontal (inclusion horn₂₁InSimplex)) X

/-- This comparison only involves the shapes and their powers in presheaves.
An interpretation of object-language extension types is a separate input. -/
def compare55 (X : Double.{t}) : Comparison (rs55 X) (a22 X) :=
  restrictionSquare ((compareBox innerIncl).trans (liftSquare hornSquare)) X

end RSTT.Simplicial.Transfer.Double
