import Diagrams.Geometry.Ground
import Foundation.RSTT.Simplicial.Segal.Characterization

/-!
# Reading both arrows of 5.5 in a split target

Keep the comparison of the two function types with their classifiers
visible, including the generalized element at which they are evaluated.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Classifying Transfer Transfer.Double Families
universe u
variable {R : Rule.{u}} {W : Double.{u}} {Γ : Context theory.bare}
  {A : Ty sig Γ.n Γ.m} (t : IsType Γ.base Γ.tel A)
  {D : Coordinates theory.bare (Split.split R)} (L : D.Equations)

abbrev direction (x y : Family R W) :=
  Sec (function x.d.p y.d.p) (encode (p := x.d.p) (a := x.name) (y.name.comp x.projection)).map

def useArrow {x y : Family R W} (f : direction x y) (a : x.Value) : y.Value :=
  (applyAt (y.name.comp x.projection) f).pull (graph a)

/-- Read a Foundation witness at an arbitrary semantic input. -/
noncomputable def read (L : D.Equations) {T : Ty sig Γ.n Γ.m} (w : Witness Γ.base Γ.tel T)
    (g : Double.Hom W (D.obj Γ)) :
    (Family.pull (D.ty (Γ := Γ) ⟨T,w.typed.regular.out⟩) g).Value := by
  let c : Code Γ := ⟨T,w.typed.regular.out⟩
  let k := L.laws.functor.classifier (X := Γ) (Quotient.mk _ c)
  exact Split.value ((Split.split R).reindex (Classifying.interpret k w.typed) g)

def Matches (D : Coordinates theory.bare (Split.split R)) {T : Ty sig Γ.n Γ.m}
    (w : Witness Γ.base Γ.tel T) (g : Double.Hom W (D.obj Γ)) (x y : Family R W) :=
  ∃ h : R (function x.d.p y.d.p),
    Family.pull (D.ty (Γ := Γ) ⟨T,w.typed.regular.out⟩) g =
      (⟨⟨_,_,function x.d.p y.d.p,h⟩,
        (encode (p := x.d.p) (a := x.name) (y.name.comp x.projection)).map⟩ : Family R W)

theorem arrow {T : Ty sig Γ.n Γ.m} (w : Witness Γ.base Γ.tel T)
    (g : Double.Hom W (D.obj Γ)) (x y : Family R W)
    (e : Matches (Γ := Γ) D w g x y) (L : D.Equations) : Nonempty x.Value → Nonempty y.Value := by
  rintro ⟨a⟩
  obtain ⟨h,k⟩ := e
  have p := read (Γ := Γ) L w g
  rw [k] at p
  exact ⟨useArrow (x := x) (y := y) p a⟩

theorem theorem55 (t : IsType Γ.base Γ.tel A) (L : D.Equations)
    (g : Double.Hom W (D.obj Γ)) (x y : Family R W)
    (f : Matches (Γ := Γ) D (Segal.theorem55 t).1 g x y)
    (r : Matches (Γ := Γ) D (Segal.theorem55 t).2 g y x) :
    Nonempty x.Value ↔ Nonempty y.Value :=
  ⟨arrow _ _ _ _ f L,arrow _ _ _ _ r L⟩

end RSTT.Simplicial.Split.Geometry
