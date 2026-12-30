import Simplicial.Extension

/-!
# Invertibility of the RS restriction for nerves

For a category C the vertically discrete bisimplicial set NC has a strict
inverse to the map of powers. The construction first fills a universal
parametrized horn, then transposes the result. Comparison transfers the
actual inverse and the two inverse laws.
-/
namespace RSTT.Simplicial.Transfer
universe u v w x

namespace Double

variable {A : Double.{u}} {B : Double.{v}} {C : Double.{w}} {D : Double.{x}}

structure Inverse (p : Hom A B) where
  inv : Hom B A
  left : inv.comp p = .id A
  right : p.comp inv = .id B

def Comparison.transfer {p : Hom A B} {q : Hom C D} (e : Comparison p q) (i : Inverse p) :
    Inverse q where
  inv := e.source.hom.comp (i.inv.comp e.target.inv)
  left := Hom.ext fun z => (congrArg e.source.hom.app
    ((congrArg i.inv.app (e.symm.comm z)).trans (Hom.at i.left _))).trans (e.source.right z)
  right := Hom.ext fun z => (e.comm _).symm.trans
    ((congrArg e.target.hom.app (Hom.at i.right _)).trans (e.target.right z))

theorem Inverse.test {p : Hom A B} (i : Inverse p) : RectangleTest p :=
  fun _ _ => Invertible.lifts ⟨i.inv,i.left,i.right⟩ _

theorem uncurry_inj {f g : Hom A (power B C)} (h : uncurry f = uncurry g) : f = g :=
  (curry_uncurry f).symm.trans ((congrArg curry h).trans (curry_uncurry g))

end Double

namespace Cat
open Double Sample

variable (C : Cat.{u,v})

abbrev object := horiz C.nerve
abbrev restriction := restrict (horizontal innerIncl) C.object
abbrev horns := Double.power (horiz innerHorn) C.object
abbrev triangles := Double.power (horiz (standard 2)) C.object

def sections : Hom C.horns C.triangles :=
  curry (ofHorn (C := C) (uncurry (Hom.id C.horns))).fill

theorem sections_right : C.restriction.comp C.sections = Hom.id C.horns :=
  (congrArg curry (fill_right (C := C) (uncurry (Hom.id C.horns)))).trans
    (curry_uncurry (Hom.id C.horns))

theorem cancel {W : Double.{w}} {f g : Hom W C.triangles}
    (h : C.restriction.comp f = C.restriction.comp g) : f = g := by
  have e : (uncurry f).comp (Sample.boundary W) = (uncurry g).comp (Sample.boundary W) :=
    congrArg uncurry h
  apply uncurry_inj
  exact (fill_left (C := C) (uncurry f)).symm.trans
    ((congrArg (fun u : HornMap W C => (ofHorn u).fill) e).trans (fill_left (uncurry g)))

def inverse : Inverse C.restriction where
  inv := C.sections
  left := C.cancel (congrArg (fun f : Hom C.horns C.horns => f.comp C.restriction) C.sections_right)
  right := C.sections_right

/-- The bisimplicial exponential in (A.22), with all parameters. -/
def a22Inverse : Inverse (a22 C.object) :=
  (restrictionSquare (compareBox innerIncl) C.object).transfer C.inverse

/-- The same result for the horizontal image of the concrete Foundation inclusion. -/
def rs55Inverse : Inverse (rs55 C.object) :=
  (compare55 C.object).symm.transfer C.a22Inverse

theorem rs55Test : RectangleTest (rs55 C.object) := C.rs55Inverse.test

end Cat
end RSTT.Simplicial.Transfer
