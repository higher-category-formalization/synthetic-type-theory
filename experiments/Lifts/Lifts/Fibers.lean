import Lifts.Substitution
import Lifts.Representable

/-!
# Strict hom-objects and equality fibers (RS 8.19–8.20)

The fiber is taken by an ordinary pullback. The equality example is
the strict diagonal, without any assertion about a path-object model.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

def Strict.discrete (s : Strict p) (d : Discrete A) : Discrete E :=
  Discrete.ofConstant fun l => s.determine (d.freeze (p.comp l)) rfl

def terminalDiscrete : Discrete one := Discrete.ofConstant fun _ => terminal _ _

def Strict.fiber (s : Strict p) (x : Hom one A) : Discrete (Sec.context p x) :=
  (s.pullback x).discrete terminalDiscrete

def Based.homDiscrete (r : Inverse (rs55 A)) (a b : Hom one A) :
    Discrete (Sec.context (Based.π a) b) := (Based.strict r a).fiber b

def diagonal (A : Double) : Hom A (prod A A) := pair (.id A) (.id A)

def equalityDiscrete (a b : Hom one A) :
    Discrete (Sec.context (diagonal A) (pair a b)) := by
  apply Discrete.ofConstant
  intro l
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  exact Prod.ext rfl ((congrArg Prod.fst (l.app z).property).trans
    (congrArg Prod.fst (l.app (z.1,constAt 0)).property).symm)

end RSTT.Simplicial.Families.Covariant
