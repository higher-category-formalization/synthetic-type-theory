import Diagrams.Split.Names

/-! Dependent pairs over the same parameters as the dependent product. -/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u
variable {B E U F X W : Double.{u}} {p : Hom E B} {q : Hom F U}
  {a : Hom X B} {b : Hom (Sec.context p a) U}

def tuple (x : Sec p a) (y : Sec q (b.comp (graph x))) :
    Sec (sum p q) (encode b).map :=
  ⟨Sec.extend ((toGeneric b).comp (graph x))
    ⟨y.map, y.lies.trans (congrArg (fun k => Hom.comp k (graph x)) (compute b).symm)⟩,rfl⟩

def first (z : Sec (sum p q) (encode b).map) : Sec p a :=
  ⟨(Sec.var p (proj p U)).map.comp ((inner p q).comp z.map),by
    apply Hom.ext; intro m n x
    exact (z.map.app x).val.1.property.trans (congrArg (proj p U).app (Hom.at z.lies x))⟩

def second (z : Sec (sum p q) (encode b).map) : Sec q (b.comp (graph (first z))) :=
  ⟨(Sec.var q (ev p U)).map.comp z.map,by
    apply Hom.ext; intro m n x
    have eq : (z.map.app x).val.1 = (toGeneric b).app ((graph (first z)).app x) :=
      Subtype.ext (Prod.ext (Hom.at z.lies x) rfl)
    exact (z.map.app x).property.trans ((congrArg (ev p U).app eq).trans
      (Hom.at (compute b) ((graph (first z)).app x)))⟩

theorem first_tuple (x : Sec p a) (y : Sec q (b.comp (graph x))) :
    first (tuple x y) = x := rfl

theorem second_tuple (x : Sec p a) (y : Sec q (b.comp (graph x))) :
    second (tuple x y) = y := rfl

theorem sumEta (z : Sec (sum p q) (encode b).map) :
    tuple (first z) (second z) = z := by
  apply Sec.ext; apply Hom.ext; intro m n x
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Hom.at z.lies x).symm rfl)) rfl)

theorem tuple_natural (x : Sec p a) (y : Sec q (b.comp (graph x))) (g : Hom W X) :
    (tuple (b := b.comp (lift p a g)) (x.pull g) (y.pull g)).map = (tuple x y).map.comp g := by
  apply Hom.ext; intro m n z
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Hom.at (name_pull b g) z) rfl)) rfl)

end RSTT.Simplicial.Split
