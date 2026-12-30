import FamilyTransfer.NerveYoneda.Transport

/-! The covariant Hom family C(x,−) has the coslice as its category of elements. -/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

variable {C : Cat.{u,v}}

def represent (x : C.Obj) : Family.{u,v,v} C where
  obj y := Between C x y
  map f a := a.seq f
  id _ := Between.right
  seq f g a := (Between.assoc a f g).symm

def precompose {x y : C.Obj} (f : Between C x y) : Family.NatMap (represent y) (represent x) where
  app _ g := f.seq g
  natural _ _ := Between.assoc _ _ _

end RSTT.Simplicial.Transfer.NerveYoneda
