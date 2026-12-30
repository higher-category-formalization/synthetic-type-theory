import Diagrams.Extension

/-! The horizontal interval and its two endpoint inclusions. -/
namespace RSTT.Simplicial.Transfer.Geometric
open Double

abbrev simplexAt (d : Nat) := horiz (standard d)
abbrev intervalObject := simplexAt 1

variable {m : Nat}

def constAt {d : Nat} (i : Fin (d+1)) : Arrow m d := ⟨fun _ => i,fun _ => Fin.le_refl _⟩

def pinAt (A : Double) (i : Fin 2) : Hom A (prod A intervalObject) where
  app x := (x,constAt i)
  nat _ _ _ := rfl

end RSTT.Simplicial.Transfer.Geometric
