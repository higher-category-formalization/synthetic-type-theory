import Geometric.Composite

/-!
# Ordinary transformations from extension terms

Fix two maps of nerves. Form their global names in the function
object, impose them as the boundary of a directed arrow, and read a
term of that extension as an ordinary natural transformation. The two
constructions are inverse on actual terms with the given boundary.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families Diagrams
universe u v w r

namespace Directed
variable {A : Double.{u}} {B : Double.{v}} {F G : Hom A B}

def point (F : Hom A B) : Hom Families.one (Double.power A B) :=
  curry (F.comp (snd Families.one A))

def unitIn (A : Double) : Hom A (prod Families.one A) := pair (unique A) (.id A)

/-- The two endpoint sections after exchanging the parameters. -/
theorem read_data (F G : Hom A B) :
    Components.read (data (point F) (point G)) = (data F G).comp (snd Families.one A) := by
  unfold Components.read data
  rw [uncurry_curry,← curry_pre]
  apply congrArg curry
  apply Hom.ext
  intro m n z
  change ((if (toEnds.app z.2).val 0 = 0 then (point F).app z.1.1 else
    (point G).app z.1.1).app (top m n,z.1.2)) =
      if (toEnds.app z.2).val 0 = 0 then F.app z.1.2 else G.app z.1.2
  split <;> rfl

abbrev InPower (F G : Hom A B) := Arrows (point F) (point G)

def applyTo (t : InPower F G) : Arrows F G := by
  refine asFill ⟨(Components.read t.map).comp (unitIn A), ?_⟩
  have e := ((Components.read_restrict (i := edge) t.map).symm.trans
    (congrArg Components.read (asLift t).lies)).trans (read_data F G)
  exact congrArg (fun g => Hom.comp g (unitIn A)) e

def abstract (t : Arrows F G) : InPower F G := by
  refine asFill ⟨Components.pack (t.map.comp (snd Families.one A)), ?_⟩
  have e : (restrict edge B).comp (t.map.comp (snd Families.one A)) =
      Components.read (data (point F) (point G)) :=
    (congrArg (fun g => Hom.comp g (snd Families.one A)) (asLift t).lies).trans (read_data F G).symm
  exact (Components.pack_restrict _).symm.trans
    ((congrArg Components.pack e).trans (Components.pack_read _))

theorem apply_abstract (t : Arrows F G) : applyTo (abstract t) = t :=
  Sec.ext (congrArg (fun g => Hom.comp g (unitIn A))
    (Components.read_pack (t.map.comp (snd Families.one A))))

theorem abstract_apply (t : InPower F G) : abstract (applyTo t) = t := by
  have e : ((Components.read t.map).comp (unitIn A)).comp (snd Families.one A) = Components.read t.map :=
    Hom.ext fun z => congrArg (Components.read t.map).app
      (Prod.ext (Hom.at (terminal (unique _) (fst Families.one A)) z) rfl)
  exact Sec.ext ((congrArg Components.pack e).trans (Components.pack_read t.map))

end Directed

namespace Nerves
variable {C : Cat.{u,v}} {D : Cat.{w,r}} {F G : Hom C.object D.object}

def transfer (t : Directed.InPower F G) : Transformation (toFunctor F) (toFunctor G) :=
  toNat (Directed.ofTerm (Directed.applyTo t))

def realize (t : Transformation (toFunctor F) (toFunctor G)) : Directed.InPower F G :=
  Directed.abstract (ofNat t).term

theorem transfer_realize (t : Transformation (toFunctor F) (toFunctor G)) :
    transfer (realize t) = t := by
  unfold transfer realize
  rw [Directed.apply_abstract, Directed.ofTerm_term, toNat_ofNat]

theorem realize_transfer (t : Directed.InPower F G) : realize (transfer t) = t := by
  unfold realize transfer
  rw [ofNat_toNat, Directed.term_ofTerm, Directed.abstract_apply]

end Nerves
end RSTT.Simplicial.Transfer.Geometric
