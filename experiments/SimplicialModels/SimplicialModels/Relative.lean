import SimplicialModels.Parameters

/-!
# Unique relative fillers

When both restriction maps are isomorphisms, a horn over a specified
triangle fills uniquely even for a nonconstant displayed parameter.
-/
namespace RSTT.Simplicial.Families.Parameters
open Transfer Transfer.Double
universe u v w r
variable {W : Double.{w}} {V : Double.{r}} {E : Double.{u}} {X : Double.{v}}
  {p : Hom E X} {x : Full W X}

noncomputable section

private theorem cancel {A B : Double} {i : Hom A B} (e : Inverse i)
    {a b : Hom W A} (h : i.comp a = i.comp b) : a = b :=
  Hom.ext fun z => (Hom.at e.left _).symm.trans
    ((congrArg e.inv.app (Hom.at h z)).trans (Hom.at e.left _))

variable (t : Inverse (interpreted E)) (s : Inverse (interpreted X))

/-- The inverse in E lies over the right base diagram by uniqueness in X.
No given functorial choice of filling in the fibers is needed. -/
def relative (b : Sections p ((interpreted X).comp x)) : RelativeFill b := by
  have h : (interpreted E).comp (t.inv.comp b.map) = b.map :=
    congrArg (fun g => Hom.comp g b.map) t.right
  refine ⟨t.inv.comp b.map,(criterion _).mpr ⟨cancel s ?_,h⟩⟩
  apply Hom.ext
  intro i j z
  exact ((Hom.at (square p) (t.inv.app (b.map.app z))).symm.trans
    (congrArg (postAt _ p).app (Hom.at h z))).trans (Hom.at b.lies z)

include t in
theorem unique {b : Sections p ((interpreted X).comp x)} (y z : RelativeFill b) : y = z :=
  Sec.ext (cancel t (((criterion _).mp y.lies).2.trans ((criterion _).mp z.lies).2.symm))

theorem natural_fill (b : Sections p ((interpreted X).comp x)) (g : Hom V W) :
    (relative t s (x := x.comp g) (b.pull g)).map = (relative t s b).map.comp g := rfl

variable (C : Cat.{u,v}) (D : Cat.{w,r})

/-- Any map of vertically discrete ordinary nerves admits the construction. -/
def onNerves {U : Double} {p : Hom C.object D.object} {x : Full U D.object}
    (b : Sections p ((interpreted D.object).comp x)) : RelativeFill b :=
  relative (Nerve.inverse C) (Nerve.inverse D) b

end
end RSTT.Simplicial.Families.Parameters
