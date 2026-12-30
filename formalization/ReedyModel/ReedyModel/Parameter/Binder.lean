import ReedyModel.Parameter.Objects

/-!
# Testing an extension into a constant object

All operations retain the split display. A map into the comprehension is
exactly a base point and a diagram restricting to the prescribed boundary.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section
variable {W V E : Double.{u}}
  (h : IsReedyFibrant (obj E)) {I : Cube sig} {D F : Shape I}
  (i : Shape.Inclusion theory D F) (b : Hom (prod W (horiz (shape D))) E)

def objType (W : Double.{u}) := (constant h).pull (Split.forget W)

def assign (g : Hom V W) (x : Hom V E) : Hom V (objType h W).total :=
  Sec.extend g ⟨x,rfl⟩

def element (W : Double.{u}) : Hom (objType h W).total E := (fresh _).map

abbrev weight {I : Cube sig} (K : Shape I) := horiz (shape K)

def ext : TypeOver W := TypeOver.extension i (objType h (prod W (weight F))) ⟨b,rfl⟩

def openAt (g : Hom V (ext h i b).total) : Hom (prod V (weight F)) E :=
  uncurry ((fresh (ext h i b)).map.comp g)

theorem wall (g : Hom V (ext h i b).total) :
    (openAt h i b g).comp (base V (horizontal (inclusion i))) =
      b.comp (over ((ext h i b).projection.comp g) (weight D)) := by
  let k := (ext h i b).projection.comp g
  let d : Sec (Split.forget E)
      ((Split.forget (prod W (weight F))).comp (base W (horizontal (inclusion i)))) := ⟨b,rfl⟩
  have l := ((fresh (ext h i b)).pull g).lies
  exact (Extension.classify _ |>.mp (l.trans (Extension.name_pull
    (i := horizontal (inclusion i)) (a := Split.forget (prod W (weight F))) d k).symm)).2

variable (g : Hom V W) (f : Hom (prod V (weight F)) E)
  (r : f.comp (base V (horizontal (inclusion i))) = b.comp (over g (weight D)))

def fill : Hom V (ext h i b).total := by
  let d : Sec (Split.forget E)
      ((Split.forget (prod W (weight F))).comp (base W (horizontal (inclusion i)))) := ⟨b,rfl⟩
  refine Sec.extend g (p := (ext h i b).d.p) (a := (ext h i b).name) ⟨curry f,?_⟩
  refine Eq.trans ?_ (Extension.name_pull (i := horizontal (inclusion i))
    (a := Split.forget (prod W (weight F))) d g)
  apply (Extension.classify _).mpr
  exact ⟨rfl,(congrArg (fun t => Hom.comp t (base V (horizontal (inclusion i))))
    (uncurry_curry f)).trans r⟩

theorem fill_proj : (ext h i b).projection.comp (fill h i b g f r) = g := rfl

theorem fill_open : openAt h i b (fill h i b g f r) = f := uncurry_curry _

theorem inject {x y : Hom V (ext h i b).total}
    (p : (ext h i b).projection.comp x = (ext h i b).projection.comp y)
    (q : openAt h i b x = openAt h i b y) : x = y :=
  Family.unique (ext h i b) p
    (congrArg (Element.mk (ext h i b).d) (uncurry_inj q))

end
end RSTT.Simplicial.Split.Parameter.Pasting
