import ReedyModel.Parameter.Objects

/-!
# External type and dependent family parameters

An assignment over W is exactly an X over W and a Y over W.X. Pullback
acts on both names. It does not require smallness or a chosen classifier
of all Reedy fibrations.
-/
namespace RSTT.Simplicial.Split.Parameter
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

structure Assignment (W : Double.{u}) where
  X : TypeOver W
  Y : TypeOver X.total

namespace Assignment
variable {W V U E F : Double.{u}} (a : Assignment W)

def pull (g : Hom V W) : Assignment V :=
  ⟨a.X.pull g,a.Y.pull (lift a.X.d.p a.X.name g)⟩

theorem pull_id : a.pull (.id W) = a := rfl

theorem pull_comp (g : Hom V W) (h : Hom U V) :
    (a.pull g).pull h = a.pull (g.comp h) := rfl

def fiber (x : a.X.Value) : TypeOver W := a.Y.pull (graph x)

theorem fiber_pull (x : a.X.Value) (g : Hom V W) :
    (a.pull g).fiber (x.pull g) = (a.fiber x).pull g := rfl

theorem fiber_newest : (a.pull a.X.projection).fiber (fresh a.X) = a.Y := rfl

theorem fiber_congr {x y : a.X.Value} (e : x.map = y.map) :
    a.fiber x = a.fiber y := congrArg a.fiber (Sec.ext e)

def sections : TypeOver W := TypeOver.pi a.X a.Y

theorem sections_pull (g : Hom V W) :
    (a.pull g).sections = a.sections.pull g := TypeOver.pi_pull _ _ _

/-- No inhabitant of E or of one of the fibers is selected. -/
def external (h : IsReedyFibrant (obj E)) {p : Hom F E} (hp : Fib p) :
    Assignment terminal.{u} :=
  ⟨constant h,⟨⟨_,_,p,hp⟩,(fresh (constant h)).map⟩⟩

theorem at_input (h : IsReedyFibrant (obj E)) {p : Hom F E} (hp : Fib p)
    (x : Hom W E) :
    ((external h hp).pull (Split.forget W)).fiber ⟨x,rfl⟩ = ⟨⟨_,_,p,hp⟩,x⟩ := rfl

end Assignment
end
end RSTT.Simplicial.Split.Parameter
