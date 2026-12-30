import ReedyModel.Parameter.Telescope

/-!
# The actual start used in the syntax of covariance

The shape called lo uses the equality with zero. The geometric A.27
test uses the intersection of this shape with the one-simplex. We
transport the parameter object and display along the comparison.
-/
namespace RSTT.Simplicial.Split.Parameter.Lower
open Transfer Double Families Families.Covariant Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

def inside : Shape.Inclusion theory Segal.lo Segal.line := ⟨.truth⟩
abbrev K := horiz (shape Segal.lo)
abbrev L := horiz (shape Segal.line)
abbrev i := horizontal (inclusion inside)

def lowFace : Double.Equiv Start.singleton K where
  hom := ⟨fun z => ⟨z.val,z.property.1,z.property.2.2⟩,fun _ _ _ => rfl⟩
  inv := ⟨fun z => ⟨z.val,z.property.1,True.intro,z.property.2⟩,fun _ _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

variable {X E : Double.{u}} (p : Hom E X)

def atPoint (X : Double.{u}) : Double.Equiv (Double.power K X) X :=
  (powerIso lowFace X).trans (Start.singletonPower X)

def source (X : Double.{u}) : Hom (Double.power L X) X :=
  (atPoint X).hom.comp (Double.restrict i X)

def inputs : Double.Equiv (Extension.Parameters i p) (Sec.context p (source X)) :=
  Start.change (atPoint E) (Telescope.identity _) (atPoint X) rfl rfl

def change : Double.Equiv (Extension.Parameters i p) (Extension.Parameters initialFace p) :=
  Start.change (powerIso lowFace E) (Telescope.identity _) (powerIso lowFace X) rfl rfl

def comparison : Comparison (Extension.display i p) (Extension.display initialFace p) :=
  ⟨Telescope.identity _,change p,fun _ => rfl⟩

theorem left (hp : Fib p) :
    Triv (Extension.display i p) ↔ IsReedyLeftFibration (map p) :=
  (rectangleTest _).symm.trans ((comparison p).test.trans (a27 p hp))

end
end RSTT.Simplicial.Split.Parameter.Lower
