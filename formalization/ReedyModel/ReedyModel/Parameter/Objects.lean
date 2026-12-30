import ReedyModel.Transfer

/-!
# Interpreting restriction and its equivalence predicate

A parameter is a split family, including both its display and its name.
Changing the ambient object only reindexes the name. Computation of the
restriction test uses the chosen Π, Σ, identity and extension operations.
-/
namespace RSTT.Simplicial.Split.Parameter
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces

universe u
noncomputable section
variable {X W E B : Double.{u}} {I : Cube sig} {D F : Shape I}

def constant {E : Double.{u}} (h : IsReedyFibrant (obj E)) : TypeOver terminal.{u} :=
  ⟨⟨_,_,Split.forget E,Restriction.constant_fib h⟩,.id _⟩

variable (A : TypeOver X)
def fresh : (A.pull A.projection).Value := Sec.var _ _

def arrow (C : TypeOver X) := TypeOver.pi A (C.pull A.projection)

def diagrams (D : Shape I) : TypeOver X :=
  TypeOver.extension (.ofEmpty D)
    (A.pull (fst X (horiz (shape D)))) (Restriction.noneOn D A.name)

def contract : TypeOver X :=
  TypeOver.sigma A <| TypeOver.pi (A.pull A.projection) <|
    TypeOver.identity ((A.pull A.projection).pull (A.pull A.projection).projection)
      ((fresh A).pull (A.pull A.projection).projection) (fresh (A.pull A.projection))

theorem contract_eq : contract A = TypeOver.contractible A := rfl

variable (C : TypeOver X)

abbrev Field := (C.pull A.projection).Value

def fiber (f : Field A C) : TypeOver C.total :=
  TypeOver.sigma (A.pull C.projection) <|
    TypeOver.identity ((C.pull C.projection).pull (A.pull C.projection).projection)
      (f.pull (lift A.d.p A.name C.projection))
      ((fresh C).pull (A.pull C.projection).projection)

def equivalent (f : Field A C) : TypeOver X :=
  TypeOver.pi C (contract (fiber A C f))

variable (i : Shape.Inclusion theory D F)

def restrict : Field (diagrams A F) (diagrams A D) :=
  Restriction.morphism i A.d.p A.name

def test : TypeOver X :=
  equivalent (diagrams A F) (diagrams A D) (restrict A i)

theorem diagram_eq (D : Shape I) :
    diagrams A D = ⟨Restriction.parameter D A.d.ok,Restriction.code D A.d.p A.name⟩ := rfl

theorem diagram_pull (D : Shape I) (g : Hom W X) :
    diagrams (A.pull g) D = (diagrams A D).pull g :=
  congrArg (Family.mk (Restriction.parameter D A.d.ok)) (Restriction.code_pull D _ _ _)

theorem restriction_at (i : Shape.Inclusion theory D F) :
    (restrict A i).map =
      (Double.restrict (horizontal (inclusion i)) A.d.E).comp (fresh (diagrams A F)).map :=
  rfl

theorem test_eq : test A i = Restriction.test i A.name A.d.ok := rfl

theorem tested (h : IsReedyFibrant (obj E)) :
    Nonempty (test (constant h) horn₂₁InSimplex).Value ↔ IsSegalSpace (obj E) :=
  Restriction.transfer55 h

end
end RSTT.Simplicial.Split.Parameter
