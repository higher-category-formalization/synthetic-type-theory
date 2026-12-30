import ReedyModel.Parameter.Objects

/-!
# Arbitrary stages of the restriction-equivalence predicate

The comparison is natural in the ambient stage. We keep the encoding of
both diagram spaces and use the actual restricted map on the newest
variable, including when the two ways of writing a name differ.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section
variable {W V E : Double.{u}} {I : Cube sig} {D F : Shape I}

theorem equivalent_pull (A C : TypeOver W) (f : Field A C) (g : Hom V W) :
    equivalent (A.pull g) (C.pull g) (f.pull (lift A.d.p A.name g)) =
      (equivalent A C f).pull g := by
  unfold equivalent
  erw [← TypeOver.pi_pull,contract_eq,contract_eq,← TypeOver.contractible_pull]
  unfold fiber
  erw [← TypeOver.sigma_pull]
  rfl

theorem useName {A C : Display admissible.{u}}
    {a a' : Hom W A.V} {c c' : Hom W C.V} (s : a = a') (t : c = c')
    (k : Hom A.E C.E)
    (f : Field ⟨A,a⟩ ⟨C,c⟩) (r : Field ⟨A,a'⟩ ⟨C,c'⟩)
    (u : f.map = k.comp (Sec.var A.p a).map)
    (v : r.map = k.comp (Sec.var A.p a').map) :
    equivalent ⟨A,a⟩ ⟨C,c⟩ f = equivalent ⟨A,a'⟩ ⟨C,c'⟩ r := by
  subst a' c'
  exact congrArg (equivalent _ _) (Sec.ext (u.trans v.symm))

theorem test_pull (A : TypeOver W) (i : Shape.Inclusion theory D F) (g : Hom V W) :
    test (A.pull g) i = (test A i).pull g := by
  refine Eq.trans ?_ (equivalent_pull (diagrams A F) (diagrams A D) (restrict A i) g)
  exact useName (A := Restriction.parameter F A.d.ok) (C := Restriction.parameter D A.d.ok)
    (Restriction.code_pull F A.d.p A.name g) (Restriction.code_pull D A.d.p A.name g)
    (Double.restrict (horizontal (inclusion i)) A.d.E) _ _ rfl rfl

def diagramSpace (D : Shape I) (E : Double.{u}) (g : Hom W terminal.{u}) :
    Double.Equiv (Restriction.space D (Split.forget E) g)
      (prod W (Double.power (horiz (shape D)) E)) where
  hom := ⟨fun z => z.val,fun _ _ _ => rfl⟩
  inv := Sec.extend (fst _ _) ⟨snd _ _,Restriction.uniqueCode _ _⟩
  left _ := rfl
  right _ := rfl

def restrictionSquare (E : Double.{u}) (g : Hom W terminal.{u}) :
    Comparison (Fibers.total (Restriction.morphism horn₂₁InSimplex (Split.forget E) g))
      (tensor (.id W) (rs55 E)) :=
  ⟨diagramSpace _ _ _,diagramSpace _ _ _,fun _ => rfl⟩

theorem rightAt (h : IsReedyFibrant (obj E)) (g : Hom W terminal.{u}) :
    Nonempty ((test (constant h) horn₂₁InSimplex).pull g).Value ↔
      Triv (tensor (.id W) (rs55 E)) := by
  rw [← test_pull]
  exact (Restriction.open_test horn₂₁InSimplex g (Restriction.constant_fib h)).trans
    ((rectangleTest _).symm.trans ((restrictionSquare E g).test.trans (rectangleTest _)))

end
end RSTT.Simplicial.Split.Parameter.Pasting
