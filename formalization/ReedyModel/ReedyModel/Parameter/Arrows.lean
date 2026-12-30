import ReedyModel.Parameter.Segal
import ReedyModel.Parameter.Restriction
import ReedyModel.Parameter.Stages

/-!
# Two geometric implications at the split function types

Inhabitance of the two predicates agrees over every generalized element.
In particular it agrees over the generic element of each predicate.
Transposing a witness at those two inputs gives actual sections of the
two split function types. This makes no claim about the values chosen
by a syntactic interpreter.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

variable {E W : Double.{u}} (h : IsReedyFibrant (obj E))

/-- Stable probes are closed under dependent products, irrespective of the
number of variables in the telescope. -/
def Probes {X Y Z : Double.{u}} (A : TypeOver X) (p : Hom Y Z) :=
  ∀ {V W : Double.{u}} (e : Double.Equiv V (prod W X)),
    Stages.reads e A ↔ Triv (tensor (.id W) p)

theorem probesPi {X Y Z : Double.{u}} {p : Hom Y Z} (A : TypeOver X) (C : TypeOver A.total)
    (q : Probes C p) : Probes (TypeOver.pi A C) p :=
  fun e => (Stages.quantify e A C).trans (q (Stages.extend e A))

theorem probesContract {X : Double.{u}} (A : TypeOver X) : Probes (contract A) A.projection :=
  fun e => Stages.contraction e A

theorem probes : Probes (isSegal h) (composites h).projection :=
  probesPi (HornData.first h) _ (probesPi (HornData.second h) _ (probesPi (HornData.third h) _
    (probesPi (HornData.xy h) _ (probesPi (HornData.yz h) _ (probesContract (composites h))))))

theorem leftAt (g : Hom W terminal.{u}) :
    Nonempty ((isSegal h).pull g).Value ↔ Triv (tensor (.id W) (rs55 E)) :=
  (probes h (Stages.root g)).trans
  ((rectangleTest _).symm.trans (((Stages.compare W (compare h)).test).trans
    (rectangleTest _)))

abbrev restrictionTest := test (constant h) horn₂₁InSimplex

theorem criterionAt (g : Hom W terminal.{u}) :
    Nonempty ((isSegal h).pull g).Value ↔ Nonempty ((restrictionTest h).pull g).Value :=
  (leftAt h g).trans (rightAt h g).symm

def directions (A B : TypeOver terminal.{u})
    (t : ∀ {V : Double.{u}} (g : Hom V terminal.{u}),
      Nonempty (A.pull g).Value ↔ Nonempty (B.pull g).Value) :
    (arrow A B).Value × (arrow B A).Value :=
  ⟨lam ((t A.projection).mp ⟨fresh A⟩).some,
    lam ((t B.projection).mpr ⟨fresh B⟩).some⟩

def toRestriction : (arrow (isSegal h) (restrictionTest h)).Value :=
  (directions (isSegal h) (restrictionTest h) (fun g => criterionAt h g)).1

def fromRestriction : (arrow (restrictionTest h) (isSegal h)).Value :=
  (directions (isSegal h) (restrictionTest h) (fun g => criterionAt h g)).2

end
end RSTT.Simplicial.Split.Parameter.Pasting
