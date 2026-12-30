import Diagrams.Split.Restriction
import ReedyModel.Equivalence
import Reedy.Segal

/-! A.21 from the internal restriction-equivalence side of 5.5. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

namespace Restriction
variable {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)
  (a : Hom X B)

theorem fib (hp : Fib p) : Fib (Fibers.total (morphism i p a)) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr (shape_fibration i _ hp)
  apply (c.fib _).mp
  rw [fibration_iff,← trivialCofibrations_rlp]
  apply fromTests
  intro W Z j hj
  obtain ⟨_,_⟩ := (mem_trivialCofibrations_iff _).mp hj
  exact lifts i j p a ((lifting _ _).mpr inferInstance)

theorem trivial_iff (hp : Fib p) :
    Levelwise (Fibers.total (morphism i p a)) ↔ Triv (Fibers.total (morphism i p a)) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr (fib i a hp)
  unfold Levelwise Triv
  rw [← c.weak,← weakEquivalence_iff,← c.triv,mem_trivialFibrations_iff]
  exact ⟨fun h => ⟨inferInstance,h⟩,And.right⟩

def parameter (D : Shape I) (hp : Fib p) : Display admissible.{u} :=
  ⟨_,_,maps D p,shape_fibration _ p hp⟩

def fibers (_i : Shape.Inclusion theory D F) (hp : Fib p) : Display admissible.{u} :=
  ⟨_,_,sum (maps F p) (paths (parameter D hp)).q,
    sum_fib (parameter F hp).ok (paths_valid _).endpoints⟩

abbrev Equivalence (hp : Fib p) :=
  Fibers.equivSection (paths (parameter D hp)) (morphism i p a) (paths (fibers i hp))

theorem open_test (hp : Fib p) :
    Nonempty (Equivalence i a hp) ↔ Triv (Fibers.total (morphism i p a)) :=
  (Fibers.equiv_iff _ (parameter F hp).ok (paths_valid _) (paths_valid _)).trans
    (trivial_iff i a hp)

def contextIso (D : Shape I) (E : Double.{u}) :
    obj (space D (Split.forget E) (.id terminal)) ≅ obj (Pow (shape D) E) where
  hom := map (value D _ _)
  inv := map (constantInverse D E)
  hom_inv_id := congrArg map (left_inverse D E)
  inv_hom_id := by ext x y z; rfl

def compare (E : Double.{u}) :
    CategoryTheory.Arrow.mk (map (Fibers.total (morphism horn₂₁InSimplex (Split.forget E) (.id terminal))))
      ≅ CategoryTheory.Arrow.mk (map (rs55 E)) :=
  CategoryTheory.Arrow.isoMk (contextIso _ _) (contextIso _ _) (by ext x y z; rfl)

def terminalObject : IsTerminal (obj terminal.{u}) :=
  IsTerminal.ofUniqueHom (fun Z => express (Split.forget (dataOf Z))) (by
    intro Z f; ext x y z; exact Subsingleton.elim (α := PUnit.{u+1}) _ _)

theorem constant_fib (h : IsReedyFibrant (obj E)) : Fib (Split.forget E) :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObject _).mpr h

theorem transfer55 (h : IsReedyFibrant (obj E)) :
    Nonempty (Equivalence horn₂₁InSimplex (.id terminal) (constant_fib h)) ↔
      IsSegalSpace (obj E) := by
  rw [open_test,shape_a21, and_iff_right h]
  exact trivial_iso (compare E)

end Restriction

end
end RSTT.Simplicial.Split
