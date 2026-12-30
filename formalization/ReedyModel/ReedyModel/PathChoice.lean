import ReedyModel.Diagonal

/-!
# A path choice preserving monic displays

When p is monic its relative diagonal is already an isomorphism.
Use that diagonal with the identity as reflexivity. Otherwise retain
the general Reedy factorization. The choice is made at each display
once, independently of its name.
-/
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Transfer.Double Families Transfer.Reedy
noncomputable section
universe u
variable {E B : Double.{u}} {p : Hom E B}

structure InjectiveDisplay (p : Hom E B) : Prop where
  inj : ∀ {m n}, Function.Injective (@p.app m n)

namespace InjectiveDisplay

theorem diagonal_inv (h : InjectiveDisplay p) :
    (diagonal p).comp (Sec.drop p p) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (h.inj z.property.symm))

def discrete (p : Hom E B) : Paths p := ⟨E,diagonal p,.id E,rfl⟩

theorem discrete_valid (h : InjectiveDisplay p) : Valid (discrete p) := by
  have t : IsIso (map (diagonal p)) :=
    ⟨map (Sec.drop p p),rfl,congrArg map h.diagonal_inv⟩
  constructor
  · change IsReedyFibration (map (diagonal p))
    rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
    exact fun _ _ _ _ => inferInstance
  · change IsReedyTrivialFibration (𝟙 (obj E))
    rw [isReedyTrivialFibration_iff_rlp_monomorphisms]
    exact fun _ _ _ _ => inferInstance

theorem diag (p : Hom E B) : InjectiveDisplay (diagonal p) :=
  ⟨fun {_ _ _ _} h => congrArg (fun x => x.val.1) h⟩

end InjectiveDisplay

def chosenPaths (hp : Fib p) : Paths p := by
  classical
  exact if InjectiveDisplay p then InjectiveDisplay.discrete p else (choose_paths hp).choose

theorem chosenPaths_valid (hp : Fib p) : Valid (chosenPaths hp) := by
  unfold chosenPaths
  split
  · exact InjectiveDisplay.discrete_valid (by assumption)
  · exact (choose_paths hp).choose_spec

theorem chosenPaths_injective (hp : Fib p) (h : InjectiveDisplay p) :
    InjectiveDisplay (chosenPaths hp).q := by
  rw [chosenPaths,ite_eq_left h]
  exact InjectiveDisplay.diag p

end
end RSTT.Simplicial.Split
