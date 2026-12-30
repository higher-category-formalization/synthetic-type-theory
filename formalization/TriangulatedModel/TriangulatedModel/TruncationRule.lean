import TriangulatedModel.TruncationBinders

/-! # The dependent pair of the inclusion and the two truncation laws -/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Truncation
open Universe

open HomotopyPushout HomotopyPushout.Section HomotopyPushout.Substitution Universe.Split
namespace Rule
variable {B : Cubes.{u+1}} (A : Over B) [Fibration A.hom]

open Context

abbrev assumptions := FiberMap.family (premise A) (𝟙 _)
abbrev results := FiberMap.family (conclusion A) (𝟙 _)
abbrev condition := Context.arrow (assumptions A) (results A)
abbrev implication := FiberMap.term (solution A) (𝟙 _)

theorem apply_beta (h : (assumptions A).Value) :
    ((assumptions A).app _ (implication A) h).val = h.val ≫ (exists_witness A).choose :=
  FiberMap.apply _ _ _

abbrev elimination := (D A).pi (condition A)
abbrev abstraction := (D A).lam (condition A) (implication A)
abbrev tail := (P A).sigma (elimination A)
abbrev type := (L A).sigma (tail A)

theorem motive_beta (d : (D A).Value) :
    (D A).app (condition A) (abstraction A) d =
      substitute (implication A) ((D A).graph d) :=
  (D A).app_beta _ _ _

def mapTerm : (L A).Value :=
  ⟨(Binary.quoted (unit A) (Over.mk (𝟙 B))).left,Over.w _⟩

abbrev chooseMap := (L A).graph (mapTerm A)
abbrev property := (P A).pull (chooseMap A)

def propertyTerm : (property A).Value :=
  ⟨proof (T A).hom (property A).name,proof_eq _ _⟩

abbrev body := (elimination A).pull ((P A).lift (chooseMap A))
abbrev withProof := (property A).graph (propertyTerm A)
abbrev proofTerm := substitute (substitute (abstraction A) ((P A).lift (chooseMap A))) (withProof A)
abbrev pairTerm := (property A).pack (body A) (propertyTerm A) (proofTerm A)

def tailTerm : ((tail A).pull (chooseMap A)).Value :=
  ⟨(pairTerm A).val,(pairTerm A).2.trans ((P A).encode_pull (elimination A) (chooseMap A))⟩

def term : (type A).Value := (L A).pack (tail A) (mapTerm A) (tailTerm A)

theorem map_beta : (L A).first (tail A) (term A) = mapTerm A := Family.first_beta _ _ _ _

theorem tail_beta :
    ((L A).second (tail A) (term A)).val = (pairTerm A).val := Family.second_beta _ _ _ _

theorem property_beta :
    (property A).first (body A) (pairTerm A) = propertyTerm A := Family.first_beta _ _ _ _

theorem proof_beta :
    ((property A).second (body A) (pairTerm A)).val = (proofTerm A).val :=
  Family.second_beta _ _ _ _

theorem change {C : Cubes.{u+1}} (k : C ⟶ B) :
    ((L A).pull k).pack ((tail A).pull ((L A).lift k))
      (substitute (mapTerm A) k) ((L A).secondChange (tail A) (mapTerm A) (tailTerm A) k) =
      (L A).sumChange (tail A) (term A) k :=
  Family.pack_pull _ _ _ _ _

end Rule
end Truncation
end RSTT.Triangulated
