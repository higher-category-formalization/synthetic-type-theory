import TriangulatedModel.SimplicialComputation

/-!
# A universal motive, locality witness and branch

The parameter first records the reflected type and the name of
a motive with a proof of simpliciality. A dependent product adds
a branch over the source of the unit. Solve the elimination problem
once at this parameter, including its identity proof.
-/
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


namespace Context

namespace Reflection
variable (D M : Display.{u})

def proven (M : Display.{u}) : Display.{u} :=
  ⟨M.isSimp.E,M.isSimp.E,𝟙 _,inferInstance⟩

abbrev parameters := D.reflection.params (proven M)
abbrev original : Family (parameters D M) := ⟨D,D.reflection.base (proven M)⟩
abbrev read := D.reflection.read (proven M)
abbrev motive : Family (original D M).reflection.total := ⟨M,read D M ≫ M.isSimp.p⟩

def evidence : (motive D M).isSimp.Value := ⟨read D M,rfl⟩

abbrev condition := (motive D M).pull (original D M).insertion
abbrev branches := Products.object (original D M).projection (condition D M).projection
abbrev forget := Products.display (original D M).projection (condition D M).projection
abbrev source := (original D M).pull (forget D M)
abbrev target := (source D M).reflection
abbrev name := (original D M).reflection.lift (forget D M)
abbrev family := (motive D M).pull (name D M)

def context := ((original D M).lift_square (forget D M)).flip.isoPullback

theorem context_fst :
    (context D M).hom ≫ pullback.fst (forget D M) (original D M).projection =
      (source D M).projection := IsPullback.isoPullback_hom_fst _

theorem context_snd :
    (context D M).hom ≫ pullback.snd (forget D M) (original D M).projection =
      (original D M).lift (forget D M) := IsPullback.isoPullback_hom_snd _

def premise : ((family D M).pull (source D M).insertion).Value :=
  ⟨(context D M).hom ≫ Products.ev (original D M).projection (condition D M).projection ≫ (condition D M).coord,by
    change (_ ≫ _ ≫ _) ≫ (condition D M).d.p =
      (source D M).insertion ≫ name D M ≫ (motive D M).name
    rw [Category.assoc,Category.assoc,(condition D M).square.w,← Category.assoc (Products.ev _ _),
      Products.ev_over,← Category.assoc,context_snd]
    change (original D M).lift (forget D M) ≫ (original D M).insertion ≫ _ = _
    rw [← Category.assoc,← Family.insertion_pull,Category.assoc]⟩

theorem solution : ∃ g : (family D M).Value, Nonempty
    (((family D M).pull (source D M).insertion).identity
      (substitute g (source D M).insertion) (premise D M)).Value := by
  have := (source D M).insertion_iso
  exact (family D M).elimination_problem (source D M).insertion
    (substitute (evidence D M) (name D M)) (premise D M)

def extend := (solution D M).choose
def compute := Classical.choice (solution D M).choose_spec

theorem extend_over : (extend D M).val ≫ M.p = name D M ≫ (motive D M).name :=
  (extend D M).2

theorem compute_left :
    (compute D M).val ≫ Contracts.src M.p = (source D M).insertion ≫ (extend D M).val :=
  Family.path_left _ _ _ (compute D M)

theorem compute_right : (compute D M).val ≫ Contracts.tgt M.p = (premise D M).val :=
  Family.path_right _ _ _ (compute D M)

end Reflection
end Context
end RSTT.Triangulated
