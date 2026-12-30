import TriangulatedModel.PathAction
import TriangulatedModel.ModalCode

/-!
# Small boxed types and modal identities

Use the replacement of the image of the generic display. This makes
the replacement independent of the context. The comparison on
identities, including its proof of equivalence, stays small.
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

open RSTT.LICS
namespace Context.Locked
open ModeAction Modal.Paths

variable (μ : Mode)
local instance : Fibration Universe.generic.{u} := Universe.fibration

def boundedFactor (D : Display.{u+1}) (h : D.Bounded) :
    Universe.Split.Replacement (Over.mk ((read μ).map D.p)) :=
  Modal.named (stable μ) (Modal.smallFactor (stable μ) (bounded μ)) (D.names h)

theorem bounded_box (D : Display.{u+1}) (h : D.Bounded) :
    (boxed μ D (boundedFactor μ D h)).Bounded :=
  Universe.small_pullback (Modal.decode (stable μ) (bounded μ) (D.names h)) Universe.small

variable {Γ Δ : Cubes.{u+1}} (A : Family ((lock μ).obj Γ)) (h : A.d.Bounded)

abbrev smallBox := boxAt μ A (boundedFactor μ A.d h)

def smallCode := (smallBox μ A h).classify (bounded_box μ A.d h)

theorem smallCode_subst (f : Δ ⟶ Γ) :
    smallCode μ (subst μ A f) h = change (smallCode μ A h) f := by
  apply Subtype.ext
  let r := (boxed μ A.d (boundedFactor μ A.d h)).name (bounded_box μ A.d h)
  change name μ (subst μ A f) ≫ r = f ≫ name μ A ≫ r
  rw [name_subst,Category.assoc]

abbrev smallAction := action μ A (boundedFactor μ A.d h) (boundedFactor μ A.d.identity h.identity)

theorem smallProof : Universe.HasCode (Fibers.proof (smallAction μ A h).val) := by
  have := left_fibration A.d.p (boundedFactor μ A.d h)
  exact (Universe.recognized _).mpr
    ⟨Universe.small_isEquiv
      (Universe.small_pullback (IsPullback.of_hasPullback _ _).flip
        (Universe.small_eval (bounded_box μ A.d h)))
      (bounded_box μ A.d.identity h.identity) _,Fibers.proof_fibration _⟩

def smallIsEquiv (a b : A.Value) : Family Γ :=
  ⟨⟨_,_,Fibers.proof (smallAction μ A h).val,((Universe.recognized _).mp (smallProof μ A h)).2⟩,
    pathName μ A a b⟩

theorem genericProof :
    ∃ w : (read μ).obj (pullback A.d.p A.d.p) ⟶ Fibers.isEquiv (smallAction μ A h).val,
      w ≫ Fibers.proof (smallAction μ A h).val = 𝟙 _ :=
  (internal A.d.p _ _ (stable μ) (smallAction μ A h).2 (𝟙 _)).1

def smallAxiom3 (a b : A.Value) : (smallIsEquiv μ A h a b).Value :=
  ⟨pathName μ A a b ≫ (genericProof μ A h).choose,by
    change (_ ≫ _) ≫ Fibers.proof (smallAction μ A h).val = pathName μ A a b
    rw [Category.assoc,(genericProof μ A h).choose_spec,Category.comp_id]⟩

theorem smallAxiom3_subst (a b : A.Value) (f : Δ ⟶ Γ) :
    (smallAxiom3 μ (subst μ A f) h (substitute a ((lock μ).map f))
      (substitute b ((lock μ).map f))).val = f ≫ (smallAxiom3 μ A h a b).val := by
  change pathName μ (subst μ A f) _ _ ≫ (genericProof μ A h).choose =
    f ≫ pathName μ A a b ≫ (genericProof μ A h).choose
  rw [pathName_subst,Category.assoc]

theorem smallIsEquiv_bounded (a b : A.Value) : (smallIsEquiv μ A h a b).d.Bounded :=
  ((Universe.recognized _).mp (smallProof μ A h)).1

end Context.Locked
end RSTT.Triangulated
