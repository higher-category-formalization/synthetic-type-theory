import TriangulatedModel.ModalPaths
import TriangulatedModel.Box
import TriangulatedModel.CodeTerms

/-!
# Axiom 3 for modal types in a locked context

The comparison is chosen at the display, independently of the
endpoints. It is interpreted on the identity family of introduced
terms, with the boxed identity as target.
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

variable {Γ Δ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ)) (Q : Factor μ A)

abbrev PathFactor := Universe.Split.Replacement
  (Over.mk ((read μ).map (Identity.eval A.d.p)))

variable (R : PathFactor μ A)

abbrev Action := { m : leftPath A.d.p Q ⟶ R.q //
  atRefl A.d.p Q ≫ m.left = rightRefl A.d.p R }

def action : Action μ A Q R :=
  ⟨(comparison A.d.p Q R (stable μ)).choose,(comparison A.d.p Q R (stable μ)).choose_spec⟩

variable (a b : A.Value)

abbrev idSource := (boxAt μ A Q).identity (introAt μ A Q a) (introAt μ A Q b)
abbrev boxTarget := boxAt μ (A.identity a b) R
abbrev pathName : Γ ⟶ (read μ).obj (pullback A.d.p A.d.p) := name μ (A.identity a b)

theorem pathName_endpoints :
    pathName μ A a b ≫ Modal.Paths.endpoints A.d.p Q = (idSource μ A Q a b).name := by
  apply pullback.hom_ext (f := Q.q.hom) (g := Q.q.hom)
  · change (_ ≫ _) ≫ Identity.left Q.q.hom = _
    rw [Category.assoc,first_endpoint,← Category.assoc]
    change ((adj μ).homEquiv _ _ (A.identity a b).name ≫ _) ≫ _ = _
    rw [← Adjunction.homEquiv_naturality_right]
    have e : (A.identity a b).name ≫ Identity.left A.d.p = a.val := pullback.lift_fst _ _ _
    rw [e]
    exact (pullback.lift_fst _ _ _).symm
  · change (_ ≫ _) ≫ Identity.right Q.q.hom = _
    rw [Category.assoc,second_endpoint,← Category.assoc]
    change ((adj μ).homEquiv _ _ (A.identity a b).name ≫ _) ≫ _ = _
    rw [← Adjunction.homEquiv_naturality_right]
    have e : (A.identity a b).name ≫ Identity.right A.d.p = b.val := pullback.lift_snd _ _ _
    rw [e]
    exact (pullback.lift_snd _ _ _).symm

def pathValue (t : (idSource μ A Q a b).Value) : Γ ⟶ (leftPath A.d.p Q).left :=
  pullback.lift (pathName μ A a b) t.val ((pathName_endpoints μ A Q a b).trans t.2.symm)

theorem pathValue_first (t : (idSource μ A Q a b).Value) :
    pathValue μ A Q a b t ≫ (leftPath A.d.p Q).hom = pathName μ A a b :=
  pullback.lift_fst _ _ _

theorem pathValue_second (t : (idSource μ A Q a b).Value) :
    pathValue μ A Q a b t ≫ toPath A.d.p Q = t.val := pullback.lift_snd _ _ _

def applyPath (m : Action μ A Q R) (t : (idSource μ A Q a b).Value) :
    (boxTarget μ A R a b).Value :=
  ⟨pathValue μ A Q a b t ≫ m.val.left,by
    change (_ ≫ _) ≫ R.q.hom = _
    rw [Category.assoc,Over.w,pathValue_first]
    rfl⟩

theorem axiom3 (m : Action μ A Q R) :
    (∃ w : Γ ⟶ Fibers.isEquiv m.val, w ≫ Fibers.proof m.val = pathName μ A a b) ∧
    trivialFibrations _ (pullback.fst (pathName μ A a b) (Fibers.proof m.val)) :=
  internal A.d.p Q R (stable μ) m.2 _

theorem apply_refl (m : Action μ A Q R) :
    applyPath μ A Q R a a m ((boxAt μ A Q).refl (introAt μ A Q a)) =
      introAt μ (A.identity a a) R (A.refl a) := by
  let t := (boxAt μ A Q).refl (introAt μ A Q a)
  have e : pathValue μ A Q a a t = (adj μ).homEquiv _ _ a.val ≫ atRefl A.d.p Q := by
    apply pullback.hom_ext (f := Modal.Paths.endpoints A.d.p Q) (g := Identity.eval Q.q.hom)
    · change _ ≫ (leftPath A.d.p Q).hom = _ ≫ (leftPath A.d.p Q).hom
      rw [pathValue_first,Category.assoc,firstPath,← Adjunction.homEquiv_naturality_right]
      have r : (A.identity a a).name = a.val ≫ Identity.diagonal A.d.p := by
        have c : (a.val ≫ Identity.refl A.d.p) ≫ Identity.eval A.d.p =
            (A.identity a a).name := (A.refl a).2
        rw [Category.assoc,Identity.refl_over] at c
        exact c.symm
      exact congrArg ((adj μ).homEquiv _ _) r
    · change _ ≫ toPath A.d.p Q = _ ≫ toPath A.d.p Q
      rw [pathValue_second,Category.assoc,secondPath,← Category.assoc]
      rfl
  apply Subtype.ext
  change pathValue μ A Q a a t ≫ m.val.left =
    (adj μ).homEquiv _ _ (a.val ≫ Identity.refl A.d.p) ≫ R.i.left
  rw [e,Category.assoc,m.2,rightRefl,Adjunction.homEquiv_naturality_right,Category.assoc]

end Context.Locked
end RSTT.Triangulated
