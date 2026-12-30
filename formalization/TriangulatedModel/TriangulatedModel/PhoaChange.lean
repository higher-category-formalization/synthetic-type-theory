import TriangulatedModel.PhoaRule

/-! # Laws in all contexts and strict substitution of the two proof terms -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
open Binder Restriction
variable {X Y : Cubes.{u}}

theorem form_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    form (change f p) (p ≫ i) = (form f i).pull p := by
  change Id (atArg _ _) (join (atArg _ (p ≫ lo _)) (meet (atArg _ (p ≫ hi _)) _)) = _
  rw [app_pull,app_pull,app_pull,← meet_pull,← join_pull,id_pull]

theorem low_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    low (change f p) (p ≫ i) = (low f i).pull p := by
  change Le (meet (atArg _ (p ≫ hi _)) _) (atArg _ _) = _
  rw [app_pull,app_pull,← meet_pull,le_pull]

theorem upper_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    high (change f p) (p ≫ i) = (high f i).pull p := by
  change Le (atArg _ _) (atArg _ (p ≫ hi _)) = _
  rw [app_pull,app_pull,le_pull]

theorem const_pull {A B : Family X} {A' B' : Family Y} {p : Y ⟶ X} (e : A' = A.pull p)
    (h : B' = B.pull p) : A'.sigma (B'.pull A'.projection) = (A.sigma (B.pull A.projection)).pull p := by
  apply (lifted e).sigma
  subst B'
  apply congrArg (Family.mk B.d)
  change A'.projection ≫ p ≫ B.name = Binder.lift e ≫ A.projection ≫ B.name
  rw [← Category.assoc (Binder.lift e),(lifted e).base,Category.assoc]

theorem both_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    both (change f p) (p ≫ i) = (both f i).pull p :=
  const_pull (low_pull f i p) (upper_pull f i p)

theorem via_mono {A : Family X} {A' : Family Y} {p : Y ⟶ X}
    (e : A' = A.pull p) (h : Mono A.d.p) (s : A.Value) (t : A'.Value) : Over s t p := by
  subst A'
  have k : t = substitute s p :=
    Subtype.ext ((cancel_mono A.d.p).mp (t.2.trans (substitute s p).2.symm))
  subst t
  rfl

theorem proof_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    Over (proofAt f i) (proofAt (change f p) (p ≫ i)) p :=
  via_mono (form_pull f i p) id_mono _ _

theorem pair_mono : Mono (axis.{u}.identity.sigma axis.identity).p := by
  have := id_mono.{u}
  change Mono (axis.identity.output axis.identity ≫ axis.identity.input axis.identity)
  infer_instance

theorem bound_pull (f : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    Over (boundAt f i) (boundAt (change f p) (p ≫ i)) p :=
  via_mono (both_pull f i p) pair_mono _ _

variable (p : Y ⟶ X)

abbrev fnLift := Binder.lift (fn_pull p)
abbrev argLift := step (fnLift p)

theorem variable_pull : variableAt Y = change (variableAt X) (fnLift p) :=
  Subtype.ext (eq_of_heq (Element.mk.inj (lifted (fn_pull p)).term).2)

theorem function_pull : function Y = change (function X) (argLift p) := by
  apply Subtype.ext
  dsimp only [function,change]
  rw [variable_pull]
  change _ ≫ fnLift p ≫ (variableAt X).val =
      step (fnLift p) ≫ (I _).projection ≫ (variableAt X).val
  rw [step_proj_assoc]

theorem argument_pull : argument Y = argLift p ≫ argument X := (step_coord _).symm

theorem normalBody_pull : form (function Y) (argument Y) =
    (form (function X) (argument X)).pull (argLift p) := by
  rw [function_pull p,argument_pull p,form_pull]

theorem unaryBody_pull : both (function Y) (argument Y) =
    (both (function X) (argument X)).pull (argLift p) := by
  rw [function_pull p,argument_pull p,both_pull]

theorem normalType_pull : normalType Y = (normalType X).pull p :=
  (lifted (fn_pull p)).pi ((step_along (fnLift p)).pi (normalBody_pull p))

theorem unaryType_pull : unaryType Y = (unaryType X).pull p :=
  (lifted (fn_pull p)).pi ((step_along (fnLift p)).pi (unaryBody_pull p))

theorem normalTerm_pull : Over (normalTerm X) (normalTerm Y) p :=
  (lifted (fn_pull p)).lam ((step_along (fnLift p)).pi (normalBody_pull p))
    ((step_along (fnLift p)).lam (normalBody_pull p)
      (via_mono (normalBody_pull p) id_mono _ _))

theorem unaryTerm_pull : Over (unaryTerm X) (unaryTerm Y) p :=
  (lifted (fn_pull p)).lam ((step_along (fnLift p)).pi (unaryBody_pull p))
    ((step_along (fnLift p)).lam (unaryBody_pull p)
      (via_mono (unaryBody_pull p) pair_mono _ _))

end A2.Phoa
end RSTT.Triangulated.Context
