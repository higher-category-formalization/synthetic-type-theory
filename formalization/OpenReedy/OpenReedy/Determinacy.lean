import OpenReedy.Action
import OpenReedy.Rigid
import OpenReedy.Introductions

/-!
# Determinacy for an arbitrary assignment

For a rigid term the result family is itself unique. At an introduction or
an exceptional spine we compare readings in the same family. No separation
of all sections of a display is assumed. In particular this result also
applies to leaves with nontrivial spaces of sections.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Descent.Access
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}

theorem comparison (t : Table.{u} L) {z : Closed sig} (d : Safe z) :
    Fixed (@t) z ∧ Determined (@t) z := by
  induction d with
  | intro z _ ih =>
    have rig : Fixed (@t) z := by
      intro n m B X e a v w h j r x y
      subst z
      exact x.fixed h r y (fun s => (ih _ (.inl s)).1) (fun s => (ih _ (.inl s)).2)
    refine ⟨rig,?_⟩
    intro n m B X e a v w h j x y p
    subst z
    by_cases r : Rigid a
    · exact rig h rfl r x y
    by_cases s : ∃ k, Spine B k a
    · obtain ⟨k,u⟩ := s
      exact x.blocked (substitution (@t)) h y p (fun q => (ih _ (.inr q)).2) u
    exact x.introUnique h y p (fun q => (ih _ (.inl q)).2) r (fun u => s ⟨_,u⟩)

variable {H : Language sig} {D : Base H n} {Γ : Ctx sig n m}

theorem Named.agree {A T V} (x : Named (@t) e A T) (y : Named (@t) e A V)
    (w : WF B.cube B.faces) (a : IsType D Γ A) : T = V :=
  x.unique y w fun z => (comparison (@t) (typeSafe a _ (fun _ => dummy _) z)).2

theorem Eval.agree {a v w A} (x : Eval (@t) e a v) (y : Eval (@t) e a w)
    (h : WF B.cube B.faces) (p : v.type = w.type) (j : HasType D Γ a A) : v = w :=
  (comparison (@t) (termination j)).2 h rfl x y p

theorem Eval.values {a A} {T : FamilyAt X} {s r : T.Value}
    (x : Eval (@t) e a (T.elem s)) (y : Eval (@t) e a (T.elem r))
    (h : WF B.cube B.faces) (j : HasType D Γ a A) : s = r :=
  Determined.values (comparison (@t) (termination j)).2 h rfl x y

end
end RSTT.Simplicial.Split.Open
