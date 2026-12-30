import OpenReedy.Append
import OpenReedy.Equations

/-!
# Reading an applied free declaration

Extract the map of argument environments, including its point and
ordinary components. When the chosen family comes from syntax, unfolding
the head gives exactly the same split family. Tags may change.
-/
namespace RSTT.Simplicial.Split.Open.Model
open Ordinary Transfer Transfer.Double Families Geometry Descent Classifying
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {L : Profile} {R : Arity sig} (M : Open.Model.{u} L)
  (w : WFContext (arityBase (language L) R) R.tel)
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {ρ : PSub sig R.n n} {σ : TSub sig n R.m m} {T : FamilyAt X}

theorem application (V : TypeOver (M.space (domain w)))
    (s : Named (@Model.table _ (M.extend w V)) e (.symbol L.length ρ σ) T) :
    ∃ g : Hom X (M.space (domain w)),
      Reindexes (@Model.table _ (M.extend w V)) (M.env (domain w)) e ρ σ g ∧
      T.forget = V.pull g := by
  have a := s.slot (Table.last L R)
  rw [M.last] at a
  obtain ⟨g,rfl,p,q⟩ := a
  exact ⟨g,⟨p,q⟩,rfl⟩

variable {A : Ty sig R.n R.m} (d : IsType (arityBase (language L) R) R.tel A)

abbrev body := M.typeAt (Coordinates.family w d)

/-- Compute an instance with arbitrary arguments in the extended language.
The two readings share the entire display and its name, even when the
syntactic head of the body differs from the new slot. -/
theorem unfoldLast
    (s : Named (@Model.table _ (M.extend w (M.body w d).forget)) e
      (.symbol L.length ρ σ) T) :
    ∃ Z, Named (@Model.table _ (M.extend w (M.body w d).forget)) e
      ((A.ps ρ).sub σ) Z ∧ T.forget = Z.forget := by
  obtain ⟨g,q,f⟩ := M.application w _ s
  have k : Named (@Model.table _ (M.extend w (M.body w d).forget))
      (M.env (domain w)) A (M.body w d) :=
    (M.typeName (Coordinates.family w d)).weaken (M.keeps w _)
  exact ⟨_,k.action q,f⟩

end
end RSTT.Simplicial.Split.Open.Model
