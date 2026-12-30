import OpenReedy.Reader
import OpenReedy.Scope
import Foundation.Semantics.Descent.Assignment

/-!
# The semantics of a free family extension

The extension may use the full dependent mixed telescope of earlier
symbols. The new family is any split display with a name over that
telescope. A validity tree is used for construction, never as part of
the data of an assignment.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Classifying
variable {L : Profile} {R : Arity sig}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def domain (w : WFContext (arityBase (language L) R) R.tel) : Context (language L) :=
  ⟨_,_,_,_,w⟩

namespace Model

def empty : Model.{u} [] := ⟨.bare theory,@Table.empty,Admissible.empty⟩

variable (M : Model.{u} L) (w : WFContext (arityBase (language L) R) R.tel)

def extend (V : TypeOver (M.space (domain w))) : Model.{u} (L ++ [R]) where
  valid := .snoc M.valid w
  table := Table.snoc (@M.table) ((M.built (domain w)).entry (R := R) V)
  ok := Admissible.snoc (R := R) M.ok (M.built (domain w)) V

theorem keeps (V : TypeOver (M.space (domain w))) :
    Table.Extends (@M.table) (@Model.table _ (M.extend w V)) := Table.snoc_extends _ _

theorem last (V : TypeOver (M.space (domain w))) :
    (M.extend w V).table (Table.last L R) = (M.built (domain w)).entry (R := R) V :=
  Table.snoc_last (@M.table) ((M.built (domain w)).entry (R := R) V)

private theorem read {i : Nat} (a : L[i]? = some R)
    {X : Double.{u}} (e : Env (arityBase theory.bare R) R.m X)
    (p : Built (@M.table) (arityBase theory.bare R) R.tel e) (V : TypeOver X)
    (q : M.table a = p.entry V) :
    HEq (M.coords.assign M.valid a) V := by
  let C := Declaration.context M.valid a
  let A := Declaration.family M.valid a
  have k : Built (@M.table) (arityBase theory.bare R) R.tel (M.env C) := M.built C
  have z := M.typeName A
  have h := (M.valid.lookup a).wf
  suffices ∀ (W : Double.{u}) (f : Env (arityBase theory.bare R) R.m W)
      (T : FamilyAt W), Built (@M.table) (arityBase theory.bare R) R.tel f →
      Named (@M.table) f (.symbol i (Point.var : PSub sig R.n R.n)
        (Tm.var : TSub sig R.n R.m R.m)) T → HEq T.forget V from
    this _ _ _ k z
  intro W f T b n
  obtain ⟨rfl,hf⟩ := p.unique b h (M.valid.lookup a)
  obtain rfl := eq_of_heq hf
  have j := Named.fromEntry (t := @M.table) (e := e) (g := .id X)
    (ρ := Point.var) (σ := Tm.var) a q ⟨.id h,rfl⟩ (fun j => Eval.var _ j)
  cases n.agree j h (Ordinary.generic M.valid a)
  exact HEq.rfl

theorem assigned {i : Nat} (a : L[i]? = some R) :
    HEq (M.coords.assign M.valid a) (M.table a).value :=
  M.read a _ (M.ok a) _ rfl

theorem assigned_last (V : TypeOver (M.space (domain w))) :
    HEq ((M.extend w V).coords.assign (M.extend w V).valid (Table.last L R)) V := by
  have p := (M.extend w V).assigned (Table.last L R)
  rw [M.last] at p
  exact p

end Model
end
end RSTT.Simplicial.Split.Open
