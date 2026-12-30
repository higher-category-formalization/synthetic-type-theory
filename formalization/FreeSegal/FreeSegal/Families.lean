import FreeSegal.Assignment
import OpenReedy.Append

/-!
# A pair of declarations for a space and a dependent family

For a fibrant X and any Reedy fibration p : E → X the second symbol has
one argument of the first type. Its name is the generic element of X.
No covariance witness or global point is part of the assignment.
-/
namespace RSTT.Simplicial.Split.FreeSegal.Dependent
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Descent Classifying Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev arity : Arity sig := ⟨0,1,CubeCtx.empty,[],.snoc .nil Free.X⟩
abbrev slots := [Free.slot,arity]

def context : WFContext (arityBase Free.T arity) arity.tel :=
  .snoc Free.Γ.wf Free.formation

variable {X E : Double.{u}} (h : IsReedyFibrant (obj X)) (p : Double.Hom E X) (hp : Fib p)

def project : Double.Hom ((reader h).space (Open.domain context)) X := by
  let T := (reader h).typeAt (Declaration.family Free.valid Free.found)
  have e : T.d = (constant h).d := assigned h
  exact (congrArg (fun D : Display admissible => Double.Hom T.total D.E) e).mp T.newest.point

def display : TypeOver ((reader h).space (Open.domain context)) :=
  ⟨⟨X,E,p,hp⟩,project h⟩

def pair : Open.Model.{u} slots := (reader h).extend context (display h p hp)

theorem reads : HEq ((pair h p hp).coords.assign (pair h p hp).valid
    (Table.last [Free.slot] arity)) (display h p hp) :=
  (reader h).assigned_last context (display h p hp)

theorem readsDisplay :
    Family.d ((pair h p hp).coords.assign (pair h p hp).valid (Table.last [Free.slot] arity)) =
      (⟨X,E,p,hp⟩ : Display admissible) := by
  let M := pair h p hp
  let a := Table.last [Free.slot] arity
  obtain ⟨g,q,_⟩ := (M.typeName (Declaration.family M.valid a)).slot (R := arity) (i := 1)
    (η := Point.var) (τ := Tm.var) a
  have l : M.table a = ((reader h).built (Open.domain context)).entry
      (R := arity) (display h p hp) := (reader h).last context _
  exact (congrArg Tagged.Ty.d q).trans (congrArg (fun z : Entry arity => z.value.d) l)

theorem occurrence {Δ : Context (language slots)}
    (f : Classifying.Arrow Δ (Declaration.context (pair h p hp).valid
      (Table.last [Free.slot] arity))) :
    Family.d ((pair h p hp).coords.ty (Declaration.application (pair h p hp).valid
      (Table.last [Free.slot] arity) f)) = (⟨X,E,p,hp⟩ : Display admissible) := by
  rw [← (pair h p hp).basic.apply_symbol]
  exact readsDisplay h p hp

end
end RSTT.Simplicial.Split.FreeSegal.Dependent
