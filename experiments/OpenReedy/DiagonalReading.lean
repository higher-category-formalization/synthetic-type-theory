import OpenReedy.Equations
import DiagonalBase

/-! Equality in every open split Reedy interpretation fails to reflect
the chosen judgmental congruence, even at a single declared type. -/
namespace RSTT.Simplicial.DiagonalBase
open Ordinary Transfer Transfer.Double Families Split Split.Open
open Descent.Coordinates
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem geometric : substitute identity = substitute diagonal :=
  Hom.ext fun z => Subtype.ext (semantics z.property.2)

def ctx : WFContext DiagonalBase.domain .nil := .nil wf

theorem realized (M : Split.Open.Model.{u} [arity]) :
    M.typeAt (Descent.Coordinates.family ctx openFamily) =
      M.typeAt (Descent.Coordinates.family ctx repeatFamily) := by
  have a : [arity][0]? = some arity := rfl
  obtain ⟨g,x,p,_⟩ := (M.typeName (Descent.Coordinates.family ctx openFamily)).slot
    (i := 0) (R := arity) (η := Point.var) (τ := Tm.var) a
  obtain ⟨f,y,q,_⟩ := (M.typeName (Descent.Coordinates.family ctx repeatFamily)).slot
    (i := 0) (R := arity) (η := dup) (τ := Tm.var) a
  have k : Goes (M.table a).args (M.env (fiber ctx)) dup g := by
    obtain ⟨b,r⟩ := p
    have j : substitute b = substitute diagonal := geometric
    exact ⟨diagonal,r.trans (congrArg (fun t => Hom.comp t ((snd _ _).comp (M.env (fiber ctx)).pts)) j)⟩
  have h := (M.table a).joint (k.unique q) (fun i => Fin.elim0 i)
  exact x.trans ((congrArg ((M.table a).atMap 0) h).trans y.symm)

theorem not_reflected (M : Split.Open.Model.{u} [arity]) :
    M.coords.ty (Descent.Coordinates.family ctx openFamily) =
      M.coords.ty (Descent.Coordinates.family ctx repeatFamily) ∧
    ¬ Derivable DiagonalBase.domain .nil (.te (DiagonalBase.family Point.var) (DiagonalBase.family dup)) :=
  ⟨congrArg Tagged.Ty.forget (realized M), unequal⟩
end
end RSTT.Simplicial.DiagonalBase
