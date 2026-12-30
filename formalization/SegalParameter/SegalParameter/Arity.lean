import SegalParameter.Read

/-!
# Segal tests for a family at any mixed argument

An occurrence can use point, face and ordinary data in its argument.
The tested display comes directly from the slot's generic interpretation.
-/
namespace RSTT.Simplicial.Split.Parameter.OpenCore
open Transfer Double Families Ordinary Descent Classifying Transfer.Reedy
universe u
noncomputable section

variable {decls : List (Arity sig)} {i : Nat} {R : Arity sig}
  {D : Coordinates (RSTT.Language.mk theory decls) Split.model.{u}}
  {Δ : Context (RSTT.Language.mk theory decls)} {W : Double.{u}}

/-- The geometric restriction at the displayed input is a base change
of the family assigned to the generic instance of the declaration. -/
theorem atOccurrence (L : D.Basic) (v : (RSTT.Language.mk theory decls).Valid)
    (e : decls[i]? = some R) (f : Classifying.Arrow Δ (Declaration.context v e))
    (g : Double.Hom W (D.obj Δ)) (H : Constructors Δ.base L) (b : Beta Δ.base D) :
    let A := Family.pull (D.assign v e) (Double.Hom.comp (L.eval f) g)
    let t := (Declaration.application v e f).ok
    Nonempty (family (Γ := Δ) (D := D) (Segal.segalForm t) g).Value ↔
      Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex A.d.p A.name)) := by
  let t := (Declaration.application v e f).ok
  have p : family (Γ := Δ) (D := D) t g =
      Family.pull (D.assign v e) (Double.Hom.comp (L.eval f) g) :=
    congrArg (fun A => Family.pull A g) (L.apply_symbol v e f).symm
  have q := open55 (Γ := Δ) L t g H b
  dsimp only at q
  rw [p] at q
  exact q

end
end RSTT.Simplicial.Split.Parameter.OpenCore
