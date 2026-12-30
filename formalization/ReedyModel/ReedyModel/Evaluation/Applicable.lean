import ReedyModel.Evaluation.Current

/-!
# Both classifier matches for every source type in the concrete interpretation
-/
namespace RSTT.Simplicial.Split.Geometry.Core
open Ordinary Descent Classifying Transfer Transfer.Double Parameter
universe u
noncomputable section
variable {Γ : Context theory.bare} {a : Ty sig Γ.n Γ.m} {W E : Double.{u}}

set_option maxRecDepth 400
set_option maxHeartbeats 60000

theorem matchBoth (t : IsType Γ.base Γ.tel a) (g : Hom W (reader.{u}.coords.obj Γ)) :
    let S := Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) (Segal.segalForm t) g
    let V := test (Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) t g) horn₂₁InSimplex
    Matches (Γ := Γ) reader.{u}.coords (Segal.theorem55 t).1 g S V ∧
      Matches (Γ := Γ) reader.{u}.coords (Segal.theorem55 t).2 g V S :=
  (Saturated.instanceOf unique.{u}).matchBoth (Γ := Γ) (a := a) (W := W)
    Saturated.closed.reduces ((Saturated.instanceOf unique.{u}).restriction Saturated.closed.extensions) t g


theorem criterion (t : IsType Γ.base Γ.tel a) (g : Hom W (reader.{u}.coords.obj Γ)) :
    let S := Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) (Segal.segalForm t) g
    let V := test (Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) t g) horn₂₁InSimplex
    Nonempty S.Value ↔ Nonempty V.Value :=
  Geometry.theorem55 (Γ := Γ) (D := reader.{u}.coords) t equations.{u} g
    (Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) (Segal.segalForm t) g)
    (test (Parameter.Core.family (Γ := Γ) (D := reader.{u}.coords) t g) horn₂₁InSimplex)
    (matchBoth (Γ := Γ) t g).1 (matchBoth (Γ := Γ) t g).2

end
end RSTT.Simplicial.Split.Geometry.Core
