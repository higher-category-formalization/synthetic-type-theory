import ReedyModel.Evaluation.Monic
import ReedyModel.Evaluation.Determinacy

/-!
# Relative soundness for the unit-generated ordinary grammar

Only the ordinary types of the unextended signature have monic
displays in this argument. The split target also contains arbitrary
Reedy fibrations. A new external symbol can denote any of those and
requires an additional determinacy argument.
-/
namespace RSTT.Simplicial.Split.Geometry.Core
open Ordinary Descent Classifying Transfer Transfer.Double Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u

theorem keepsPaths : Layout.KeepsPaths.{u} :=
  fun D h => chosenPaths_injective D.ok h

theorem sections {X : Double.{u}} (T : TypeOver X) (k : Presented T) (s t : T.Value) : s = t := by
  obtain ⟨n,m,A,h⟩ := k
  have p : InjectiveDisplay T.d.p := by rw [h]; exact Layout.monic keepsPaths A
  exact InjectiveDisplay.sections p s t

theorem unique : Functional Saturated.{u} := by
  intro n m B X e a T s t d _ _
  exact sections T d s t

def reader : Reader admissible.{u} := (Saturated.instanceOf unique.{u}).reader

theorem equations : reader.{u}.coords.Equations :=
  (Saturated.instanceOf unique.{u}).equations Saturated.closed.toOperations

def realization : Realization (Classifying.model theory.bare) Split.model.{u} :=
  equations.{u}.laws.functor.realization

variable {Γ : Context theory.bare}

theorem recover (x : Classifying.Value Γ) :
    (Classifying.interpret (equations.{u}.laws.functor.classifier (X := Γ)
      (Quotient.mk _ x.code)) x.ok).val = reader.{u}.termAt x :=
  equations.{u}.realization x

theorem sound {A t} (a : IsType Γ.base Γ.tel A) (d : HasType Γ.base Γ.tel t A) :
    Nonempty (reader.{u}.typeAt (Coordinates.family Γ.wf a)).Value :=
  ⟨Parameter.Core.Canonical.observation equations.{u}.toBasic Γ.wf a d⟩

theorem typeEq {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {A C}
    (e : TyEq B Γ A C) : reader.{u}.coords.TypeEq B Γ A C :=
  equations.{u}.types e

theorem termEq {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {a b A}
    (e : TmEq B Γ a b A) : reader.{u}.coords.TermEq B Γ a b A :=
  equations.{u}.terms e

theorem substType {Δ : Context theory.bare} (f : Classifying.Arrow Δ Γ) (A : Code Γ) :
    (reader.{u}.typeAt A).pull (equations.{u}.toBasic.eval f) = reader.{u}.typeAt (A.pull f) :=
  equations.{u}.toBasic.code f A

theorem substTerm {Δ : Context theory.bare} (f : Classifying.Arrow Δ Γ) (x : Classifying.Value Γ) :
    (reader.{u}.termAt x).pull (equations.{u}.toBasic.eval f) = reader.{u}.termAt (x.pull f) :=
  equations.{u}.toBasic.value f x

/-- A concrete obstruction to treating a free type as a parameter
obtained by reindexing an existing type of the unit-generated grammar. -/
theorem represented {E : Double.{u}} (d : IsReedyFibrant (obj E))
    (A : Code Γ) (g : Hom terminal (reader.{u}.env Γ).space)
    (p : (reader.{u}.typeAt A).pull g = Parameter.constant d) (m n : Nat) :
    Subsingleton (E.level m n) := by
  have k : (reader.{u}.typeAt A).d = Layout.ofTy A.expr :=
    ((Saturated.instanceOf unique.{u}).typeName A).display
  have j : InjectiveDisplay ((reader.{u}.typeAt A).pull g).d.p := by
    change InjectiveDisplay (reader.{u}.typeAt A).d.p
    rw [k]
    exact Layout.monic keepsPaths A.expr
  rw [p] at j
  exact ⟨fun _ _ => j.inj rfl⟩

end
end RSTT.Simplicial.Split.Geometry.Core
