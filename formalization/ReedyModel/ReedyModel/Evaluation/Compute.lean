import ReedyModel.Evaluation.Assemble

/-!
# Conversions, computation and face descent in open environments

A change of expected type preserves the element whenever the two
semantic families agree. This gives the conversion operation required
by descent without assuming judgmental equality is already sound.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double
open Coordinates (family sectionAt)
universe u
variable {R : Evaluation.{u}} (h : Graph R)

theorem coherent : h.reader.coords.Coherent where
  toBasic := h.basic
  convert := by
    intro X x y p _ q
    have r := h.valueRead y
    rw [← p] at r
    apply Reads.unique h.unique (h.valueRead x) r (h.presented x)
    rw [h.valueType,h.valueType]
    exact q

def Reduces (R : Evaluation.{u}) : Prop :=
  ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {a b T s}, Step B a b → R e a T s → R e b T s

theorem computes (k : Reduces R) : h.reader.coords.Computes := by
  intro n m B Γ a b A s x w
  obtain ⟨d⟩ := s.subject x
  let y := d.regular.out.2.2
  refine ⟨y,?_⟩
  have z : Reads R (h.atEnv (Coordinates.fiber w)) b (h.reader.termAt (sectionAt w x)) :=
    k s (h.valueRead (sectionAt w x))
  apply Reads.unique h.unique z (h.valueRead (sectionAt w y)) (h.presented (sectionAt w x))
  rw [h.valueType,h.valueType]
  exact h.independent.tyRaw rfl

theorem covers (k : Reduces R) : h.reader.coords.Covers :=
  Geometry.covers h.coherent rfl
    (fun p _ _ _ _ _ => Coordinates.Computes.branches (h.computes k) h.independent p)

theorem reopen {n m} {B : Base theory.bare n} {Γ : Ctx sig n m}
    {A : Ty sig n m} {d : Tm sig n (m+1)} {P : Ty sig n (m+1)}
    (k : Reduces R) : h.reader.coords.TermEq B (Γ.snoc A) (Tm.lam d).expand d P := by
  have p : Step B (Tm.lam d).expand d := by
    have r : Step B (Tm.lam d).expand
        ((d.sub (TSub.lift TSub.shift)).sub (TSub.one (.var 0))) := .pi
    rw [Tm.reopen] at r
    exact r
  exact Coordinates.Computes.sound (h.computes k) h.independent p

end RSTT.Simplicial.Split.Geometry.Graph
