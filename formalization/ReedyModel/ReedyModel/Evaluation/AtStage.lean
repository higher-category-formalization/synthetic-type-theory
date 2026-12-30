import ReedyModel.Evaluation.Factor
/-!
# Equality at all legal assignments

Observation at the generic environment determines the value at any
assignment. This is needed to use the hypotheses in the two point
contexts occurring in the extension formation rule.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
open Coordinates (family sectionAt)
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X}
  {A C : Ty sig n m} {x y : Tm sig n m} {T : TypeOver X} {s : T.Value}

theorem changeType (v : Legal R Γ e) (p : h.reader.coords.TypeEq B Γ A C)
    (a : IsType B Γ A) (c : IsType B Γ C) (d : Named R e A T) : Named R e C T := by
  let w := a.regular.ctx
  obtain ⟨g,f⟩ := h.factor w v
  have l := (h.typeName (family w a)).substitute h.toWeakening h.sub f
  have r := (h.typeName (family w c)).substitute h.toWeakening h.sub f
  have q : h.reader.typeAt (family w a) = h.reader.typeAt (family w c) := p w a c
  erw [Ty.ps_id,Ty.sub_id,q] at l
  erw [Ty.ps_id,Ty.sub_id] at r
  exact (Named.unique h.unique l d) ▸ r

theorem changeTerm (v : Legal R Γ e) (p : h.reader.coords.TermEq B Γ x y A)
    (a : HasType B Γ x A) (b : HasType B Γ y A) (d : Named R e A T)
    (r : R e x T s) : R e y T s := by
  let w := a.regular.ctx
  obtain ⟨g,f⟩ := h.factor w v
  have l := h.sub f (h.valueRead (sectionAt w a))
  have u := h.sub f (h.valueRead (sectionAt w b))
  have q : h.reader.termAt (sectionAt w a) = h.reader.termAt (sectionAt w b) := p w a b
  erw [Tm.ps_id,Tm.sub_id,q] at l
  erw [Tm.ps_id,Tm.sub_id] at u
  have j := (h.typeName (sectionAt w b).code).substitute h.toWeakening h.sub f
  erw [Ty.ps_id,Ty.sub_id] at j
  have t := (congrArg (fun z => Family.pull z g) (h.valueType (sectionAt w b))).trans
    (Named.unique h.unique j d)
  cases t
  cases h.unique d.presented l r
  exact u

theorem typeEq (f : ∀ {X : Double.{u}} {e : Assignment B m X} {T : TypeOver X},
    Legal R Γ e → Named R e A T → Named R e C T) :
    h.reader.coords.TypeEq B Γ A C := by
  intro w a c
  have d : Legal R Γ (h.atEnv (Coordinates.fiber w)) := (h.reader.assemble w).property
  exact Named.unique h.unique (f d (h.typeName (family w a))) (h.typeName (family w c))

theorem termEq (f : ∀ {X : Double.{u}} {e : Assignment B m X} {T : TypeOver X} {s : T.Value},
    Legal R Γ e → Named R e A T → R e x T s → R e y T s) :
    h.reader.coords.TermEq B Γ x y A := by
  intro w a b
  have d : Legal R Γ (h.atEnv (Coordinates.fiber w)) := (h.reader.assemble w).property
  have t : Named R (h.atEnv (Coordinates.fiber w)) A (h.reader.termAt (sectionAt w a)).type := by
    rw [h.valueType]
    exact h.typeName (sectionAt w a).code
  have p : Reads R (h.atEnv (Coordinates.fiber w)) y (h.reader.termAt (sectionAt w a)) :=
    f d t (h.valueRead (sectionAt w a))
  apply Reads.unique h.unique p (h.valueRead (sectionAt w b)) t.presented
  rw [h.valueType,h.valueType]
  exact h.independent.tyRaw rfl

end
end RSTT.Simplicial.Split.Geometry.Graph
