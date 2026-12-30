import OpenModels.Products
import OpenModels.ShapeDisplay

/-!
# Open model tests using the three-element chain

The omitted diagonal point detects non-singleton parameters.
Empty parameters and empty fibers exercise genuine failures of
inhabitation, even when the chosen unit has exactly one element.
-/
namespace RSTT.OpenSemantics.Graph.Examples
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal
open Transfer Instance
universe v w

noncomputable section
open Classical

/-- A purely external property of the three-element point model. -/
theorem three (K : Type w) :
    Nonempty (Inverse (hornRestriction (chain_models 1) K)) ↔ Subsingleton K := by
  constructor
  · rintro ⟨i⟩
    constructor
    intro a b
    let x : Val (chain 1).Carrier := .pair (.atom (1 : Fin 3)) (.atom (1 : Fin 3))
    have hx : (chain 1).Contains triangle x :=
      ⟨.pair (.atom trivial) (.atom trivial), Fin.le_refl _⟩
    have miss : ¬ (chain 1).Contains horn₂₁ x := by
      rintro ⟨_, e | e⟩ <;> cases e
    let f : Diagrams (chain 1) triangle K := fun _ _ => a
    let g : Diagrams (chain 1) triangle K := fun y _ =>
      if (chain 1).Contains horn₂₁ y then a else b
    have e : hornRestriction (chain_models 1) K f = hornRestriction (chain_models 1) K g := by
      funext y q
      exact (ite_eq_left q).symm
    have same := (i.left f).symm.trans ((congrArg i.inv e).trans (i.left g))
    simpa only [f,g,ite_eq_right miss] using congrFun (congrFun same x) hx
  · intro h
    let x : Val (chain 1).Carrier := .pair (.atom (0 : Fin 3)) (.atom (0 : Fin 3))
    have hx : (chain 1).Contains horn₂₁ x :=
      ⟨.pair (.atom trivial) (.atom trivial), Or.inr rfl⟩
    exact ⟨fun d _ _ => d x hx, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

theorem base (X : Type v) (Y : X → Type w) :
    Nonempty (BaseEvidence (chain_models 1) X Y) ↔ Subsingleton X :=
  (Instance.base (chain_models 1) X Y).trans (three X)

theorem fiber (X : Type v) (Y : X → Type w) (x : X) :
    Nonempty (FiberEvidence (chain_models 1) X Y x) ↔ Subsingleton (Y x) :=
  (Instance.fiber (chain_models 1) X Y x).trans (three (Y x))

theorem product (X : Type v) (Y : X → Type w) :
    Nonempty (ProductEvidence (chain_models 1) X Y) ↔ Subsingleton ((x : X) → Y x) :=
  (Instance.product (chain_models 1) X Y).trans (three _)

theorem emptyBase :
    Nonempty (BaseEvidence (chain_models 1) Empty (fun _ => Bool)) :=
  (base _ _).mpr inferInstance

def vary : Bool → Type
  | false => Empty
  | true => Bool

/-- At the same model assignment, one fiber is Segal, one is not,
and the entire section type is Segal because it is empty. -/
theorem different :
    Nonempty (FiberEvidence (chain_models 1) Bool vary false) ∧
    ¬ Nonempty (FiberEvidence (chain_models 1) Bool vary true) ∧
    Nonempty (ProductEvidence (chain_models 1) Bool vary) := by
  refine ⟨(fiber _ _ _).mpr (inferInstanceAs (Subsingleton Empty)), ?_, (product _ _).mpr ?_⟩
  · intro h
    have q : Subsingleton Bool := (fiber _ _ _).mp h
    cases q.elim true false
  · exact ⟨fun a _ => Empty.elim (a false)⟩

theorem noElement (a : Tm sig 0 0) : ¬ Derivable start .nil (.tm a (.domain 0)) := by
  rintro ⟨d⟩
  let w := valid (chain 1) (assign Empty fun _ => Bool)
  let c := Display.base 0 (formed (chain_models 1) w (.domainF 0 wf)).per
  exact (c.out (interpret (chain_models 1) w d)).elim

theorem noSection (a : Tm sig 0 0) : ¬ Derivable start .nil (.tm a (Display.sections 0)) := by
  rintro ⟨d⟩
  let w := valid (chain 1) (assign Bool vary true)
  let c := Display.product 0 (formed (chain_models 1) w (Display.formed wf 0)).per
  exact Empty.elim (c.out (interpret (chain_models 1) w d) false)

theorem noGenericSegal (a : Tm sig 0 0) :
    ¬ Derivable start .nil (.tm a (isSegal (.domain 0))) := by
  rintro ⟨d⟩
  have e : BaseEvidence (chain_models 1) Bool vary :=
    interpret (chain_models 1) (valid _ _) d
  cases ((base Bool vary).mp ⟨e⟩).elim true false

end
end RSTT.OpenSemantics.Graph.Examples
