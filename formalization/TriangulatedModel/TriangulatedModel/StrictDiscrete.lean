import TriangulatedModel.StrictCounit
import TriangulatedModel.FlatDetection

/-!
# Internal discreteness detected by the derived term

Over the empty world the raw flat domain is isomorphic to the
flat diagram. The introduction and evaluation of the syntactic
counit give a model and its comparison map for the internal
interval test.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

theorem eval_subst (ρ : Nat → Value.{u}) (σ : Nat → ModalSTT.Raw) (x : ModalSTT.Raw) :
    eval ρ (ModalSTT.Raw.subst σ x) = eval (eval ρ ∘ σ) x := by
  refine ModalSTT.Raw.rec (motive_1 := fun t =>
    eval ρ (ModalSTT.Raw.subst σ t) = eval (eval ρ ∘ σ) t)
    (motive_2 := fun xs => (xs.map (ModalSTT.Raw.subst σ)).map (eval ρ) =
      xs.map (eval (eval ρ ∘ σ))) (fun _ => rfl) ?_ rfl
    (fun _ _ hx hs => congrArg₂ List.cons hx hs) x
  intro o xs ih
  unfold ModalSTT.Raw.subst eval at *
  rw [ModalSTT.Raw.fold_call, ModalSTT.Raw.fold_call, ModalSTT.Raw.fold_call, ih]

theorem restrict {th ψ : ModalTheory} {σ : Nat → ModalSTT.Raw} {ρ : Nat → Value.{u}}
    (s : Interprets th ψ σ) (h : Models ψ ρ) : Models th (eval ρ ∘ σ) := by
  intro j hj
  have e := sound h (s j hj)
  cases j <;> simp only [Fact.map,eval_subst] at e ⊢ <;> exact e

namespace Closed
variable (X : Cubes.{u}) [IsFibrant X]

def parameter : Fam empty.lock :=
  ⟨⟨_,_,terminal.from X,inferInstance⟩,terminal.from _⟩

abbrev A := empty.opened (parameter X)
abbrev box := empty.boxTy (parameter X) (empty.choice (parameter X))
abbrev enter := empty.includeAt (parameter X) (empty.choice (parameter X))
abbrev actual : (box X).total ⟶ X := (empty.counit (parameter X)).val

instance : IsIso (Locked.coord .flat (A X)) := by
  let _ := shapeDiscrete.{u}.isRightAdjoint
  have : IsIso (Locked.name .flat (A X)) :=
    isIso_of_isTerminal terminalIsTerminal (terminalIsTerminal.isTerminalObj discrete.{u} _) _
  exact (Locked.square .flat (A X)).flip.isIso_snd_of_isIso

abbrev iso : (empty.scope (parameter X)).obj ≅ discrete.obj X := asIso (Locked.coord .flat (A X))

def resolved : Flat.Model X where
  obj := (box X).total
  into := (iso X).inv ≫ enter X
  mono := by
    have : Mono (enter X) := (cof_iff _).mp ((cofibration_iff _).mpr (empty.include_trivial _ _).1)
    infer_instance
  weak := by
    have : WeakEquivalence (enter X) := (weakEquivalence_iff _).mpr (empty.include_trivial _ _).2
    infer_instance
  fibrant := by
    have : IsFibrant empty.obj := (isFibrant_iff_of_isTerminal (𝟙 (⊤_ Cubes.{u}))
      terminalIsTerminal).mpr inferInstance
    exact (box X).total_fibrant

theorem beta : (resolved X).into ≫ actual X = RSTT.Triangulated.counit.app X := by
  change ((iso X).inv ≫ enter X) ≫ _ = _
  rw [Category.assoc]
  exact (congrArg ((iso X).inv ≫ ·) (empty.extract_include (parameter X))).trans
    ((iso X).inv_hom_id_assoc _)

theorem axiom5 : Flat.Invertible (actual X) ↔ Flat.Invertible (Flat.constant X) :=
  Flat.discrete_internal (resolved X) _ (beta X)

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
