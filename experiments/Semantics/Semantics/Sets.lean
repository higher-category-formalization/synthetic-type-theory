import Foundation.RSTT.Models.Valuation
import Foundation.RSTT.Ordinary.BaseChange
import Semantics.Abstract

/-!
# Valuations as bases for dependent telescopes

Each valid valuation is a point of a Lean type. A syntactic BaseMap
induces a function between these types in the opposite direction.
This gives examples of the reindexing and pullback results of Abstract.
-/
namespace RSTT.Semantics

open Ordinary
universe u

/-- Typed elements keep their type, so substitution can reindex both together. -/
abbrev Element := Σ A : Type u, A

private theorem element_transport (z : Element.{u}) {A : Type u} (h : z.1 = A) :
    (⟨A, h ▸ z.2⟩ : Element) = z := by
  cases h
  rfl

/-- Split comprehension by dependent sums of small families. -/
def sets : CwF.{u+1,u,u+1,u+1} where
  Con := Type u
  Hom X Y := X → Y
  id _ := id
  comp f g := f ∘ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  empty := PUnit
  drop _ _ := PUnit.unit
  drop_unique _ := rfl
  Ty X := X → Type u
  Tm X := X → Element.{u}
  tp t x := (t x).1
  subTy A f := A ∘ f
  subTm t f := t ∘ f
  subTy_id _ := rfl
  subTm_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_comp _ _ _ := rfl
  tp_subTm _ _ := rfl
  extend A := Sigma A
  p _ := Sigma.fst
  q A x := ⟨A x.1, x.2⟩
  tp_q _ := rfl
  pair _ f a e x := ⟨f x, cast (congrFun e x) (a x).2⟩
  p_pair _ _ _ _ := rfl
  q_pair _ _ a e := funext fun x => element_transport (a x) (congrFun e x)
  hom_ext _ _ _ h k := by
    funext x
    exact Sigma.ext (congrFun h x) (Sigma.mk.inj (congrFun k x)).2

namespace Valuations

variable {S : Signature} {T : Theory S} {n m l : Nat}
  {B : Base T n} {D : Base T m} {E : Base T l} {σ : PSub S n m} {τ : PSub S m l}

def Space (M : Interpretation.{u} S) (B : Base T n) :=
  { ρ : M.Env n // M.Assigns B.cube ρ ∧ M.Satisfies ρ B.faces }

variable {M : Interpretation.{u} S} (ok : M.Models T)

def pull (ok : M.Models T) (h : BaseMap B D σ) (v : Space M D) : Space M B := by
  refine ⟨M.pull v.1 σ, v.2.1.pull h.typed, ?_⟩
  intro p hp
  obtain ⟨i⟩ := Slot.of_mem hp
  exact (M.test_subst v.1 σ p).mp (ok.sound (h.faces p i).proof v.2.1 v.2.2)

theorem pull_id (w : WF B.cube B.faces) : pull ok (BaseMap.id (B := B) w) = id := rfl

theorem pull_comp (f : BaseMap B D σ) (g : BaseMap D E τ) :
    pull ok (f.comp g) = pull ok f ∘ pull ok g := by
  funext v
  exact Subtype.ext (funext fun i => M.eval_subst v.1 τ (σ i))

theorem reindex {X : Type u} (L : sets.Tel (Space M B) X)
    (f : BaseMap B D σ) (g : BaseMap D E τ) :
    (L.rebase (pull ok f)).again (pull ok g) = L.rebase (pull ok (f.comp g)) := by
  rw [pull_comp]
  exact (L.rebase_comp (pull ok f) (pull ok g)).symm

end Valuations
end RSTT.Semantics
