import Semantics.Graph.Full
import Semantics.Graph.Segal

/-!
# Tests on nontrivial discrete models
-/

namespace RSTT.Semantics.Graph.Examples

open Ordinary Interpretation Simplicial Relative.Separation

noncomputable section
open Classical

abbrev two : Ground := ⟨⟨Bool, false⟩, false⟩
abbrev M := chain 1
abbrev V := Obs M two

private theorem detect (a b : Bool) {m : Nat} {γ : Store M two m}
    (h : rel (M := M) (G := two) (n := 0) Fin.elim0 γ .unit (ground a) (ground b)) : a = b := by
  obtain ⟨_, e, t⟩ := h
  have eq := congrFun (e.trans t.symm) (.atom a)
  exact Token.atom.inj (eq.mp rfl)

private def empty : Store M two 0 := Fin.elim0

/-- The identity λ on the pointed ground set is nonconstant. -/
theorem not_constant : ¬ Derivable base .nil
    (.eq .identity (.lam .unit) (.arrow .unit .unit)) := by
  rintro ⟨d⟩
  have v : Valid base .nil Fin.elim0 empty empty :=
    ⟨fun i => Fin.elim0 i, (fun _ h => by cases h), trivial⟩
  let y : V := ground true
  have e := rel_arrow.mp (sound (chain_models 1) d v).2 y y ⟨true,rfl,rfl⟩
  rw [identity, beta] at e
  obtain ⟨_, u, t⟩ := e
  have q := congrFun (u.trans t.symm) (.atom true)
  have : Token.atom (M := M) (G := two) true = .atom false := q.mp rfl
  cases this

private def value (x : Val M.Carrier) : V :=
  if M.Contains boundary₁ x then ground false else ground true

private def assignment : Store M two 1 := fun _ => sectionVal value

private theorem valid : Valid base Relative.Separation.context Fin.elim0 assignment assignment := by
  refine ⟨fun i => Fin.elim0 i, (fun _ e => by cases e), trivial, ?_, ?_⟩
  · exact ⟨fun _ h => ⟨h.1,trivial⟩, fun _ _ => trivial, fun _ _ => ⟨false,rfl,rfl⟩⟩
  · constructor
    · intro x _
      change ∃ b, value x = ground b ∧ value x = ground b
      unfold value
      split <;> exact ⟨_,rfl,rfl⟩
    · intro x e
      change ∃ b, value x = ground b ∧ ground (M := M) (G := two) false = ground b
      rw [value, ite_eq_left e]
      exact ⟨false,rfl,rfl⟩

/-- This strengthens Relative.Separation.not_constant to arbitrary proof
trees, including those that use Π and J along the way. -/
theorem distinct_sections : ¬ Derivable base Relative.Separation.context (.eq (.var 0)
    (.extLam (.full interval) .unit) (edge 1)) := by
  rintro ⟨d⟩
  let x : Val M.Carrier := .atom (1 : Fin 3)
  have hx : M.Contains (.full interval) x := ⟨.atom trivial, trivial⟩
  have hn : ¬ M.Contains boundary₁ x := by
    rintro ⟨_, e | e⟩ <;> cases e
  have r := (sound (chain_models 1) d valid).2.1 _ hx
  change rel (n := 0) Fin.elim0 assignment .unit (value x) (ground false) at r
  rw [value, ite_eq_right hn] at r
  cases detect true false r

/-- In a two-element interval model the horn contains every semantic
point of the triangle. -/
theorem twoPoint (x : Val (chain 0).Carrier) (p : (chain 0).Contains (simplex 2) x) :
    (chain 0).Contains horn₂₁ x := by
  refine ⟨p.1, ?_⟩
  obtain ⟨u,v⟩ := p
  change (chain 0).Sorted (.prod interval interval) x at u
  cases u with
  | pair a b =>
    obtain ⟨i,rfl,_⟩ := a.atom_exists
    obtain ⟨j,rfl,_⟩ := b.atom_exists
    have e : ∀ i j : Fin 2, j ≤ i → i = 1 ∨ j = 0 := by decide
    rcases e i j v with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Test the converse on arbitrary open types. -/
def allSegal {n m} {B : Base theory n} {Γ : Ctx sig n m} {A : Ty sig n m}
    {G : Ground} {ρ : (chain 0).Env n} {γ : Store (chain 0) G m}
    (w : Valid B Γ ρ γ γ) (t : IsType B Γ A) (h : G.finiteOnly = false) :
    Segal.Evidence (chain_models 0) w t :=
  Segal.ofCover _ w t h twoPoint

/-- On the three-element interval there is a diagonal point outside
the horn. The two-valued ground type cannot then be Segal. -/
theorem noSegalEvidence :
    ¬ Nonempty (Segal.Evidence (chain_models 1)
      (show Valid base .nil Fin.elim0 empty empty from
        ⟨fun i => Fin.elim0 i, (fun _ e => by cases e), trivial⟩)
      (.unitF (.nil .nil))) := by
  rintro ⟨s⟩
  let x : Val M.Carrier := .pair (.atom (1 : Fin 3)) (.atom (1 : Fin 3))
  have hx : M.Contains (simplex 2) x :=
    ⟨.pair (.atom trivial) (.atom trivial), Fin.le_refl _⟩
  have miss : ¬ M.Contains horn₂₁ x := by
    rintro ⟨_, e | e⟩ <;> cases e
  have h : Good (n := 0) Fin.elim0 empty empty .unit := trivial
  let elt := fun b : Bool => h.per.element (x := ground b) ⟨b, rfl, rfl⟩
  have eq := Segal.collapse _ _ _ s x hx miss (elt true) (elt false)
  cases detect true false (h.per.equal.mp eq)

end
end RSTT.Semantics.Graph.Examples
