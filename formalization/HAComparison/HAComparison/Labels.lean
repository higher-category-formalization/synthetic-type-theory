import HAComparison.Inclusion

/-! # Change of the decoration group

A homomorphism changes labels while preserving and reflecting the
coCartesian color test. This also settles existence of operad maps
between examples with different groups.
-/

open CategoryTheory HigherAlgebra HigherToposTheory.NerveSimplices
open scoped Simplicial

namespace RSTT.HAComparison

open Simplicial.Transfer.FinStar ClassifyingDiagram.FinGeometry FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem push_labels (φ : A →+ B) {n m : ℕ} (f : Based n m) (a : Labels A n) :
    push f (φ ∘ a) = φ ∘ push f a := by
  funext i
  simp only [Function.comp_apply, push, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

variable (q : Prop)

def relabel (φ : A →+ B) : ListObj q A ⥤ ListObj q B where
  obj X := ⟨X.arity, X.color⟩
  map {X Y} u := (⟨u.base, φ ∘ u.label, u.allowed, u.bound⟩ :
    Op (⟨X.arity, X.color⟩ : ListObj q B) ⟨Y.arity, Y.color⟩)
  map_id X := by
    refine Op.ext ?_ ?_
    · rfl
    funext i
    exact map_zero φ
  map_comp {X Y Z} u v := by
    refine Op.ext ?_ ?_
    · rfl
    change φ ∘ (push v.base u.label + v.label) =
      push v.base (φ ∘ u.label) + φ ∘ v.label
    rw [push_labels]
    funext i
    exact map_add φ _ _

theorem relabel_id : relabel q (AddMonoidHom.id A) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y u
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem relabel_comp (φ : A →+ B) (ψ : B →+ C) :
    relabel q (ψ.comp φ) = relabel q φ ⋙ relabel q ψ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y u
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem relabel_inert_iff (φ : A →+ B) (e : Δ[1] ⟶ nerve (ListObj q A)) :
    Operad.IsInertEdge (projection q B) (e ≫ nerveMap (relabel q φ)) ↔
      Operad.IsInertEdge (projection q A) e := by
  obtain ⟨X, Y, u, rfl⟩ := edge_exists e
  rw [edge_map, inert_edge_iff, inert_edge_iff]
  rfl

theorem relabel_isOperadMap (φ : A →+ B) :
    Operad.IsOperadMap (projection q A) (projection q B) (nerveMap (relabel q φ)) :=
  ⟨rfl, fun e => (relabel_inert_iff q φ e).mpr⟩

/-- The fold is the only obstruction to *existence* in this family.
The reverse implication uses the zero homomorphism on decorations. -/
theorem exists_operadMap_between_iff (r : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (∃ F, Operad.IsOperadMap (projection q A) (projection r B) F) ↔ (q → r) :=
  ⟨fun ⟨_, h⟩ => forced_permission h.1,
    fun h => ⟨_, (relabel_isOperadMap q (0 : A →+ B)).comp (enlarge_isOperadMap h B)⟩⟩

end
end RSTT.HAComparison
