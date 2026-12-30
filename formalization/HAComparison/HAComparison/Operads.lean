import HAComparison.Lifts

/-!
# Two ∞-operads with integer colors and abelian decorations

The HA nerve criterion reduces the Segal mapping-space condition to
unique reconstruction of a decorated operator from its components.
The reconstruction below accepts any chosen projection lifts.
-/

open CategoryTheory HigherAlgebra
open HigherAlgebra.FinitePointed (ρ IsInert)

namespace RSTT.HAComparison
open Simplicial.Transfer.FinStar ClassifyingDiagram.FinGeometry FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {q : Prop} {A : Type} [AddCommGroup A] {Y : ListObj q A}

/-- A lift of any admissible map, over exactly the requested HA morphism. -/
theorem lift_allowed (X : ListObj q A) (N : FinitePointed.{0})
    (f : (operators q A).obj X ⟶ N) (h : q ∨ IsInert f) :
    ∃ (Z : ListObj q A) (u : X ⟶ Z), (operators q A).IsStronglyCocartesian f u := by
  obtain ⟨g, rfl⟩ : ∃ g : Based X.arity N.arity, encode g = f := ⟨decode f, encode_decode f⟩
  have hg : Allowed q g := h.imp_right (encode_inert g).mp
  exact ⟨_, FinLifts.lift X hg, strong (FinLifts.lift X hg) rfl⟩

theorem strong_projection (L : Projections Y) (j : ULift.{0} (Fin Y.arity)) :
    (operators q A).IsStronglyCocartesian (ρ (ar Y.arity) j) (L.leg j.down) := by
  have h := strong (L.leg j.down) ((cocart _).mp (L.cocart j.down))
  rw [L.base, encode_projection] at h
  exact h

/-- Recover a unique operation with the prescribed base and unary composites.
This also applies when there are no outputs. -/
theorem glue_unique (L : Projections Y) (X : ListObj q A)
    (f : (operators q A).obj X ⟶ (operators q A).obj Y)
    (g : ∀ j : ULift.{0} (Fin Y.arity), X ⟶ L.target j.down)
    (hg : ∀ j, (operators q A).IsHomLift (f ≫ ρ (ar Y.arity) j) (g j)) :
    ∃! u : X ⟶ Y, (operators q A).IsHomLift f u ∧ ∀ j, u ≫ L.leg j.down = g j := by
  obtain ⟨a, rfl⟩ : ∃ a : Based X.arity Y.arity, encode a = f := ⟨decode f, encode_decode f⟩
  let parts (i : Fin Y.arity) : L.Piece X a i := by
    refine ⟨g ⟨i⟩, (homLift_iff _ _).mp ?_⟩
    rw [encode_seq, encode_projection]
    exact hg ⟨i⟩
  let split := L.operations X a
  let u := split.symm parts
  have hu : split u = parts := split.apply_symm_apply parts
  refine ⟨u.val, ⟨(homLift_iff _ _).mpr u.property, ?_⟩, ?_⟩
  · intro j
    exact congrArg Subtype.val (congrFun hu j.down)
  · rintro v ⟨hv, he⟩
    let w : Projections.Ops X Y a := ⟨v, (homLift_iff _ _).mp hv⟩
    have hw : split w = parts := by
      funext i
      exact Subtype.ext (he ⟨i⟩)
    exact congrArg Subtype.val (split.injective (hw.trans hu.symm))

/-- Assemble any tuple of unary objects, retaining their specified colors. -/
theorem gather_unary (q : Prop) (A : Type) [AddCommGroup A] (N : FinitePointed.{0})
    (z : ULift.{0} (Fin N.arity) → ListObj q A)
    (hz : ∀ i, (operators q A).obj (z i) = ar 1) :
    ∃ (Y : ListObj q A) (e : ∀ i, Y ⟶ z i), (operators q A).obj Y = N ∧
      ∀ i, (operators q A).IsStronglyCocartesian (ρ N i) (e i) := by
  have shape (i) : ∃ c : Colors 1, z i = ⟨1, c⟩ := by
    have hi : (z i).arity = 1 := congrArg FinitePointed.arity (hz i)
    generalize z i = X at hi ⊢
    obtain ⟨n, c⟩ := X
    change n = 1 at hi
    subst n
    exact ⟨c, rfl⟩
  choose c hc using shape
  obtain rfl : z = fun i => ⟨1, c i⟩ := funext hc
  let xs : Fin N.arity → Colors 1 := fun i => c ⟨i⟩
  choose e he hm using assemble_projection q A xs
  refine ⟨gather q A xs, fun i => e i.down, rfl, fun i => ?_⟩
  have h := strong (e i.down) ((marked_iff _).mp (hm i.down)).2
  rw [he, encode_projection] at h
  exact h

/-- Both categories of operators give ∞-operads in the sense of Higher Algebra. -/
theorem isOperad (q : Prop) (A : Type) [AddCommGroup A] :
    Operad.IsInfinityOperad (projection q A) := by
  apply Operad.isInfinityOperad_nerveMap (operators q A)
  · exact fun X N f hf => lift_allowed X N f (.inr hf)
  · intro Y
    let L := Projections.standard Y
    exact ⟨fun i => L.target i.down, fun i => L.leg i.down, strong_projection L, glue_unique L⟩
  · exact gather_unary q A

end
end RSTT.HAComparison
