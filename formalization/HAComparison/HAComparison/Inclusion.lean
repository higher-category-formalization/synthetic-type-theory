import HAComparison.Operads

/-!
# Inclusion of the restricted operators

Enlarging the allowed class of pointed maps retains the colors and
the entire decoration of each arrow. Over any permitted base map
the operation sets on both sides agree.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.NerveSimplices
open scoped Simplicial
open HigherAlgebra

namespace RSTT.HAComparison
open Simplicial.Transfer.FinStar ClassifyingDiagram.FinGeometry FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {q r : Prop} {A : Type} [AddCommGroup A]

def enlarge (h : q → r) (A : Type) [AddCommGroup A] : ListObj q A ⥤ ListObj r A where
  obj X := ⟨X.arity, X.color⟩
  map {X Y} u := (⟨u.base, u.label, u.allowed.imp_left h, u.bound⟩ :
    Op (⟨X.arity, X.color⟩ : ListObj r A) ⟨Y.arity, Y.color⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem enlarge_over (h : q → r) (A : Type) [AddCommGroup A] :
    enlarge h A ⋙ FinLifts.forget r A = FinLifts.forget q A := rfl

/-- Over each permitted pointed map the inclusion has an inverse
on all operations, including arbitrary labels. -/
def operationEquiv (h : q → r) (X Y : ListObj q A) {f : Based X.arity Y.arity}
    (hf : Allowed q f) :
    Projections.Ops X Y f ≃
      Projections.Ops ((enlarge h A).obj X) ((enlarge h A).obj Y) f where
  toFun u := ⟨(enlarge h A).map u.val, u.property⟩
  invFun u := ⟨(⟨u.val.base, u.val.label, u.property.symm ▸ hf, u.val.bound⟩ : Op X Y), u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem in_image_iff (h : q → r) {X Y : ListObj q A}
    (u : (enlarge h A).obj X ⟶ (enlarge h A).obj Y) :
    (∃ v : X ⟶ Y, (enlarge h A).map v = u) ↔ Allowed q u.base := by
  constructor
  · rintro ⟨v,rfl⟩
    exact v.allowed
  · intro e
    let w := operationEquiv h X Y e
    exact ⟨(w.symm ⟨u,rfl⟩).val, congrArg Subtype.val (w.apply_symm_apply ⟨u,rfl⟩)⟩


theorem enlarge_projection (h : q → r) (A : Type) [AddCommGroup A] :
    nerveMap (enlarge h A) ≫ projection r A = projection q A := rfl

/-- Inertness of the underlying HA map. A strict color inequality may
still prevent the edge in the total space from being inert. -/
def overInert (e : Δ[1] ⟶ FinitePointed.nerve.{0}) : Prop :=
  FinitePointed.IsInert (SSet.yonedaEquiv e).hom

theorem overInert_edge {X Y : ListObj q A} (u : X ⟶ Y) :
    overInert (edge u ≫ projection q A) ↔ Inert u.base := by
  rw [projection, edge_map]
  change FinitePointed.IsInert ((SSet.yonedaEquiv (X := nerve FinitePointed.{0}) (n := ⦋1⦌))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((operators q A).map u)))).hom ↔ _
  rw [Equiv.apply_symm_apply]
  exact encode_inert u.base

theorem permitted (e : Δ[1] ⟶ nerve (ListObj q A)) :
    q ∨ overInert (e ≫ projection q A) := by
  obtain ⟨X,Y,u,rfl⟩ := edge_exists e
  rw [overInert_edge]
  exact u.allowed

/-- The image on edges contains all arrows over admissible HA base maps,
including those whose color bound is strict. -/
theorem enlarge_image_iff (h : q → r) (e : Δ[1] ⟶ nerve (ListObj r A)) :
    (∃ d : Δ[1] ⟶ nerve (ListObj q A), d ≫ nerveMap (enlarge h A) = e) ↔
      q ∨ overInert (e ≫ projection r A) := by
  constructor
  · rintro ⟨d,rfl⟩
    rw [Category.assoc, enlarge_projection]
    exact permitted d
  · obtain ⟨X,Y,u,rfl⟩ := edge_exists e
    rw [overInert_edge]
    intro hu
    let X' : ListObj q A := ⟨X.arity,X.color⟩
    let Y' : ListObj q A := ⟨Y.arity,Y.color⟩
    obtain ⟨v,hv⟩ := (in_image_iff h (X := X') (Y := Y') u).mpr hu
    exact ⟨edge v, (edge_map _ v).trans (congrArg edge hv)⟩

abbrev inclusion (A : Type) [AddCommGroup A] :=
  nerveMap (enlarge (fun _ : False => True.intro) A)

theorem inclusion_image_iff (e : Δ[1] ⟶ nerve (ListObj True A)) :
    (∃ d : Δ[1] ⟶ nerve (ListObj False A), d ≫ inclusion A = e) ↔
      overInert (e ≫ projection True A) :=
  (enlarge_image_iff (fun _ : False => True.intro) e).trans (iff_of_eq (false_or _))

/-- Enlarging the class of maps preserves and reflects inertness in HA. -/
theorem enlarge_inert_iff (h : q → r) (e : Δ[1] ⟶ nerve (ListObj q A)) :
    Operad.IsInertEdge (projection r A) (e ≫ nerveMap (enlarge h A)) ↔
      Operad.IsInertEdge (projection q A) e := by
  obtain ⟨X,Y,u,rfl⟩ := edge_exists e
  rw [edge_map, inert_edge_iff, inert_edge_iff]
  rfl

theorem enlarge_isOperadMap (h : q → r) (A : Type) [AddCommGroup A] :
    Operad.IsOperadMap (projection q A) (projection r A) (nerveMap (enlarge h A)) :=
  ⟨enlarge_projection h A, fun e => (enlarge_inert_iff h e).mpr⟩

theorem inclusion_isOperadMap (A : Type) [AddCommGroup A] :
    Operad.IsOperadMap (projection False A) (projection True A) (inclusion A) :=
  enlarge_isOperadMap (fun _ : False => True.intro) A

/-- A vertical strict increase of color occurs in the image over an inert
base map, although it fails the cocartesian part of the inert-edge test. -/
theorem strict_in_image (A : Type) [AddCommGroup A] :
    (∃ d : Δ[1] ⟶ nerve (ListObj False A), d ≫ inclusion A = edge (rise True A)) ∧
      ¬ Operad.IsInertEdge (projection True A) (edge (rise True A)) := by
  refine ⟨⟨edge (rise False A),edge_map _ _⟩, ?_⟩
  intro h
  have e := ((inert_edge_iff _).mp h).2
  change push (.id 1) (0 : Colors 1) = (fun _ => (1 : ℤ)) at e
  rw [push_id] at e
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun e 0)

/-- The fold detects the necessary condition on any simplicial map over
the HA base. The source and target decorations need not be the same. -/
theorem forced_permission {B : Type} [AddCommGroup B]
    {F : nerve (ListObj q A) ⟶ nerve (ListObj r B)}
    (over : F ≫ projection r B = projection q A) : q → r := by
  intro hq
  let X : ListObj q A := ⟨2,0⟩
  let u := FinLifts.lift X (f := fold) (.inl hq)
  have h := permitted (edge u ≫ F)
  rw [Category.assoc, over, overInert_edge] at h
  exact h.resolve_right fold_not_inert

/-- The inclusions realize every possible direction of an operad map
for fixed decorations. -/
theorem exists_operadMap_iff (q r : Prop) (A : Type) [AddCommGroup A] :
    (∃ F, Operad.IsOperadMap (projection q A) (projection r A) F) ↔ (q → r) :=
  ⟨fun ⟨_,h⟩ => forced_permission h.1, fun h => ⟨_,enlarge_isOperadMap h A⟩⟩

theorem no_reverse (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    ¬ ∃ F, Operad.IsOperadMap (projection True A) (projection False B) F :=
  fun ⟨_,h⟩ => forced_permission h.1 trivial

end
end RSTT.HAComparison
