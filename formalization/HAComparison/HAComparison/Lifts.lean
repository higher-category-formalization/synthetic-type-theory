import HAComparison.Base
import HigherAlgebra.Operad.OperadMap

/-!
# Transport the coCartesian-edge test to the HA base

A factorization over one skeleton can be read over the other. In particular
the same color equality detects coCartesian edges in both nerves.
-/

open CategoryTheory HigherAlgebra HigherToposTheory HigherToposTheory.NerveSimplices
open HigherAlgebra.FinitePointed (ρ IsInert)
open scoped Simplicial

namespace RSTT.HAComparison
open Simplicial.Transfer.FinStar ClassifyingDiagram.FinGeometry FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {q : Prop} {A : Type} [AddCommGroup A] {X Y : ListObj q A}

theorem homLift_iff (u : X ⟶ Y) (f : Based X.arity Y.arity) :
    (operators q A).IsHomLift (encode f) u ↔ u.base = f := by
  constructor
  · intro h
    exact encode_injective (IsHomLift.eq_of_isHomLift (operators q A) (encode f) u).symm
  · rintro rfl
    exact Functor.IsHomLift.map _

theorem universal_iff (u : X ⟶ Y) :
    Universal (operators q A) u ↔ Universal (FinLifts.forget q A) u := by
  constructor
  · intro h Z g w e
    obtain ⟨v, ⟨hv, he⟩, hu⟩ := h Z (encode g) w
      ((encode_seq u.base g).symm.trans (congrArg encode e))
    refine ⟨v, ⟨encode_injective hv, he⟩, ?_⟩
    rintro t ⟨rfl, ht⟩
    exact hu t ⟨rfl, ht⟩
  · intro h Z g w e
    obtain ⟨f, rfl⟩ : ∃ f : Based Y.arity Z.arity, encode f = g := ⟨decode g, encode_decode g⟩
    have hh : u.base.seq f = w.base := encode_injective ((encode_seq u.base f).trans e)
    obtain ⟨v, ⟨hv, he⟩, hu⟩ := h Z f w hh
    refine ⟨v, ⟨congrArg encode hv, he⟩, ?_⟩
    rintro t ⟨ht, ht'⟩
    exact hu t ⟨encode_injective ht, ht'⟩

theorem cocartesian_edge_iff (u : X ⟶ Y) :
    IsCocartesianEdge (projection q A) (edge u) ↔ push u.base X.color = Y.color :=
  (FinLifts.cocartesian_iff _ _).trans ((universal_iff u).trans ⟨necessary, universal⟩)

/-- The same unique factorization proves the Mathlib lifting property
used by HA's criterion for nerves. -/
theorem strong (u : X ⟶ Y) (h : push u.base X.color = Y.color) :
    (operators q A).IsStronglyCocartesian (encode u.base) u where
  toIsHomLift := Functor.IsHomLift.map _
  universal_property' {Z} g w _ := by
    have hw := IsHomLift.eq_of_isHomLift (operators q A) (encode u.base ≫ g) w
    obtain ⟨v, ⟨hv, he⟩, hu⟩ := (universal_iff u).mpr (universal h) Z g w hw
    refine ⟨v, ⟨hv ▸ Functor.IsHomLift.map _, he⟩, ?_⟩
    rintro t ⟨ht, ht'⟩
    exact hu t ⟨(IsHomLift.eq_of_isHomLift (operators q A) g t).symm, ht'⟩

/-- HA's inert edges recover precisely the existing marking of the operators. -/
theorem inert_edge_iff (u : X ⟶ Y) :
    Operad.IsInertEdge (projection q A) (edge u) ↔
      Inert u.base ∧ push u.base X.color = Y.color := by
  rw [Operad.IsInertEdge, cocartesian_edge_iff]
  apply and_congr_left
  intro _
  rw [projection, edge_map]
  constructor
  · rintro ⟨M, N, f, he, hf⟩
    have h : ComposableArrows.mk₁ ((operators q A).map u) = ComposableArrows.mk₁ f :=
      (SSet.yonedaEquiv (X := FinitePointed.nerve.{0}) (n := ⦋1⦌)).symm.injective he
    apply (encode_inert u.base).mp
    change IsInert (ComposableArrows.mk₁ ((operators q A).map u)).hom
    rw [h]
    exact hf
  · exact fun h => ⟨_, _, encode u.base, rfl, (encode_inert _).mpr h⟩

theorem marking (e : Δ[1] ⟶ nerve (ListObj q A)) :
    Operad.IsInertEdge (projection q A) e ↔ e ∈ (total q A).marked := by
  obtain ⟨X, Y, u, rfl⟩ := edge_exists e
  exact (inert_edge_iff u).trans (marked_iff u).symm

end
end RSTT.HAComparison
