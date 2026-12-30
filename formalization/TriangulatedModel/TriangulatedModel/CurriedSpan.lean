import TriangulatedModel.ArrowContext
import TriangulatedModel.PushoutOperation

/-! # The five input binders of the pushout rule -/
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Primitive.Inputs
open Context
variable (Γ : Cubes.{u+1})

abbrev source := universeType Γ
abbrev left := universeType (source Γ).total
abbrev right := universeType (left Γ).total
abbrev a : (right Γ).total ⟶ U.{u} :=
  (right Γ).projection ≫ (left Γ).projection ≫ (source Γ).coord
abbrev l : (right Γ).total ⟶ U.{u} := (right Γ).projection ≫ (left Γ).coord
abbrev r : (right Γ).total ⟶ U.{u} := (right Γ).coord
abbrev first := Arrows.arr (a Γ) (l Γ)
abbrev second := Arrows.arr ((first Γ).projection ≫ a Γ) ((first Γ).projection ≫ r Γ)
abbrev t := (second Γ).projection ≫ (first Γ).projection
abbrev drop := t Γ ≫ (right Γ).projection ≫ (left Γ).projection ≫ (source Γ).projection
abbrev f := Arrows.arrow (a Γ) (l Γ)
abbrev g := Arrows.arrow ((first Γ).projection ≫ a Γ) ((first Γ).projection ≫ r Γ)

theorem same_source :
    ((second Γ).projection ≫ f Γ) ≫ Maps.src = g Γ ≫ Maps.src := by
  rw [Category.assoc,f,g,Arrows.source,Arrows.source]

def names : (second Γ).total ⟶ Spans.base :=
  pullback.lift ((second Γ).projection ≫ f Γ) (g Γ) (same_source Γ)

@[reassoc] theorem first_code :
    names Γ ≫ Spans.firstCode = (second Γ).projection ≫ f Γ := pullback.lift_fst _ _ _

@[reassoc] theorem second_code :
    names Γ ≫ Spans.secondCode = g Γ := pullback.lift_snd _ _ _

@[reassoc] theorem source_name :
    names Γ ≫ Spans.domain = t Γ ≫ a Γ := by
  rw [Spans.domain,first_code_assoc,f,Arrows.source,t,Category.assoc]

@[reassoc] theorem left_name :
    names Γ ≫ Spans.result Spans.firstCode = t Γ ≫ l Γ := by
  rw [Spans.result,first_code_assoc,f,Arrows.target,t,Category.assoc]

@[reassoc] theorem right_name :
    names Γ ≫ Spans.result Spans.secondCode = t Γ ≫ r Γ := by
  rw [Spans.result,second_code_assoc,g,Arrows.target,t,Category.assoc]

theorem ext {Δ : Cubes.{u+1}} {i j : Δ ⟶ (second Γ).total}
    (hn : i ≫ names Γ = j ≫ names Γ) (hd : i ≫ drop Γ = j ≫ drop Γ) : i = j := by
  have h (z : Spans.base.{u} ⟶ U.{u}) : i ≫ names Γ ≫ z = j ≫ names Γ ≫ z := by
    rw [← Category.assoc,← Category.assoc,hn]
  have ha := h Spans.domain
  have hl := h (Spans.result Spans.firstCode)
  have hr := h (Spans.result Spans.secondCode)
  rw [source_name] at ha
  rw [left_name] at hl
  rw [right_name] at hr
  have h₁ := congrArg (· ≫ Spans.firstCode) hn
  have h₂ := congrArg (· ≫ Spans.secondCode) hn
  rw [Category.assoc,Category.assoc,first_code] at h₁
  rw [Category.assoc,Category.assoc,second_code] at h₂
  apply (Arrows.cartesian _ _).hom_ext h₂
  apply (Arrows.cartesian _ _).hom_ext (by rw [Category.assoc,Category.assoc];exact h₁)
  rw [Category.assoc,Category.assoc]
  apply (right Γ).square.hom_ext (by rw [Category.assoc,Category.assoc];exact hr)
  apply (left Γ).square.hom_ext (by simp only [Category.assoc];exact hl)
  apply (source Γ).square.hom_ext (by simp only [Category.assoc];exact ha)
  simp only [Category.assoc]
  exact hd

end Primitive.Inputs
end HomotopyPushout
end RSTT.Triangulated
