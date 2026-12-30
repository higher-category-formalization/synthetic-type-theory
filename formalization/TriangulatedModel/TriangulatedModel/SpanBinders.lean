import TriangulatedModel.CurriedSpan

/-! # Reconstruct the five binders from a span and a context map -/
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

variable {Δ : Cubes.{u+1}} (z : Δ ⟶ Spans.base.{u}) (k : Δ ⟶ Γ)

theorem triple (x y w : Δ ⟶ U.{u}) :
    ∃ i : Δ ⟶ (right Γ).total, i ≫ a Γ = x ∧ i ≫ l Γ = y ∧ i ≫ r Γ = w ∧
      i ≫ (right Γ).projection ≫ (left Γ).projection ≫ (source Γ).projection = k := by
  let s : ((source Γ).pull k).Value := ⟨x,terminalIsTerminal.hom_ext _ _⟩
  let i := (source Γ).pair k s
  let p : ((left Γ).pull i).Value := ⟨y,terminalIsTerminal.hom_ext _ _⟩
  let j := (left Γ).pair i p
  let q : ((right Γ).pull j).Value := ⟨w,terminalIsTerminal.hom_ext _ _⟩
  refine ⟨(right Γ).pair j q,?_,?_,(right Γ).pair_coord j q,?_⟩
  · dsimp only [j,i]
    rw [a,Family.pair_projection_assoc,Family.pair_projection_assoc,Family.pair_coord]
  · dsimp only [j]
    rw [l,Family.pair_projection_assoc,Family.pair_coord]
  · dsimp only [j,i]
    rw [Family.pair_projection_assoc,Family.pair_projection_assoc,Family.pair_projection]

theorem insert_exists :
    ∃ i, i ≫ names Γ = z ∧ i ≫ drop Γ = k := by
  obtain ⟨i,ha,hl,hr,hd⟩ := triple Γ k (z ≫ Spans.domain) (z ≫ Spans.result Spans.firstCode)
    (z ≫ Spans.result Spans.secondCode)
  have h : (z ≫ Spans.firstCode) ≫ Maps.ends = i ≫ prod.lift (a Γ) (l Γ) := by
    apply prod.hom_ext
    · rw [Category.assoc i,Category.assoc _ Maps.ends,prod.lift_fst,ha]
      exact Category.assoc _ _ _
    · rw [Category.assoc i,Category.assoc _ Maps.ends,prod.lift_snd,hl]
      exact Category.assoc _ _ _
  have F := Arrows.cartesian (a Γ) (l Γ)
  let j := F.lift _ _ h
  have jf : j ≫ f Γ = z ≫ Spans.firstCode := F.lift_fst _ _ _
  have jp : j ≫ (first Γ).projection = i := F.lift_snd _ _ _
  have t₀ : (z ≫ Spans.secondCode) ≫ Maps.ends =
      j ≫ prod.lift ((first Γ).projection ≫ a Γ) ((first Γ).projection ≫ r Γ) := by
    apply prod.hom_ext
    · rw [Category.assoc j,Category.assoc _ Maps.ends,prod.lift_fst,← Category.assoc j,jp,ha]
      change (_ ≫ _) ≫ Maps.src = z ≫ Spans.firstCode ≫ Maps.src
      rw [Category.assoc]
      exact congrArg (z ≫ ·) pullback.condition.symm
    · rw [Category.assoc j,Category.assoc _ Maps.ends,prod.lift_snd,← Category.assoc j,jp,hr]
      exact Category.assoc _ _ _
  have G := Arrows.cartesian ((first Γ).projection ≫ a Γ) ((first Γ).projection ≫ r Γ)
  let m := G.lift _ _ t₀
  have mg : m ≫ g Γ = z ≫ Spans.secondCode := G.lift_fst _ _ _
  have mp : m ≫ (second Γ).projection = j := G.lift_snd _ _ _
  refine ⟨m,?_,?_⟩
  · apply pullback.hom_ext
    · change (m ≫ names Γ) ≫ Spans.firstCode = z ≫ Spans.firstCode
      rw [Category.assoc,first_code,← Category.assoc,mp,jf]
    · change (m ≫ names Γ) ≫ Spans.secondCode = z ≫ Spans.secondCode
      rw [Category.assoc,second_code,mg]
  · rw [drop,t,Category.assoc,← Category.assoc,mp,← Category.assoc,jp,hd]

def insert := (insert_exists Γ z k).choose

@[reassoc] theorem insert_names : insert Γ z k ≫ names Γ = z :=
  (insert_exists Γ z k).choose_spec.1

@[reassoc] theorem insert_drop : insert Γ z k ≫ drop Γ = k :=
  (insert_exists Γ z k).choose_spec.2

theorem cartesian : IsPullback (names Γ) (drop Γ) (terminal.from _) (terminal.from Γ) :=
  IsPullback.mk' (terminalIsTerminal.hom_ext _ _) (fun _ _ _ => ext Γ)
    (fun _ u v _ => ⟨insert Γ u v,insert_names _ _ _,insert_drop _ _ _⟩)

theorem insert_change {Θ : Cubes.{u+1}} (h : Θ ⟶ Δ) :
    h ≫ insert Γ z k = insert Γ (h ≫ z) (h ≫ k) := by
  apply ext Γ
  · rw [Category.assoc,insert_names,insert_names]
  · rw [Category.assoc,insert_drop,insert_drop]

end Primitive.Inputs
end HomotopyPushout
end RSTT.Triangulated
