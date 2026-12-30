import TriangulatedModel.SimplicialElimStability

/-!
# The dependent sum of small types with a proof of simpliciality

The proof uses the actual interval predicate. Its comparison with
the equivalent unit predicate is a span of trivial fibrations over U.
This yields simpliciality of the sum and identifies its classifier.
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


namespace Simplicial.Codes
open Universe

local instance : Fibration generic.{u} := Universe.fibration

abbrev space := Family.type generic.{u}
abbrev forget : space.{u} ⟶ Universe.U := Family.proof generic
abbrev display := pullback.fst forget.{u} generic

theorem forget_fib : Fibration forget.{u} := Family.fibration _

theorem space_fib : IsFibrant space.{u} := by
  have := Universe.fibrant.{u}
  have := forget_fib.{u}
  exact isFibrant_of_fibration forget

theorem display_local : Reflect.Local display.{u} :=
  (Family.substituted (IsPullback.of_hasPullback forget.{u} generic).flip).mp
    ⟨𝟙 _,Category.id_comp _⟩

theorem display_code : HasCode display.{u} :=
  ⟨_,_,(IsPullback.of_hasPullback _ _).flip⟩

theorem display_fib : Reflect.Model.fib display.{u} :=
  (Reflect.Model.fib_iff _).mpr ((Reflect.localized _).mpr
    ⟨((recognized _).mp display_code).2,display_local⟩)

abbrev graph := pullback forget.{u} Reflect.Codes.forget
abbrev left : graph.{u} ⟶ space := pullback.fst _ _
abbrev right : graph.{u} ⟶ Reflect.Codes.space := pullback.snd _ _

theorem left_trivial : trivialFibrations _ left.{u} := by
  have : Fibration (Over.mk generic.{u}).hom := Universe.fibration
  have := Reflect.relative generic.{u}
  exact Fibers.unique (Reflect.unit generic) forget
    ((Reflect.local_iff (IsPullback.of_hasPullback forget.{u} generic).flip).mp display_local)

theorem right_trivial : trivialFibrations _ right.{u} := by
  have t := Family.proof_contractible
    (IsPullback.of_hasPullback Reflect.Codes.forget.{u} generic).flip
    Reflect.Codes.display_local
  have v := IsPullback.of_hasPullback forget.{u} Reflect.Codes.forget
  let i := v.flip.isoPullback
  have e : i.hom ≫ pullback.fst _ _ = right.{u} := v.flip.isoPullback_hom_fst
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp t
  rw [← e]
  exact mem_trivialFibrations _

theorem witness : ∃ i : space.{u} ⟶ graph, i ≫ left = 𝟙 _ := by
  have : Cofibration (initial.to space.{u}) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp left_trivial.{u}
  have sq : CommSq (initial.to _) (initial.to space.{u}) left (𝟙 _) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

def toUnit := witness.{u}.choose ≫ right

theorem toUnit_over : toUnit.{u} ≫ Reflect.Codes.forget = forget := by
  unfold toUnit
  rw [Category.assoc,show right.{u} ≫ Reflect.Codes.forget = left ≫ forget from pullback.condition.symm,
    ← Category.assoc,witness.{u}.choose_spec,Category.id_comp]

theorem toUnit_weak : WeakEquivalence toUnit.{u} := by
  have := ((mem_trivialFibrations_iff _).mp left_trivial.{u}).2
  have := ((mem_trivialFibrations_iff _).mp right_trivial.{u}).2
  have : WeakEquivalence witness.{u}.choose := weakEquivalence_of_postcomp_of_fac witness.choose_spec
  unfold toUnit
  infer_instance

theorem simplicial : IsSimp space.{u} := by
  have := space_fib.{u}
  have := Reflect.Codes.space_fibrant.{u}
  have := toUnit_weak.{u}
  exact transfer toUnit Reflect.Codes.simplicial

theorem contractible : trivialFibrations _ (Test.proof space.{u}) := by
  have := space_fib.{u}
  exact Test.contractible _ simplicial

end Simplicial.Codes
end RSTT.Triangulated
