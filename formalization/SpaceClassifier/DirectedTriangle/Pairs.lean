import DirectedTriangle.Composition

/-! Composability is preserved by the universal action comparison. -/
open CategoryTheory HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
set_option maxRecDepth 4096


namespace Two
open scoped SSet.modelCategoryQuillen
local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y Z U : Double.{u}}

theorem base_change {p : Hom X Z} (a : Hom Y Z) (i : Hom U Y)
    (hp : Fib p) (w : Levelwise i) : Levelwise (Split.lift p a i) := by
  obtain ⟨M, c⟩ := compatible.{u}
  let _ := M
  unfold Levelwise at w ⊢
  rw [← c.weak,← weakEquivalence_iff] at w ⊢
  exact (isRightProper_iff _).mp c.proper (cartesian p a i).flip
    ((c.fib _).mpr (pull_fibration p a hp)) w

theorem comp {p : Hom X Y} {q : Hom Y Z} (h : Levelwise p) (k : Levelwise q) :
    Levelwise (q.comp p) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  unfold Levelwise at h k ⊢
  rw [← c.weak,← weakEquivalence_iff] at h k ⊢
  change WeakEquivalence (map p ≫ map q)
  infer_instance

theorem first_projection {Y : Double.{u}} (X : Double.{u}) (h : IsReedyFibrant (obj Y)) :
    Fib (fst X Y) := by
  apply (hornTest _).mp
  intro m n j l r e
  obtain ⟨v,hv,_⟩ := (hornTest _).mpr (Restriction.constant_fib h) m n j
    ((snd _ _).comp l) ⟨fun _ => PUnit.unit,fun _ _ _ => rfl⟩ rfl
  exact ⟨pair r v,Hom.ext fun z => Prod.ext (Hom.at e.symm z) (Hom.at hv z),rfl⟩

theorem second_projection {X : Double.{u}} (Y : Double.{u}) (h : IsReedyFibrant (obj X)) :
    Fib (snd X Y) := by
  apply (hornTest _).mp
  intro m n j l r e
  obtain ⟨v,hv,_⟩ := (hornTest _).mpr (Restriction.constant_fib h) m n j
    ((fst _ _).comp l) ⟨fun _ => PUnit.unit,fun _ _ _ => rfl⟩ rfl
  exact ⟨pair v r,Hom.ext fun z => Prod.ext (Hom.at hv z) (Hom.at e.symm z),rfl⟩

theorem finish_fib : Fib Action.finish.{u} := by
  have h := isReedyFibration_comp Action.arrow_fib.{u}
    (second_projection Spaces DirectedUniverse.fibrant)
  exact h

theorem src_fib : Fib src.{u} := by
  have h := isReedyFibration_comp (pull_fibration _ Action.codes.{u} Maps.endpoints_fib)
    (first_projection Spaces DirectedUniverse.fibrant)
  exact h

abbrev Arrows := Sec.context Action.start.{u} Action.finish
abbrev Mid := Sec.context src.{u} Action.finish
abbrev Maps₂ := Sec.context src.{u} tgt

def first : Hom Arrows.{u} Mid where
  app z := ⟨(z.val.1,Action.comparison.app z.val.2),z.property⟩
  nat i j z := Subtype.ext (Prod.ext rfl (Action.comparison.nat i j z.val.2))

def second : Hom Mid.{u} Maps₂ := Split.lift src tgt Action.comparison

def flip (p : Hom X Z) (q : Hom Y Z) : Double.Equiv (Sec.context p q) (Sec.context q p) where
  hom := ⟨fun z => ⟨(z.val.2,z.val.1),z.property.symm⟩,fun _ _ _ => rfl⟩
  inv := ⟨fun z => ⟨(z.val.2,z.val.1),z.property.symm⟩,fun _ _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

def first_square : Comparison first.{u} (Split.lift Action.finish src Action.comparison) :=
  ⟨flip Action.start Action.finish,flip src Action.finish,fun _ => rfl⟩

def compare : Hom Arrows.{u} Maps₂ := second.comp first

theorem pair_weak : Levelwise compare.{u} :=
  comp ((weak_size.{u+1,0} first_square).mpr
    (base_change src Action.comparison finish_fib directed_univalence))
    (base_change tgt Action.comparison src_fib directed_univalence)

end Two

end
end RSTT.Simplicial.DirectedUniverse.Triangle
