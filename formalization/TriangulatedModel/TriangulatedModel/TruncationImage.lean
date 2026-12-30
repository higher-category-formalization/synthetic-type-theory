import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import TriangulatedModel.SmallReduction

/-! # Images of injective fibrations over cubical presheaves -/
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


namespace Truncation
open Universe


open SSet

theorem mono_factor {E I B : SSet.{u}} (e : E ⟶ I) (m : I ⟶ B)
    [Epi e] [Mono m] [Fibration (e ≫ m)] : Fibration m := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨v⟩⟩ := hi
  constructor
  intro a b sq
  obtain ⟨j,hj⟩ := exists_ne v
  let d := horn.ι v j hj
  have se : Function.Surjective (e.app (op ⦋n⦌)) := (epi_iff_surjective _).mp inferInstance
  obtain ⟨x,hx⟩ := se (yonedaEquiv (d ≫ a))
  let c : Δ[n] ⟶ E := yonedaEquiv.symm x
  have h : c ≫ e = d ≫ a := by
    unfold c
    rw [yonedaEquiv_symm_comp,hx,Equiv.symm_apply_apply]
  have : Cofibration (stdSimplex.δ.{u} j) := (SSet.modelCategoryQuillen.cofibration_iff _).mpr
    inferInstance
  have : WeakEquivalence (stdSimplex.δ.{u} j) :=
    (weakEquivalence_iff _).mpr (simplicialGeometricWeakEquivalences_stdSimplex _)
  have t : CommSq c (stdSimplex.δ j) (e ≫ m) b := by
    constructor
    rw [← Category.assoc,h,Category.assoc,sq.w,← Category.assoc,horn.ι_ι]
  refine CommSq.HasLift.mk' ⟨t.lift ≫ e,?_,(Category.assoc _ _ _).trans t.fac_right⟩
  apply (cancel_mono m).mp
  rw [Category.assoc,Category.assoc,t.fac_right,sq.w]

variable {E I B : Cubes.{u}}

theorem fibration_of_rows (m : I ⟶ B) [Mono m] (h : RowFib m) : Fibration m := by
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro X Y i hi
  obtain ⟨hc,hw⟩ := (mem_trivialCofibrations_iff _).mp hi
  constructor
  intro a b sq
  let s (j : Shapeᵒᵖ) : CommSq (a.app j) (i.app j) (m.app j) (b.app j) :=
    ⟨NatTrans.congr_app sq.w j⟩
  have h' (j : Shapeᵒᵖ) : (s j).HasLift := by
    have := h j
    have : WeakEquivalence (i.app j) := (TinyInterval.Derived.weak_iff _).mp hw j
    have : Cofibration (i.app j) := (SSet.modelCategoryQuillen.cofibration_iff _).mpr
      ((NatTrans.mono_iff_mono_app _).mp ((cof_iff _).mp hc) j)
    infer_instance
  let l : Y ⟶ I :=
    { app := fun j => (s j).lift
      naturality := by
        intro j k t
        apply (cancel_mono (m.app k)).mp
        rw [Category.assoc,(s k).fac_right,Category.assoc,m.naturality,
          ← Category.assoc,(s j).fac_right,b.naturality] }
  exact CommSq.HasLift.mk' ⟨l,NatTrans.ext (funext fun j => (s j).fac_left),
    NatTrans.ext (funext fun j => (s j).fac_right)⟩

variable (p : E ⟶ B)

def support : Cubes.{u} where
  obj j := (Subfunctor.range (p.app j)).toFunctor
  map {j k} t := Subfunctor.lift ((Subfunctor.range (p.app j)).ι ≫ B.map t) (by
    intro d _ e
    obtain ⟨⟨_,x,rfl⟩,rfl⟩ := e
    exact ⟨(E.map t).app d x, ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality t) d) x⟩)
  map_id j := by
    apply (cancel_mono (Subfunctor.range (p.app j)).ι).mp
    rw [Subfunctor.lift_ι,B.map_id,Category.comp_id,Category.id_comp]
  map_comp {j k l} t s := by
    apply (cancel_mono (Subfunctor.range (p.app l)).ι).mp
    rw [Subfunctor.lift_ι,B.map_comp,Category.assoc,Subfunctor.lift_ι,Subfunctor.lift_ι_assoc,Category.assoc]

def inclusion : support p ⟶ B where
  app j := (Subfunctor.range (p.app j)).ι
  naturality _ _ _ := rfl

def inc : E ⟶ support p where
  app j := Subfunctor.toRange (p.app j)
  naturality j k t := by
    apply (cancel_mono (Subfunctor.range (p.app k)).ι).mp
    rw [Category.assoc,Subfunctor.toRange_ι,Category.assoc]
    exact p.naturality t

@[reassoc] theorem inc_inclusion : inc p ≫ inclusion p = p := rfl

instance : Mono (inclusion p) :=
  (NatTrans.mono_iff_mono_app _).mpr fun j =>
    inferInstanceAs (Mono (Subfunctor.range (p.app j)).ι)

instance : Epi (inc p) :=
  (NatTrans.epi_iff_epi_app _).mpr fun j =>
    inferInstanceAs (Epi (Subfunctor.toRange (p.app j)))

theorem inclusion_fib (h : RowFib p) : Fibration (inclusion p) := by
  apply fibration_of_rows
  intro j
  have : Fibration ((inc p).app j ≫ (inclusion p).app j) := h j
  exact mono_factor ((inc p).app j) ((inclusion p).app j)

instance [hp : Fibration p] : Fibration (inclusion p) := by
  apply inclusion_fib
  intro j
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SmallTest.pointwise ((fibration_iff_small_tests.{u,0} p).mp hp) j

end Truncation
end RSTT.Triangulated
