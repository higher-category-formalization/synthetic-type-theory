import HigherToposTheory.Chapter2.GrothendieckGroupoids
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import ClassifyingDiagram.Elements
import HigherFin

/-! A left fibration of simplicial sets over a quasicategory induces a
Reedy left fibration of coherent nerves. Specialize to the projection of
the Grothendieck construction of a small diagram of groupoids. -/

namespace RSTT.ClassifyingDiagram.FinGeometry
open CategoryTheory Limits MonoidalClosed
open MorphismProperty (monomorphisms)
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open SSet
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A B K L : SSet.{u}}
abbrev cotensor (p : A ⟶ B) (i : K ⟶ L) :=
  Functor.PullbackObjObj.ofHasPullback internalHom i p

/-- Identify the whole relative restriction target, retaining both projections. -/
theorem square (p : A ⟶ B) (i : K ⟶ L) :
    IsPullback
      (ordinalGroupoidSingular.map (cotensor p i).fst ≫ (coherentNerveWeightedLimitIso K A).inv)
      (ordinalGroupoidSingular.map (cotensor p i).snd ≫ (coherentNerveWeightedLimitIso L B).inv)
      (horizontalWeightedLimitMap (coherentNerve.map p) K)
      (horizontalRestriction (coherentNerve.obj B) i) := by
  let := ordinalGroupoidAdjunction.rightAdjoint_preservesLimits
  have h := (cotensor p i).isPullback.map ordinalGroupoidSingular
  refine h.of_iso' (Iso.refl _) (coherentNerveWeightedLimitIso K A)
    (coherentNerveWeightedLimitIso L B) (coherentNerveWeightedLimitIso K B) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact (coherentNerveWeightedLimitIso_natural_target K p).symm
  · exact (coherentNerveWeightedLimitIso_natural_weight i B).symm

def relative (p : A ⟶ B) (i : K ⟶ L) :
    Arrow.mk (relativeHorizontalRestriction (coherentNerve.map p) i) ≅
      Arrow.mk (ordinalGroupoidSingular.map (cotensor p i).π) := by
  let h := square p i
  refine Arrow.isoMk (coherentNerveWeightedLimitIso L A) h.isoPullback.symm ?_
  change (coherentNerveWeightedLimitIso L A).hom ≫ ordinalGroupoidSingular.map (cotensor p i).π =
    relativeHorizontalRestriction (coherentNerve.map p) i ≫ h.isoPullback.inv
  apply h.hom_ext
  · have r := congrArg ordinalGroupoidSingular.map (cotensor p i).π_fst
    rw [Functor.map_comp] at r
    simp only [Category.assoc,h.isoPullback_inv_fst,relativeHorizontalRestriction_fst]
    rw [reassoc_of% r,← Category.assoc,Iso.comp_inv_eq]
    exact (coherentNerveWeightedLimitIso_natural_weight i A).symm
  · have r := congrArg ordinalGroupoidSingular.map (cotensor p i).π_snd
    rw [Functor.map_comp] at r
    simp only [Category.assoc,h.isoPullback_inv_snd,relativeHorizontalRestriction_snd]
    rw [reassoc_of% r,← Category.assoc,Iso.comp_inv_eq]
    exact (coherentNerveWeightedLimitIso_natural_target L p).symm

/-- Apply the initial-vertex test after identifying the relative comparison arrow. -/
theorem coherent_left {p : A ⟶ B} [B.Quasicategory] (hp : leftFibrations p) :
    IsReedyLeftFibration (coherentNerve.map p) := by
  have h : quasicategoryIsofibrations p :=
    (quasicategoryIsofibrations_iff _).mpr
      ⟨⟨leftFibrations_le_innerFibrations _ hp⟩,leftAnodyneExtensions_coherentSource p hp⟩
  refine ⟨coherentNerve_isReedyFibration_of_quasicategoryIsofibrations h,fun n => ?_⟩
  apply ((monomorphisms SSet).rlp.arrow_mk_iso_iff (relative p (horizontalInitialVertex n))).mpr
  exact ordinalGroupoidSingular_rlp_monomorphisms
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne
      (leftAnodyneExtensions_initialVertex n) hp (cotensor p (horizontalInitialVertex n)))

theorem groupoids {C : Type u} [SmallCategory C] (F : C ⥤ Grpd.{u,u}) :
    IsReedyLeftFibration (onFunctor (Grothendieck.forget (F ⋙ Grpd.forgetToCat))) :=
  coherent_left ((HigherToposTheory.isLeftFibration_iff_leftFibrations _).mp
    (HigherToposTheory.isLeftFibration_nerveMap_grothendieck_forget F))

end
end RSTT.ClassifyingDiagram.FinGeometry

/-! Functors into a Grothendieck construction with constant projection.
The comparison is strict, including all vertical simplices of the fiber. -/
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.ClassifyingDiagram.FinGeometry
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Strict
variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
  (F : C ⥤ Cat.{u,u}) (c : C)
open Grothendieck

theorem overObject (x : Grothendieck F) (e : x.base = c) :
    ∃ y, (ι F c).obj y = x := by subst c; exact ⟨x.fiber,rfl⟩

theorem overHom {x y : F.obj c} (f : (ι F c).obj x ⟶ (ι F c).obj y)
    (h : f.base = 𝟙 c) : ∃ g, (ι F c).map g = f := by
  rcases f with ⟨a,b⟩
  change a = 𝟙 c at h
  subst a
  change (F.map (𝟙 c)).toFunctor.obj x ⟶ y at b
  refine ⟨eqToHom (by simp) ≫ b,Grothendieck.ext _ _ rfl ?_⟩
  simp [ι]

/-- Lift a whole diagram whose projection is constant. -/
theorem lift (X : D ⥤ Grothendieck F)
    (e : X ⋙ Grothendieck.forget F = (CategoryTheory.Functor.const D).obj c) :
    ∃ Y : D ⥤ F.obj c, Y ⋙ ι F c = X := by
  choose y h using fun i => overObject F c (X.obj i) (CategoryTheory.Functor.congr_obj e i)
  have r {i j : D} (f : i ⟶ j) :
      ∃ g : y i ⟶ y j, (ι F c).map g = eqToHom (h i) ≫ X.map f ≫ eqToHom (h j).symm := by
    apply overHom
    have q := CategoryTheory.Functor.congr_hom e f
    change (X.map f).base = _ at q
    rw [comp_base,comp_base,base_eqToHom,base_eqToHom,q]
    simp
    rfl
  choose g w using @r
  let Y : D ⥤ F.obj c := {
    obj := y
    map := fun f => g f
    map_id := by
      intro i
      apply (ι F c).map_injective
      rw [w]
      simp
      rfl
    map_comp := by
      intro i j k f t
      apply (ι F c).map_injective
      rw [CategoryTheory.Functor.map_comp,w,w,w]
      simp }
  exact ⟨Y,CategoryTheory.Functor.ext h (@w)⟩

theorem injective : Function.Injective (fun Y : D ⥤ F.obj c => Y ⋙ ι F c) := by
  intro X Y e
  have h (i : D) : X.obj i = Y.obj i := by
    have t := CategoryTheory.Functor.congr_obj e i
    change (⟨c,X.obj i⟩ : Grothendieck F) = ⟨c,Y.obj i⟩ at t
    injection t
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  apply (ι F c).map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom e f
end Strict

namespace Fiber
variable {C : Type u} [SmallCategory C] (F : C ⥤ Cat.{u,u}) (c : C)
open Grothendieck Evaluation

abbrev R := (onFunctor (Grothendieck.forget F)).app (op ⦋0⦌)
abbrev target := atVertex (R F) (vertex C c)
abbrev V := Higher.objects (nerve (F.obj c))
abbrev incl := (onFunctor (ι F c)).app (op ⦋0⦌)

theorem identity (n : ℕ) :
    cells C 0 n (vertexInColumn (diagram C) (vertex C c) (op ⦋n⦌)) =
      (CategoryTheory.Functor.const (Box.{u} 0 n)).obj c :=
  (asGrid C 0 n).injective (vertex_grid c n)

theorem universal (n : ℕ) (x : Cell (Grothendieck F) 0 n) :
    (R F).app (op ⦋n⦌) x = vertexInColumn (diagram C) (vertex C c) (op ⦋n⦌) ↔
      cells (Grothendieck F) 0 n x ⋙ Grothendieck.forget F =
        (CategoryTheory.Functor.const (Box.{u} 0 n)).obj c := by
  rw [← (cells C 0 n).injective.eq_iff,identity]
  rw [cells_map]

def includeAt (n : ℕ) (x : (V F c) _⦋n⦌) :
    {s : Cell (Grothendieck F) 0 n //
      (R F).app (op ⦋n⦌) s = vertexInColumn (diagram C) (vertex C c) (op ⦋n⦌)} :=
  ⟨(incl F c).app (op ⦋n⦌) x, by
    rw [universal,cells_map]
    rfl⟩

theorem bijective (n : ℕ) : Function.Bijective (includeAt F c n) := by
  constructor
  · intro x y h
    apply (cells (F.obj c) 0 n).injective
    apply Strict.injective F c
    dsimp only
    rw [← cells_map,← cells_map]
    exact congrArg (cells _ 0 n) (congrArg Subtype.val h)
  · rintro ⟨y,h⟩
    obtain ⟨Y,k⟩ := Strict.lift F c _ ((universal F c n y).mp h)
    refine ⟨(cells (F.obj c) 0 n).symm Y, Subtype.ext ((cells _ 0 n).injective ?_)⟩
    change cells _ _ _ ((incl F c).app (op ⦋n⦌) _) = _
    rw [cells_map,Equiv.apply_symm_apply]
    exact k

def equiv (n : ℕ) : (V F c) _⦋n⦌ ≃ (target F c) _⦋n⦌ :=
  (Equiv.ofBijective _ (bijective F c n)).trans (simplices (R F) (vertex C c) n).symm

abbrev eval := pullback.fst (R F) (SSet.const (vertex C c) : (Δ[0] : SSet.{u}) ⟶ _)

theorem projects (n : ℕ) (x : (V F c) _⦋n⦌) :
    (eval F c).app (op ⦋n⦌) (equiv F c n x) = (incl F c).app (op ⦋n⦌) x := by
  rw [← simplices_val]
  exact congrArg Subtype.val ((simplices _ _ n).apply_symm_apply (includeAt F c n x))

/-- Identify the strict vertical fiber by the full subdiagram with constant projection. -/
def objIso : V F c ≅ target F c :=
  NatIso.ofComponents (fun d => (equiv F c d.unop.len).toIso) (by
    intro d e θ
    apply ConcreteCategory.hom_ext
    intro x
    apply (simplices (R F) (vertex C c) e.unop.len).injective
    apply Subtype.ext
    rw [simplices_val,simplices_val]
    change (eval F c).app e (equiv F c e.unop.len _) =
      (eval F c).app e ((target F c).map θ (equiv F c d.unop.len x))
    rw [projects]
    have h := ConcreteCategory.congr_hom ((eval F c).naturality θ) (equiv F c d.unop.len x)
    refine Eq.trans ?_ h.symm
    change _ = ((diagram (Grothendieck F)).obj (op ⦋0⦌)).map θ
      ((eval F c).app d (equiv F c d.unop.len x))
    rw [projects]
    exact ConcreteCategory.congr_hom ((incl F c).naturality θ) x)

end Fiber

namespace Groups
variable {C : Type u} [SmallCategory C] (F : C ⥤ Grpd.{u,u}) (c : C)

abbrev P := onFunctor (Grothendieck.forget (F ⋙ Grpd.forgetToCat))
abbrev fibre := Higher.fiber (P F) (vertex C c)
abbrev sections := verticalSliceMappingSpace (P F)
    (covariantRepresentableProjection (diagram C) (vertex C c))

/-- The isomorphism on the strict fiber comes from the fiber inclusion. -/
def identify : fibre F c ≅ nerve (F.obj c) :=
  (Fiber.objIso (F ⋙ Grpd.forgetToCat) c).symm ≪≫ Higher.zeroIso (F.obj c)

abbrev read : sections F c ⟶ nerve (F.obj c) :=
  covariantYonedaEvaluation (P F) (vertex C c) ≫ (identify F c).hom

/-- The concrete evaluation has lifting against all simplicial monomorphisms. -/
theorem yoneda : (MorphismProperty.monomorphisms SSet).rlp (read F c) :=
  (MorphismProperty.monomorphisms SSet).rlp.comp_mem _ _
    (RSTT.Simplicial.Split.RelativeYoneda.join _ (complete C) (groupoids F))
    (MorphismProperty.rlp_of_isIso _ _)

theorem mappingLoop {x : F.obj c} {g h : x ⟶ x} (e : g ≠ h) :
    Higher.hasLoop (sections F c) := by
  obtain ⟨i,w⟩ := RSTT.Simplicial.Split.RelativeYoneda.sectionOf (yoneda F c)
  exact Higher.detects (F.obj c) i _ w e

end Groups

end
end RSTT.ClassifyingDiagram.FinGeometry
