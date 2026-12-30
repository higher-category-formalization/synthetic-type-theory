import HornLifts.Preserving.DiagramCore
import HigherToposTheory.Chapter1.RightMappingCompositionChoices

/-! Mapping paths in a union of connected components. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open HomotopicalAlgebra SimplicialMappingPath
open scoped SSet.modelCategoryQuillen

theorem path_iso {f g : Arrow SSet.{u}} (a : f ⟶ g) [IsIso a.left] [Mono a.right]
    [Fibration a.right] : IsIso (SimplicialMappingPath.map a) := by
  have : Mono (sourceComparison a) := by
    constructor
    intro T u v h
    have s := congrArg (· ≫ pullback.fst _ _) h
    rw [Category.assoc,Category.assoc,sourceComparison_fst] at s
    apply pullback.hom_ext
    · apply (cancel_mono ((ihom (Δ[1] : SSet.{u})).map a.right)).mp
      change (u ≫ path f.hom) ≫ _ = (v ≫ path f.hom) ≫ _
      rw [Category.assoc,Category.assoc,← map_path,← Category.assoc,s,Category.assoc]
    · have t := congrArg (· ≫ pullback.snd _ _) h
      rw [Category.assoc,Category.assoc,sourceComparison_snd] at t
      exact t
  have rlp := sourceComparison_rlp a (sourceComparison a) this
  let sq : CommSq (𝟙 _) (sourceComparison a) (sourceComparison a) (𝟙 _) :=
    ⟨by rw [Category.id_comp,Category.comp_id]⟩
  obtain ⟨l⟩ := (rlp.sq_hasLift sq).exists_lift
  have : IsIso (sourceComparison a) := ⟨l.l,l.fac_left,l.fac_right⟩
  rw [← sourceComparison_fst]
  infer_instance

private theorem path_factor_aux {f g : Arrow SSet.{u}} (a : f ⟶ g) [IsIso a.left]
    [Mono a.right] [Fibration a.right] [f.left.KanComplex] [f.right.KanComplex]
    (h : simplicialGeometricWeakEquivalences f.hom) :
    ∃ p : SimplicialMappingPath.obj g.hom ⟶ f.right, trivialKanFibrations p ∧
      p ≫ a.right = SimplicialMappingPath.target g.hom := by
  have := path_iso a
  refine ⟨inv (SimplicialMappingPath.map a) ≫ SimplicialMappingPath.target f.hom,
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivialKanFibrations_mappingPath_target_of_weakEquivalence h),?_⟩
  rw [Category.assoc,← map_target,IsIso.inv_hom_id_assoc]

/-- A Kan inclusion of components neither adds nor loses mapping paths.
Hence the original endpoint map over the ambient space factors through
the chosen components by a trivial Kan fibration. -/
theorem path_factor {A D : SSet.{u}} [X.KanComplex] [A.KanComplex]
    (f : X ⟶ A) (j : A ⟶ D) [Mono j] [Fibration j]
    (h : simplicialGeometricWeakEquivalences f) :
    ∃ p : SimplicialMappingPath.obj (f ≫ j) ⟶ A, trivialKanFibrations p ∧
      p ≫ j = SimplicialMappingPath.target (f ≫ j) := by
  let a : Arrow.mk f ⟶ Arrow.mk (f ≫ j) :=
    Arrow.homMk (𝟙 X) j (Category.id_comp _)
  have : IsIso a.left := inferInstanceAs (IsIso (𝟙 X))
  have : Mono a.right := inferInstanceAs (Mono j)
  have : Fibration a.right := inferInstanceAs (Fibration j)
  have : (Arrow.mk f).left.KanComplex := inferInstanceAs X.KanComplex
  have : (Arrow.mk f).right.KanComplex := inferInstanceAs A.KanComplex
  exact path_factor_aux a h

/-- A family with a lift into the selected components has a trivial
Kan fibration of choices of inverse image and comparison path. -/
theorem pullback_trivial {A D : SSet.{u}} {t : X ⟶ D} (j : A ⟶ D) [Mono j]
    (p : X ⟶ A) (hp : trivialKanFibrations p) (e : p ≫ j = t)
    {z : Y ⟶ D} (v : Y ⟶ A) (w : v ≫ j = z) :
    trivialKanFibrations (pullback.snd t z) := by
  have a : IsPullback (pullback.fst t z) (pullback.snd t z) p v := by
    apply IsPullback.mk'
    · apply (cancel_mono j).mp
      rw [Category.assoc,Category.assoc,e,w,pullback.condition]
    · intro T f g h k
      exact pullback.hom_ext h k
    · intro T f g h
      have l : f ≫ t = g ≫ z := by
        rw [← e,← w,← Category.assoc,← Category.assoc,h]
      exact ⟨pullback.lift f g l,pullback.lift_fst ..,pullback.lift_snd ..⟩
  exact trivialKanFibrations.of_isPullback a hp

end RSTT.Grothendieck.HornLifts.Diagrams
