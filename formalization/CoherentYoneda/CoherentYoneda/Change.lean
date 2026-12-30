import SpaceBridge.Equivalence
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

/-! Full faithfulness under equivalence of functors. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 5200
section
variable {X Y Z : SSet.{u}}

theorem cancelFF {f : X ⟶ Y} {g : Y ⟶ Z} (hg : SimplicialMap.IsFullyFaithful g)
    (h : SimplicialMap.IsFullyFaithful (f ≫ g)) : SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at h hg ⊢
  intro x y
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let R := coherentRealization.{u}
  let v := coherentRealizationObjectsIso.{u}
  have e := congrArg Q.map (RightMappingComparison.realizedHomMap_comp R v
    (f := f) (g := g) (h := f ≫ g) rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl)
  rw [CategoryTheory.Functor.map_comp] at e
  let := hg (f.app _ x) (f.app _ y)
  let := h x y
  exact IsIso.of_isIso_fac_right e

theorem changeFF [X.Quasicategory] [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic f g) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  let P : ObjectProperty Y.HomotopyCategory := fun y =>
    ∃ x, f.app (op ⦋0⦌) x = SSet.HomotopyCategory.objEquiv y ∨
      g.app (op ⦋0⦌) x = SSet.HomotopyCategory.objEquiv y
  let T := HigherToposTheory.fullSubcategory Y P
  let a : X ⟶ T := SSet.Subcomplex.lift f
    (range_le_fullSubcategory_of_vertices P f (fun x => ⟨x,Or.inl rfl⟩))
  let b : X ⟶ T := SSet.Subcomplex.lift g
    (range_le_fullSubcategory_of_vertices P g (fun x => ⟨x,Or.inr rfl⟩))
  have ea : a ≫ T.ι = f := SSet.Subcomplex.lift_ι _ _
  have eb : b ≫ T.ι = g := SSet.Subcomplex.lift_ι _ _
  let : T.toSSet.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory P
  have hi := isFullyFaithful_fullSubcategory_ι P
  have c : AreHomotopic a b := AreHomotopic.of_comp_isFullyFaithful hi
    (by rw [ea,eb]; exact h)
  have hb : SimplicialMap.IsCategoricalEquivalence b := by
    apply (SimplicialMap.isGeometricEquivalence_iff b).mpr
    refine ⟨cancelFF hi (by rw [eb]; exact hg),?_⟩
    constructor
    intro y
    obtain ⟨z,rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    have hz : P (SSet.HomotopyCategory.mk z.val) := by
      have t := z.property (𝟙 ⦋0⦌)
      rw [op_id,CategoryTheory.Functor.map_id] at t
      exact t
    obtain ⟨x,t|t⟩ := hz
    · have e : a.app _ x = z := Subtype.ext t
      refine ⟨SSet.HomotopyCategory.mk x,?_⟩
      rw [← e]
      exact c.symm.nonempty_vertex_iso x
    · have e : b.app _ x = z := Subtype.ext t
      exact ⟨SSet.HomotopyCategory.mk x,⟨eqToIso (congrArg SSet.HomotopyCategory.mk e)⟩⟩
  obtain ⟨s,u,v⟩ := (SSet.categoricalEquivalences_iff_exists_inverse b).mp
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences b).mp hb)
  have ha : SSet.categoricalEquivalences a := by
    refine (SSet.categoricalEquivalences_iff_exists_inverse a).mpr ⟨s,?_,?_⟩
    · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (c.comp_right s)).trans u
    · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (c.comp_left s)).trans v
  rw [← ea]
  exact (SimplicialMap.isGeometricEquivalence_iff a |>.mp
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr ha)).1.comp hi
end


open MonoidalClosed


theorem unitCurry {X Y Z : SSet.{u}} (f : X ⊗ Y ⟶ Z) :
    curry' f ≫ ihomCurry X Y Z = curry' (curry f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_uncurry_ihomCurry,
    curry',curry',uncurry_curry,uncurry_natural_left,uncurry_curry]
  rw [← Category.assoc,associator_inv_naturality_right,Category.assoc]
  change (α_ X Y _).inv ≫ uncurry (curry ((ρ_ _).hom ≫ f)) = _
  rw [uncurry_curry,whiskerLeft_rightUnitor,Category.assoc]

theorem curryVertex {X Y Z : SSet.{u}} (f : X ⊗ Y ⟶ Z) :
    (ihomCurry X Y Z).app _ ((X ⊗ Y).functionSpaceVertexEquiv Z f) =
      Y.functionSpaceVertexEquiv _ (curry f) := by
  let t := SemiCartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{u}
  change (ihomCurry X Y Z).app _ (SSet.yonedaEquiv (t.inv ≫ curry' f ≫ 𝟙 _)) =
    SSet.yonedaEquiv (t.inv ≫ curry' (curry f) ≫ 𝟙 _)
  rw [← SSet.yonedaEquiv_comp,Category.comp_id,Category.comp_id,Category.assoc,unitCurry]

theorem carryIso {T S : SSet.{u}} (k : T ⟶ S)
    {a b : T _⦋0⦌} {c d : S _⦋0⦌} (i : k.app _ a = c) (j : k.app _ b = d)
    (e : SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b) :
    Nonempty (SSet.HomotopyCategory.mk c ≅ SSet.HomotopyCategory.mk d) := by
  subst c d
  exact ⟨(SSet.mapHomotopyCategory k).mapIso e⟩

theorem curryHom {X Y Z : SSet.{u}} {f g : X ⊗ Y ⟶ Z} (h : AreHomotopic f g) :
    AreHomotopic (curry f) (curry g) := by
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso f g).mp h
  exact (areHomotopic_iff_nonempty_iso (curry f) (curry g)).mpr
    (carryIso (ihomCurry X Y Z) (curryVertex f) (curryVertex g) e)

end
end RSTT.YonedaBridge
