import LocalLifts
import LeanFormalizations.Quasicategories.CartesianTriangleChoices
import LeanFormalizations.Quasicategories.OvercategoryRelativeAnodyne
import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Two restriction maps for relative horns

We use Cartesian orientation throughout. In a triangle whose final edge
is fixed, index 0 prescribes the long edge and index 1 the first edge.
The cone construction retains all simplices of the space of choices.
-/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CartesianTriangle (read pack read_pack read_injective read_last)
open scoped Simplicial CategoryTheory.Prod

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
set_option backward.isDefEq.respectTransparency false

variable {X S : SSet.{u}}

/-- The last edge and the specified side in a triangle share one vertex. -/
structure Data (p : X ⟶ S) (a : Δ[1] ⟶ X) (i : Fin 2) where
  side : Δ[1] ⟶ X
  base : Δ[2] ⟶ S
  end_eq : stdSimplex.δ 0 ≫ side = stdSimplex.δ i ≫ a
  last_eq : stdSimplex.δ 0 ≫ base = a ≫ p
  side_eq : stdSimplex.δ i.succ ≫ base = side ≫ p

abbrev post (p : X ⟶ S) (a : Δ[1] ⟶ X) (i : Fin 2) :=
  leftJoinExtensionsPostcomp (stdSimplex.δ i ≫ a) p ≫
    (leftJoinExtensionsAssocIso (stdSimplex.δ i) a p).hom

abbrev res (p : X ⟶ S) (a : Δ[1] ⟶ X) (i : Fin 2) :=
  leftJoinExtensionsRestrict (stdSimplex.δ i) (a ≫ p)

abbrev horns (p : X ⟶ S) (a : Δ[1] ⟶ X) (i : Fin 2) := pullback (post p a i) (res p a i)

abbrev restrict (p : X ⟶ S) (a : Δ[1] ⟶ X) (i : Fin 2) :
    leftJoinExtensions a ⟶ horns p a i :=
  leftJoinExtensionsRelativeComparison (stdSimplex.δ i) a p

theorem endFace :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]; congr 1; ext i; fin_cases i; rfl

theorem lastFace :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr]; congr 1; ext i; fin_cases i <;> rfl

theorem readEnd {y : Δ[0] ⟶ X} (v : Δ[0] ⟶ leftJoinExtensions y) :
    stdSimplex.δ 0 ≫ read v = y := by
  rw [← endFace, CartesianTriangle.read, Category.assoc, Iso.hom_inv_id_assoc]
  exact Under.w (SSet.yonedaEquiv v)

theorem readFace {a : Δ[1] ⟶ X} (i : Fin 2) (v : Δ[0] ⟶ leftJoinExtensions a) :
    read (v ≫ leftJoinExtensionsRestrict (stdSimplex.δ i) a) =
      stdSimplex.δ i.succ ≫ read v := by
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
      (simplicialJoinStdIso 0 1).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ := by
    have e : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ i.succ := by fin_cases i <;> decide
    simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, e] using
      simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  simp only [CartesianTriangle.read, SSet.yonedaEquiv_comp]
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map _ ≫ _ = _
  have e := congrArg (fun d ↦ (simplicialJoinStdIso.{u} 0 0).inv ≫ d ≫
    (simplicialJoinStdIso 0 1).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at e
  rw [← Category.assoc, e, Category.assoc]

variable {p : X ⟶ S} {a : Δ[1] ⟶ X} {i : Fin 2}

theorem readPost (v : Δ[0] ⟶ leftJoinExtensions (stdSimplex.δ i ≫ a)) :
    read (v ≫ post p a i) = read v ≫ p := by
  simp only [CartesianTriangle.read, SSet.yonedaEquiv_comp, Category.assoc]
  change _ ≫ (((SSet.yonedaEquiv v).right ≫ p) ≫ 𝟙 S) = _
  rw [Category.comp_id]

def Data.point (d : Data p a i) : Δ[0] ⟶ horns p a i :=
  pullback.lift
    (pack d.side (by rw [← Category.assoc, endFace, d.end_eq]))
    (pack d.base (by rw [← Category.assoc, lastFace, d.last_eq])) (by
      apply read_injective
      rw [readPost, res, readFace, read_pack, read_pack, d.side_eq])

theorem Data.point_fst (d : Data p a i) :
    read (d.point ≫ pullback.fst (post p a i) (res p a i)) = d.side := by
  rw [point, pullback.lift_fst, read_pack]

theorem Data.point_snd (d : Data p a i) :
    read (d.point ≫ pullback.snd (post p a i) (res p a i)) = d.base := by
  rw [point, pullback.lift_snd, read_pack]

def dataEquiv : (Δ[0] ⟶ horns p a i) ≃ Data p a i where
  toFun v :=
    let b := v ≫ pullback.fst _ _
    let c := v ≫ pullback.snd _ _
    ⟨read b, read c, readEnd b, read_last c, by
      rw [← readFace, ← readPost]
      exact congrArg read (by unfold b c; rw [Category.assoc, Category.assoc, pullback.condition])⟩
  invFun d := d.point
  left_inv v := by
    apply pullback.hom_ext
    · apply read_injective
      exact Data.point_fst _
    · apply read_injective
      exact Data.point_snd _
  right_inv d := by
    cases d
    simp only [Data.point_fst, Data.point_snd]

abbrev Data.space (d : Data p a i) := pullback (restrict p a i) d.point

theorem Data.over_iff (d : Data p a i) (v : Δ[0] ⟶ leftJoinExtensions a) :
    v ≫ restrict p a i = d.point ↔
      stdSimplex.δ i.succ ≫ read v = d.side ∧ read v ≫ p = d.base := by
  have s : read (v ≫ restrict p a i ≫ pullback.fst _ _) = stdSimplex.δ i.succ ≫ read v := by
    rw [restrict, leftJoinExtensionsRelativeComparison_fst, readFace]
  have t : read (v ≫ restrict p a i ≫ pullback.snd _ _) = read v ≫ p := by
    rw [restrict, leftJoinExtensionsRelativeComparison_snd]
    simp only [CartesianTriangle.read, SSet.yonedaEquiv_comp, Category.assoc]; rfl
  rw [← s, ← t, ← Category.assoc v, ← Category.assoc v]
  refine ⟨fun h => by rw [h, d.point_fst, d.point_snd]; exact ⟨rfl,rfl⟩, fun h => ?_⟩
  exact pullback.hom_ext (read_injective _ (h.1.trans d.point_fst.symm))
    (read_injective _ (h.2.trans d.point_snd.symm))

/-- Vertices recover the actual two faces and the prescribed base triangle. -/
def Data.triangles (d : Data p a i) : (Δ[0] ⟶ d.space) ≃
    {t : Δ[2] ⟶ X // stdSimplex.δ 0 ≫ t = a ∧
      stdSimplex.δ i.succ ≫ t = d.side ∧ t ≫ p = d.base} where
  toFun k := ⟨read (k ≫ pullback.fst _ _), read_last _, (d.over_iff _).1 (by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (k ≫ pullback.snd _ _) (𝟙 _), Category.id_comp])⟩
  invFun t :=
    let v : Δ[0] ⟶ leftJoinExtensions a := pack t.val (by
      rw [← Category.assoc,lastFace,t.property.1])
    let h := (d.over_iff v).2 (by rw [show read v = t.val from read_pack ..]; exact t.property.2)
    pullback.lift v (𝟙 _) (h.trans (Category.id_comp _).symm)
  left_inv k := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact read_injective _ (read_pack ..)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv t := by apply Subtype.ext; simp only [pullback.lift_fst, read_pack]

open HigherToposTheory (trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms
  trivialKanFibrations_of_isRightFibration_of_contractibleFibers
  hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
  isRightFibration_iff_rightFibrations isCartesianEdge_iff_shared)

/-- The triangle used to transport a boundary always has contractible
choices, without any hypothesis on the final edge. -/
theorem inner_trivial [InnerFibration p] (d : Data p a 1) :
    trivialKanFibrations (pullback.snd (restrict p a 1) d.point) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.pullback_snd _ _
    (rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne _
      leftAnodyneExtensions_initialEndpoint a p)

/-- Detect the marked edge by the entire spaces of outer-horn extensions. -/
theorem strict_iff [InnerFibration p] :
    HigherToposTheory.IsCartesianEdge p a ↔
    ∀ d : Data p a 0, HasSimplicialHomotopyInverse (terminal.from d.space) := by
  rw [isCartesianEdge_iff_shared]
  change (monomorphisms SSet.{u}).rlp (restrict p a 0) ↔ _
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  refine ⟨fun h d => hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
    h d.point, fun h => ?_⟩
  apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers _
    ((isRightFibration_iff_rightFibrations _).2
      (rightFibrations_leftJoinExtensionsRelativeComparison _ _ _))
  intro t
  obtain ⟨d,rfl⟩ := dataEquiv.symm.surjective t
  exact h d

end RSTT.Grothendieck.HornLifts
