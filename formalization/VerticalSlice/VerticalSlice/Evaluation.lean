import VerticalSlice.Represent
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Evaluation in the actual strict vertex fiber

The split value object is a pullback along a map out of the terminal
diagram. Evaluation at horizontal degree zero identifies it with the
pullback along the HCFP vertical point. Under the two comparison
isomorphisms, evaluation commutes strictly.
-/
open LeanFormalizations.Quasicategories HigherToposTheory
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.VerticalSlice
open Transfer Transfer.Double Transfer.Reedy Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000


variable {E X A S : Double.{u}} (p : Hom E X) (f : Hom A X) (i : Hom Split.terminal A)

def vertex : vertexObject ⟶ obj A :=
  Split.Restriction.terminalObject.from vertexObject ≫ map i

def terminalIso : (Δ[0] : SSet.{u}) ≅ stage Split.terminal :=
  verticalPointIso ≪≫
    (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u} |>.obj (op ⦋0⦌)).mapIso
      (vertexObjectIsTerminal.uniqueUpToIso Split.Restriction.terminalObject)

theorem point_eq : verticalPoint (vertex i ≫ map f) = terminalIso.hom ≫ (map (f.comp i)).app (op ⦋0⦌) := by
  ext j z
  rfl

theorem fiberSquare :
    IsPullback ((map (Sec.var p (f.comp i)).map).app (op ⦋0⦌))
      ((map (Sec.drop p (f.comp i))).app (op ⦋0⦌) ≫ terminalIso.inv)
      ((map p).app (op ⦋0⦌)) (verticalPoint (vertex i ≫ map f)) := by
  have h : IsPullback ((map (Sec.var p (f.comp i)).map).app (op ⦋0⦌))
      ((map (Sec.drop p (f.comp i))).app (op ⦋0⦌))
      ((map p).app (op ⦋0⦌)) ((map (f.comp i)).app (op ⦋0⦌)) :=
    (Reedy.context p (f.comp i)).map
      ((CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌))
  exact h.of_iso (Iso.refl _) (Iso.refl _) terminalIso.symm (Iso.refl _)
    (by simp) (by simp) (by simp) (by rw [point_eq]; simp)

def fiber :
    stage (Sec.context p (f.comp i)) ≅
      pullback ((map p).app (op ⦋0⦌)) (verticalPoint (vertex i ≫ map f)) :=
  (fiberSquare p f i).isoPullback

def insert (W : Double.{u}) : Hom W (prod W A) :=
  pair (.id W) (i.comp (Split.forget W))

theorem eval_read {K : SSet.{u}}
    (s : K ⟶ verticalSliceMappingSpace (map p) (map f)) :
    s ≫ verticalSlicePointEvaluation (map p) (map f) (vertex i) ≫ pullback.fst _ _ =
      verticalParameterHomEquiv K (obj E)
        (express ((read p f K s).map.comp (insert i (probe K)))) := by
  rw [slice_at]
  apply congrArg
  ext m n x
  rfl

variable (ev : Hom S (Sec.context p (f.comp i)))
  (r : ∀ W : Double.{u}, Hom W S ≃ Sec p (f.comp (snd W A)))
  (rn : ∀ {W U : Double.{u}} (b : Hom W S) (k : Hom U W),
    r U (b.comp k) = (r W b).pull (over k A))
  (atPoint : ∀ {W : Double.{u}} (b : Hom W S),
    (Sec.var p (f.comp i)).map.comp (ev.comp b) =
      (r W b).map.comp (pair (.id W) (i.comp (Split.forget W))))

theorem express_post {K : SSet.{u}} (b : Hom (probe K) S) (v : Hom S E) :
    express (v.comp b) = express b ≫ map v := by ext m n z; rfl

include atPoint in
theorem square :
    (sections p f r rn).hom ≫ verticalSlicePointEvaluation (map p) (map f) (vertex i) =
      (map ev).app (op ⦋0⦌) ≫ (fiber p f i).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc,eval_read,Category.assoc,fiber,IsPullback.isoPullback_hom_fst]
  change verticalParameterHomEquiv _ _
      (express ((read p f _ (evaluate p f r _ (𝟙 _))).map.comp
        (insert i (probe (stage S))))) = _
  rw [evaluate_read,insert,← atPoint]
  let k := point (stage S) S (𝟙 _)
  change verticalParameterHomEquiv _ _
      (express (((Sec.var p (f.comp i)).map.comp ev).comp k)) = _
  rw [express_post,in_base]
  have e : verticalParameterHomEquiv (stage S) (obj S) (express k) = 𝟙 _ :=
    (point (stage S) S).symm_apply_apply _
  rw [e,Category.id_comp]
  rfl

include atPoint rn in
theorem transfer (he : Levelwise ev) :
    IsIso (toKanHomotopyCategory.map
      (verticalSlicePointEvaluation (map p) (map f) (vertex i))) := by
  have w := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    ((map ev).app (op ⦋0⦌)) (he _)
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (sections p f r rn).hom),
    ← Functor.map_comp,square p f i ev r rn atPoint,Functor.map_comp]
  infer_instance

end
end RSTT.Simplicial.Split.VerticalSlice
