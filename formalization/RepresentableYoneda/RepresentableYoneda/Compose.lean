import RepresentableYoneda.Fiber

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.Representable
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

open CartesianMonoidalCategory
variable {D : BisimplicialSet.{u}} {p : A ⟶ X} {q : B ⟶ X} {r : E ⟶ X} {s : D ⟶ X}

abbrev Space (p : A ⟶ X) (q : B ⟶ X) := verticalSliceMappingSpace q p

/-- Compose over X, sharing the vertical parameter. -/
def seq (f : K ⟶ Space p q) (g : K ⟶ Space q r) : K ⟶ Space p r :=
  (verticalSliceMappingSpaceHomEquiv r p K).symm
    ⟨CartesianMonoidalCategory.lift (family q p f) (snd _ _) ≫ family r q g, by
      rw [Category.assoc, family_comp, lift_fst_assoc, family_comp]⟩

theorem seq_family (f : K ⟶ Space p q) (g : K ⟶ Space q r) :
    family r p (seq f g) = CartesianMonoidalCategory.lift (family q p f) (snd _ _) ≫ family r q g := by
  unfold family seq
  rw [Equiv.apply_symm_apply]

theorem baseChange (i : L ⟶ K) (f : K ⟶ Space p q) (g : K ⟶ Space q r) :
    i ≫ seq f g = seq (i ≫ f) (i ≫ g) := by
  apply ReedySliceRestriction.hom_ext
  rw [family_precomp,seq_family,seq_family,family_precomp,family_precomp,
    ← Category.assoc,← Category.assoc]
  congr 1

theorem assoc (f : K ⟶ Space p q) (g : K ⟶ Space q r) (h : K ⟶ Space r s) :
    seq (seq f g) h = seq f (seq g h) := by
  apply ReedySliceRestriction.hom_ext
  rw [seq_family,seq_family,seq_family,seq_family,← Category.assoc]
  congr 1

def unitMap (p : A ⟶ X) (K : SSet.{u}) : K ⟶ Space p p :=
  (verticalSliceMappingSpaceHomEquiv p p K).symm ⟨fst _ _,rfl⟩

theorem unit_family (p : A ⟶ X) : family p p (unitMap p K) = fst _ _ := by
  unfold family unitMap
  rw [Equiv.apply_symm_apply]

theorem unit_pull (p : A ⟶ X) (i : L ⟶ K) : i ≫ unitMap p K = unitMap p L := by
  apply ReedySliceRestriction.hom_ext
  rw [family_precomp, unit_family,unit_family,whiskerLeft_fst]

theorem unit_seq (f : K ⟶ Space p q) : seq (unitMap p K) f = f := by
  apply ReedySliceRestriction.hom_ext
  rw [seq_family,unit_family]
  simp

theorem seq_unit (f : K ⟶ Space p q) : seq f (unitMap q K) = f := by
  apply ReedySliceRestriction.hom_ext
  rw [seq_family,unit_family,lift_fst]

abbrev atFiber (p : E ⟶ X) := atVertex (p.app (op ⦋0⦌)) (SSet.const a)
abbrev proj (p : E ⟶ X) := pullback.fst (p.app (op ⦋0⦌)) (SSet.const a : Δ[0] ⟶ _)

theorem read (p : E ⟶ X) (f : K ⟶ Space (rep a) p) :
    f ≫ covariantYonedaEvaluation p a ≫ proj a p =
      verticalParameterHomEquiv K E
        (constantPair (covariantRepresentableIdentityMap X a) K ≫ family p (rep a) f) := by
  unfold covariantYonedaEvaluation proj
  rw [Category.assoc,verticalSlicePointEvaluation_cast_fst]
  · exact slice_at _ _ _ _
  · exact covariantRepresentableIdentityMap_projection X a

theorem readUnit :
    unitMap (rep a) Δ[0] ≫ covariantYonedaEvaluation (rep a) a ≫ first a a =
      verticalPoint (covariantRepresentableIdentityMap X a) := by
  rw [read,unit_family,constantPair, lift_fst,in_base,verticalPoint]
  congr 1
  exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

abbrev ident := unitMap (rep a) Δ[0] ≫ evaluation a a

theorem identity_edge :
    ident a ≫ edge a a = SSet.const a ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op := by
  rw [ident,evaluation,Category.assoc,Category.assoc,compare_edge,← Category.assoc,
    ← Category.assoc,Category.assoc _ _ (first a a), readUnit]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,verticalPoint,SSet.yonedaEquiv_comp,
    ← vertexMapEquiv_eq_app,covariantRepresentableIdentityMap,Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const]
  let Y := horizontalColumn X (op ⦋0⦌)
  let x := vertexInColumn X a (op ⦋0⦌)
  let e := joinExtensionsSimplexEquiv
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y) ⦋0⦌
  change SSet.yonedaEquiv (X := Y) ((prefixPointJoinStdIso 0).inv ≫
    (e (e.symm ⟨SSet.const x,_⟩)).val) = _
  rw [Equiv.apply_symm_apply,SSet.comp_const]
  change (X.map (SimplexCategory.isTerminalZero.from ⦋1⦌).op).app (op ⦋0⦌)
      ((X.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from ⦋0⦌).op a) = _
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 _),
      SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋1⦌) (SimplexCategory.σ 0),
      op_id, CategoryTheory.Functor.map_id]
  rfl

end
end RSTT.Simplicial.Split.Representable
