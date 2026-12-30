import RepresentableYoneda.Duplicate
import RepresentableYoneda.Natural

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
variable {a b c}

abbrev eta (K : SSet.{u}) := verticalParameterHomEquiv K (verticalParameter K) (𝟙 _)

theorem realization (g : verticalParameter K ⟶ E) :
    verticalParameterHomEquiv K E g = eta K ≫ g.app (op ⦋0⦌) := by
  rw [eta, ← in_base, Category.id_comp]

/-- Apply the same family of maps in any horizontal degree. -/
def operate (f : K ⟶ maps b c) (m : Nat) (w : K ⟶ (R b).obj (op ⦋m⦌)) :
    K ⟶ (R c).obj (op ⦋m⦌) :=
  CartesianMonoidalCategory.lift w (eta K) ≫ (family (rep c) (rep b) f).app (op ⦋m⦌)

theorem operate_over (f : K ⟶ maps b c) (w : K ⟶ (R b).obj (op ⦋1⦌)) :
    operate f 1 w ≫ (rep c).app (op ⦋1⦌) = w ≫ (rep b).app (op ⦋1⦌) := by
  rw [operate,Category.assoc,← NatTrans.comp_app, family_comp, NatTrans.comp_app]
  exact lift_fst_assoc _ _ _

theorem operate_face (f : K ⟶ maps b c) (w : K ⟶ (R b).obj (op ⦋1⦌)) (i : Fin 2) :
    operate f 1 w ≫ face c i = operate f 0 (w ≫ face b i) := by
  rw [operate,Category.assoc,face,← NatTrans.naturality, ← Category.assoc,operate]
  apply congrArg (· ≫ (family (rep c) (rep b) f).app (op ⦋0⦌))
  change CartesianMonoidalCategory.lift w (eta K) ≫ (face b i ⊗ₘ 𝟙 _) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Coordinates of the evaluation of an arbitrary family of maps. -/
abbrev value (f : K ⟶ maps a b) := f ≫ covariantYonedaEvaluation (rep b) a ≫ first a b

theorem value_edge (f : K ⟶ maps a b) :
    value f ≫ cone b 0 = f ≫ evaluation a b ≫ edge a b := by
  rw [value,evaluation, Category.assoc,Category.assoc,Category.assoc,compare_edge]

theorem value_unit :
    value (unitMap (rep a) K) = drop K ≫ verticalPoint (covariantRepresentableIdentityMap X a) := by
  rw [← readUnit,← Category.assoc,unit_pull]

theorem value_seq (f : K ⟶ maps a b) (g : K ⟶ maps b c) :
    value (seq f g) = operate g 0 (value f) := by
  unfold value
  rw [read,read,seq_family,realization,realization,← Category.assoc, NatTrans.comp_app, ← Category.assoc]
  unfold operate
  apply congrArg (· ≫ (family (rep c) (rep b) g).app (op ⦋0⦌))
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,lift_fst]
    apply congrArg (eta K ≫ ·)
    exact NatTrans.congr_app (show
      (constantPair (covariantRepresentableIdentityMap X a) K ≫
        CartesianMonoidalCategory.lift (family (rep b) (rep a) f) (snd _ _)) ≫
          fst (R b) (verticalParameter K) = _ from
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))) _
  · rw [Category.assoc,lift_snd]
    refine (congrArg (eta K ≫ ·) ?_).trans (Category.comp_id _)
    exact NatTrans.congr_app (show
      (constantPair (covariantRepresentableIdentityMap X a) K ≫
        CartesianMonoidalCategory.lift (family (rep b) (rep a) f) (snd _ _)) ≫
          snd (R b) (verticalParameter K) = 𝟙 _ by
            rw [Category.assoc,lift_snd,constantPair,lift_snd]) _

theorem triangle (f : K ⟶ maps a b) (g : K ⟶ maps b c) :
    ∃ t : K ⟶ X.obj (op ⦋2⦌),
      t ≫ d X (Fin.succ (1 : Fin 2)) = g ≫ evaluation b c ≫ edge b c ∧
      t ≫ d X 0 = f ≫ evaluation a b ≫ edge a b ∧
      t ≫ d X (Fin.succ (0 : Fin 2)) = seq f g ≫ evaluation a c ≫ edge a c := by
  refine ⟨operate g 1 (value f ≫ duplicate b) ≫ cone c 1,?_,?_,?_⟩
  · rw [Category.assoc,← cone_face c (1 : Fin 2),← Category.assoc,operate_face,
      Category.assoc,duplicate_source,← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (value f ≫ drop _) (drop K), ← value_unit,← value_seq,unit_seq,value_edge]
  · rw [Category.assoc,← cone_zero,operate_over,Category.assoc,duplicate_proj,value_edge]
  · rw [Category.assoc,← cone_face c (0 : Fin 2),← Category.assoc,operate_face,
      Category.assoc,duplicate_face,Category.comp_id,← value_seq,value_edge]

variable (hx : IsCompleteSegalSpaceSpec X)
include hx

/-- Every chosen composite is the middle face of a triangle in X, in families. -/
theorem compose_triangle (f : K ⟶ edges a b) (g : K ⟶ edges b c) :
    ∃ t : K ⟶ X.obj (op ⦋2⦌),
      t ≫ d X 2 = g ≫ edge b c ∧ t ≫ d X 0 = f ≫ edge a b ∧
      t ≫ d X 1 = compose hx f g ≫ edge a c := by
  obtain ⟨t,u,v,w⟩ := triangle (f ≫ inverse a b hx) (g ≫ inverse b c hx)
  rw [Category.assoc,← Category.assoc (inverse _ _ _),right,Category.id_comp] at u v
  exact ⟨t,u,v,w.trans (Category.assoc _ _ _).symm⟩

theorem component_inverse (f : Δ[0] ⟶ edges a b) :
    (components hx a b).symm (point f) = point (f ≫ inverse a b hx) := by
  apply (components hx a b).injective
  rw [Equiv.apply_symm_apply]
  change point f = SSet.mapπ₀ (evaluation a b) (point (f ≫ inverse a b hx))
  rw [push,Category.assoc,right,Category.comp_id]

theorem component_comp (f : Δ[0] ⟶ edges a b) (g : Δ[0] ⟶ edges b c) :
    (show Obj.mk (hx := hx) c ⟶ Obj.mk (hx := hx) b from point g) ≫
      (show Obj.mk (hx := hx) b ⟶ Obj.mk (hx := hx) a from point f) =
        point (compose hx f g) := by
  change components hx a c (mul ((components hx a b).symm (point f))
    ((components hx b c).symm (point g))) = _
  rw [component_inverse,component_inverse,mulPoint]
  exact push _ _

theorem component_id : 𝟙 (Obj.mk (hx := hx) a) = point (ident a) := push _ _

end
end RSTT.Simplicial.Split.Representable
