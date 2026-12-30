import ClassifyingDiagram
import ReedyYoneda

/-! Synthetic Yoneda for the classifying diagram of finite pointed sets.
The strict evaluation fiber remembers the entire underlying set. -/
open CategoryTheory CategoryTheory.Limits Opposite
open LeanFormalizations.CompleteSegalSpaces HigherToposTheory
open scoped Simplicial

namespace RSTT.ClassifyingDiagram.Evaluation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {E X : SSet.{u}} (p : E ⟶ X) (x : X _⦋0⦌)

abbrev atVertex := pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

def simplices (n : ℕ) : (atVertex p x) _⦋n⦌ ≃
    {s : E _⦋n⦌ // p.app (op ⦋n⦌) s = X.map (SimplexCategory.isTerminalZero.from ⦋n⦌).op x} :=
  let b : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let v := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  SSet.yonedaEquiv.symm.trans {
    toFun := fun h => ⟨SSet.yonedaEquiv (h ≫ pullback.fst p b),by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.condition]
      rfl⟩
    invFun := fun z => pullback.lift (SSet.yonedaEquiv.symm z.val) v (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact z.property)
    left_inv := fun h => by
      dsimp only
      apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [pullback.lift_fst,Equiv.symm_apply_apply]
    right_inv := fun z => by
      apply Subtype.ext
      dsimp only
      rw [pullback.lift_fst,Equiv.apply_symm_apply] }

theorem simplices_val (n : ℕ) (z : (atVertex p x) _⦋n⦌) :
    (simplices p x n z).val =
      (pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋n⦌) z := by
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ pullback.fst p _) = _
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

variable {C : Type u} [SmallCategory C] {a : C} {F : SetFamily C} (r : Names a F) (c : C)

abbrev P (F : SetFamily C) := (onFunctor (drop F)).app (op ⦋0⦌)
abbrev B (F : SetFamily C) (c : C) := atVertex (P F) (vertex C c)
abbrev constantGrid (c : C) (n : ℕ) : Apex.Gr (plain C) 0 n :=
  ModalFin.Cat.Grid.constant _ c

def decorate (n : ℕ) :
    Fiber a (constantGrid c n) ≃ {s : Cell (Elements F) 0 n //
      (P F).app (op ⦋n⦌) s = vertexInColumn (diagram C) (vertex C c) (op ⦋n⦌)} :=
  Equiv.subtypeEquiv (r.compareCells 0 n) (by
    intro s
    change grids C 0 n (project a s) = _ ↔
      ((onFunctor (drop F)).app _).app _ (r.compareCells 0 n s) = _
    unfold constantGrid
    rw [r.compare_drop,← vertex_grid c n]
    exact (grids C 0 n).injective.eq_iff)

def identify (n : ℕ) : (B F c) _⦋n⦌ ≃ F.el c :=
  (((simplices (P F) (vertex C c) n).trans (decorate r c n).symm).trans
    (fiber a (constantGrid c n))).trans (r.identify c)

theorem identify_symm (n : ℕ) (y : F.el c) :
    (pullback.fst (P F) (SSet.const (vertex C c) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋n⦌)
      ((identify r c n).symm y) =
      r.compareCells 0 n (over a (constantGrid c n) ((r.identify c).symm y)) := by
  let g := (P F)
  let b := (SSet.const (vertex C c) : (Δ[0] : SSet.{u}) ⟶ _)
  let s := (decorate r c n) ((fiber a (constantGrid c n)).symm ((r.identify c).symm y))
  change (pullback.fst g b).app _ ((simplices g (vertex C c) n).symm s) = _
  have e := congrArg Subtype.val ((simplices g (vertex C c) n).apply_symm_apply s)
  rw [← simplices_val g (vertex C c)]
  exact e

theorem restrict {n k : ℕ} (η : ⦋k⦌ ⟶ ⦋n⦌) (y : F.el c) :
    (B F c).map η.op ((identify r c n).symm y) = (identify r c k).symm y := by
  apply (simplices (P F) (vertex C c) k).injective
  apply Subtype.ext
  rw [simplices_val,simplices_val]
  let b := (SSet.const (vertex C c) : (Δ[0] : SSet.{u}) ⟶ _)
  let q := pullback.fst (P F) b
  change q.app _ ((B F c).map η.op _) = q.app _ _
  have h := ConcreteCategory.congr_hom (q.naturality η.op) ((identify r c n).symm y)
  refine h.trans ?_
  change ((diagram (Elements F)).obj (op ⦋0⦌)).map η.op
    (q.app _ ((identify r c n).symm y)) = q.app _ ((identify r c k).symm y)
  dsimp only [q,b]
  rw [identify_symm,identify_symm]
  have t := r.compare_change (over a (constantGrid c n) ((r.identify c).symm y)) (𝟙 ⦋0⦌) η
  rw [over_natural, op_id, (diagram (Elements F)).map_id] at t
  change r.compareCells 0 k (over a (constantGrid c k) ((r.identify c).symm y ≫ 𝟙 c)) = _ at t
  rw [Category.comp_id] at t
  exact t.symm

def fiberIso : (Functor.const SimplexCategoryᵒᵖ).obj (F.el c) ≅ B F c :=
  NatIso.ofComponents (fun n => (identify r c n.unop.len).symm.toIso) fun {n k} η => by
    apply ConcreteCategory.hom_ext
    intro s
    exact (restrict r c η.unop s).symm

include r in
theorem transfer : simplicialGeometricWeakEquivalences
    (covariantYonedaEvaluation (onFunctor (drop F)) (vertex C c)) :=
  RSTT.Simplicial.Split.External.Native.yonedaWeak (complete C) r.left _

/-- Evaluation with values in the constant simplicial set on the ordinary fiber. -/
def readValue :=
  covariantYonedaEvaluation (onFunctor (drop F)) (vertex C c) ≫ (fiberIso r c).inv

theorem readValue_weak : simplicialGeometricWeakEquivalences (readValue r c) := by
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    (transfer r c)
  rw [readValue,Functor.map_comp]
  infer_instance

theorem skeleton (s : Pointed.Size) : simplicialGeometricWeakEquivalences
    (covariantYonedaEvaluation (onFunctor Pointed.forgetMark) (vertex Pointed.Size s)) :=
  transfer Pointed.names s

theorem allPointed (s : Pointed.All) : simplicialGeometricWeakEquivalences
    (covariantYonedaEvaluation (onFunctor (drop Pointed.allUnderlying)) (vertex Pointed.All s)) :=
  transfer Pointed.allNames s

end
end RSTT.ClassifyingDiagram.Evaluation
