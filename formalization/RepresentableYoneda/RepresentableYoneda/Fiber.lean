import RelativeYoneda
import LeanFormalizations.CompleteSegalSpaces.Finality

/-! Identify the honest evaluation fiber with the matching fiber, in every vertical degree. -/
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

section
variable {E X : SSet.{u}} (p : E ⟶ X) (x : (Δ[0] : SSet.{u}) ⟶ X)

abbrev atVertex := pullback p x

def simplices (n : ℕ) : (atVertex p x) _⦋n⦌ ≃
    {s : E _⦋n⦌ // p.app (op ⦋n⦌) s = x.app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))} :=
  let b : (Δ[0] : SSet.{u}) ⟶ X := x
  let v := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  SSet.yonedaEquiv.symm.trans {
    toFun := fun h => ⟨SSet.yonedaEquiv (h ≫ pullback.fst p b),by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.condition]
      rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext (h ≫ pullback.snd p b) v]⟩
    invFun := fun z => pullback.lift (SSet.yonedaEquiv.symm z.val) v (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [SSet.yonedaEquiv_comp]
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
      (pullback.fst p x).app (op ⦋n⦌) z := by
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ pullback.fst p _) = _
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

end

abbrev rep := covariantRepresentableProjection X a
abbrev fiber := atVertex ((rep b).app (op ⦋0⦌)) (SSet.const a)
abbrev maps := verticalSliceMappingSpace (rep b) (rep a)
abbrev edges := orderedMappingSpace X b a

def cone (m : Nat) : (covariantRepresentable X b).obj (op ⦋m⦌) ⟶ X.obj (op ⦋m+1⦌) where
  app d := ↾fun z => (covariantRepresentableObjEquiv X b m d z).val
  naturality d d' θ := by
    ext s
    let C := horizontalColumn X d
    let Y := horizontalColumn X d'
    let t : (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[m] ⟶
        Under.mk (SSet.const (X := (Δ[0] : SSet.{u})) (Y := C) (vertexInColumn X b d)) := s
    let g : C ⟶ Y := (transposeSimplicialSpace X).map θ
    change SSet.yonedaEquiv (X := Y) ((prefixPointJoinStdIso m).inv ≫ t.right ≫ g) =
      g.app _ (SSet.yonedaEquiv (X := C) ((prefixPointJoinStdIso m).inv ≫ t.right))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]

    rfl

abbrev first := pullback.fst ((rep b).app (op ⦋0⦌)) (SSet.const a : Δ[0] ⟶ _)
abbrev edge := pullback.fst (matchingMap X 1) (orderedBoundaryPoint X b a)

def compareAt (n : Nat) : (fiber a b) _⦋n⦌ ≃ (edges a b) _⦋n⦌ := by
  let d := op ⦋n⦌
  let t := SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))
  let e := covariantRepresentableObjEquiv X b 0 d
  let h := matchingMap_eq_orderedBoundaryPoint_iff X b a d
  have hδ : SimplexCategory.δ (1 : Fin 2) = ⦋0⦌.const ⦋1⦌ 0 := by ext i; fin_cases i; rfl
  refine (simplices ((rep b).app (op ⦋0⦌)) (SSet.const a) n).trans
    (Equiv.trans ?_ (simplices (matchingMap X 1) (orderedBoundaryPoint X b a) n).symm)
  refine {
    toFun := fun z => ⟨(e z.val).val,(h _ t).mpr ⟨?_,?_⟩⟩
    invFun := fun z => ⟨e.symm ⟨z.val,?_⟩,?_⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
    right_inv := fun z => ?_ }
  · rw [hδ]
    exact (e z.val).property
  · have q := z.property
    change ((covariantRepresentableProjection X b).app (op ⦋0⦌)).app d z.val = _ at q
    rw [covariantRepresentableProjection_objEquiv] at q
    exact q
  · rw [← hδ]
    exact ((h _ t).mp z.property).1
  · unfold rep
    rw [covariantRepresentableProjection_objEquiv]
    change (X.map (SimplexCategory.δ (0 : Fin 2)).op).app d ((e (e.symm _)).val) = _
    rw [Equiv.apply_symm_apply]
    exact ((h _ t).mp z.property).2
  · apply Subtype.ext
    change (e (e.symm _)).val = _
    rw [Equiv.apply_symm_apply]

theorem val (n : Nat) (z : (fiber a b) _⦋n⦌) :
    (edge a b).app (op ⦋n⦌) (compareAt a b n z) =
      (first a b ≫ cone b 0).app (op ⦋n⦌) z := by
  unfold edge
  rw [← simplices_val]
  unfold compareAt
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (cone b 0).app _ (simplices _ _ n z).val = _
  rw [simplices_val]
  rfl

def compare : fiber a b ≅ edges a b :=
  NatIso.ofComponents (fun d => (compareAt a b d.unop.len).toIso) (by
    intro d d' θ
    apply ConcreteCategory.hom_ext
    intro s
    apply (simplices (matchingMap X 1) (orderedBoundaryPoint X b a) d'.unop.len).injective
    apply Subtype.ext
    rw [simplices_val,simplices_val]
    change (edge a b).app d' (compareAt a b _ ((fiber a b).map θ s)) =
      (edge a b).app d' ((edges a b).map θ (compareAt a b _ s))
    rw [val, NatTrans.naturality_apply (first a b ≫ cone b 0) θ, NatTrans.naturality_apply (edge a b) θ, val])

@[reassoc] theorem compare_edge : (compare a b).hom ≫ edge a b = first a b ≫ cone b 0 := by
  ext d z
  exact val a b _ z

abbrev evaluation : maps a b ⟶ edges a b :=
  covariantYonedaEvaluation (rep b) a ≫ (compare a b).hom

theorem trivial (h : IsCompleteSegalSpaceSpec X) :
    (monomorphisms SSet).rlp (evaluation a b) :=
  (monomorphisms SSet).rlp.comp_mem _ _
    (RelativeYoneda.join a h (isReedyLeftFibration_covariantRepresentableProjection h.1 b))
    (rlp_of_isIso _ _)

end
end RSTT.Simplicial.Split.Representable
