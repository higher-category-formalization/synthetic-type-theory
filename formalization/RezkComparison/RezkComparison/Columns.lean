import RezkComparison.Completeness
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-! In a Segal space the invertibility of every horizontal arrow is
detected on the zero row. Coherent choices over arbitrary vertical
simplicial parameters follow from lifting over their boundaries. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace Groupoidal

/-- All horizontal arrows at all vertical parameters. -/
abbrev column (W : BisimplicialSet.{u}) (K : SSet.{u}) :=
  horizontalWeightedLimit (transposeSimplicialSpace W) K

theorem inverse {X : SSet.{u}} [X.KanComplex] (s : X _⦋1⦌) :
    Nonempty (Edge.mk' s).InvStruct := by
  let e := Edge.mk' s
  let F := toEdgeHomotopyCategory X
  have : IsIso (HomotopyCategory.homMk e) :=
    ((kanComplex_iff_quasicategory_and_isGroupoid X).mp inferInstance).2.all_isIso _
  have h : IsIso (F.map (HomotopyCategory.homMk e)) := inferInstance
  have he : F.map (HomotopyCategory.homMk e) =
      Truncated.HomotopyCategory₂.homMk e.toTruncated := by
    dsimp only [F, toEdgeHomotopyCategory, HomotopyCategory.homMk]
    exact Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
      (fun t ↦ t.homotopyCategory₂_fac) e.toTruncated
  rw [he] at h
  exact (SSet.edge_invStruct_iff_isIso₂ e).mpr h

theorem liftEdge {X Y : SSet.{u}} [X.KanComplex] [Y.Quasicategory] (p : X ⟶ Y)
    [InnerFibration p] : HasLiftingProperty Weight.edge p := by
  constructor
  intro f d sq
  obtain ⟨b,hb,hp⟩ := Weight.extendEdge p f d sq.w (inverse _)
  exact CommSq.HasLift.mk' ⟨b,hb,hp⟩

variable {W : BisimplicialSet.{u}}

theorem columnSimplex (hr : IsReedyFibrant W) (hz : (rowZero.obj W).KanComplex)
    (n : ℕ) : (column W Δ[n]).KanComplex := by
  let : IsFibrant ((transposeSimplicialSpace W).obj (op ⦋0⦌)) := hz
  let s := (horizontalWeightedLimitStdSimplex (transposeSimplicialSpace W) 0).hom
  let _ : Fibration s := inferInstance
  have hk : (column W Δ[0]).KanComplex := isFibrant_of_fibration s
  let i := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let p := horizontalRestriction (transposeSimplicialSpace W) i
  let _ : Fibration p := (modelCategoryQuillen.fibration_iff p).mpr
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _
      (rlp_monomorphisms_horizontalRestriction_transpose hr
        (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex n))))
  exact isFibrant_of_fibration p

theorem edgeTest (hs : IsSegalSpace W) (hz : (rowZero.obj W).KanComplex) :
    (monomorphisms SSet).rlp (horizontalRestriction W Weight.edge) := by
  rw [SSet.rlp_monomorphisms]
  rintro A B j ⟨n⟩
  let : (column W Δ[n]).KanComplex := columnSimplex hs.1 hz n
  let : (column W ∂Δ[n]).Quasicategory :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hs _
  let _ := innerFibration_transposeHorizontalRestriction_of_isSegalSpace hs (boundary n).ι
  exact (horizontalRestriction_hasLiftingProperty_iff_transpose W Weight.edge (boundary n).ι).mpr
    (liftEdge (horizontalRestriction (transposeSimplicialSpace W) (boundary n).ι))

theorem columnKan (hs : IsSegalSpace W) (hz : (rowZero.obj W).KanComplex)
    (K : SSet.{u}) : (column W K).KanComplex := by
  let : (column W K).Quasicategory := quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hs K
  apply kanComplex_of_quasicategory_of_invStruct
  intro e
  let i := initialBoundaryZero.to K
  let : Mono i := by
    let a := initialBoundaryZero.uniqueUpToIso (initialIsInitial (C := SSet.{u}))
    have eq : i = a.hom ≫ initial.to K := initialBoundaryZero.hom_ext _ _
    rw [eq]
    infer_instance
  have p := (horizontalRestriction_hasLiftingProperty_iff_transpose W Weight.edge i).mp
    (edgeTest hs hz i inferInstance)
  let d := horizontalRestriction (transposeSimplicialSpace W) i
  let t : IsTerminal (column W ∂Δ[0]) := matchingObjectZeroTerminal (transposeSimplicialSpace W)
  let f := yonedaEquiv.symm e
  have sq : CommSq f Weight.edge d (t.from Weight.E) := ⟨t.hom_ext _ _⟩
  obtain ⟨b⟩ := (p.sq_hasLift sq).exists_lift
  have r : Weight.edge ≫ b.l = f := b.fac_left
  have s := Weight.inverse_of_map b.l
  rw [r, show f = yonedaEquiv.symm e from rfl, Equiv.apply_symm_apply] at s
  exact s

end Groupoidal

end
end RSTT.RezkComparison
