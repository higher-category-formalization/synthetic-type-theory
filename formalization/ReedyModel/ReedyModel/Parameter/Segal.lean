import ReedyModel.Parameter.Triangle

/-!
# Segal types in the split Reedy model

The predicate below is the nested formation in Segal.Composition.
Its comparison with HCFP is geometric. No reader of typing trees or
identification of a classifier from a reader occurs in the proof.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open HornData TriangleData
universe u
noncomputable section

variable {E : Double.{u}} (h : IsReedyFibrant (obj E))

/-- The dependent pair of a third edge and a triangle with the resulting rim. -/
def composites : TypeOver (span h) := TypeOver.sigma (chord h) (triangles h)

/-- First the five arguments of composition, then contractibility of
the type of composites. The contraction is expanded into Σ, Π and Id. -/
def isSegal : TypeOver terminal.{u} :=
  TypeOver.pi (HornData.first h) <| TypeOver.pi (HornData.second h) <| TypeOver.pi (third h) <|
  TypeOver.pi (xy h) <| TypeOver.pi (yz h) <| contract (composites h)

def compare : Comparison (composites h).projection (rs55 E) :=
  let s : Comparison (composites h).projection (project h) :=
    ⟨Telescope.associated (chord h) (triangles h),Telescope.identity _,fun _ => rfl⟩
  s.trans (TriangleData.comparison h)

theorem trivial : Nonempty (isSegal h).Value ↔ Triv (rs55 E) := by
  unfold isSegal
  rw [Telescope.forallAt,Telescope.forallAt,Telescope.forallAt,Telescope.forallAt,
    Telescope.forallAt,Telescope.contractible]
  exact (rectangleTest _).symm.trans ((compare h).test.trans (rectangleTest _))

theorem segalSpace : Nonempty (isSegal h).Value ↔ IsSegalSpace (obj E) :=
  (trivial h).trans ((shape_a21 E).trans (and_iff_right h)).symm

theorem criterion :
    Nonempty (isSegal h).Value ↔ Nonempty (test (constant h) horn₂₁InSimplex).Value :=
  (segalSpace h).trans (tested h).symm

end
end RSTT.Simplicial.Split.Parameter.Pasting
