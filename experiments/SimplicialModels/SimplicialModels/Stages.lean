import SimplicialModels.Fillers

/-!
# A degreewise comparison that fails

For exactly the same input shapes and target, restriction of all
functions at one degree fails injectivity, while the interpreted map
on powers has an inverse. This distinguishes the two semantics.
-/
namespace RSTT.Simplicial.Families.Stages
open Transfer Transfer.Double Transfer.Examples

abbrev Y := boolEnd.object.level 1 0
abbrev T := (geo (simplex 2)).level 1 0
abbrev H := (geo horn₂₁).level 1 0

def naive (f : T → Y) : H → Y := fun z => f ((embed horn₂₁InSimplex).app z)

def alternative (z : T) : Y :=
  if Simplex.decode z 0 = 0 ∧ Simplex.decode z 1 = 2 then
    sample.pull e12
  else sample.pull e01

theorem same : naive alternative = naive (fun _ => sample.pull e01) := by
  funext z
  let x : T := (embed horn₂₁InSimplex).app z
  change alternative x = _
  apply ite_eq_right
  intro h
  have f : Simplex.decode x = e02 := by
    apply Arrow.ext
    intro j
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl | rfl
    · exact h.1
    · exact h.2
  have r : x = Simplex.encode e02 := (Simplex.encode_decode _).symm.trans (congrArg _ f)
  apply outside
  rw [← r]
  exact z.property

theorem different : alternative ≠ fun _ => sample.pull e01 := by
  intro h
  have q : alternative (Simplex.encode e02) = sample.pull e01 := congrFun h _
  unfold alternative at q
  erw [Simplex.decode_encode,ite_eq_left (show e02 0 = 0 ∧ e02 1 = 2 from ⟨rfl,rfl⟩)] at q
  have e := congrArg (fun y : Y => (y.mor 0 1 (by decide)) true) q
  exact Bool.noConfusion (show false = true from e)

/-- The counterexample concerns plain functions on levels, with no
naturality condition. The second clause uses the full exponential. -/
theorem separation :
    (¬ ∀ f g, naive f = naive g → f = g) ∧ Nonempty (Inverse (interpreted boolEnd.object)) :=
  ⟨fun h => different (h _ _ same),⟨Nerve.inverse _⟩⟩

end RSTT.Simplicial.Families.Stages
