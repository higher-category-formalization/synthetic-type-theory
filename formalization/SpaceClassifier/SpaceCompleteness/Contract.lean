import SpaceCompleteness.Interval

/-! From inverse transports to a deformation of the entire coherent interval diagram. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Completeness
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse Triangle Triangle.Based
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


def move (x y : Point.{u}) : Hom (total (atPoint x)) (total (atPoint y)) :=
  transport (step x y)

def still (x : Point.{u}) : Acts (fixed x) (.id (total (atPoint x))) where
  src := rfl
  tgt := rfl
  over := rfl
  lift := curry ((decode (atPoint x)).tag.comp (fst _ intervalObject))
  lies := rfl
  starts := at_curry _ _
  finishes := at_curry _ _

theorem round (x y : Point.{u}) :
    Nonempty (Deformation ((move y x).comp (move x y)) (.id _)) := by
  have s : Acts (short₁ (across x y)) (move x y) := by
    rw [first]
    exact Acts.chosen _
  have t : Acts (short₂ (across x y)) (move y x) := by
    rw [second]
    exact Acts.chosen _
  have k := Acts.compose (across x y) s t
  rw [outer] at k
  exact unique k (still x)

theorem paths (x y : Point.{u}) : Nonempty (Deformation (atPoint y) (atPoint x)) :=
  code_path (move x y) rfl (Deformation.weak (Classical.choice (round x y))
    (Classical.choice (round y x)))

abbrev res := restrict (horizontal originMap) Spaces.{u}
abbrev constDiagram := restrict (horizontal dropJ) Spaces.{u}

def zero : Point.{u} := ⟨fun _ _ => false, fun _ _ _ => rfl⟩

def swapLast : Hom (prod (prod D.{u} Vertical.interval) (horiz J))
    (prod P.{u} Vertical.interval) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2),fun _ _ _ => rfl⟩

theorem retract : Nonempty (Deformation (constDiagram.comp res.{u}) (.id _)) := by
  obtain ⟨d⟩ := paths.{u} (snd _ _) zero
  refine ⟨⟨curry (d.run.comp swapLast),?_,?_⟩⟩
  · exact (curry_pre _ _).symm.trans ((congrArg curry d.start).trans (curry_uncurry (constDiagram.comp res)))
  · exact (curry_pre _ _).symm.trans ((congrArg curry d.finish).trans (curry_uncurry _))

theorem section_eq : res.comp constDiagram.{u} = .id _ := by
  apply Hom.ext
  intro m n f
  apply Hom.ext
  intro k l z
  exact congrArg f.app (Prod.ext rfl (Transfer.Arrow.ext fun _ => (show ∀ t : Fin 1, 0 = t by decide) _))

theorem weak : Levelwise res.{u} := by
  refine Deformation.weak (Classical.choice retract) ?_
  rw [section_eq]
  exact ⟨fst _ _,rfl,rfl⟩

end
end RSTT.Simplicial.DirectedUniverse.Completeness
