import DirectedTriangle.Vertices

/-! The restriction of two-simplex codes to the spine is a weak equivalence. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


def interchange (X : Double) (s : Bool) :
    Hom (prod (prod X Vertical.interval) (region s))
      (prod (prod X (region s)) Vertical.interval) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2),fun _ _ _ => rfl⟩

theorem rebuild (s : Bool) :
    Nonempty (Deformation (curry (rebuilt.{u} s)) (.id _)) := by
  obtain ⟨l⟩ := code_path (recover s) rfl (weak s)
  let h := l.run.comp (interchange (W s) s)
  exact ⟨⟨curry h, (curry_pre _ h).symm.trans (congrArg curry l.start),
    (curry_pre _ h).symm.trans ((congrArg curry l.finish).trans (curry_uncurry _))⟩⟩

theorem restrict_full : curry (rebuilt.{u} false) = filler.comp forget :=
  curry_pre _ _

theorem restrict_thin : curry (rebuilt.{u} true) = forget.comp filler := by
  have k : uncurry (forget.comp filler.{u}) = rebuilt true :=
    congrArg (fun d => Hom.comp d (base H inc)) (uncurry_curry (shaped f g rfl rfl false))
  exact (congrArg curry k.symm).trans (curry_uncurry _)

theorem spine_weak : Levelwise forget.{u} := by
  have h := rebuild.{u} false
  have k := rebuild.{u} true
  rw [restrict_full] at h
  rw [restrict_thin] at k
  exact Deformation.weak (Classical.choice h) (Classical.choice k)

end
end RSTT.Simplicial.DirectedUniverse.Triangle
