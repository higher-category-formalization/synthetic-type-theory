import DirectedTriangle.Composition

/-! Two lifts of the same arrow out of the same decoded family agree vertically. -/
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

variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}} {h : Hom Γ Action.arrows.{u}}
  {f g : Hom (total a) (total b)}

theorem unique (s : Acts h f) (t : Acts h g) : Nonempty (Deformation f g) := by
  have e : Action.arrowsToInputs.comp s.lift = Action.arrowsToInputs.comp t.lift := by
    apply Hom.ext
    intro m n z
    exact Subtype.ext (Prod.ext (Hom.at (s.lies.trans t.lies.symm) z)
      (Hom.at (s.starts.trans t.starts.symm) z))
  obtain ⟨k,hk⟩ := Deformation.connect Action.trivial e
  let v := (atEnd _ 1).comp k.run
  have hv : pointed.comp v = (b.comp (proj a)).comp (fst _ Vertical.interval) :=
    (congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d)) hk).trans
      (congrArg (fun d => Hom.comp d (fst _ Vertical.interval))
        ((congrArg Action.finish.comp s.lies).trans
          (congrArg (fun d => Hom.comp d (proj a)) s.tgt)))
  let d : Hom (prod (total a) Vertical.interval) (total b) :=
    Sec.extend ((proj a).comp (fst _ _)) ⟨Inverse.raw.comp v,by
      exact (congrArg (fun z => Hom.comp z v) (Sec.var generic tests.inclusion).lies).trans
        (congrArg tests.inclusion.comp hv)⟩
  refine ⟨⟨d,Hom.ext fun z => ?_,Hom.ext fun z => ?_⟩⟩
  · exact Subtype.ext (Prod.ext (Hom.at s.over.symm z)
      (congrArg Inverse.raw.app (Hom.at ((congrArg (atEnd _ 1).comp k.start).trans s.finishes) z)))
  · exact Subtype.ext (Prod.ext (Hom.at t.over.symm z)
      (congrArg Inverse.raw.app (Hom.at ((congrArg (atEnd _ 1).comp k.finish).trans t.finishes) z)))

end
end RSTT.Simplicial.DirectedUniverse.Completeness
