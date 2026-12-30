import DirectedTriangle.Relative

/-! The middle face of every two-simplex acts by composition. -/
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


namespace Based

variable {Γ : Double.{u+1}} {a b c : Hom Γ Spaces.{u}}
    {h : Hom Γ Action.arrows.{u}} {f : Hom (total a) (total b)}
    {g : Hom (total b) (total c)}

/-- A map of decoded families carried by a single lift of an arrow. -/
structure Acts (h : Hom Γ Action.arrows.{u}) (f : Hom (total a) (total b)) where
  src : Action.start.comp h = a
  tgt : Action.finish.comp h = b
  over : (proj b).comp f = proj a
  lift : Hom (total a) Fill.pointedArrows.{u}
  lies : (postAt intervalObject pointed).comp lift = h.comp (proj a)
  starts : (atEnd _ 0).comp lift = (decode a).tag
  finishes : (atEnd _ 1).comp lift = (decode b).tag.comp f

def Acts.line (e : (proj b).comp f = proj a) :
    Acts (curry (Inverse.line f e)) f :=
  ⟨(at_curry _ _).trans (Inverse.initial f e),(at_curry _ _).trans (Inverse.final f e),e,
    chosenLift f e, Inverse.lies f e, Inverse.starts f e, Inverse.finishes f e⟩

def transport (h : Hom Γ Action.arrows.{u}) := read (Action.comparison.comp h)

def Acts.chosen (h : Hom Γ Action.arrows.{u}) :
    Acts h (transport h) where
  src := rfl
  tgt := rfl
  over := rfl
  lift := Action.chosen.comp (Inverse.input h)
  lies := congrArg (fun d => Hom.comp d (Inverse.input h)) Action.over
  starts := congrArg (fun d => Hom.comp d (Inverse.input h)) Action.starts
  finishes := Hom.ext fun z => Subtype.ext (Prod.ext
    (Hom.at (congrArg (fun d => Hom.comp d (Inverse.input h)) Action.value.lies) z)
    (Hom.at (computes h).symm z))

theorem Acts.action (w : Acts h f) :
    Relative (Action.comparison.comp h) (pack f w.over) :=
  compare h (pack f w.over) w.src w.tgt w.lift w.lies w.starts
    (w.finishes.trans (congrArg (decode b).tag.comp (read_pack f w.over).symm))

def Acts.compose (U : Hom Γ (W.{u} false))
    (s : Acts (short₁ U) f) (t : Acts (short₂ U) g) :
    Acts (chord U) (g.comp f) := by
  have r : (postAt intervalObject pointed).comp (t.lift.comp f) =
      short₂ (U.comp (proj a)) :=
    (congrArg (fun d => Hom.comp d f) t.lies).trans (congrArg (short₂ U).comp s.over)
  have e : (atEnd _ 1).comp s.lift = (atEnd _ 0).comp (t.lift.comp f) :=
    s.finishes.trans (congrArg (fun d => Hom.comp d f) t.starts.symm)
  have v := Fill.diagonal (U.comp (proj a)) s.lift (t.lift.comp f) s.lies r e
  let l := Classical.choose v
  have d := Classical.choose_spec v
  exact ⟨s.src,t.tgt,(congrArg (fun p => Hom.comp p f) t.over).trans s.over,
    l,d.1,d.2.1.trans s.starts,d.2.2.trans (congrArg (fun p => Hom.comp p f) t.finishes)⟩

/-- For every parameter and every triangle, the comparison sends d₁
to the composite of the comparisons of d₂ and d₀, over the endpoints. -/
theorem composition (U : Hom Γ (W.{u} false)) :
    Relative (Action.comparison.comp (chord U))
      (pack ((transport (short₂ U)).comp (transport (short₁ U))) rfl) :=
  (Acts.compose U (Acts.chosen _) (Acts.chosen _)).action

end Based

end
end RSTT.Simplicial.DirectedUniverse.Triangle
