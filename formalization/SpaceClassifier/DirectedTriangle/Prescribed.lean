import DirectedTriangle.Glue

/-! Prescribed short faces, middle-face transport and substitution. -/
open CategoryTheory HomotopicalAlgebra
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


namespace Two

variable {Γ : Double.{u+1}} {a b c : Hom Γ Spaces.{u}}
    {f : Hom (total a) (total b)} {g : Hom (total b) (total c)}

theorem section_exists : ∃ d : Hom H.{u} (W false), forget.comp d = .id _ := by
  obtain ⟨M,C⟩ := compatible.{u+1}
  let _ := M
  have p : Fib forget.{u} := (C.fib _).mp ((mem_trivialFibrations_iff _).mp
    ((C.triv _).mpr Triangle.trivial)).1
  obtain ⟨k,_,m,_⟩ := (criterion p (Vertical.valid p)).mp Triangle.trivial
  exact ⟨k,m⟩

def extend := Classical.choose section_exists.{u}

theorem extend_spec : forget.comp extend.{u} = .id _ := Classical.choose_spec section_exists

def compose (x y : Hom Γ Action.arrows.{u}) (e : Action.finish.comp x = Action.start.comp y) :=
  extend.comp (combine x y e)

theorem short_faces (x y : Hom Γ Action.arrows.{u}) (e : Action.finish.comp x = Action.start.comp y) :
    short₁ (compose x y e) = x ∧ short₂ (compose x y e) = y :=
  ⟨(congrArg (fun d => leg1.comp (Hom.comp d (combine x y e))) extend_spec).trans (one x y e),
    (congrArg (fun d => leg2.comp (Hom.comp d (combine x y e))) extend_spec).trans (two x y e)⟩

theorem unique_fill (U R : Hom Γ (W.{u} false)) (e : short₁ U = short₁ R)
    (k : short₂ U = short₂ R) :
    ∃ d : Deformation U R, forget.comp d.run = (forget.comp U).comp (fst _ Vertical.interval) :=
  Deformation.connect Triangle.trivial (by_edges e k)

open Based
variable (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b)

def prescribed (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :=
  compose (curry (line f e)) (curry (line g d)) ((Acts.line e).tgt.trans (Acts.line d).src.symm)

theorem edges (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    short₁ (prescribed e d) = curry (line f e) ∧
    short₂ (prescribed e d) = curry (line g d) := short_faces _ _ _

theorem triangle (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    Relative (Action.comparison.comp (short₁ (prescribed e d))) (pack f e) ∧
    Relative (Action.comparison.comp (short₂ (prescribed e d))) (pack g d) ∧
    Relative (Action.comparison.comp (chord (prescribed e d))) (pack (g.comp f)
      ((congrArg (fun p => Hom.comp p f) d).trans e)) := by
  have w := edges e d
  let s : Acts (short₁ (prescribed e d)) f := w.1.symm ▸ Acts.line e
  let t : Acts (short₂ (prescribed e d)) g := w.2.symm ▸ Acts.line d
  exact ⟨s.action,t.action,(Acts.compose _ s t).action⟩

theorem substitution {X : Double.{u+1}} (x y : Hom Γ Action.arrows.{u})
    (e : Action.finish.comp x = Action.start.comp y) (i : Hom X Γ) :
    compose (x.comp i) (y.comp i) (congrArg (fun k => Hom.comp k i) e) =
      (compose x y e).comp i := by
  let d := congrArg (fun k => Hom.comp k i) e
  change extend.comp (combine (x.comp i) (y.comp i) d) =
    extend.comp ((combine x y e).comp i)
  apply congrArg extend.comp
  exact by_edges ((one (x.comp i) (y.comp i) d).trans (congrArg (fun k => Hom.comp k i) (one x y e).symm))
    ((two (x.comp i) (y.comp i) d).trans (congrArg (fun k => Hom.comp k i) (two x y e).symm))

end Two

end
end RSTT.Simplicial.DirectedUniverse.Triangle
