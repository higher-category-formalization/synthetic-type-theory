import GrothSyntax.Endpoints
import DiagramTransport.Lift
import DiagramTransport.Prism

/-!
# The §8 action on a parameterized arrow

Use the entire source family times the parameter as an open context.
This keeps the input point as well as the parameter in the action.
-/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.Simplicial.GrothAction
open SpaceBridge SpaceBridge.Transport Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split DiagramTransport
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {B K : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})
  (s : K ⟶ Real.arrows a b)

open Transfer.Geometric Split.Open Split.Parameter Geometry
abbrev line := (Sec.drop pointed Action.start).comp (Real.datum a b s)
abbrev point := (Sec.var pointed Action.start).pull (Real.datum a b s)
abbrev scene := Groth.env Groth.universeInput generic_left (line a b s) (point a b s)

theorem legal : Legal (@Groth.universeInput.model.table) Groth.args (scene a b s) :=
  Groth.legal Groth.universeInput generic_left _ _

abbrev fiber := Groth.universeInput.atMap (Action.finish.comp (line a b s))

/-- Read the target of the open base line, independently of any chosen lift. -/
theorem finish :
    Eval (@Groth.universeInput.model.table) (scene a b s) (.eval Groth.pathVar RSTT.Simplicial.one)
      (Tagged.Elem.mk (Groth.universeInput.baseTy (context (Real.P a ⊗ K))).tag
        (Action.finish.comp (line a b s))) := by
  let I := Groth.universeInput.{u}
  let d := line a b s
  let t := point a b s
  let r := Groth.read I d
  let v := Groth.readPointAt I d t
  have q : (Double.uncurry r).comp (Groth.lineOne I generic_left r v) =
      Action.finish.comp (line a b s) := by
    rw [← Groth.axisOne I generic_left d t]
    exact congrArg (fun m => Hom.comp m (pinAt _ 1)) (Groth.readOver I d)
  rw [← q]
  let g := Groth.param I r
  let c := Restriction.noneOn Segal.line I.X₀.name (p := I.X₀.d.p)
  let U := I.X₀.pull (fst terminal (geo Segal.line))
  exact Eval.eval (T := U.pull (over g (geo Segal.line)))
    (b := c.pull (over g (geo (.empty interval)))) (s := Groth.lineSec I r)
    (.ofEmpty Segal.line) typedOne ⟨WF.nil,.truth⟩ (Eval.fst (Groth.readPair I generic_left r v))

theorem targetName :
    Named (@Groth.universeInput.model.table) (scene a b s)
      (Segal.fiberAt Groth.argP (.eval Groth.pathVar RSTT.Simplicial.one)) (fiber a b s) :=
  Groth.universeInput.familyName _ _ _ WF.nil ⟨_,rfl⟩ (finish a b s)

/-- Existence follows from open soundness for the specific derivation. -/
theorem denotes :
    ∃ t : (fiber a b s).Value,
      Eval (@Groth.universeInput.model.table) (scene a b s) Groth.out ((fiber a b s).elem t) :=
  Reads.atName (Groth.evalTyped Groth.universeInput generic_left (line a b s) (point a b s))
    WF.nil Groth.output.regular.out (targetName a b s)

def result := Classical.choose (denotes a b s)

/-- The evaluation judgment refers to the actual `Covariant.act` term. -/
structure Reading (a b : Hom (context B) Spaces.{u}) (s : K ⟶ Real.arrows a b) where
  lift : Hom (Double.prod (context (Real.P a ⊗ K)) intervalObject) Groth.universeInput.{u}.E
  over : pointed.comp lift = Double.uncurry (line a b s)
  starts : lift.comp (pinAt _ 0) = (point a b s).map
  eval : Eval (@Groth.universeInput.model.table) (scene a b s) Groth.out
    (Tagged.Elem.mk (Groth.universeInput.atMap (Action.finish.comp (line a b s))).tag
      (lift.comp (pinAt _ 1)))

theorem existsReading : Nonempty (Reading a b s) := by
  obtain ⟨v,e,r,t⟩ := Groth.transport Groth.universeInput generic_left (line a b s) (point a b s)
  exact ⟨v,e,r,t⟩

namespace Reading
variable {a b s} (t : Reading a b s)

abbrev endMap := t.lift.comp (pinAt _ 1)

theorem endLies : pointed.comp t.endMap = Action.finish.comp (line a b s) :=
  congrArg (fun m => Hom.comp m (pinAt _ 1)) t.over

theorem reads : (result a b s).map = t.endMap := by
  let v : (fiber a b s).Value := ⟨t.endMap,t.endLies⟩
  have h : Eval (@Groth.universeInput.model.table) (scene a b s) Groth.out
      ((fiber a b s).elem v) := t.eval
  have e := (Classical.choose_spec (denotes a b s)).agree h WF.nil
    ((Tagged.Ty.elem_type _ _).trans (Tagged.Ty.elem_type _ _).symm) Groth.output
  exact eq_of_heq (Tagged.Elem.mk.inj e).2

theorem projection : prism t.lift ≫ family = Real.runPath a b s ≫ family := by
  refine (congrArg prism t.over).trans ?_
  exact congrArg prism (congrArg Double.uncurry
    (congrArg (fun f => Hom.comp f (Real.datum a b s)) Action.over.symm))

theorem source : SSet.ι₀ ≫ prism t.lift = SSet.ι₀ ≫ Real.runPath a b s := by
  refine (congrArg row t.starts).trans ?_
  exact congrArg row (congrArg (fun f => Hom.comp f (Real.datum a b s)) Action.starts.symm)

theorem endOver : row t.endMap ≫ family =
    CartesianMonoidalCategory.fst (Real.P a) K ≫ Real.proj a ≫ row b := by
  change (SSet.ι₁ ≫ prism t.lift) ≫ family = _
  rw [Category.assoc,t.projection,← Category.assoc,Real.run_one,Sections.over]

end Reading

theorem resultOver : row (result a b s).map ≫ family =
    CartesianMonoidalCategory.fst (Real.P a) K ≫ Real.proj a ≫ row b := by
  obtain ⟨t⟩ := existsReading a b s
  rw [t.reads]
  exact t.endOver

/-- The action on the entire parameter gives a map to the section space. -/
def value : K ⟶ Real.sections a b :=
  (sectionSpaceHomEquiv family (Real.proj a ≫ row b) K).symm ⟨row (result a b s).map,resultOver a b s⟩

theorem run : Sections.run (value a b s) = row (result a b s).map := by
  rw [value,Sections.run,Equiv.apply_symm_apply]

namespace Reading
variable {a b s} (t : Reading a b s)

theorem atOne : Sections.run (value a b s) = SSet.ι₁ ≫ prism t.lift := by
  rw [run,t.reads]
  rfl

end Reading

theorem motion :
    Nonempty (SSet.Homotopy (value a b s) (s ≫ Real.motion a b)) := by
  obtain ⟨t⟩ := existsReading a b s
  exact same_action family_left t.projection t.source t.atOne (Real.run_one a b s).symm

end
end RSTT.Simplicial.GrothAction
