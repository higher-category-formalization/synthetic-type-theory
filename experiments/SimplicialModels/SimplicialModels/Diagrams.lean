import SimplicialModels.Points
import SimplicialModels.Extension

/-!
# Diagrams and strict fillers in any parameter context

For a constant display with value X the terms of the extension are
exactly the lifts of a prescribed diagram through restriction on powers.
-/
namespace RSTT.Simplicial.Families.Diagrams
open Transfer Transfer.Double Extension

universe u v w r s
variable {K : Double.{u}} {L : Double.{v}} {W : Double.{w}}
  {V : Double.{r}} {X : Double.{s}} {i : Hom K L}

def boundary (i : Hom K L) (b : Hom W (Double.power K X)) :
    Sec (unique X) ((unique (prod W L)).comp (base W i)) := Sec.constant (uncurry b)

abbrev Fill (i : Hom K L) (b : Hom W (Double.power K X)) :=
  Term (a := unique (prod W L)) (i := i) (boundary i b)

theorem filling (g : Hom W (Double.power L X)) (b : Hom W (Double.power K X)) :
    (display i (unique X)).comp g = name (a := unique (prod W L)) (i := i) (boundary i b)
      ↔ (restrict i X).comp g = b := by
  rw [classify]
  have h : (uncurry g).comp (base W i) = (boundary i b).map ↔
      (restrict i X).comp g = b := by
    change uncurry ((restrict i X).comp g) = uncurry b ↔ _
    exact ⟨uncurry_inj,congrArg uncurry⟩
  exact ⟨fun p => h.mp p.2, fun e => ⟨terminal _ _, h.mpr e⟩⟩

def asLift {b : Hom W (Double.power K X)} (t : Fill i b) :
    Sec (restrict i X) b := ⟨t.map,(filling _ _).mp t.lies⟩

def asFill {b : Hom W (Double.power K X)} (t : Sec (restrict i X) b) :
    Fill i b := ⟨t.map,(filling _ _).mpr t.lies⟩

theorem lift_fill {b : Hom W (Double.power K X)} (t : Sec (restrict i X) b) :
    asLift (asFill t) = t := rfl

theorem fill_lift {b : Hom W (Double.power K X)} (t : Fill i b) :
    asFill (asLift t) = t := rfl

def pull {b : Hom W (Double.power K X)} (t : Fill i b) (g : Hom V W) :
    Fill i (b.comp g) := reindex t g

theorem lift_pull {b : Hom W (Double.power K X)} (t : Fill i b) (g : Hom V W) :
    asLift (pull t g) = (asLift t).pull g := rfl

variable {I : Cube sig} {D F : Shape I}

def initial (W : Double) (I : Cube sig) (X : Double) :
    Hom (prod W (geo (.empty I))) X where
  app z := False.elim z.2.property.2
  nat _ _ z := False.elim z.2.property.2

abbrev Diagram (W : Double) (D : Shape I) (X : Double) :=
  Fill (embed (Shape.Inclusion.ofEmpty D)) (curry (initial W I X))

def diagram (f : Hom W (Double.power (geo D) X)) : Diagram W D X :=
  asFill ⟨f,by
    apply uncurry_inj
    rw [uncurry_curry]
    exact Hom.ext fun z => False.elim z.2.property.2⟩

theorem represent (t : Diagram W D X) : diagram t.map = t := rfl

/-- Opening at the generic point and abstracting on a smaller shape. -/
def smaller (j : Shape.Inclusion theory F D) (t : Diagram W D X) : Diagram W F X :=
  diagram (curry ((openBody t).sectionOn.map.comp (base W (embed j))))

theorem smaller_map (j : Shape.Inclusion theory F D) (t : Diagram W D X) :
    (smaller j t).map = (restrict (embed j) X).comp t.map := by
  change curry ((uncurry t.map).comp (tensor (.id _) (embed j))) = _
  rw [curry_restrict,curry_uncurry]

end RSTT.Simplicial.Families.Diagrams
