import InternalUniverse.Classification
import Diagrams.Extension

/-!
# Small fibers of the Leibniz exponential

Only the section domain L contributes an additional level. The boundary
and the naturality constraints are predicates. The original display may
have arbitrarily large source and target.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double Extension
universe u v w r s
variable {E : Double.{v}} {P : Double.{w}} {p : Hom E P}
  {K : Double.{r}} {L : Double.{s}} {m n : Nat}

namespace Sections
variable (S : Presentation.{u} p) (i : Hom K L) (y : (Parameters i p).level m n)

/-- The first parameter is a map from the whole rectangle times L. -/
abbrev Values : Type (max u s) :=
  ∀ {k l} (z : (prod (rectangle m n) L).level k l), S.Slot (y.val.1.app z)

def value (x : Values S i y) {k l} (z : (prod (rectangle m n) L).level k l) :
    E.level k l :=
  S.read _ (x z)

/-- Naturality and the specified boundary both cut out a subtype. -/
structure Valid (x : Values S i y) : Prop where
  natural : ∀ {k l h j} (a : Arrow h k) (b : Arrow j l)
    (z : (prod (rectangle m n) L).level k l),
    value S i y x ((prod (rectangle m n) L).pull a b z) = E.pull a b (value S i y x z)
  boundary : ∀ {k l} (z : (prod (rectangle m n) K).level k l),
    value S i y x ((base (rectangle m n) i).app z) = y.val.2.app z

abbrev Solution : Type (max u s) := {x : Values S i y // Valid S i y x}

def read (x : Solution S i y) : (Double.power L E).level m n :=
  ⟨value S i y x.val, x.property.natural⟩

theorem over (x : Solution S i y) : (display i p).app (read S i y x) = y :=
  Subtype.ext (Prod.ext (Hom.ext fun _ => S.over _ _) (Hom.ext x.property.boundary))

theorem injective (x x' : Solution S i y) (h : read S i y x = read S i y x') : x = x' := by
  apply Subtype.ext
  funext k l z
  exact S.inj _ (Hom.at h z)

variable (f : (Double.power L E).level m n) (h : (display i p).app f = y)
include h in
theorem source {k l} (z : (prod (rectangle m n) L).level k l) :
    p.app (f.app z) = y.val.1.app z :=
  Hom.at (congrArg (fun q => q.val.1) h) z

include h in
theorem edge {k l} (z : (prod (rectangle m n) K).level k l) :
    f.app ((base (rectangle m n) i).app z) = y.val.2.app z :=
  Hom.at (congrArg (fun q => q.val.2) h) z

def choices : Values S i y :=
  fun z => S.write _ (f.app z) (source i y f h z)

theorem value_choices {k l} (z : (prod (rectangle m n) L).level k l) :
    value S i y (choices S i y f h) z = f.app z :=
  S.read_write _ _ _

def write : Solution S i y :=
  ⟨choices S i y f h, {
    natural := fun a b z => (value_choices _ _ _ _ _ _).trans
      ((f.nat a b z).trans (congrArg (E.pull a b) (value_choices _ _ _ _ _ z).symm))
    boundary := fun z => (value_choices _ _ _ _ _ _).trans (edge i y f h z) }⟩

theorem read_write : read S i y (write S i y f h) = f :=
  Hom.ext (value_choices S i y f h)

end Sections

/-- Explicit closure under arbitrary shape maps with fixed codomain size.
In particular `s = 0` preserves `u` even when the parameters live in `u+1`. -/
def Presentation.extension (S : Presentation.{u} p) (i : Hom K L) :
    Presentation.{max u s} (display i p) where
  Slot := Sections.Solution S i
  read := Sections.read S i
  over := Sections.over S i
  write := Sections.write S i
  read_write := Sections.read_write S i
  inj := by intro m n y x x' h; exact Sections.injective S i y x x' h

end RSTT.Simplicial.Families.Universe
