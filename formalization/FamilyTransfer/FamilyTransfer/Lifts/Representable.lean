import FamilyTransfer.Lifts.Box

/-!
# The covariant representable (RS 8.13–8.14)

Fix a global point a. The object of arrows starting at a has target
projection π. Its sections are directed arrows with fixed endpoints,
already compared with the interpreted Foundation extension. A strict
Segal inverse gives an inverse to (A.29) for π.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Based

abbrev Object (a : Hom one A) := Sec.context (atEnd A 0) a

def paths (a : Hom one A) := (Sec.var (atEnd A 0) a).map
def π (a : Hom one A) : Hom (Object a) A := (atEnd A 1).comp (paths a)

def universal (a : Hom one A) : Directed (a.comp (unique _)) (π a) :=
  ⟨uncurry (paths a), Hom.ext fun z => z.property,rfl⟩

variable {a : Hom one A}

/-- A map into the based arrow object is determined by its underlying line. -/
theorem ext {l k : Hom W (Object a)}
    (h : (paths a).comp l = (paths a).comp k) : l = k :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at h z))

def line (l : Hom W (Object a)) := uncurry ((paths a).comp l)

theorem line_ext {l k : Hom W (Object a)} (e : line l = line k) : l = k := ext (uncurry_inj e)

theorem src (l : Hom W (Object a)) : (line l).comp (pinAt W 0) = a.comp (unique W) :=
  Hom.ext fun z => (l.app z).property

theorem tgt (l : Hom W (Object a)) : (line l).comp (pinAt W 1) = (π a).comp l := rfl

def read (u : Sec (π a) x) : Directed (a.comp (unique W)) x := ⟨line u.map,src _,u.lies⟩

def classify (d : Directed (a.comp (unique W)) x) : Sec (π a) x :=
  ⟨Sec.extend (unique W) ⟨curry d.run, (at_curry _ _).trans d.src⟩,
    (at_curry _ _).trans d.tgt⟩

theorem read_classify (d : Directed (a.comp (unique W)) x) : read (classify d) = d :=
  Directed.ext (uncurry_curry _)

theorem classify_read (u : Sec (π a) x) : classify (read u) = u :=
  Sec.ext (ext (curry_uncurry _))

theorem read_pull (u : Sec (π a) x) (j : Hom V W) : read (u.pull j) = (read u).pre j := rfl

def asTerm (u : Sec (π a) x) : Directed.Arrows (a.comp (unique W)) x := (read u).term

def ofTerm (d : Directed.Arrows (a.comp (unique W)) x) : Sec (π a) x :=
  classify (Directed.ofTerm d)

theorem term_roundtrip (d : Directed.Arrows (a.comp (unique W)) x) :
    asTerm (ofTerm d) = d := by
  rw [asTerm,ofTerm,read_classify,Directed.term_ofTerm]

theorem section_roundtrip (u : Sec (π a) x) : ofTerm (asTerm u) = u := by
  rw [asTerm,ofTerm,Directed.ofTerm_term,classify_read]

variable (r : Inverse (rs55 A)) (f : Directed x y) (u : Sec (π a) x)

def lifted : Lift f u :=
  let l := Box.extend (read u) f r
  ⟨Sec.extend (unique _) ⟨curry l,(at_curry _ _).trans (Box.bottom _ _ _)⟩,
    (at_curry _ _).trans (Box.top _ _ _),
    ext ((curry_pre (pinAt W 0) l).symm.trans
      ((congrArg curry (Box.initial _ _ _)).trans (curry_uncurry _)))⟩

theorem lifted_line : line (lifted r f u).run = Box.extend (read u) f r := uncurry_curry _

theorem uniqueLift (l : Lift f u) : l = lifted r f u := by
  have h : (line l.run).comp (over (pinAt W 0) intervalObject) = (read u).run :=
    congrArg line l.starts
  exact Lift.ext (line_ext ((Box.unique (read u) f r _ h l.lies (src l.run)).trans
    (lifted_line r f u).symm))

def strict (r : Inverse (rs55 A)) (a : Hom one A) : Strict (π a) :=
  Strict.ofUniversal (lifted r _ _) fun l k =>
    (uniqueLift r _ _ l).trans (uniqueLift r _ _ k).symm

theorem action : read ((strict r a).transport f u) = Vertical.compose (read u) f r := by
  unfold Strict.transport
  rw [(strict r a).unique (lifted r f u)]
  exact Directed.ext ((congrArg (fun k => Hom.comp k (over (pinAt W 1) intervalObject))
    (lifted_line r f u)).trans (Box.final _ _ _))

end Based
end RSTT.Simplicial.Families.Covariant
