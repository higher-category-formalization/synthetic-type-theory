import Diagrams.Display

/-!
# A representing display for dependent extensions

An inclusion i : K → L, a display p : E → P, a family a : W × L → P
and a section b on W × K determine an extension type over W. Its
display is independent of W. Everything here also works for general i.
-/
namespace RSTT.Simplicial.Families.Extension
open Transfer Transfer.Double
universe u v w r s t
variable {K : Double.{u}} {L : Double.{v}} {P : Double.{r}} {E : Double.{s}}
  {W : Double.{w}} {V : Double.{t}}

abbrev Parameters (i : Hom K L) (p : Hom E P) :=
  Sec.context (postAt K p) (restrict i P)

/-- The Leibniz exponential of p by i. -/
def display (i : Hom K L) (p : Hom E P) : Hom (Double.power L E) (Parameters i p) :=
  Sec.extend (postAt L p) ⟨restrict i E, rfl⟩

variable {p : Hom E P} {i : Hom K L} {a : Hom (prod W L) P}

def name (b : Sec p (a.comp (base W i))) : Hom W (Parameters i p) :=
  Sec.extend (curry a) ⟨curry b.map, congrArg curry b.lies⟩

theorem name_pull (b : Sec p (a.comp (base W i))) (g : Hom V W) :
    name (i := i) (a := a.comp (over g L)) (b.pull (over g K)) = (name b).comp g := by
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  exact Prod.ext (Hom.at (curry_pre g a) z) (Hom.at (curry_pre g b.map) z)

abbrev Term (b : Sec p (a.comp (base W i))) := Sec (display i p) (name b)

structure Body (b : Sec p (a.comp (base W i))) where
  sectionOn : Sec p a
  boundary : sectionOn.pull (base W i) = b

variable {b : Sec p (a.comp (base W i))}

def Body.pull (x : Body b) (g : Hom V W) :
    Body (i := i) (a := a.comp (over g L)) (b.pull (over g K)) :=
  ⟨x.sectionOn.pull (over g L), congrArg (fun y => Sec.pull y (over g K)) x.boundary⟩

theorem classify (z : Hom W (Double.power L E)) :
    (display i p).comp z = name b ↔
      p.comp (uncurry z) = a ∧ (uncurry z).comp (base W i) = b.map := by
  constructor
  · intro h
    have l : (postAt L p).comp z = curry a :=
      congrArg (Hom.comp (Sec.drop (postAt K p) (restrict i P))) h
    have r : (restrict i E).comp z = curry b.map :=
      congrArg (Hom.comp (Sec.var (postAt K p) (restrict i P)).map) h
    exact ⟨(congrArg uncurry l).trans (uncurry_curry a),
      (congrArg uncurry r).trans (uncurry_curry b.map)⟩
  · rintro ⟨l,r⟩
    have x := congrArg curry l
    have y := congrArg curry r
    rw [curry_post, curry_uncurry] at x
    change curry ((uncurry z).comp (tensor (.id _) i)) = _ at y
    rw [curry_restrict, curry_uncurry] at y
    exact Hom.ext fun w => Subtype.ext (Prod.ext (Hom.at x w) (Hom.at y w))

def abstractBody (x : Body b) : Term b :=
  ⟨curry x.sectionOn.map, classify _ |>.mpr (by
    rw [uncurry_curry]
    exact ⟨x.sectionOn.lies, congrArg Sec.map x.boundary⟩)⟩

def openBody (t : Term b) : Body b :=
  let laws := (classify _).mp t.lies
  ⟨⟨uncurry t.map, laws.1⟩, Sec.ext laws.2⟩

theorem beta (x : Body b) : openBody (abstractBody x) = x := by
  have h : (openBody (abstractBody x)).sectionOn = x.sectionOn :=
    Sec.ext (uncurry_curry _)
  exact (show ∀ y z : Body b, y.sectionOn = z.sectionOn → y = z by
    rintro ⟨y,_⟩ ⟨z,_⟩ e; cases e; rfl) _ _ h

theorem eta (t : Term b) : abstractBody (openBody t) = t :=
  Sec.ext (curry_uncurry _)

def reindex (t : Term b) (g : Hom V W) :
    Term (i := i) (a := a.comp (over g L)) (b.pull (over g K)) :=
  ⟨t.map.comp g, (congrArg (fun f => Hom.comp f g) t.lies).trans (name_pull b g).symm⟩

theorem abstract_pull (x : Body b) (g : Hom V W) :
    abstractBody (x.pull g) = reindex (abstractBody x) g := Sec.ext (curry_pre _ _)

theorem open_pull (t : Term b) (g : Hom V W) :
    (openBody (reindex t g)).sectionOn = ((openBody t).pull g).sectionOn := rfl

def eval (t : Term b) (x : Hom W L) : Sec p (a.comp (pair (.id _) x)) :=
  (openBody t).sectionOn.pull (pair (.id _) x)

theorem eval_beta (u : Body b) (x : Hom W L) :
    eval (abstractBody u) x = u.sectionOn.pull (pair (.id _) x) := by
  rw [eval, beta]

theorem eval_boundary (t : Term b) (x : Hom W K) :
    eval t (i.comp x) = b.pull (pair (.id _) x) :=
  congrArg (fun y => Sec.pull y (pair (.id _) x)) (openBody t).boundary

theorem eval_pull (t : Term b) (g : Hom V W) (x : Hom W L) :
    eval (reindex t g) (x.comp g) = (eval t x).pull g := rfl

end RSTT.Simplicial.Families.Extension
