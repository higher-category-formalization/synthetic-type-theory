import FamilyTransfer.Lifts.Start

/-!
# Generalized elements of the start display

Extension values over the actual initial face, directed lifts in a display
and sections of (A.29) are compared without any fibrancy assumption.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Lift

open Directed

def initialData (f : Directed x y) (u : Sec p x) :
    Sec p ((f.run.comp (base W toLine)).comp (base W initialFace)) :=
  ⟨u.map.comp (fst _ _), Hom.ext fun z => (Hom.at u.lies z.1).trans
    ((Hom.at f.src z.1).symm.trans (congrArg f.run.app (Prod.ext rfl (Start.initial z.2).symm)))⟩

abbrev Terms (f : Directed x y) (u : Sec p x) :=
  Extension.Term (i := initialFace) (a := f.run.comp (base W toLine)) (initialData f u)

def term (l : Lift f u) : Terms f u := by
  refine ⟨curry (l.run.comp (base W toLine)), (Extension.classify _).mpr ?_⟩
  rw [uncurry_curry]
  refine ⟨congrArg (fun k => Hom.comp k (base W toLine)) l.lies, Hom.ext ?_⟩
  intro m n z
  refine Eq.trans ?_ (Hom.at l.starts z.1)
  exact congrArg l.run.app (Prod.ext rfl (Start.initial z.2))

def ofTerm (t : Terms f u) : Lift f u := by
  have h := (Extension.classify _).mp t.lies
  refine ⟨(uncurry t.map).comp (base W fromLine), ?_, Hom.ext ?_⟩
  · exact (congrArg (fun k => Hom.comp k (base W fromLine)) h.1).trans
      (Hom.ext fun z => congrArg f.run.app (Prod.ext rfl ((Simplex.iso 1).left z.2)))
  · intro m n z
    exact Hom.at h.2 (z, Start.pt m)

theorem ofTerm_term (l : Lift f u) : ofTerm l.term = l := by
  apply ext
  change (uncurry (curry (l.run.comp (base W toLine)))).comp (base W fromLine) = _
  rw [uncurry_curry]
  exact Hom.ext fun z => congrArg l.run.app (Prod.ext rfl ((Simplex.iso 1).left z.2))

theorem term_ofTerm (t : Terms f u) : (ofTerm t).term = t := by
  apply Sec.ext
  refine Eq.trans ?_ (curry_uncurry _)
  apply congrArg curry
  exact Hom.ext fun z => congrArg (uncurry t.map).app (Prod.ext rfl ((Simplex.iso 1).right z.2))

theorem term_pull (l : Lift f u) (g : Hom V W) :
    (l.pull g).term.map = l.term.map.comp g := curry_pre g (l.run.comp (base W toLine))

end Lift

namespace Start

def input (f : Directed x y) (u : Sec p x) : Hom W (Inputs p) :=
  Sec.extend (curry f.run) ⟨u.map, u.lies.trans (f.src.symm.trans (at_curry _ _).symm)⟩

def path (k : Hom W (Inputs p)) := uncurry ((Sec.drop _ _).comp k)
def first (k : Hom W (Inputs p)) := (Sec.var _ _).map.comp k

def arrow (k : Hom W (Inputs p)) :
    Directed ((path k).comp (pinAt W 0)) ((path k).comp (pinAt W 1)) :=
  ⟨path k, rfl, rfl⟩

def origin (k : Hom W (Inputs p)) : Sec p ((path k).comp (pinAt W 0)) :=
  ⟨first k, Hom.ext fun z => (k.app z).property⟩

theorem reconstruct (k : Hom W (Inputs p)) : input (arrow k) (origin k) = k := by
  apply Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext (Hom.at (curry_uncurry ((Sec.drop _ _).comp k)) z) rfl)

theorem classify (k : Hom W (Inputs p)) (l : Hom W (Double.power intervalObject E)) :
    (a29 p).comp l = k ↔
      p.comp (uncurry l) = path k ∧ (uncurry l).comp (pinAt W 0) = first k := by
  constructor
  · intro h
    rw [← h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h,g⟩
    have t : (postAt intervalObject p).comp l = (Sec.drop _ _).comp k := uncurry_inj h
    exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at t z) (Hom.at g z))

theorem named (f : Directed x y) (u : Sec p x) (l : Hom W (Double.power intervalObject E)) :
    (a29 p).comp l = input f u ↔
      p.comp (uncurry l) = f.run ∧ (uncurry l).comp (pinAt W 0) = u.map := by
  rw [classify, show path (input f u) = f.run from uncurry_curry _]
  rfl

theorem input_pull (f : Directed x y) (u : Sec p x) (g : Hom V W) :
    input (f.pre g) (u.pull g) = (input f u).comp g :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at (curry_pre g f.run) z) rfl)

/-- The two constructions of the name agree under the pullback comparison. -/
theorem name_input (f : Directed x y) (u : Sec p x) :
    (inputs p).hom.comp (Extension.name (a := f.run.comp (base W Directed.toLine))
      (i := initialFace) (Lift.initialData f u)) = input f u := by
  apply Hom.ext
  intro i j z
  apply Subtype.ext
  refine Prod.ext (Hom.ext ?_) (congrArg u.map.app (W.id z))
  intro m n q
  exact congrArg f.run.app (Prod.ext rfl ((Simplex.iso 1).left q.2))

end Start

namespace Lift

open Start

def sectionOf (l : Lift f u) : Sec (a29 p) (input f u) :=
  ⟨curry l.run, (named _ _ _).mpr (by rw [uncurry_curry]; exact ⟨l.lies,l.starts⟩)⟩

def ofSection (s : Sec (a29 p) (input f u)) : Lift f u :=
  let h := (named _ _ _).mp s.lies
  ⟨uncurry s.map, h.1, h.2⟩

theorem ofSection_sectionOf (l : Lift f u) : ofSection l.sectionOf = l := ext (uncurry_curry _)

theorem sectionOf_ofSection (s : Sec (a29 p) (input f u)) : (ofSection s).sectionOf = s :=
  Sec.ext (curry_uncurry _)

theorem term_section (l : Lift f u) :
    (lines E).hom.comp l.term.map = l.sectionOf.map :=
  Hom.ext fun _ => Hom.ext fun z => congrArg l.run.app (Prod.ext rfl ((Simplex.iso 1).left z.2))

end Lift

end RSTT.Simplicial.Families.Covariant
