import FamilyTransfer.Geometry.Paths

/-!
# Dependent arrows and lifts with fixed source

RS 8.1 uses both endpoints of the actual shape. RS 8.4 keeps only the
initial endpoint. Both descriptions below use arbitrary parameters W.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

/-- An arrow in the total space with a specified projection. -/
structure Dhom (f : Directed x y) (u : Sec p x) (v : Sec p y) where
  arrow : Directed u.map v.map
  lies : p.comp arrow.run = f.run

namespace Dhom

@[ext] theorem ext {s t : Dhom f u v} (h : s.arrow.run = t.arrow.run) : s = t := by
  cases s; cases t; cases Directed.ext h; rfl

def pull (d : Dhom f u v) (g : Hom V W) : Dhom (f.pre g) (u.pull g) (v.pull g) :=
  ⟨d.arrow.pre g, congrArg (fun k => Hom.comp k (over g _)) d.lies⟩

open Directed

/-- The boundary of the dependent extension lies over the given base arrow. -/
def endsOver (f : Directed x y) (u : Sec p x) (v : Sec p y) :
    Sec p ((f.run.comp (base W toLine)).comp (base W edge)) := by
  refine ⟨(prescribe u.map v.map).comp (base W toEnds), ?_⟩
  have h : p.comp (prescribe u.map v.map) = prescribe x y := by
    apply Hom.ext
    intro m n z
    change p.app (if z.2.val 0 = 0 then u.map.app z.1 else v.map.app z.1) =
      if z.2.val 0 = 0 then x.app z.1 else y.app z.1
    split
    · exact Hom.at u.lies _
    · exact Hom.at v.lies _
  exact congrArg (fun k => Hom.comp k (base W toEnds)) (h.trans f.boundary.symm)

abbrev Terms (f : Directed x y) (u : Sec p x) (v : Sec p y) :=
  Extension.Term (a := f.run.comp (base W toLine)) (i := edge) (endsOver f u v)

def term (d : Dhom f u v) : Terms f u v := by
  refine ⟨d.arrow.term.map, (Extension.classify _).mpr ?_⟩
  change _ ∧ (uncurry (curry (d.arrow.run.comp (base W toLine)))).comp _ = _
  change p.comp (uncurry (curry (d.arrow.run.comp (base W toLine)))) = _ ∧ _
  rw [uncurry_curry]
  exact ⟨congrArg (fun k => Hom.comp k (base W toLine)) d.lies,
    congrArg (fun k => Hom.comp k (base W toEnds)) d.arrow.boundary⟩

def total (t : Terms f u v) : Arrows u.map v.map :=
  Diagrams.asFill ⟨t.map, uncurry_inj (((Extension.classify _).mp t.lies).2.trans
    (uncurry_curry _).symm)⟩

def ofTerm (t : Terms f u v) : Dhom f u v := by
  refine ⟨Directed.ofTerm (total t), ?_⟩
  have h := ((Extension.classify _).mp t.lies).1
  exact (congrArg (fun k => Hom.comp k (base W fromLine)) h).trans
    (Hom.ext fun z => congrArg f.run.app (Prod.ext rfl ((Simplex.iso 1).left z.2)))

theorem ofTerm_term (d : Dhom f u v) : ofTerm d.term = d :=
  ext (congrArg Directed.run (Directed.ofTerm_term d.arrow))

theorem term_ofTerm (t : Terms f u v) : (ofTerm t).term = t := by
  have h := congrArg Sec.map (Directed.term_ofTerm (total t))
  exact Sec.ext h

theorem pull_term (d : Dhom f u v) (g : Hom V W) :
    (d.pull g).term.map = d.term.map.comp g := d.arrow.pre_term g

end Dhom

/-- A partial boundary, with no choice of terminal value in the input. -/
structure Lift (f : Directed x y) (u : Sec p x) where
  run : Hom (prod W intervalObject) E
  lies : p.comp run = f.run
  starts : run.comp (pinAt W 0) = u.map

/-- The total space in RS 8.2 at f and u. -/
abbrev Outgoing (f : Directed x y) (u : Sec p x) := Σ v : Sec p y, Dhom f u v

namespace Lift

@[ext] theorem ext {s t : Lift f u} (h : s.run = t.run) : s = t := by
  cases s; cases t; cases h; rfl

def pull (t : Lift f u) (g : Hom V W) : Lift (f.pre g) (u.pull g) :=
  ⟨t.run.comp (over g _), congrArg (fun k => Hom.comp k (over g _)) t.lies,
    congrArg (fun k => Hom.comp k g) t.starts⟩

def endpoint (t : Lift f u) : Sec p y :=
  ⟨t.run.comp (pinAt W 1), (congrArg (fun k => Hom.comp k (pinAt W 1)) t.lies).trans f.tgt⟩

def arrow (t : Lift f u) : Dhom f u t.endpoint :=
  ⟨⟨t.run, t.starts, rfl⟩, t.lies⟩

def pack (t : Lift f u) : Outgoing f u := ⟨t.endpoint, t.arrow⟩

def forget (d : Outgoing f u) : Lift f u := ⟨d.2.arrow.run, d.2.lies, d.2.arrow.src⟩

theorem forget_pack (t : Lift f u) : forget t.pack = t := rfl

theorem pack_forget (d : Outgoing f u) : (forget d).pack = d := by
  rcases d with ⟨⟨v,h⟩,⟨⟨l,s,t⟩,e⟩⟩
  cases t
  rfl

theorem pack_pull (t : Lift f u) (g : Hom V W) :
    (t.pull g).pack = ⟨t.endpoint.pull g, t.arrow.pull g⟩ := rfl

theorem endpoint_pull (t : Lift f u) (g : Hom V W) :
    (t.pull g).endpoint = t.endpoint.pull g := rfl

end Lift

end RSTT.Simplicial.Families.Covariant
