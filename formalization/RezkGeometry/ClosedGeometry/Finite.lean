import ClosedGeometry.Inverses

/-! A finite weight for the actual displayed space of inverse data. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Parameter.Pasting
open Classified (Edges fits wall_iff bottomFace sideFace longFace)
open Binder
variable {W V : Double.{u}} (h : FamilyAt terminal.{u})

open Pasting.Finite
abbrev objects := h
abbrev objVar := Hom.id h.total
abbrev ys := fam h (objects h).total
abbrev yVar := elementAt h (objects h).total
abbrev xVar := (objVar h).comp (ys h).projection
abbrev lines := edge h (xVar h) (yVar h)
abbrev lineBase := (lines h).projection

def generic : Arrow (lines h).total h.total :=
  ⟨(xVar h).comp (lineBase h),(yVar h).comp (lineBase h),Segment.read h (xVar h) (yVar h) (.id _),
    Segment.fromPoint h _ _ _,Segment.toPoint h _ _ _⟩

abbrev choices := Arrow.both h (generic h)
abbrev overY := (lines h).sigma (choices h)
abbrev overX := (ys h).sigma (overY h)

abbrev pathAt (g : Hom W (lines h).total) := (generic h).f.comp (over g Line)
def toPower := curry (generic h).f

theorem lines_ext {b c : Hom W (lines h).total} (e : pathAt h b = pathAt h c) : b = c := by
  have i : (generic h).x.comp b = (generic h).x.comp c :=
    (congrArg (fun p => Hom.comp p b) (generic h).left.symm).trans
      ((congrArg src e).trans (congrArg (fun p => Hom.comp p c) (generic h).left))
  have j : (generic h).y.comp b = (generic h).y.comp c :=
    (congrArg (fun p => Hom.comp p b) (generic h).right.symm).trans
      ((congrArg tgt e).trans (congrArg (fun p => Hom.comp p c) (generic h).right))
  apply injectAt h endIn (Pasting.ends (xVar h) (yVar h)) _ e
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at i z) (Hom.at (congrArg (raw h) j) z))

def lineOf (p : Pasting.Path W h.total) : Hom W (lines h).total :=
  Segment.make h (xVar h) (yVar h) (assignAt h (src p) (tgt p)) p rfl
    (raw_inj h rfl)

theorem onLine (p : Pasting.Path W h.total) : pathAt h (lineOf h p) = p := by
  have r : tgt p = (yVar h).comp (assignAt h (src p) (tgt p)) := raw_inj h rfl
  exact Segment.computes h (xVar h) (yVar h) (assignAt h (src p) (tgt p)) p rfl r

abbrev projection := (choices h).projection

def diagram (z : Hom W (choices h).total) : Data W h.total where
  e := pathAt h ((projection h).comp z)
  l := Arrow.first h (generic h) z
  r := Arrow.second h (generic h) z
  l01 := (restriction h (Arrow.leftSides h (generic h))
    ((Arrow.splitL h (generic h)).hom.comp ((Arrow.leftMap h (generic h)).comp z))).1
  r12 := (restriction h (Arrow.rightSides h (generic h))
    ((Arrow.splitR h (generic h)).hom.comp ((Arrow.rightMap h (generic h)).comp z))).2.1
  l02 := (restriction h (Arrow.leftSides h (generic h))
    ((Arrow.splitL h (generic h)).hom.comp ((Arrow.leftMap h (generic h)).comp z))).2.2.trans
      (congrArg (fun x => Hom.comp x (((projection h).comp z).comp (fst W Line))) (generic h).left.symm)
  r02 := (restriction h (Arrow.rightSides h (generic h))
    ((Arrow.splitR h (generic h)).hom.comp ((Arrow.rightMap h (generic h)).comp z))).2.2.trans
      (congrArg (fun x => Hom.comp x (((projection h).comp z).comp (fst W Line))) (generic h).right.symm)

theorem diagram_ext {b c : Hom W (choices h).total} (e : diagram h b = diagram h c) : b = c :=
  Arrow.unique h (generic h) (lines_ext h (congrArg Data.e e)) (congrArg Data.l e) (congrArg Data.r e)

theorem realize_diagram (d : Data W h.total) : ∃ z : Hom W (choices h).total, diagram h z = d := by
  let g := lineOf h d.e
  obtain ⟨z,a,l,r⟩ := Arrow.existsPair h (generic h) g d.l d.r
    (d.l01.trans (onLine h d.e).symm) (d.r12.trans (onLine h d.e).symm)
    d.l02 d.r02 d.src_l12 d.tgt_l12 d.src_r01 d.tgt_r01
  exact ⟨z,Data.ext ((congrArg (pathAt h) a).trans (onLine h d.e)) l r⟩

def classify := (Pasting.Finite.equiv _ h.total).symm (diagram h (.id _))

theorem classify_at (z : Hom W (choices h).total) :
    Pasting.Finite.equiv W h.total ((classify h).comp z) = diagram h z := by
  rw [Pasting.Finite.natural,classify,_root_.Equiv.apply_symm_apply]
  rfl

def iso : Double.Equiv (choices h).total (Pow h.total) := by
  let v := realize_diagram h (Pasting.Finite.equiv (Pow h.total) h.total (.id _))
  let z := v.choose
  have q := v.choose_spec
  have e : (classify h).comp z = .id _ :=
    (Pasting.Finite.equiv _ h.total).injective ((classify_at h z).trans q)
  have j : z.comp (classify h) = .id _ := by
    apply diagram_ext h
    rw [← classify_at,← classify_at]
    exact congrArg (Pasting.Finite.equiv _ h.total) (congrArg (fun f => Hom.comp f (classify h)) e)
  exact ⟨classify h,z,Hom.at j,Hom.at e⟩

abbrev unfoldFields :=
  (Telescope.associated (ys h).forget (overY h).forget).trans
    (Telescope.associated (lines h).forget (choices h).forget)

def comparison : Comparison (overX h).projection (Pasting.Finite.source h.total) where
  source := (unfoldFields h).trans (iso h)
  target := Telescope.identity _
  comm z := by
    have e : (Pasting.Finite.source h.total).comp (classify h) =
        (generic h).x.comp (choices h).projection := by
      have q := Pasting.Finite.source_at (X := h.total) (classify h)
      have k := classify_at h (Hom.id _)
      exact q.trans ((congrArg (fun s => src (Pasting.Finite.Data.e s)) k).trans
        (congrArg (fun f => Hom.comp f (choices h).projection) (generic h).left))
    exact (Hom.at e ((unfoldFields h).hom.app z)).symm


end
end RSTT.Simplicial.Split.ClosedGeometry
