import ArrowColumns.Comparison
import FamilyTransfer.YonedaComparison.Comparison

/-!
# The strict based object represents synthetic fixed-source paths

The two presentations use different intervals. Both endpoint equations
are transported through the geometric comparison with the standard
one-simplex.
-/
namespace RSTT.Simplicial.Split.Parameter.OrdinarySlice
open Transfer Double Geometric Families Families.Covariant
open ArrowColumns (Presentation)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {X W : Double.{u}} {b : Hom Families.one X}

def global (b : Hom Families.one X) : Hom terminal.{u} X :=
  b.comp (Families.unique _)

def mark (b : Hom Families.one X) : Hom terminal.{u} (Based.Object b) :=
  (Based.identity b).map.comp (Families.unique _)

abbrev lineEquiv : Double.Equiv intervalObject Pasting.Line := liftIso (Simplex.iso 1)

def asPath (s : Hom W (Based.Object b)) : ArrowColumns.Based (global b) W :=
  ⟨(Based.line s).comp (base W lineEquiv.inv),by
    apply Hom.ext
    intro m n z
    have h : lineEquiv.inv.app (Pasting.start.app (m := m) (n := n) ()) =
        constAt (m := m) (d := 1) 0 := by
      rw [← ArrowColumns.start]
      exact (Simplex.iso 1).left _
    exact (congrArg (fun l => (Based.line s).app (z,l)) h).trans (Hom.at (Based.src s) z)⟩

def asDirected (z : ArrowColumns.Based (global b) W) :
    Directed (b.comp (Families.unique W)) (Pasting.tgt z.val) where
  run := z.val.comp (base W lineEquiv.hom)
  src := Hom.ext fun {m n} x =>
    (congrArg (fun l => z.val.app (x,l)) (ArrowColumns.start m n)).trans (Hom.at z.property x)
  tgt := Hom.ext fun {m n} x =>
    congrArg (fun l => z.val.app (x,l)) (ArrowColumns.finish m n)

def classify (z : ArrowColumns.Based (global b) W) : Hom W (Based.Object b) :=
  (Based.classify (asDirected z)).map

theorem classify_line (z : ArrowColumns.Based (global b) W) :
    Based.line (classify z) = z.val.comp (base W lineEquiv.hom) :=
  congrArg Directed.run (Based.read_classify (asDirected z))

def paths (b : Hom Families.one X) (W : Double.{u}) :
    Hom W (Based.Object b) ≃ ArrowColumns.Based (global b) W where
  toFun := asPath
  invFun := classify
  left_inv s := by
    apply Based.line_ext
    refine (classify_line (asPath s)).trans ?_
    exact Hom.ext fun z => congrArg (fun l => (Based.line s).app (z.1,l)) (lineEquiv.left z.2)
  right_inv z := by
    apply Subtype.ext
    change (Based.line (classify z)).comp _ = _
    rw [classify_line]
    exact Hom.ext fun p => congrArg (fun l => z.val.app (p.1,l)) (lineEquiv.right p.2)

theorem asPath_target (s : Hom W (Based.Object b)) :
    Pasting.tgt (asPath s).val = (Based.π b).comp s := by
  apply Hom.ext
  intro m n z
  have h : lineEquiv.inv.app (Pasting.finish.app (m := m) (n := n) ()) =
      constAt (m := m) (d := 1) 1 := by
    rw [← ArrowColumns.finish]
    exact (Simplex.iso 1).left _
  exact (congrArg (fun l => (Based.line s).app (z,l)) h).trans (Hom.at (Based.tgt s) z)

def standard (b : Hom Families.one X) :
    Presentation (global b) (Based.π b) (mark b) where
  e := paths b
  natural _ _ := rfl
  target := asPath_target
  unit := by
    apply Hom.ext
    intro m n z
    exact Hom.at (Based.identity_line b) (m := m) (n := n)
      ((),lineEquiv.inv.app z.2)

end
end RSTT.Simplicial.Split.Parameter.OrdinarySlice
