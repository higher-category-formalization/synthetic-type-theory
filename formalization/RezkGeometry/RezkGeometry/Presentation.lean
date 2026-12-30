import RezkGeometry.Read
import RezkGeometry.Assembly
import FiniteDiagrams

/-! Reconstruct a finite diagram and its two projections from the interpreted terms. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

namespace Presentation
open Pasting.Finite

def vertex (x : Hom W X) : Hom W (objects h).total :=
  assign h (Split.forget W) x

theorem objects_ext {b c : Hom W (objects h).total}
    (e : (objVar h).comp b = (objVar h).comp c) : b = c :=
  Hom.ext fun u => Subtype.ext (Prod.ext rfl (Hom.at e u))

def objectIso : Double.Equiv (objects h).total X :=
  ⟨objVar h,vertex h (.id _),fun _ => Subtype.ext (Prod.ext rfl rfl),fun _ => rfl⟩

abbrev pathAt (g : Hom W (lines h).total) := (generic h).f.comp (over g Line)
def toPower := curry (generic h).f

theorem lines_ext {b c : Hom W (lines h).total} (e : pathAt h b = pathAt h c) : b = c := by
  have i : (generic h).x.comp b = (generic h).x.comp c :=
    (congrArg (fun p => Hom.comp p b) (generic h).left.symm).trans
      ((congrArg src e).trans (congrArg (fun p => Hom.comp p c) (generic h).left))
  have j : (generic h).y.comp b = (generic h).y.comp c :=
    (congrArg (fun p => Hom.comp p b) (generic h).right.symm).trans
      ((congrArg tgt e).trans (congrArg (fun p => Hom.comp p c) (generic h).right))
  apply Pasting.inject h endIn (Pasting.ends (xVar h) (yVar h)) _ e
  have v := objects_ext h (b := (ys h).projection.comp ((lineBase h).comp b))
    (c := (ys h).projection.comp ((lineBase h).comp c)) i
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at v z) (Hom.at j z))

def lineOf (p : Pasting.Path W X) : Hom W (lines h).total :=
  Pasting.Edge.make h (xVar h) (yVar h) (assign h (vertex h (src p)) (tgt p)) p rfl rfl

theorem onLine (p : Pasting.Path W X) : pathAt h (lineOf h p) = p :=
  Pasting.Edge.computes h (xVar h) (yVar h) (assign h (vertex h (src p)) (tgt p)) p rfl rfl

theorem power_at (b : Hom W (lines h).total) : uncurry ((toPower h).comp b) = pathAt h b := by
  rw [toPower,uncurry_pre,uncurry_curry]

def lineIso : Double.Equiv (lines h).total (Double.power Line X) where
  hom := toPower h
  inv := lineOf h (uncurry (.id _))
  left := by
    have p := congrArg (fun k => Hom.comp k (over (toPower h) Line))
      (onLine h (uncurry (.id _)))
    exact fun {_ _} z => Hom.at (lines_ext h
      (b := (lineOf h (uncurry (.id _))).comp (toPower h)) (c := .id _)
      (p.trans (uncurry_curry (generic h).f))) z
  right := by
    let b := lineOf h (uncurry (Hom.id (Double.power Line X)))
    exact fun {_ _} z => Hom.at (uncurry_inj ((power_at h b).trans (onLine h _))) z

abbrev projection := (choices h).projection

def diagram (z : Hom W (choices h).total) : Data W X where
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

theorem realize_diagram (d : Data W X) : ∃ z : Hom W (choices h).total, diagram h z = d := by
  let g := lineOf h d.e
  obtain ⟨z,a,l,r⟩ := Arrow.existsPair h (generic h) g d.l d.r
    (d.l01.trans (onLine h d.e).symm) (d.r12.trans (onLine h d.e).symm)
    d.l02 d.r02 d.src_l12 d.tgt_l12 d.src_r01 d.tgt_r01
  exact ⟨z,Data.ext ((congrArg (pathAt h) a).trans (onLine h d.e)) l r⟩

def classify := (Pasting.Finite.equiv _ X).symm (diagram h (.id _))

theorem classify_at (z : Hom W (choices h).total) :
    Pasting.Finite.equiv W X ((classify h).comp z) = diagram h z := by
  rw [Pasting.Finite.natural,classify,_root_.Equiv.apply_symm_apply]
  rfl

def iso : Double.Equiv (choices h).total (Pow X) := by
  let v := realize_diagram h (Pasting.Finite.equiv (Pow X) X (.id _))
  let z := v.choose
  have q := v.choose_spec
  have e : (classify h).comp z = .id _ :=
    (Pasting.Finite.equiv _ X).injective ((classify_at h z).trans q)
  have j : z.comp (classify h) = .id _ := by
    apply diagram_ext h
    rw [← classify_at,← classify_at]
    exact congrArg (Pasting.Finite.equiv _ X) (congrArg (fun f => Hom.comp f (classify h)) e)
  exact ⟨classify h,z,Hom.at j,Hom.at e⟩

end Presentation

end
end RSTT.Simplicial.Split.Classified
