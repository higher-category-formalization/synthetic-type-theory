import YonedaGeometry.Arrows
import YonedaGeometry.Call

/-! Interpret the identity argument by the constant line over the
given vertex, retaining the full terminal parameter. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

namespace Lines
open Pasting
variable (I : Input.{u}) (a : Hom terminal I.X) {W : Double.{u}}

abbrev arg : (T I).Value := ⟨a,rfl⟩

def idArg : ((arrows I a).pull (graph (arg I a))).Value := by
  refine ⟨curry (a.comp (fst _ Line)), (boundary I a (graph (arg I a)) _).mpr ?_⟩
  rw [uncurry_curry]
  exact ⟨(constant I a).property,rfl⟩

theorem point_eq :
    Probe.point (T I) (arrows I a) (arg I a) (idArg I a) = unit I a := by
  apply (represents I a terminal).injective
  apply Subtype.ext
  refine Eq.trans ?_ (recoverPath I a (constant I a)).symm
  change (genericLine I a).comp (over _ Line) = _
  rw [genericLine, ← uncurry_pre]
  exact uncurry_curry (a.comp (fst terminal Line))

def idBody (g : Hom W terminal.{u}) :
    Open.Body endIn ((family I).pull (over ((graph (arg I a)).comp g) Line))
      ((bdy I a).pull (over ((graph (arg I a)).comp g) Ends)) := by
  refine ⟨⟨(a.comp g).comp (fst W Line),rfl⟩,Sec.ext ?_⟩
  exact (Pasting.endpoints (fixed I a) (objAt I) ((graph (arg I a)).comp g)
    ((a.comp g).comp (fst W Line))).mpr ⟨rfl,rfl⟩

theorem readId {n m : Nat} {B : Open.Stage n} {e : Open.Env B m W} {x : Tm sig n m}
    (h : WF B.cube B.faces) (g : Hom W terminal.{u})
    (v : Eval (@I.model.table) e x (((T I).pull g).elem ((arg I a).pull g))) :
    Eval (@I.model.table) e (Segal.identity x)
      (((arrows I a).pull ((graph (arg I a)).comp g)).elem ((idArg I a).pull g)) := by
  have y := (termMode (@I.model.table)).point h v line
  have j := Eval.extLam (e := e) (t := @I.model.table) (x := x.ps .weaken) endIn (idBody I a g) y
  have q := congrArg (Tagged.Elem.mk (arrows I a).tag) (curry_pre g (a.comp (fst terminal Line)))
  exact Eq.mp (congrArg (Eval (@I.model.table) e (Segal.identity x)) q) j

abbrev D := I.atMap (target I a)
abbrev maps := (T I).pi ((arrows I a).pi (D I a))

theorem mapsName (h : IsReedyLeftFibration (map I.p)) :
    Named (@I.model.table) (I.atPoint h a) Input.funTy (maps I a) := by
  have b : Named (@I.model.table) (env I a h) cp (I.atMap (objAt I)) :=
    I.familyName _ _ _ WF.nil (fresh (T I).forget) (.var _ 0)
  exact .pi (aName I a h) (.pi (outName I a h) (b.shift WF.nil (arrows I a)))

end Lines

end
end RSTT.Simplicial.Split.External
